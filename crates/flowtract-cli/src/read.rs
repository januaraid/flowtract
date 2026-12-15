//! `flowtract read`: the I/O around the Lean reader of compiled artifacts.
//!
//! What this code does: it takes the options as typed, reads the files that `--compiled`,
//! `--compiled-incremental` and `--compiled-full-refresh` name, describes their bytes (`flowtract_core::read`),
//! starts the reader `flowtract-read`, writes the input document to its standard input,
//! reads its answer from its standard output, prints the answer (as the document, or
//! rendered as plain text, as the answer asks) and ends with the exit code the answer
//! states. It decides nothing else: an unknown or repeated option, a missing one, a wrong
//! value, a combination that is not supported, a path that is missing or of the wrong
//! kind, a file that is not JSON, the content of an artifact — all of this is handed over
//! and judged by the definitions of the formal specification that the reader runs. The
//! only refusals of this code are an argument list that is not pairs `--name value` (there
//! is nothing to hand over; exit code 2) and failures of the processing itself
//! (exit code 5): the reader cannot be started, ends with a status other than 0 (its exit
//! status 1 is a failure of its own processing), does not answer in the form of this
//! version, or a resource limit stopped the run.
//!
//! Resource limits (`--time-limit`, `--memory-limit`): the specification gives `read` these options and
//! leaves their enforcement to this program. They are enforced with the mechanism of `translate`
//! (`crate::bounded`, which says what is enforced on which operating system): one deadline for the whole run,
//! counted from the start of this code — the reader is killed at the deadline, and the reading of the files
//! and the building of the document, which run on a worker thread, are given up at the deadline; the memory
//! of the reader is limited on Windows and Linux only. A run a limit stops ends with exit code 5 and prints
//! no answer. Whether the options are valid is the reader's judgement like everything else; this code only
//! needs the two numbers, and no definition of the specification hands them over, so it reads them itself by
//! the rule of the specification (`bounded::Limits`): the value of an option typed exactly once that is a
//! positive decimal number, and the default otherwise (the reader refuses such a command line anyway).
//!
//! What is read from disk, and nothing else: for a path that is a file, that file; for a
//! path that is a directory, every regular file directly in it whose name ends in `.json`,
//! and every regular file below its subdirectory `compiled`. The named path itself is
//! followed if it is a symbolic link (the caller named it); inside a directory no symbolic
//! link is followed: it is listed with the error `symbolic link`. Nothing is written, no
//! compiler and no SQL is run, no network is used.
//!
//! Trust boundary: reading the files (the bytes described are the bytes the operating
//! system returned at that moment), SHA-256 and strict JSON parsing in `flowtract-core`,
//! the transport of the document to the reader and of the answer back, the start of the
//! executable found beside this one, and the plain-text rendering. The input document
//! carries the options as typed (so a path as the caller typed it), the names of the files
//! relative to the named directory, and the text of operating-system errors; no path is
//! resolved to an absolute one.

use std::fs;
use std::path::Path;
use std::time::Instant;

use flowtract_core::read as core;
use flowtract_core::value::Value;

use crate::bounded::{self, Bounds, Ended, Limits, Stopped, DEFAULT_LIMITS};
use crate::Outcome;

/// What `read` does and what it does not restrict, as stated in the usage text.
pub const READ_BOUNDARY: &str = "read: reads the compiled artifacts named (a file, or a directory: its *.json files and the files below its subdirectory compiled) and hands them to the reader flowtract-read, expected beside this executable, which runs the definitions of the formal specification and decides everything, including the options. It runs no compiler and no SQL, connects to nothing and writes no file. Which dbt directory holds which state (creation, incremental, full refresh) is the caller's statement. Exit code 0 of read means that reading succeeded; it is never a verification result.";

/// The options as typed: pairs `--name value`, names without the dashes, in order,
/// repetitions kept. Whether a name exists and a value is allowed is not decided here.
pub fn options(args: &[String]) -> Result<Vec<(String, String)>, Outcome> {
    options_of("read", args)
}

/// `options` for the operation named (the name appears in the message only).
pub fn options_of(operation: &str, args: &[String]) -> Result<Vec<(String, String)>, Outcome> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let Some(name) = args[i].strip_prefix("--") else {
            return Err(Outcome::Usage(format!("{} is not an option: {} takes pairs --name value", args[i], operation)));
        };
        let Some(value) = args.get(i + 1) else {
            return Err(Outcome::Usage(format!("option {} needs a value", args[i])));
        };
        out.push((name.to_string(), value.clone()));
        i += 2;
    }
    Ok(out)
}

const SYMLINK: &str = "symbolic link";

/// The name of a directory entry, and whether it is that name exactly (a name that is
/// not Unicode is shown with replacement characters and is never read).
fn entry_name(e: &fs::DirEntry) -> (String, bool) {
    let n = e.file_name();
    match n.to_str() {
        Some(s) => (s.to_string(), true),
        None => (n.to_string_lossy().into_owned(), false),
    }
}

/// Every regular file below `dir`, as text; `rel` is the path of `dir` relative to the
/// named directory, with `/`.
fn texts_below(dir: &Path, rel: &str, out: &mut Vec<(String, Value)>) {
    let entries = match fs::read_dir(dir) {
        Ok(e) => e,
        Err(e) => {
            out.push((rel.to_string(), core::not_read("path", rel, &format!("directory cannot be listed: {}", e))));
            return;
        }
    };
    for e in entries {
        let e = match e {
            Ok(e) => e,
            Err(e) => {
                out.push((rel.to_string(), core::not_read("path", rel, &format!("directory cannot be listed: {}", e))));
                continue;
            }
        };
        let (name, exact) = entry_name(&e);
        let path = format!("{}/{}", rel, name);
        let entry = if !exact {
            core::not_read("path", &path, "file name is not Unicode")
        } else {
            match e.file_type() {
                Err(e) => core::not_read("path", &path, &format!("cannot be examined: {}", e)),
                Ok(t) if t.is_symlink() => core::not_read("path", &path, SYMLINK),
                Ok(t) if t.is_dir() => {
                    texts_below(&e.path(), &path, out);
                    continue;
                }
                Ok(t) if t.is_file() => match fs::read(e.path()) {
                    Ok(bytes) => core::text_file(&path, &bytes),
                    Err(e) => core::not_read("path", &path, &format!("cannot be read: {}", e)),
                },
                Ok(_) => core::not_read("path", &path, "not a regular file"),
            }
        };
        out.push((path, entry));
    }
}

fn sorted(mut xs: Vec<(String, Value)>) -> Vec<Value> {
    xs.sort_by(|a, b| a.0.cmp(&b.0));
    xs.into_iter().map(|(_, v)| v).collect()
}

/// What `path` is on disk, described for the option `option`.
fn artifact(option: &str, path: &Path) -> Value {
    let unusable = |e: &std::io::Error| {
        let kind = if e.kind() == std::io::ErrorKind::NotFound { "missing" } else { "unreadable" };
        core::artifact(option, kind, &e.to_string(), Vec::new(), Vec::new())
    };
    let meta = match fs::metadata(path) {
        Ok(m) => m,
        Err(e) => return unusable(&e),
    };
    if meta.is_file() {
        return match fs::read(path) {
            Ok(bytes) => core::artifact(option, "file", "", vec![core::json_file("", &bytes)], Vec::new()),
            Err(e) => unusable(&e),
        };
    }
    if !meta.is_dir() {
        return core::artifact(option, "unreadable", "neither a regular file nor a directory", Vec::new(), Vec::new());
    }
    let entries = match fs::read_dir(path) {
        Ok(e) => e,
        Err(e) => return unusable(&e),
    };
    let mut files: Vec<(String, Value)> = Vec::new();
    let mut texts: Vec<(String, Value)> = Vec::new();
    for e in entries {
        let e = match e {
            Ok(e) => e,
            Err(e) => return unusable(&e),
        };
        let (name, exact) = entry_name(&e);
        let json = name.ends_with(".json");
        let compiled = name == "compiled";
        if !json && !compiled {
            continue;
        }
        let key = if json { "name" } else { "path" };
        let refused = if !exact {
            Some("file name is not Unicode".to_string())
        } else {
            match e.file_type() {
                Err(e) => Some(format!("cannot be examined: {}", e)),
                Ok(t) if t.is_symlink() => Some(SYMLINK.to_string()),
                Ok(t) if json && t.is_file() => match fs::read(e.path()) {
                    Ok(bytes) => {
                        files.push((name.clone(), core::json_file(&name, &bytes)));
                        None
                    }
                    Err(e) => Some(format!("cannot be read: {}", e)),
                },
                Ok(t) if compiled && t.is_dir() => {
                    texts_below(&e.path(), "compiled", &mut texts);
                    None
                }
                // a directory named *.json, a file named compiled: not what is read
                Ok(_) => None,
            }
        };
        if let Some(reason) = refused {
            let entry = core::not_read(key, &name, &reason);
            if json { files.push((name, entry)) } else { texts.push((name, entry)) }
        }
    }
    core::artifact(option, "directory", "", sorted(files), sorted(texts))
}

/// The input document for the options given: every occurrence of `compiled`,
/// `compiled-incremental` and `compiled-full-refresh` is read from disk, in the order typed.
pub fn input_document(options: &[(String, String)]) -> Value {
    let artifacts = options
        .iter()
        .filter(|(k, _)| k == "compiled" || k == "compiled-incremental" || k == "compiled-full-refresh")
        .map(|(k, v)| artifact(k, Path::new(v)))
        .collect();
    core::input(options, artifacts)
}

/// The input document, read as one consistent content: the artifacts are read, read again and compared (the
/// documents carry the bytes of every file as parsed and their SHA-256). All first readings come before all
/// second readings, so if no file was changed and changed back in between, every file had the content read
/// at the moment between the two. (Only the bytes are compared: unlike the copy of the Lean sources,
/// `area::Area::fill`, this reading does not look at which file a file is or when it was changed, so a
/// compile result whose files are replaced and replaced back between the readings is not seen.) A compile that is writing the artifacts while they are read — a mixture of
/// an old and a new compile result — is so not taken for a compile result: the reading is repeated a few
/// times and then given up (`Err`: the message; unusable input). Used by the operations whose answer rests
/// on the artifacts as a whole (`translate`, `verify`, `check`, `instruct`); `read` itself describes one
/// reading.
pub(crate) fn stable_input_document(options: &[(String, String)]) -> Result<Value, String> {
    let mut read = input_document(options);
    for attempt in 0..3 {
        if attempt > 0 {
            std::thread::sleep(std::time::Duration::from_millis(300));
        }
        let again = input_document(options);
        if again == read {
            return Ok(again);
        }
        read = again;
    }
    Err("the compiled artifacts kept changing while they were read (the files a --compiled... option names had other bytes, or were other files, at each of four readings): Flowtract reads one consistent content of the artifacts, the one they have at the start of the run. Run the command again when the compile has ended; nothing was read further".to_string())
}

/// Reading can meet deeply nested JSON: it runs on a thread with a large stack.
pub(crate) fn on_large_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> Result<T, Outcome> {
    match std::thread::Builder::new().stack_size(1 << 28).spawn(f).map(|h| h.join()) {
        Ok(Ok(v)) => Ok(v),
        _ => Err(Outcome::Failed("reading failed: the worker thread did not end normally".into())),
    }
}

/// Developer aid (`flowtract-dev read-input`): the input document `read` would hand to
/// the reader, printed instead. Starts nothing.
pub fn read_input(args: &[String]) -> Outcome {
    let options = match options(args) {
        Ok(o) => o,
        Err(o) => return o,
    };
    match on_large_stack(move || input_document(&options).text()) {
        Ok(text) => Outcome::Delivered(text),
        Err(o) => o,
    }
}

/// The limits of the run, from the options as typed (`bounded::Limits`).
fn limits_of(options: &[(String, String)]) -> Limits {
    let typed = |name: &str, default: u64| {
        let mut values = options.iter().filter(|(k, _)| k == name).map(|(_, v)| v.as_str());
        match (values.next(), values.next()) {
            (Some(v), None) => bounded::limit_value(v).unwrap_or(default),
            _ => default,
        }
    };
    Limits { seconds: typed("time-limit", DEFAULT_LIMITS.seconds), megabytes: typed("memory-limit", DEFAULT_LIMITS.megabytes) }
}

/// What a stopped run of `read` did not deliver.
const NOTHING: &str = "the reading was not finished and no answer is printed";

/// `flowtract read`: hands the artifacts to `reader` and reports its answer.
pub fn read(args: &[String], reader: &Path) -> Outcome {
    let started = Instant::now();
    let options = match options(args) {
        Ok(o) => o,
        Err(o) => return o,
    };
    let limits = limits_of(&options);
    let bounds = limits.bounds(started);
    let reader = reader.to_path_buf();
    bounded::within(bounds.deadline, "reading", limits.interrupted(Stopped::Time, NOTHING), move |_| read_inner(&options, &reader, &limits, &bounds))
}

/// One exchange with an executable of Flowtract (`who`: what it is, for the messages): `document` goes to its
/// standard input, its standard output comes back as text. Anything else is a failure of the processing: the
/// executable cannot be started, ends with a status other than 0, did not take the whole input or did not
/// write UTF-8. What it wrote to its standard error is passed on. With `bounds` the executable runs under the
/// limits of the run, and `stopped` says how a run ends that one of them stops.
pub(crate) fn exchange(exe: &Path, args: &[&str], who: &str, document: String, bounds: Option<&Bounds>, stopped: impl FnOnce(Stopped) -> Outcome) -> Result<String, Outcome> {
    exchange_with(bounded::command(exe, args), who, document, bounds, stopped)
}

/// `exchange` for a command the caller prepared (its directory and environment).
pub(crate) fn exchange_with(cmd: std::process::Command, who: &str, document: String, bounds: Option<&Bounds>, stopped: impl FnOnce(Stopped) -> Outcome) -> Result<String, Outcome> {
    let failed = |what: &str, detail: &str| Outcome::Failed(format!("the {} {}: {}", who, what, detail));
    let ended = bounded::run(cmd, document.into_bytes(), bounds).map_err(|e| failed("could not be started (it is expected beside this executable)", &e.to_string()))?;
    let (status, stdout, stderr, took_input) = match ended {
        Ended::Exited { status, stdout, stderr, took_input, .. } => (status, stdout, stderr, took_input),
        Ended::Stopped(by) => return Err(stopped(by)),
    };
    let stderr = String::from_utf8_lossy(&stderr).trim().to_string();
    match status.code() {
        Some(0) => {}
        Some(c) => return Err(failed(&format!("failed (exit {})", c), &stderr)),
        None => return Err(failed(&bounded::without_code(&status), &stderr)),
    }
    if !took_input {
        return Err(failed("ended before it had taken the whole input", &stderr));
    }
    if !stderr.is_empty() {
        eprintln!("{}", stderr);
    }
    String::from_utf8(stdout).map_err(|_| failed("gave an answer that cannot be used", "not UTF-8"))
}

fn read_inner(options: &[(String, String)], reader: &Path, limits: &Limits, bounds: &Bounds) -> Outcome {
    let document = input_document(options).text();
    let text = match exchange(reader, &[], "reader flowtract-read", document, Some(bounds), |by| limits.interrupted(by, NOTHING)) {
        Ok(t) => t,
        Err(o) => return o,
    };
    let failed = |what: &str, detail: &str| Outcome::Failed(format!("the reader flowtract-read {}: {}", what, detail));
    match core::answer(&text) {
        Ok(a) => {
            let text = if a.json { a.doc.text() } else { core::render(&a.doc).trim_end().to_string() };
            Outcome::Answered { code: a.exit, text }
        }
        Err(e) => failed("gave an answer that cannot be used", &e),
    }
}
