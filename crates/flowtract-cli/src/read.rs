//! `flowtract read`: the I/O around the Lean reader of compiled artifacts.
//!
//! What this code does: it takes the options as typed, reads the files that `--compiled`,
//! `--compiled-incremental` and `--compiled-full-refresh` name, describes their bytes (`flowtract_core::read`),
//! starts the reader `flowtract-read`, writes the input document to its standard input,
//! reads its answer from its standard output, prints the answer (as the document, or
//! rendered as plain text, as the answer asks) and ends with the exit code the answer
//! states. It decides nothing else about the command line or the artifacts: an unknown or repeated option, a missing one, a wrong
//! value, a combination that is not supported, a path that is missing or of the wrong
//! kind, a file that is not JSON, the content of an artifact — all of this is handed over
//! and judged by the definitions of the formal specification that the reader runs. The
//! only refusals of this code are an argument list that is not pairs `--name value` (there
//! is nothing to hand over; exit code 2), artifacts that keep changing while they are read
//! (unusable input, exit code 3: every file is read twice and looked at as `stable_input_document`
//! says, so that a compile that is writing the files is not taken for a compile result) and failures of the processing itself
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
//! followed if it is a link or lies below one (the caller named it): all named paths are resolved
//! in one step before anything is read (`stamp::pin`), everything is read below the resolved places, and
//! the entries on the way to each path must be the same after the second readings; inside a directory no symbolic
//! link or junction is followed: it is listed with the error `symbolic link`. Nothing is written, no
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
use std::path::{Path, PathBuf};
use std::time::Instant;

use flowtract_core::read as core;
use flowtract_core::value::Value;

use crate::bounded::{self, Bounds, Ended, Limits, Stopped, DEFAULT_LIMITS};
use crate::stamp::{self, Named, Pin, Stamp, Unsettled};
use crate::Outcome;

/// Which reading of the artifacts.
#[derive(Clone, Copy)]
pub(crate) enum Reading {
    /// One reading, without stamps (the developer aid `read-input`).
    Once,
    /// The first of two: the stamp of a file or directory (`stamp`) is taken before it is read, and not
    /// before its times lie far enough in the past.
    First,
    /// The second: the stamp is taken after the reading, and none of its times may lie after the start of
    /// the readings (the moment given).
    Second(i128),
}

/// What a reading of the artifacts saw besides the bytes: the stamps.
pub(crate) struct Seen {
    reading: Reading,
    /// Per named path, file and directory read: what it is called in a message, a detail that is compared
    /// and not printed (the place a named path resolved to), and its stamp.
    stamps: Vec<(String, String, Option<Stamp>)>,
    /// A file or directory whose stamp cannot be relied on (it is being written).
    moving: Option<String>,
}

/// A value that differs for different bytes (within one run of this program; compared, never printed).
fn digest(bytes: &[u8]) -> String {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    bytes.hash(&mut h);
    format!("{:016x}", h.finish())
}

impl Seen {
    fn new(reading: Reading) -> Seen {
        Seen { reading, stamps: Vec::new(), moving: None }
    }

    /// The bytes of the file at `path`, called `label`.
    fn file(&mut self, path: &Path, label: &str) -> std::io::Result<Vec<u8>> {
        use std::io::Read;
        let mut bytes = Vec::new();
        match self.reading {
            Reading::Once => return fs::read(path),
            Reading::First => match stamp::settled(path, false) {
                Ok((mut file, stamp)) => {
                    file.read_to_end(&mut bytes)?;
                    self.stamps.push((label.to_string(), digest(&bytes), Some(stamp)));
                }
                Err(Unsettled::Io(e)) => return Err(e),
                Err(Unsettled::Busy) => {
                    self.moving.get_or_insert(label.to_string());
                    return Err(std::io::Error::other("it is being written"));
                }
            },
            Reading::Second(start) => {
                let mut file = stamp::open(path, false)?;
                file.read_to_end(&mut bytes)?;
                let stamp = stamp::of(&file)?;
                if stamp.since(start, stamp::now()) {
                    self.moving.get_or_insert(label.to_string());
                }
                self.stamps.push((label.to_string(), digest(&bytes), Some(stamp)));
            }
        }
        Ok(bytes)
    }

    /// The entries of the directory at `path`, called `label`.
    fn list(&mut self, path: &Path, label: &str) -> std::io::Result<Vec<std::io::Result<fs::DirEntry>>> {
        match self.reading {
            Reading::Once => Ok(fs::read_dir(path)?.collect()),
            Reading::First => match stamp::settled(path, true) {
                Ok((_, stamp)) => {
                    self.stamps.push((label.to_string(), String::new(), Some(stamp)));
                    Ok(fs::read_dir(path)?.collect())
                }
                Err(Unsettled::Io(e)) => Err(e),
                Err(Unsettled::Busy) => {
                    self.moving.get_or_insert(label.to_string());
                    Err(std::io::Error::other("it is being written"))
                }
            },
            Reading::Second(start) => {
                let entries = fs::read_dir(path)?.collect();
                let stamp = stamp::of(&stamp::open(path, true)?)?;
                if stamp.since(start, stamp::now()) {
                    self.moving.get_or_insert(label.to_string());
                }
                self.stamps.push((label.to_string(), String::new(), Some(stamp)));
                Ok(entries)
            }
        }
    }
}

/// What `read` does and what it does not restrict, as stated in the usage text.
pub const READ_BOUNDARY: &str = "read: reads the compiled artifacts named (a file, or a directory: its *.json files and the files below its subdirectory compiled) and hands them to the reader flowtract-read, expected beside this executable, which runs the definitions of the formal specification and decides everything, including the options. Every file is read twice and must be the same file with the same bytes, size and times at both readings (not seen: a write through a memory mapping that is undone between the readings, times that are set back); links at or above the named paths are followed: all named paths are resolved in one step before anything is read, and the entries on the way to each (of a link: which entry it is, its times and its target; of any other entry: which entry it is) must be the same after the second readings (a path whose way through a link this program cannot take itself ends the run with 3; not seen: a link on the way that is pointed elsewhere and pointed back in quick succession between the two looks (on Windows the change time of a junction follows such a change with a lag), and a directory on the way that is no link and is exchanged by renames and exchanged back in between); links inside a named directory are not followed; artifacts or paths that keep changing while they are read end with 3. It runs no compiler and no SQL, connects to nothing and writes no file. Which dbt directory holds which state (creation, incremental, full refresh) is the caller's statement. Exit code 0 of read means that reading succeeded; it is never a verification result.";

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
fn texts_below(dir: &Path, rel: &str, out: &mut Vec<(String, Value)>, seen: &mut Seen, option: &str) {
    let entries = match seen.list(dir, &format!("{} {}", option, rel)) {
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
                    texts_below(&e.path(), &path, out, seen, option);
                    continue;
                }
                Ok(t) if t.is_file() => match seen.file(&e.path(), &format!("{} {}", option, path)) {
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

/// What the named path pinned as `pin` is on disk, described for the option `option`; `label`: what the
/// path is called in a message. Everything is read below the place the path was resolved to when it was
/// pinned (`stamp::pin`: all named paths in one step, before anything is read).
fn artifact(option: &str, pin: &Pin, seen: &mut Seen, label: &str) -> Value {
    let unusable = |e: &std::io::Error| {
        let kind = if e.kind() == std::io::ErrorKind::NotFound { "missing" } else { "unreadable" };
        core::artifact(option, kind, &e.to_string(), Vec::new(), Vec::new())
    };
    let path = match &pin.place {
        Ok(place) => place.as_path(),
        Err((missing, said)) => return core::artifact(option, if *missing { "missing" } else { "unreadable" }, said, Vec::new(), Vec::new()),
    };
    let meta = match fs::metadata(path) {
        Ok(m) => m,
        Err(e) => return unusable(&e),
    };
    if meta.is_file() {
        return match seen.file(path, label) {
            Ok(bytes) => core::artifact(option, "file", "", vec![core::json_file("", &bytes)], Vec::new()),
            Err(e) => unusable(&e),
        };
    }
    if !meta.is_dir() {
        return core::artifact(option, "unreadable", "neither a regular file nor a directory", Vec::new(), Vec::new());
    }
    let entries = match seen.list(path, label) {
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
                Ok(t) if json && t.is_file() => match seen.file(&e.path(), &format!("{} {}", label, name)) {
                    Ok(bytes) => {
                        files.push((name.clone(), core::json_file(&name, &bytes)));
                        None
                    }
                    Err(e) => Some(format!("cannot be read: {}", e)),
                },
                Ok(t) if compiled && t.is_dir() => {
                    texts_below(&e.path(), "compiled", &mut texts, seen, label);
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
    let paths: Vec<PathBuf> = Named::paths(&named(options));
    // one reading, nothing compared: a path whose chain keeps changing is resolved as it is found
    let pins = stamp::pin(&paths, false).unwrap_or_else(|_| paths.iter().map(|p| Pin::unpinned(p)).collect());
    reading(options, Reading::Once, &pins).0
}

/// The options that name compiled artifacts, in the order typed.
fn artifact_options(options: &[(String, String)]) -> impl Iterator<Item = &(String, String)> {
    options.iter().filter(|(k, _)| k == "compiled" || k == "compiled-incremental" || k == "compiled-full-refresh")
}

/// The paths the artifact options name, in the order typed (to be pinned with `stamp::pin`).
pub(crate) fn named(options: &[(String, String)]) -> Vec<Named> {
    artifact_options(options).enumerate().map(|(i, (k, v))| Named { called: format!("the path of --{} (the {}. artifact option)", k, i + 1), typed: v.clone(), path: stamp::absolute(Path::new(v)) }).collect()
}

/// The path, as the caller would write it, of something a reading saw under the name `label` (`Seen`: what
/// the named path is called, and behind it the path below that directory, if there is one).
fn as_written(options: &[(String, String)], label: &str) -> String {
    named(options)
        .iter()
        .find_map(|n| label.strip_prefix(n.called.as_str()).map(|below| if below.is_empty() { n.typed.clone() } else { format!("{}/{}", n.typed.trim_end_matches(['/', '\\']), below.trim_start()) }))
        .unwrap_or_default()
}

/// One reading of the artifacts the options name, below the places their paths were pinned to (`pins`:
/// one per path of `named`, in that order): the input document, and what the reading saw.
pub(crate) fn reading(options: &[(String, String)], reading: Reading, pins: &[Pin]) -> (Value, Seen) {
    let mut seen = Seen::new(reading);
    let labels = named(options);
    let artifacts = artifact_options(options).zip(pins).zip(&labels).map(|(((k, _), pin), n)| artifact(k, pin, &mut seen, &n.called)).collect();
    (core::input(options, artifacts), seen)
}

/// Whether a first and a second reading agree: the documents (which carry the bytes of every file as
/// parsed and their SHA-256), the places the named paths resolved to, and the stamps of every file and
/// directory read. `Err`: the path that differs, as the caller would write it (`options`: as typed; empty
/// where there is none), and how, without a path of the machine.
pub(crate) fn agree(options: &[(String, String)], first: &(Value, Seen), second: &(Value, Seen)) -> Result<(), (String, String)> {
    if let Some(moving) = first.1.moving.as_ref().or(second.1.moving.as_ref()) {
        return Err((as_written(options, moving), format!("{} was being written while it was read (a time of its last change is too close to the reading, or lies after its start)", moving)));
    }
    let sorted = |seen: &Seen| {
        let mut stamps = seen.stamps.clone();
        stamps.sort_by(|a, b| a.0.cmp(&b.0));
        stamps
    };
    let (a, b) = (sorted(&first.1), sorted(&second.1));
    if a != b {
        let differs = a.iter().find(|x| !b.contains(x)).or_else(|| b.iter().find(|x| !a.contains(x))).map(|x| x.0.clone()).unwrap_or_default();
        return Err((as_written(options, &differs), format!("{} was changed, replaced, added or removed between the two readings (which file or directory it is, its size or the times of its last change)", differs)));
    }
    if first.0 != second.0 {
        // (every file read is among the stamps with a value of its bytes: this is not expected)
        return Err((String::new(), "what was read differs at the second reading".to_string()));
    }
    Ok(())
}

/// The input document, read as one consistent content, for `read` (the operations that also build a Lean
/// project read the artifacts in the same two passes as the sources: `area::Area::fill`). Every file is read
/// twice; with both readings the stamp of the file is taken (`stamp`: which file it is, its size, the times
/// of its last change), before the first reading and after the second, and likewise the stamp of every
/// directory that is listed; documents and stamps must agree. All first readings come before all second
/// readings, so every file had the content read at the moment between the two — as far as stamps show a
/// change (the head of `stamp` says what they do not show: a write through a memory mapping, times set
/// back). A compile that is writing the artifacts while they are read — a mixture of an old and a new
/// compile result — is so not taken for a compile result: the reading is repeated a few times and then
/// given up (`Err`: the message; unusable input).
pub(crate) fn stable_input_document(options: &[(String, String)]) -> Result<Value, String> {
    let mut difference = (String::new(), String::new());
    let named = named(options);
    let paths = Named::paths(&named);
    for attempt in 0..3 {
        if attempt > 0 {
            std::thread::sleep(std::time::Duration::from_millis(300));
        }
        let start = stamp::now();
        let chain_moves = |i: usize| named.get(i).map(|n| (n.typed.clone(), format!("{}: a link or a directory at or above it was exchanged or pointed elsewhere while the artifacts were read", n.called))).unwrap_or_default();
        // every named path is pinned in one step before anything is read, and again after everything was read twice
        let pins = match stamp::pin(&paths, true) {
            Ok(pins) => pins,
            Err(stamp::Unpinned(i, Some(by))) => return Err(format!("{}: {}. Nothing was read further", by.cause(), named[i].blocked(&by))),
            Err(stamp::Unpinned(i, None)) => {
                difference = chain_moves(i);
                continue;
            }
        };
        let first = reading(options, Reading::First, &pins);
        let second = reading(options, Reading::Second(start), &pins);
        if let Err(what) = agree(options, &first, &second) {
            difference = what;
            continue;
        }
        match stamp::pin(&paths, false) {
            Ok(again) if again == pins && !again.iter().any(|p| p.since(start, stamp::now())) => return Ok(second.0),
            Ok(again) => difference = chain_moves((0..pins.len()).find(|&i| again.get(i) != pins.get(i) || pins[i].since(start, stamp::now())).unwrap_or(0)),
            Err(stamp::Unpinned(i, _)) => difference = chain_moves(i),
        }
    }
    Err(format!(
        "sourcesChanging: the compiled artifacts kept changing while they were read (3 attempts of two readings each; the last difference, at {}: {}): Flowtract reads one consistent content of the artifacts. What to do: wait until the compile has ended and nothing is writing the files, and run the command again; nothing was read further",
        if difference.0.is_empty() { "no single path" } else { &difference.0 },
        difference.1
    ))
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
    let document = match stable_input_document(options) {
        Ok(document) => document.text(),
        Err(m) => return Outcome::Input(m),
    };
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
