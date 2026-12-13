//! `flowtract translate`: the I/O around the Lean translator of compiled SQL.
//!
//! What this code does, in this order (the real order; where an end of the run is decided is said per step):
//! 1. takes the options as typed (pairs `--name value`, as `read` does) and asks the translator
//!    (`flowtract-translate --check-options`, `Flowtract.Translate.proceed?`) for the judgement of the command
//!    line. It answers the end of the run, which is printed as it is, or `proceed` with the resource limits of
//!    the run and the end to print when one of them stops it. This first call is made before any limit is
//!    known and is itself not bounded; the time it takes counts towards the time limit;
//! 2. loads the analyzer bundle (built into this program; `flowtract-dev` can name a directory instead) and
//!    computes the SHA-256 of its two files (a build without a bundle ends here: 5);
//! 3. reads the files `--compiled`, `--compiled-incremental` and `--compiled-full-refresh` name and describes
//!    them exactly as `read` does (the same code: `read::input_document`; nothing is judged here, a file that
//!    cannot be read is described as such for the translator);
//! 4. starts the model generator `flowtract-model` in the project `--project` names, asking for the declared
//!    schemas of the external input tables (the Lean constant `[catalog] schemas` of `flowtract.toml`), and
//!    takes what it prints. **A project that cannot be used ends the run here, decided by this code** (see
//!    below) — before the translator has judged the reading of the artifacts, because the protocol has no
//!    step without schemas;
//! 5. asks the analyzer module for its identity;
//! 6. repeats: starts the translator `flowtract-translate`, writes one document to its standard input
//!    (everything above, and the answers to every request of the earlier rounds) and reads one step from its
//!    standard output. A step `need` lists requests for the analyzer module and states `roundsLeft`: each
//!    request is run in a fresh instance under the limits `ENGINE`, and its answer (status byte and payload,
//!    or the text of a trap) is appended. A step `final` carries the exit code, the texts to print and, for a
//!    delivered translation of an invocation with `--out`, the one file to write. There is no constant for
//!    the number of rounds here: a `need` whose `roundsLeft` is not smaller than that of the `need` before
//!    it, and any `need` after one that stated 0, is a failure (5), as the specification says;
//! 7. writes that file into the directory `--out` names, prints the texts as they are, and ends with the exit
//!    code the translator decided.
//!
//! It decides nothing about the command line, SQL, schemas, the supported range, the bundle or the limits:
//! the translator runs the definitions of the formal specification (`Flowtract.Translate`: `proceed?`,
//! `step`, `StepOutput.final?`, `outputFileName`, `interruptedFinal`) and gets all of it reported (the options
//! as typed are in the `read` document; the hashes, the identity text, the runtime and the limits applied to
//! the analyzer are in `bundle`). Requests and payloads are bytes to this code; it never looks inside. The
//! fields `framework`, `dialect`, `engine`, `target` and `format` of the document are the value of the option
//! if it was typed exactly once and empty otherwise.
//!
//! What this code decides itself, because no definition of the formal specification does:
//! * an argument list that is not pairs `--name value` is wrong use (2), as for `read`: there is nothing to
//!   hand over;
//! * a project whose `flowtract.toml` cannot be used or names no `schemas` constant is unusable input (3), and
//!   so is a project the generator refuses (its exit codes 2 and 3; the reading of the generator's exit codes
//!   is the one of `docs`); any other end of the generator is a failure (5);
//! * the enforcement of the permission `Flowtract.Effects.allowed` on real paths, which the specification
//!   leaves to the implementation. `Effects.writable` says: the directory `--out` names, which is none of the
//!   directories the invocation reads, and a plain file name. On real paths (symbolic links of the existing
//!   parts resolved): the output directory must not be the project directory itself, and neither the
//!   directory nor the file may be, or lie inside, something the invocation reads — a path `--compiled...`
//!   names, `flowtract.toml`, the library directory of the project and its `.lake` directory. Any other
//!   directory inside the project is allowed. An existing file is replaced only with `--overwrite yes`. A
//!   write that is not permitted ends the run as unusable input (3) and nothing of the translation is
//!   printed. The directory is created if it does not exist. A new file is created exclusively (an existing
//!   name, also a link, is never followed); a replacement is written to a new file beside it and moved over
//!   the name, which replaces a link and does not follow it. Not covered: a directory of the path that is
//!   exchanged for a link while this code runs.
//!
//! Resource limits (`--time-limit`, `--memory-limit`; the values and the end of a stopped run are the
//! translator's, `proceed`). What this code enforces, and what it does not:
//! * time — one deadline for the whole run, counted from the start of this code. A started program
//!   (`flowtract-model`, `flowtract-translate`) is killed at the deadline (`bounded::run`). Everything else
//!   (reading the files, compiling and calling the analyzer module, building the documents) runs on a worker
//!   thread; at the deadline the run ends with the stated end and the process exits, which ends the worker,
//!   whatever it is doing. A call of the analyzer is in addition bounded by its fuel. The output file is
//!   written under a lock, and that it was written is recorded under the same lock: a run stopped by the
//!   deadline writes nothing afterwards, and a run whose file was already written completely when the
//!   deadline came ends with the end the translator decided, not with "no file was written". Not covered:
//!   the first call of the translator (step 1), and the printing of the end itself;
//! * memory — per started program, on Windows and Linux only (`bounded`): its memory is sampled every few
//!   milliseconds and it is killed at the limit; on Windows the system in addition refuses memory beyond
//!   the limit plus one eighth. **There is no memory limit on any other system (macOS among them).** The
//!   analyzer module has the fixed memory limit of `ENGINE`, which the option does not change. The memory
//!   of this process itself — the documents, and the compilation of the analyzer module (about 1 GiB) — is
//!   not bounded by the option;
//! * a started program that outlives this one — if this program itself is killed, a program it started
//!   ends with it on Windows (the job object is closed); on Linux and macOS it may be left running.
//!
//! Failures of the processing itself (5): this build contains no analyzer bundle; the bundle cannot be
//! loaded or does not state its identity; the generator or the translator cannot be started, ends
//! abnormally (the translator ends with 1 when its input is not what the protocol says, for example an
//! object with a repeated key) or answers in a form that is not the one of this version; a step that breaks
//! the protocol (a request identifier asked twice, a step `need` without a request or without a falling
//! `roundsLeft`, an entry that is not one of the interface, bytes that are not lower-case hex, an exit code
//! that is not one of 0, 2, 3, 4, 5, a file with a name that is not plain, a file without `--out` or with an
//! exit code other than 0); the output file cannot be written; a limit stopped the run.
//!
//! Run-time behaviour: no network, no compiler, no SQL is run anywhere but inside the analyzer module, which
//! has no access to anything. The only file written is the one in the directory `--out` names. The generator
//! loads the compiled Lean modules of the project, with the trust boundary `docs` states; like every Lean
//! program that loads compiled modules it needs the shared library of the Lean toolchain, which this program
//! does not locate (as for `docs`: the caller's environment has to provide it — on Windows the `bin`
//! directory of the toolchain on `PATH`, elsewhere its `lib/lean` directory on the library path).

use std::collections::HashSet;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{mpsc, Arc, Mutex};
use std::time::{Duration, Instant};

use flowtract_analyzer::{Bundle, Limits, Reply};
use flowtract_core::read::sha256_hex;
use flowtract_core::value::{self, Value};

use crate::bounded::{self, Bounds, Ended, Stopped};
use crate::read::{input_document, options_of};
use crate::{project, shown, Outcome};

/// What `translate` does and what it does not restrict, as stated in the usage text.
pub const TRANSLATE_BOUNDARY: &str = "translate: reads the compiled artifacts named as read does, asks the model generator flowtract-model for the schemas the project declares (it loads the compiled Lean modules of the project: the trust boundary of docs applies), runs the analyzer module built into this program (WebAssembly without imports: it reaches no file, clock or network) on the requests the translator flowtract-translate states, and prints what the translator decides; both executables are expected beside this one. It runs no compiler, connects to nothing, sends no SQL anywhere and writes only one file into the directory --out names (an existing file only with --overwrite yes, never into the project directory itself or a place the invocation reads). The generator needs the shared library of the Lean toolchain on the library path of the caller. --time-limit (seconds, the whole run) and --memory-limit (megabytes, each started program) are enforced by this program: a started program is killed at the deadline. The memory limit is applied on Windows and Linux only, by sampling the memory of a started program every few milliseconds and killing it at the limit (on Windows the system in addition refuses memory beyond the limit plus one eighth); there is no memory limit on any other system (macOS among them). The analyzer module has its own fixed limits, and the memory of this program itself is not bounded. If this program itself is killed, a program it started ends with it on Windows; on Linux and macOS it may be left running. Exit code 0 of translate means that the translation was delivered; it is never a verification result.";

/// The limits applied to every call of the analyzer module. They are reported to the translator, which
/// compares them with the pinned ones; changing them here without the Lean side ends every run with 5.
///
/// PROVISIONAL values, from the measurements of the analyzer investigation (stack: 3,000 nested terms pass
/// at 8 MiB; memory: the module starts at 64 MiB and peaked at 99 MiB; fuel: about 7.6 units per nanosecond,
/// 22.8 G for a statement of 10,000 columns).
pub const ENGINE: Limits = Limits { max_wasm_stack: 8 << 20, memory_limit: 1 << 30, fuel: 100_000_000_000 };

const INPUT_SCHEMA: &str = "flowtract-translate-input/1";
const STEP_SCHEMA: &str = "flowtract-translate-step/1";
const TRANSLATOR: &str = "translator flowtract-translate";

/// Where the parts of Flowtract that `translate` starts and loads are.
#[derive(Debug, Clone)]
pub struct Tools {
    /// The Lean translator `flowtract-translate`.
    pub translator: PathBuf,
    /// The Lean model generator `flowtract-model`.
    pub generator: PathBuf,
    /// A directory with `flowtract_analyzer.wasm` and `flowtract_analyzer.desc` to use instead of the bundle
    /// built into this program. For developers (`flowtract-dev`); the product never sets it.
    pub analyzer_bundle: Option<PathBuf>,
    /// Instead of the end of the run, print the document of the round that the translator answered with its
    /// step `final` (the complete hand-over, with every answer of the analyzer). Nothing is written. For
    /// developers (`flowtract-dev translate-input`): the means to run the translator by hand.
    pub print_last_input: bool,
}

/// The limits of a run and what is printed when one of them stops it, as the translator stated them.
struct Run {
    bounds: Bounds,
    on_time: (i32, String, String),
    on_memory: (i32, String, String),
}

impl Run {
    fn stopped(&self, by: Stopped) -> Outcome {
        let (code, stdout, stderr) = match by {
            Stopped::Time => self.on_time.clone(),
            Stopped::Memory => self.on_memory.clone(),
        };
        Outcome::Final { code, stdout: Some(stdout), stderr }
    }
}

/// The state of the output file. The worker writes the file under this lock and records that it did; a run
/// stopped by the deadline looks at the state under the same lock, and closes it only if nothing was written.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Written {
    /// Not written; it may still be written.
    NotYet,
    /// Not written, and never to be written: the deadline stopped the run.
    Never,
    /// Written completely.
    Done,
}

type Gate = Arc<Mutex<Written>>;

/// `flowtract translate`.
pub fn translate(args: &[String], tools: &Tools) -> Outcome {
    let started = Instant::now();
    let options = match options_of("translate", args) {
        Ok(o) => o,
        Err(o) => return o,
    };
    // --- the judgement of the command line and the limits of the run, by the translator
    let run = match command_line(&options, tools, started) {
        Ok(r) => r,
        Err(o) => return o,
    };
    let (on_time, deadline) = (run.stopped(Stopped::Time), run.bounds.deadline);
    let gate: Gate = Arc::new(Mutex::new(Written::NotYet));
    let (tools, worker_gate) = (tools.clone(), gate.clone());
    let (done, result) = mpsc::channel();
    let worker = std::thread::Builder::new().stack_size(1 << 28).spawn(move || {
        let outcome = match translate_inner(&options, &tools, &run, &worker_gate) {
            Ok(o) | Err(o) => o,
        };
        let _ = done.send(outcome);
    });
    if worker.is_err() {
        return failed("translation failed: the worker thread could not be started");
    }
    // a started program is killed by the worker at the deadline; a little later everything else is given up
    let patience = deadline.saturating_duration_since(Instant::now()) + Duration::from_millis(500);
    match result.recv_timeout(patience) {
        Ok(o) => o,
        Err(mpsc::RecvTimeoutError::Disconnected) => failed("translation failed: the worker thread did not end normally"),
        Err(mpsc::RecvTimeoutError::Timeout) => {
            // under the lock: either the file was written completely, or it is never written
            let Ok(mut state) = gate.lock() else {
                return failed("translation failed: the worker thread did not end normally");
            };
            // the worker ended while this thread was waking up: its end is the end of the run
            if let Ok(o) = result.try_recv() {
                return o;
            }
            if *state == Written::Done {
                // the file is there: "no file was written" would be false. The worker has only its end left to
                // hand over, and that end is what is reported.
                drop(state);
                return result.recv_timeout(Duration::from_secs(10)).unwrap_or_else(|_| {
                    failed("the time limit was reached after the output file had been written completely, and the run did not hand over its end: the file is there, the end of the run is not known")
                });
            }
            *state = Written::Never;
            // the worker is left where it is; the process ends when the caller has printed this
            on_time
        }
    }
}

/// One call of the translator: `document` to its standard input, its step back.
fn ask(tools: &Tools, args: &[&str], document: String, run: Option<&Run>) -> Result<Value, Outcome> {
    let who = |what: &str, detail: &str| failed(format!("the {} {}: {}", TRANSLATOR, what, detail));
    let ended = bounded::run(bounded::command(&tools.translator, args), document.into_bytes(), run.map(|r| &r.bounds))
        .map_err(|e| who("could not be started (it is expected beside this executable)", &e.to_string()))?;
    let (status, stdout, stderr, took_input) = match ended {
        Ended::Exited { status, stdout, stderr, took_input } => (status, stdout, stderr, took_input),
        Ended::Stopped(by) => return Err(run.map(|r| r.stopped(by)).unwrap_or_else(|| failed("a program was stopped without a limit"))),
    };
    let stderr = String::from_utf8_lossy(&stderr).trim().to_string();
    match status.code() {
        Some(0) => {}
        // also its exit code 1: the input was not what the protocol says (for example a repeated key)
        Some(c) => return Err(who(&format!("failed (exit {})", c), &stderr)),
        None => return Err(who("ended without an exit code", &stderr)),
    }
    if !took_input {
        return Err(who("ended before it had taken the whole input", &stderr));
    }
    if !stderr.is_empty() {
        eprintln!("{}", stderr);
    }
    step_of(&String::from_utf8(stdout).map_err(|_| who("gave an answer that cannot be used", "not UTF-8"))?)
}

/// Step 1: the end of the run the command line alone decides (`Err`), or the limits of the run.
fn command_line(options: &[(String, String)], tools: &Tools, started: Instant) -> Result<Run, Outcome> {
    let typed = Value::Arr(options.iter().map(|(k, v)| Value::Arr(vec![Value::s(k), Value::s(v)])).collect()).text();
    let checked = ask(tools, &["--check-options"], typed, None)?;
    match text(&checked, "kind")? {
        "proceed" => {}
        "final" => {
            let (code, stdout, stderr) = final_step(&checked)?;
            return Err(Outcome::Final { code, stdout: Some(stdout), stderr });
        }
        other => return Err(protocol(format!("kind {} for the command line", other))),
    }
    let limit = |name: &str| match checked.get("limits").and_then(|l| l.get(name)) {
        Some(Value::Num(n)) => n.parse::<u64>().map_err(|_| protocol(format!("limit {} is not a natural number", name))),
        _ => Err(protocol(format!("no limit {}", name))),
    };
    let (seconds, megabytes) = (limit("timeSeconds")?, limit("memoryMegabytes")?);
    let end = |name: &str| -> Result<(i32, String, String), Outcome> {
        let stated = checked.get("interrupted").and_then(|i| i.get(name)).ok_or_else(|| protocol(format!("no end for the {} limit", name)))?;
        if stated.get("file").is_some() {
            return Err(protocol("an interrupted run with a file to write"));
        }
        final_step(stated)
    };
    let deadline = started.checked_add(Duration::from_secs(seconds)).ok_or_else(|| protocol("a time limit that cannot be applied"))?;
    Ok(Run { bounds: Bounds { deadline, memory: megabytes.saturating_mul(1 << 20) }, on_time: end("time")?, on_memory: end("memory")? })
}

fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        out.push(DIGITS[(b >> 4) as usize] as char);
        out.push(DIGITS[(b & 15) as usize] as char);
    }
    out
}

/// Lower-case hex only.
fn unhex(text: &str) -> Option<Vec<u8>> {
    let digit = |c: u8| match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        _ => None,
    };
    let t = text.as_bytes();
    if t.len() % 2 != 0 {
        return None;
    }
    t.chunks(2).map(|p| Some(digit(p[0])? << 4 | digit(p[1])?)).collect()
}

fn obj(members: Vec<(&str, Value)>) -> Value {
    Value::Obj(members.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}

fn num(n: impl ToString) -> Value {
    Value::Num(n.to_string())
}

/// The values of an option, in the order typed.
fn values<'a>(options: &'a [(String, String)], name: &str) -> Vec<&'a str> {
    options.iter().filter(|(k, _)| k == name).map(|(_, v)| v.as_str()).collect()
}

/// The value of an option typed exactly once; empty otherwise (the translator has the options as typed).
fn once(options: &[(String, String)], name: &str) -> Value {
    match values(options, name)[..] {
        [v] => Value::s(v),
        _ => Value::s(""),
    }
}

fn failed(what: impl Into<String>) -> Outcome {
    Outcome::Failed(what.into())
}

/// Where `path` is once symbolic links are resolved, also when its last parts do not exist yet.
fn located(path: &Path) -> Option<PathBuf> {
    let mut base = path.to_path_buf();
    let mut rest: Vec<std::ffi::OsString> = Vec::new();
    while fs::symlink_metadata(&base).is_err() {
        let name = base.file_name()?.to_os_string();
        if name == ".." || name == "." {
            return None;
        }
        rest.push(name);
        base = match base.parent() {
            Some(p) if !p.as_os_str().is_empty() => p.to_path_buf(),
            _ => PathBuf::from("."),
        };
    }
    let mut at = base.canonicalize().ok()?;
    at.extend(rest.iter().rev());
    Some(at)
}

/// A plain file name (`Flowtract.Effects.safeName` is the definition; this is the check at the boundary).
fn plain_name(name: &str) -> bool {
    !name.is_empty() && name != "." && name != ".." && name.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.'))
}

/// What the invocation reads, where it really is (symbolic links resolved).
struct Inputs {
    /// The project directory: the output directory must not be this directory itself.
    project: Option<PathBuf>,
    /// Files and directories that are read: neither the output directory nor the file may be one of them
    /// or lie inside one.
    read: Vec<PathBuf>,
}

/// Writes `content` as the file `name` into the directory `out`, if the invocation permits it.
fn write_file(out: &Path, name: &str, content: &str, overwrite: bool, inputs: &Inputs, gate: &Gate) -> Result<(), Outcome> {
    let refused = |what: String| Outcome::Input(format!("{}: nothing was written and the translation was not delivered", what));
    let Some(dir) = located(out) else {
        return Err(refused(format!("output directory {} cannot be located", out.display())));
    };
    let file = dir.join(name);
    // the name may be a link to somewhere else
    let target = located(&file).unwrap_or_else(|| file.clone());
    if inputs.project.as_ref() == Some(&dir) {
        return Err(refused(format!("output directory {} is the project directory, which this invocation reads; inputs are never written (a directory inside it can be named)", out.display())));
    }
    if inputs.read.iter().any(|r| dir.starts_with(r) || target.starts_with(r)) {
        return Err(refused(format!(
            "output directory {} is, or is inside, a place this invocation reads (a path --compiled... names, flowtract.toml, the library directory or the .lake directory of the project), or the file {} in it is; inputs are never written",
            out.display(),
            name
        )));
    }
    // from here on under the lock of the deadline: the file is written completely or not at all
    let mut state = gate.lock().map_err(|_| failed("the output file was not written: the run was given up"))?;
    if *state != Written::NotYet {
        return Err(failed("the output file was not written: the time limit stopped the run"));
    }
    match fs::symlink_metadata(&dir) {
        Ok(m) if m.is_dir() => {}
        Ok(_) => return Err(refused(format!("output {} exists and is not a directory", out.display()))),
        Err(_) => fs::create_dir_all(&dir).map_err(|e| failed(format!("output directory {}: {}", out.display(), e)))?,
    }
    let cannot = |e: std::io::Error| failed(format!("output file {} in {}: {}", name, out.display(), e));
    // exclusively: an existing name, also a link, is never opened
    let create = |path: &Path| fs::OpenOptions::new().write(true).create_new(true).open(path).and_then(|mut f| f.write_all(content.as_bytes()).and_then(|_| f.sync_all()));
    let written = match fs::symlink_metadata(&file) {
        Ok(m) if !m.is_file() => Err(refused(format!("{} in the output directory {} exists and is not a regular file", name, out.display()))),
        Ok(_) if !overwrite => Err(refused(format!("the file {} exists in the output directory {}; replace it with --overwrite yes", name, out.display()))),
        Ok(_) => {
            // a new file beside it, moved over the name: the name is replaced, never followed
            let beside = dir.join(format!(".{}.{}.new", name, std::process::id()));
            create(&beside).and_then(|_| fs::rename(&beside, &file)).map_err(|e| {
                let _ = fs::remove_file(&beside);
                cannot(e)
            })
        }
        Err(_) => create(&file).map_err(|e| match e.kind() {
            // it appeared since it was looked at
            std::io::ErrorKind::AlreadyExists => refused(format!("the file {} exists in the output directory {}; replace it with --overwrite yes", name, out.display())),
            _ => cannot(e),
        }),
    };
    if written.is_ok() {
        *state = Written::Done;
    }
    written
}

/// A step `final` as the outcome: exit code and the texts to print.
fn final_step(step: &Value) -> Result<(i32, String, String), Outcome> {
    let code = match step.get("exit") {
        Some(Value::Num(n)) => match n.as_str() {
            "0" => 0,
            "2" => 2,
            "3" => 3,
            "4" => 4,
            "5" => 5,
            other => return Err(protocol(format!("exit code {}", other))),
        },
        _ => return Err(protocol("no exit code")),
    };
    Ok((code, text(step, "stdout")?.to_string(), text(step, "stderr")?.to_string()))
}

fn step_of(answer: &str) -> Result<Value, Outcome> {
    let step = value::parse(answer).map_err(|e| protocol(&e))?;
    if step.get("schema").and_then(Value::str) != Some(STEP_SCHEMA) {
        return Err(protocol(format!("its schema is not {}", STEP_SCHEMA)));
    }
    Ok(step)
}

/// The bundle and the directory it came from, if it is not the one built in.
fn bundle(tools: &Tools) -> Result<Bundle, Outcome> {
    let loaded = match &tools.analyzer_bundle {
        Some(dir) => {
            let file = |name: &str| fs::read(dir.join(name)).map_err(|e| failed(format!("analyzer bundle {}: {}: {}", dir.display(), name, e)));
            Bundle::load(file("flowtract_analyzer.wasm")?, file("flowtract_analyzer.desc")?)
        }
        None => match Bundle::embedded() {
            Some(b) => b,
            None => {
                return Err(failed(
                    "this build contains no analyzer bundle: translate cannot run. The program has to be built with FLOWTRACT_ANALYZER_BUNDLE naming the directory of flowtract_analyzer.wasm and flowtract_analyzer.desc",
                ))
            }
        },
    };
    loaded.map_err(|e| failed(format!("the analyzer bundle cannot be used: {}", e)))
}

/// What the generator prints for the schema constant of the project (the exact bytes), and the places of
/// the project that are read.
fn schemas(dir: &Path, generator: &Path, run: &Run) -> Result<(Vec<u8>, Vec<PathBuf>), Outcome> {
    let p = project(dir)?;
    let Some(constant) = &p.manifest.schemas else {
        return Err(Outcome::Input(format!(
            "flowtract.toml of {} names no schemas constant ([catalog] schemas = \"<Lean constant>\"): the schemas of the external input tables are not declared",
            shown(dir)
        )));
    };
    let read: Vec<PathBuf> = [p.dir.join("flowtract.toml"), p.lib.clone(), p.dir.join(".lake")].iter().filter_map(|x| located(x)).collect();
    // by its full path: the generator is started in another directory
    let generator = generator.canonicalize().map_err(|e| failed(format!("the model generator flowtract-model could not be started (it is expected beside this executable): {}", e)))?;
    let mut cmd = Command::new(&generator);
    // in the project directory, so that the toolchain the project names is the one used
    cmd.current_dir(&p.dir);
    for r in &p.manifest.roots {
        cmd.arg("--root").arg(r);
    }
    cmd.arg("--lib").arg(&p.lib).arg("--schemas").arg(constant);
    let ended = bounded::run(cmd, Vec::new(), Some(&run.bounds)).map_err(|e| failed(format!("the model generator flowtract-model could not be started: {}", e)))?;
    let (status, stdout, stderr) = match ended {
        Ended::Exited { status, stdout, stderr, .. } => (status, stdout, stderr),
        Ended::Stopped(by) => return Err(run.stopped(by)),
    };
    // The generator is given resolved paths (it runs in another directory). In what it says, the project
    // directory is named as the caller wrote it: the resolved path is not something the caller wrote.
    let stderr = {
        let said = String::from_utf8_lossy(&stderr).trim().to_string();
        let resolved = p.dir.display().to_string();
        let said = said.replace(&resolved, &shown(dir));
        match resolved.strip_prefix(r"\\?\") {
            Some(plain) => said.replace(plain, &shown(dir)),
            None => said,
        }
    };
    match status.code() {
        Some(0) => Ok((stdout, read)),
        // the exit codes of the generator, as `docs` reads them: 2 and 3, it could not use the project
        Some(c @ (2 | 3)) => Err(Outcome::Input(format!("model generator refused the project (exit {}): {}", c, stderr))),
        Some(5) => Err(failed(format!("model generator failed (exit 5): {}", stderr))),
        Some(c) => Err(failed(format!(
            "model generator ended abnormally (exit {}): {} (a generator that could not load the shared library of the Lean toolchain ends this way: the toolchain's bin directory, on Windows, or lib/lean directory has to be on the library path)",
            c, stderr
        ))),
        None => Err(failed(format!("model generator ended without an exit code: {}", stderr))),
    }
}

fn protocol(what: impl AsRef<str>) -> Outcome {
    failed(format!("the translator flowtract-translate gave a step that cannot be used: {}", what.as_ref()))
}

fn text<'a>(v: &'a Value, key: &str) -> Result<&'a str, Outcome> {
    v.get(key).and_then(Value::str).ok_or_else(|| protocol(format!("no text {}", key)))
}

fn translate_inner(options: &[(String, String)], tools: &Tools, run: &Run, gate: &Gate) -> Result<Outcome, Outcome> {
    // accepted by the translator: what this code needs of the command line
    let Some(project_dir) = values(options, "project").first().map(PathBuf::from) else {
        return Err(protocol("the command line was accepted without --project"));
    };
    let out = values(options, "out").first().map(PathBuf::from);
    let overwrite = values(options, "overwrite").first() == Some(&"yes");
    let mut inputs = Inputs {
        project: located(&project_dir),
        read: options.iter().filter(|(k, _)| matches!(k.as_str(), "compiled" | "compiled-incremental" | "compiled-full-refresh")).filter_map(|(_, v)| located(Path::new(v))).collect(),
    };

    // --- the inputs
    let bundle = bundle(tools)?;
    let read = input_document(options);
    let (schema_bytes, project_reads) = schemas(&project_dir, &tools.generator, run)?;
    inputs.read.extend(project_reads);
    let schema_doc = std::str::from_utf8(&schema_bytes)
        .map_err(|_| "not UTF-8".to_string())
        .and_then(value::parse)
        .map_err(|e| failed(format!("the model generator flowtract-model printed schemas that cannot be used: {}", e)))?;
    let identity = bundle.identity(&ENGINE).map_err(|e| failed(e.to_string()))?;

    let head: Vec<(String, Value)> = vec![
        ("schema".into(), Value::s(INPUT_SCHEMA)),
        ("framework".into(), once(options, "framework")),
        ("dialect".into(), once(options, "dialect")),
        ("engine".into(), once(options, "engine")),
        ("target".into(), once(options, "target")),
        ("format".into(), once(options, "format")),
        ("read".into(), read),
        ("schemas".into(), schema_doc),
        ("schemasSha256".into(), Value::s(&sha256_hex(&schema_bytes))),
        (
            "bundle".into(),
            obj(vec![
                ("moduleSha256", Value::s(bundle.module_sha256())),
                ("descriptorSha256", Value::s(bundle.descriptor_sha256())),
                ("identity", Value::s(&identity.text)),
                ("abiVersion", num(identity.abi_version)),
                (
                    "runtime",
                    obj(vec![
                        ("name", Value::s(flowtract_analyzer::RUNTIME_NAME)),
                        ("version", Value::s(flowtract_analyzer::RUNTIME_VERSION)),
                        ("maxWasmStack", num(ENGINE.max_wasm_stack)),
                        ("memoryLimit", num(ENGINE.memory_limit)),
                        ("fuel", num(ENGINE.fuel)),
                        ("freshInstancePerCall", Value::Bool(flowtract_analyzer::FRESH_INSTANCE_PER_CALL)),
                        ("cache", Value::Bool(flowtract_analyzer::CACHE)),
                        ("nanCanonicalization", Value::Bool(flowtract_analyzer::NAN_CANONICALIZATION)),
                    ]),
                ),
            ]),
        ),
        ("descriptor".into(), Value::s(&hex(bundle.descriptor()))),
    ];
    // the part of the document that is the same in every round, written once
    let mut head_text = String::new();
    Value::Obj(head).write(&mut head_text);
    debug_assert!(head_text.ends_with('}'));
    head_text.pop();

    // --- the loop
    let mut responses: Vec<String> = Vec::new();
    let mut asked: HashSet<String> = HashSet::new();
    // `roundsLeft` of the step `need` before
    let mut rounds_left: Option<u64> = None;
    loop {
        let document = format!("{},\"responses\":[{}]}}", head_text, responses.join(","));
        let step = ask(tools, &[], document.clone(), Some(run))?;
        match text(&step, "kind")? {
            "need" => {
                let stated = match step.get("roundsLeft") {
                    Some(Value::Num(n)) => n.parse::<u64>().map_err(|_| protocol("a step need whose roundsLeft is not a natural number"))?,
                    _ => return Err(protocol("a step need without roundsLeft")),
                };
                // the rule of the specification: the value falls from one need to the next
                if let Some(before) = rounds_left.filter(|before| stated >= *before) {
                    return Err(protocol(format!("a step need with roundsLeft {} after one with {}", stated, before)));
                }
                rounds_left = Some(stated);
                let requests = match step.get("requests") {
                    Some(Value::Arr(r)) if !r.is_empty() => r,
                    _ => return Err(protocol("a step need without a request")),
                };
                for r in requests {
                    let (id, entry) = (text(r, "id")?, text(r, "entry")?);
                    let payload = unhex(text(r, "payload")?).ok_or_else(|| protocol(format!("the payload of request {} is not lower-case hex", id)))?;
                    if !asked.insert(id.to_string()) {
                        return Err(protocol(format!("request {} is asked twice", id)));
                    }
                    if Instant::now() >= run.bounds.deadline {
                        return Err(run.stopped(Stopped::Time));
                    }
                    let response = match bundle.call(entry, &payload, &ENGINE).map_err(|e| failed(format!("request {}: {}", id, e)))? {
                        Reply::Answer { status, payload } => obj(vec![("id", Value::s(id)), ("status", num(status)), ("payload", Value::s(&hex(&payload)))]),
                        Reply::Trap(t) => obj(vec![("id", Value::s(id)), ("trap", Value::s(&t))]),
                    };
                    responses.push(response.text());
                }
            }
            "final" if tools.print_last_input => return Ok(Outcome::Delivered(document)),
            "final" => {
                let (code, stdout, stderr) = final_step(&step)?;
                if let Some(file) = step.get("file") {
                    let (name, content) = (text(file, "name")?, text(file, "content")?);
                    let Some(out) = out.as_deref().filter(|_| code == 0 && plain_name(name)) else {
                        return Err(protocol("a file to write that the invocation or the exit code does not allow, or whose name is not plain"));
                    };
                    write_file(out, name, content, overwrite, &inputs, gate)?;
                }
                return Ok(Outcome::Final { code, stdout: Some(stdout), stderr });
            }
            other => return Err(protocol(format!("kind {}", other))),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hex_is_lower_case_and_strict() {
        let all: Vec<u8> = (0..=255).collect();
        assert_eq!(unhex(&hex(&all)).unwrap(), all);
        assert_eq!(hex(&[0, 0xab, 0xff]), "00abff");
        assert_eq!(unhex(""), Some(Vec::new()));
        for bad in ["AB", "a", "0g", "0x00", " 00"] {
            assert_eq!(unhex(bad), None, "{}", bad);
        }
    }
}
