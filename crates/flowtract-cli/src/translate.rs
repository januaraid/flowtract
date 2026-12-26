//! `flowtract translate`: the I/O around the Lean translator of compiled SQL.
//!
//! What this code does, in this order (the real order; where an end of the run is decided is said per step):
//! 1. takes the options as typed (pairs `--name value`, as `read` does) and asks the translator
//!    (`flowtract-translate --check-options`, `Flowtract.Translate.proceed?`) for the judgement of the command
//!    line. It answers the end of the run, which is printed as it is, or `proceed` with the resource limits of
//!    the run and the end to print when one of them stops it. This first call is made before the limits
//!    are known and has fixed ones of its own (`bounded::JUDGEMENT_LIMITS`; stopped by them the run ends with
//!    5); the time it takes counts towards the time limit;
//! 2. takes the analyzer bundle built into this program: the machine code the build compiled from the
//!    analyzer module, with the SHA-256 of that module as the build recorded it, and the descriptor set, whose
//!    SHA-256 is computed here (a build without a bundle ends here: 5; `flowtract-dev` can name the directory
//!    of the bundle the program is expected to have been built from, whose files are then hashed and compared
//!    and never run: a difference ends here, 5);
//! 3. takes the build area `<project>/.flowtract` under its lock (`workspace`; a run waits here while
//!    another run of the project is going on) and then, in the same two passes, copies the sources of the
//!    project and of the packages named by a local path and reads the files `--compiled`,
//!    `--compiled-incremental` and `--compiled-full-refresh` name, described exactly as `read` does
//!    (`area::Area::fill`, `read::reading`: every file is read twice, with its stamp, all first readings
//!    before all second readings, so that sources and artifacts are one consistent content, that of one
//!    moment after the lock was taken; nothing is judged here, a file that cannot be read is described as
//!    such for the translator). **Sources or artifacts that keep changing while they are read end the run
//!    here: unusable input (3, `sourcesChanging`)**;
//! 4. **builds the modules that declare the schemas, as `verify` builds a specification** (`lake build +<module> ...` in the copy
//!    for the modules of `[verify] specification` of `flowtract.toml` if the project has a `[verify]` table
//!    and of `[catalog] roots` otherwise). Nothing an earlier build compiled is used: before this, the
//!    schemas were read from the build directory of the user, which could be older than the sources. Then
//!    starts the model generator `flowtract-model` on the modules compiled in this run, asking for the
//!    declared schemas of the external input tables (the Lean constant `[catalog] schemas` of
//!    `flowtract.toml`) and for the contracts of external processing if the project names a constant for
//!    them (`[catalog] contracts`), and takes what it prints. **A project that cannot be used ends the run here,
//!    decided by this code** (see below) — before the translator has judged the reading of the artifacts,
//!    because the protocol has no step without schemas;
//! 5. asks the analyzer module for its identity;
//! 6. has one conversation with the translator (`conversed`) that asks for the answers of the analyzer as they are needed and
//!    ends with the translation. Where it ends without one, it repeats: starts the translator `flowtract-translate`, writes one document to its standard input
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
//!   is the one of `docs`) — among them a loaded module that was read from neither the directory of the run
//!   nor a package used as found nor the tool itself (`moduleNotOfThisRun`, the rule of origin `verify`
//!   has in the verifier), and a module of the formal package that is not the tool's
//!   (`formalPackageNotOfThisTool`); any other end of the generator is a failure (5);
//! * the ends of the build, the same as for `verify` (`workspace`), with the word for the rule at the head
//!   of the message (the end of `translate` has no member `cause`): a project configured by a
//!   `lakefile.lean`, or one that names by a local path a package configured by one, is outside the
//!   supported range (4); a project without a `lakefile.toml`, without a
//!   `lake-manifest.json`, with a build area that is not its own, whose sources cannot be copied or keep
//!   changing, or that does not build is unusable input (3); `lake` that cannot be started and a failure of
//!   the area are failures (5);
//! * the enforcement of the permission `Flowtract.Effects.allowed` on real paths, which the specification
//!   leaves to the implementation: `output`. A write that is not permitted ends the run as unusable input (3)
//!   and nothing of the translation is printed. Whether a file that is there may be replaced is decided by
//!   the translator (`--write-effects translate`, `Effects.writeEffect`).
//!
//! Resource limits (`--time-limit`, `--memory-limit`; the values and the end of a stopped run are the
//! translator's, `proceed`). What this code enforces, and what it does not:
//! * time — one deadline for the whole run, counted from the start of this code. A started program
//!   (`lake`, `flowtract-model`, `flowtract-translate`) is killed at the deadline (`bounded::run`). Everything else
//!   (reading the files, loading and calling the analyzer module, building the documents) runs on a worker
//!   thread (`bounded::within`, the mechanism every bounded operation uses); at the deadline the run ends
//!   with the stated end and the process exits, which ends the worker, whatever it is doing. A call of the
//!   analyzer is in addition bounded by its fuel. The output file is written under a lock
//!   (`bounded::write_once`), and that it was written is recorded under the same lock: a run stopped by the
//!   deadline writes nothing afterwards, and a run whose file was already written completely when the
//!   deadline came ends with the end the translator decided, not with "no file was written". Not covered:
//!   the printing of the end itself. The first call of the translator (step 1) has the fixed limit
//!   `bounded::JUDGEMENT_LIMITS`;
//! * memory — per started program, on Windows and Linux only (`bounded`): its memory is sampled every few
//!   milliseconds and it is killed at the limit; on Windows the system in addition refuses memory beyond
//!   the limit plus one eighth. **There is no memory limit on any other system (macOS among them).** The
//!   analyzer module has the fixed memory limit of `ENGINE`, which the option does not change. The memory
//!   of this process itself — the documents, and the machine code of the analyzer module, which is part of
//!   the program (the module is not compiled at run time: `flowtract_analyzer`) — is not bounded by the
//!   option;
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
//! Run-time behaviour: this code uses no network (elan may fetch a toolchain the project names and
//! that is not installed; packages are not fetched), and no SQL is run anywhere but inside the analyzer module, which has no
//! access to anything. No WebAssembly compiler: the analyzer module was compiled to machine code when this
//! program was built; the program is built without a WebAssembly compiler — no package of the workspace switches
//! the compiler on, and `scripts/check_no_compiler.py` looks at the executables —; no compiled code of the
//! analyzer is read from a file. The build runs `lake` and the Lean compiler on code of the project, with the
//! rights of the caller, as for `verify`. Written are the build area of the project and the one file in the
//! directory `--out` names. The generator
//! loads the Lean modules compiled in this run, as data; like every Lean
//! program of Flowtract it runs with the shared libraries of the Lean toolchain, which this program finds
//! (module `toolchain`).

use std::collections::HashSet;
use std::fs;
use std::io::BufReader;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;
use std::time::{Duration, Instant};

use flowtract_analyzer::{Bundle, Limits, Reply};
use flowtract_core::read::sha256_hex;
use flowtract_core::value::{self, Value};

use crate::assess::conversation;
use crate::bounded::{self, Bounds, Ended, Gate, Stopped, Watched, JUDGEMENT_LIMITS};
use crate::output::{named_places, project_places, write_files, Inputs, Judge};
use crate::read::{exchange, options_of};
use crate::workspace::{self, Refusal, Workspace};
use crate::{shown, Outcome};

/// What `translate` does and what it does not restrict, as stated in the usage text.
pub const TRANSLATE_BOUNDARY: &str = "translate: builds the Lean modules that declare the schemas as verify builds a specification (in the build area .flowtract of the project, under its lock, for which a run waits while another run of the project is going on: a copy of the sources of the project and of the packages named by a local path, taken then, without following links — a link there that leads to a file or a directory ends the run with 3 —, and compiled by lake from scratch; the compiled artifacts named are read as read does, under the same lock and in the same two readings as the sources, so that both are those of one moment (every file is read twice and must be the same file with the same bytes, size and times at both readings; not seen: a write through a memory mapping that is undone between the readings, times that are set back; links at or above the paths the caller names (--project, every --compiled option) and above the directory of a package named by a local path are followed: all these paths are resolved in one step after the run has the lock, the entries on the way to each (of a link: which entry it is, its times and its target; of any other entry: which entry it is) are taken then and again after everything was read twice and must be the same, and a project path that leads to another directory than when the run began ends the run with 3; a path whose way through a link this program cannot take itself ends the run with 3; not seen: a link on the way that is pointed elsewhere and pointed back in quick succession between the two looks (on Windows the change time of a junction follows such a change with a lag), and a directory on the way that is no link and is exchanged by renames and exchanged back in between; what is looked at before the lock is taken only ends a run early and is looked at again in the copy); nothing an earlier run compiled of the project or of those packages is used again; packages pinned to a git revision and the formal package of Flowtract are used as lake finds them — the modules of [verify] specification of flowtract.toml if it has a [verify] table, else of [catalog] roots; the build directory .lake/build of the project is neither read nor changed; the project needs a lakefile.toml and a lake-manifest.json, a lakefile.lean ends with 4, and so does a package named by a local path that has a lakefile.lean or for which the manifest names another configuration file than lakefile.toml; sources or artifacts that keep changing while they are read end with 3; building runs code of the project with the rights of the caller, and if the lake on PATH belongs to elan, elan may fetch a toolchain the project names that is not the one of this release; no package is fetched or checked out, and no compiled release of one is downloaded: one at a fixed revision must be there, as a repository of its own at the revision lake-manifest.json names, otherwise the run ends with 3), asks the model generator flowtract-model for the schemas and the contracts of external processing the project declares (it loads the modules compiled in this run as data), runs the analyzer module built into this program (a WebAssembly module without imports, compiled to machine code when this program was built: it reaches no file, clock or network, and no compiled code of it is read from a file) on the requests the translator flowtract-translate states, and prints what the translator decides; both executables are expected beside this one. It connects to nothing itself, sends no SQL anywhere and writes, outside the build area, only one file into the directory --out names (an existing file only with --overwrite yes or if it is the file as Flowtract wrote it; never a source of the project, unless it is a generated file nobody changed; never into the project directory itself or a place the invocation reads). The Lean programs run with the shared libraries of the Lean toolchain, which this program finds itself; if that toolchain is not installed, no program is started and nothing is fetched: the run ends with 5 and names flowtract setup, which has it fetched. The resource limits are enforced as stated for every operation; the analyzer module has its own fixed limits, which the options do not change, and a memory limit below the fixed memory of the analyzer is refused. Exit code 0 of translate means that the translation was delivered; it is never a verification result.";

/// The limits applied to every call of the analyzer module. They are reported to the translator, which
/// compares them with the pinned ones; changing them here without the Lean side ends every run with 5.
///
/// PROVISIONAL values, from the measurements of the analyzer investigation (stack: 3,000 nested terms pass
/// at 8 MiB; memory: the module starts at 64 MiB and peaked at 99 MiB; fuel: about 7.6 units per nanosecond,
/// 22.8 G for a statement of 10,000 columns).
pub const ENGINE: Limits = Limits { max_wasm_stack: 8 << 20, memory_limit: 1 << 30, fuel: 100_000_000_000 };

const INPUT_SCHEMA: &str = "flowtract-translate-input/2";
const STEP_SCHEMA: &str = "flowtract-translate-step/1";
const TRANSLATOR: &str = "translator flowtract-translate";

/// Where the parts of Flowtract that `translate` starts and loads are.
#[derive(Debug, Clone)]
pub struct Tools {
    /// The Lean translator `flowtract-translate`.
    pub translator: PathBuf,
    /// The Lean model generator `flowtract-model`.
    pub generator: PathBuf,
    /// A directory with the `flowtract_analyzer.wasm` and `flowtract_analyzer.desc` this program is expected
    /// to have been built from: the files are hashed and compared with what the build recorded, and a
    /// difference ends the run as a failure. Nothing of the directory is run. For developers
    /// (`flowtract-dev`); the product never sets it.
    pub analyzer_bundle: Option<PathBuf>,
    /// Instead of the end of the run, print the document of the round that the translator answered with its
    /// step `final` (the complete hand-over, with every answer of the analyzer). Nothing is written. For
    /// developers (`flowtract-dev translate-input`): the means to run the translator by hand.
    pub print_last_input: bool,
}

/// The limits of a run and what is printed when one of them stops it, as the translator stated them.
#[derive(Clone)]
pub(crate) struct Run {
    pub(crate) bounds: Bounds,
    pub(crate) on_time: (i32, String, String),
    pub(crate) on_memory: (i32, String, String),
    /// A build failed, and a program of it had reached the memory limit.
    pub(crate) on_build_memory: (i32, String, String),
}

impl Run {
    pub(crate) fn stopped(&self, by: Stopped) -> Outcome {
        let (code, stdout, stderr) = match by {
            Stopped::Time => self.on_time.clone(),
            Stopped::Memory => self.on_memory.clone(),
        };
        Outcome::Final { code, stdout: Some(stdout), stderr }
    }

    /// The end of a run whose build failed although this code did not stop it, when the system says that a
    /// program of the build had reached the memory limit.
    pub(crate) fn build_over_memory(&self) -> Outcome {
        let (code, stdout, stderr) = self.on_build_memory.clone();
        Outcome::Final { code, stdout: Some(stdout), stderr }
    }
}

/// `flowtract translate`.
pub fn translate(args: &[String], tools: &Tools) -> Outcome {
    let started = Instant::now();
    let options = match options_of("translate", args) {
        Ok(o) => o,
        Err(o) => return o,
    };
    // --- the judgement of the command line and the limits of the run, by the translator
    let run = match command_line(&options, &["--check-options"], tools, started) {
        Ok(r) => r,
        Err(o) => return o,
    };
    let (on_time, deadline) = (run.stopped(Stopped::Time), run.bounds.deadline);
    let tools = tools.clone();
    bounded::within(deadline, "translation", on_time, move |gate| match translate_inner(&options, &tools, &run, gate) {
        Ok(o) | Err(o) => o,
    })
}

/// One call of the translator: `document` to its standard input, its step back. Without a run (its limits are
/// what is asked for) the fixed `JUDGEMENT_LIMITS` hold.
fn ask(tools: &Tools, args: &[&str], document: String, run: Option<&Run>) -> Result<Value, Outcome> {
    let stopped = |by| run.map_or_else(|| bounded::judgement_stopped(TRANSLATOR, by), |r| r.stopped(by));
    let bounds = run.map_or_else(|| JUDGEMENT_LIMITS.bounds(Instant::now()), |r| r.bounds);
    step_of(&exchange(&tools.translator, args, TRANSLATOR, document, Some(&bounds), stopped)?)
}

/// Step 1: the end of the run the command line alone decides (`Err`), or the limits of the run.
pub(crate) fn command_line(options: &[(String, String)], judged_by: &[&str], tools: &Tools, started: Instant) -> Result<Run, Outcome> {
    let typed = Value::Arr(options.iter().map(|(k, v)| Value::Arr(vec![Value::s(k), Value::s(v)])).collect()).text();
    let checked = ask(tools, judged_by, typed, None)?;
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
    Ok(Run { bounds: Bounds { deadline, memory: megabytes.saturating_mul(1 << 20) }, on_time: end("time")?, on_memory: end("memory")?, on_build_memory: end("buildMemory")? })
}

pub(crate) fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        out.push(DIGITS[(b >> 4) as usize] as char);
        out.push(DIGITS[(b & 15) as usize] as char);
    }
    out
}

/// Lower-case hex only.
pub(crate) fn unhex(text: &str) -> Option<Vec<u8>> {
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

pub(crate) fn obj(members: Vec<(&str, Value)>) -> Value {
    Value::Obj(members.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}

pub(crate) fn num(n: impl ToString) -> Value {
    Value::Num(n.to_string())
}

/// The values of an option, in the order typed.
pub(crate) fn values<'a>(options: &'a [(String, String)], name: &str) -> Vec<&'a str> {
    options.iter().filter(|(k, _)| k == name).map(|(_, v)| v.as_str()).collect()
}

/// The value of an option typed exactly once; empty otherwise (the translator has the options as typed).
pub(crate) fn once(options: &[(String, String)], name: &str) -> Value {
    match values(options, name)[..] {
        [v] => Value::s(v),
        _ => Value::s(""),
    }
}

pub(crate) fn failed(what: impl Into<String>) -> Outcome {
    Outcome::Failed(what.into())
}

/// Where `path` is once symbolic links are resolved, also when its last parts do not exist yet.
pub(crate) fn located(path: &Path) -> Option<PathBuf> {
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
pub(crate) fn plain_name(name: &str) -> bool {
    !name.is_empty() && name != "." && name != ".." && name.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.'))
}

/// A step `final` as the outcome: exit code and the texts to print.
pub(crate) fn final_step(step: &Value) -> Result<(i32, String, String), Outcome> {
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

/// The format of the answer of `build-record`.
pub const BUILD_RECORD_SCHEMA: &str = "flowtract-build-record/1";

/// `flowtract build-record` (and `flowtract-dev build-record`): what this executable was built from and for,
/// as one JSON document. No definition of the formal specification decides this operation and it judges
/// nothing: it reads no file, starts no program, runs no analyzer and takes no option (an argument is wrong
/// use, 2). It exists so that the machine code built into an executable can be identified — the answers of
/// `translate` and the reports of `verify` name the analyzer module and are the same on every system, so they
/// do not name the machine code, which differs by target.
///
/// `analyzer` is `null` in a build without a bundle. Otherwise: the SHA-256 and size of the WebAssembly module
/// the machine code was compiled from (as the build recorded them; the module is not in the executable), the
/// SHA-256 of the descriptor set (computed now), and of the machine code its SHA-256 **computed now from the
/// bytes in this executable**, its size, the target and architecture it was compiled for, and what the
/// compiler recorded in it (the version text — the major version of the runtime —, NaN canonicalization, the
/// settings of the architecture that are on). If the SHA-256 computed now is not the one the build script
/// computed when it wrote the code, or the record cannot be read, the run is a failure (5).
pub fn build_record(args: &[String]) -> Outcome {
    if !args.is_empty() {
        return Outcome::Usage("build-record takes no option: it prints what this executable was built from and for".into());
    }
    let analyzer = match (Bundle::embedded(), flowtract_analyzer::precompiled(), flowtract_analyzer::embedded_code_sha256(), flowtract_analyzer::embedded_record()) {
        (Some(bundle), Some(built), Some(code_sha256), Some(record)) => {
            if code_sha256 != built.code_sha256 {
                return failed(format!("the machine code of the analyzer module in this executable has the sha256 {}, and the build recorded {}", code_sha256, built.code_sha256));
            }
            let (Some(record), Ok(compiled_as)) = (record, bundle.compiled_as()) else {
                return failed("the record of the compiler in the machine code built into this program cannot be read");
            };
            obj(vec![
                ("moduleSha256", Value::s(built.module_sha256)),
                ("moduleBytes", Value::Num(built.module_bytes.to_string())),
                ("descriptorSha256", Value::s(bundle.descriptor_sha256())),
                (
                    "machineCode",
                    obj(vec![
                        ("made", Value::s(flowtract_analyzer::MACHINE_CODE)),
                        ("sha256", Value::s(&code_sha256)),
                        ("bytes", num(built.code_bytes)),
                        ("target", Value::s(built.target)),
                        ("architecture", Value::s(built.architecture)),
                        ("recordedRuntimeVersion", Value::s(&record.runtime_version)),
                        ("recordedTarget", Value::s(&record.target)),
                        ("nanCanonicalization", Value::Bool(compiled_as.nan_canonicalization)),
                        ("cpuFeatures", Value::Arr(compiled_as.cpu_features.iter().map(|f| Value::s(f)).collect())),
                    ]),
                ),
            ])
        }
        _ => Value::Null,
    };
    let document = obj(vec![
        ("schema", Value::s(BUILD_RECORD_SCHEMA)),
        ("tool", obj(vec![("name", Value::s("flowtract")), ("version", Value::s(env!("CARGO_PKG_VERSION")))])),
        ("target", Value::s(flowtract_analyzer::TARGET)),
        ("runtime", obj(vec![("name", Value::s(flowtract_analyzer::RUNTIME_NAME)), ("version", Value::s(flowtract_analyzer::RUNTIME_VERSION))])),
        ("analyzer", analyzer),
    ]);
    let mut text = String::new();
    document.write(&mut text);
    Outcome::Delivered(text)
}

/// The analyzer bundle of this program: the machine code and the descriptor set its build embedded.
///
/// The product has no other. `flowtract-dev --analyzer-bundle <dir>` names the directory of the bundle the
/// program is expected to have been built from: its two files are hashed and compared with what the build
/// recorded, and a difference is a failure. Nothing of that directory is run or handed on: the analyzer
/// module is compiled to machine code when the program is built, and no code is taken from a file at run time.
pub(crate) fn bundle(tools: &Tools) -> Result<Bundle, Outcome> {
    let Some(built_in) = Bundle::embedded() else {
        return Err(failed(
            "this build contains no analyzer bundle: translate cannot run. The program has to be built with FLOWTRACT_ANALYZER_BUNDLE naming the directory of flowtract_analyzer.wasm and flowtract_analyzer.desc",
        ));
    };
    if let Some(dir) = &tools.analyzer_bundle {
        for (name, built_with) in [("flowtract_analyzer.wasm", built_in.module_sha256()), ("flowtract_analyzer.desc", built_in.descriptor_sha256())] {
            let bytes = fs::read(dir.join(name)).map_err(|e| failed(format!("analyzer bundle {}: {}: {}", dir.display(), name, e)))?;
            let named = sha256_hex(&bytes);
            if named != built_with {
                return Err(failed(format!(
                    "the analyzer bundle cannot be used: {} of the directory --analyzer-bundle names (sha256 {}) is not the file this program was built from (sha256 {}). The analyzer module is compiled to machine code when the program is built; a bundle named at run time is compared, never run",
                    name,
                    named,
                    built_with
                )));
            }
        }
    }
    Ok(built_in)
}

/// What the generator prints for the schema constant of the project (the exact bytes) and, where the project
/// names a constant of contracts (`[catalog] contracts`), for that one: the second line of its output.
///
/// The generator is started in the copy of the project this run built (`workspace`) and loads the modules
/// `roots` from the library directory of that copy, with the environment `lake env` gave there: the
/// declared schemas are read from the compilation of the sources as they were when the copy was taken,
/// never from a build the user made.
pub(crate) fn schemas(workspace: &Workspace, generator: &Path, run: &Run, roots: &[String]) -> Result<(Vec<u8>, Option<Vec<u8>>), Outcome> {
    let typed = &workspace.typed;
    let Some(constant) = &workspace.settings.schemas else {
        return Err(Outcome::Input(format!(
            "flowtract.toml of {} names no schemas constant ([catalog] schemas = \"<Lean constant>\"): the schemas of the external input tables are not declared",
            shown(typed)
        )));
    };
    // by its full path: the generator is started in another directory
    let generator = generator.canonicalize().map_err(|e| failed(format!("the model generator flowtract-model could not be started (it is expected beside this executable): {}", e)))?;
    let mut cmd = Command::new(&generator);
    cmd.envs(workspace.environment.iter().map(|(k, v)| (k, v)));
    // in the copy of the project, with the environment lake gave there (the toolchain the project names)
    cmd.current_dir(&workspace.sources.project);
    for r in roots {
        cmd.arg("--root").arg(r);
    }
    // a package offered as the formal package: the generator compares its modules with its own
    for dir in &workspace.sources.formal {
        cmd.arg("--formal").arg(shown(dir));
    }
    // where the modules it loads may come from: the directory of the run and what is used as found
    cmd.arg("--run").arg(shown(&workspace.run_dir));
    for found in &workspace.sources.as_found {
        cmd.arg("--as-found").arg(shown(&found.dir));
    }
    cmd.arg("--lib").arg(&workspace.own_lib);
    if let Some(contracts) = &workspace.settings.contracts {
        cmd.arg("--contracts").arg(contracts);
    }
    cmd.arg("--schemas").arg(constant);
    let ended = bounded::run_lean(cmd, Vec::new(), Some(&run.bounds)).map_err(|e| failed(format!("the model generator flowtract-model {}", e)))?;
    let (status, stdout, stderr) = match ended {
        Ended::Exited { status, stdout, stderr, .. } => (status, stdout, stderr),
        Ended::Stopped(by) => return Err(run.stopped(by)),
    };
    // The generator is given places of the copy. In what it says, the project is named as the caller wrote it.
    let stderr = workspace.typed_places(String::from_utf8_lossy(&stderr).trim());
    match status.code() {
        Some(0) if workspace.settings.contracts.is_none() => Ok((stdout, None)),
        Some(0) => match stdout.iter().position(|b| *b == b'\n') {
            Some(end) if end + 1 < stdout.len() => Ok((stdout[..=end].to_vec(), Some(stdout[end + 1..].to_vec()))),
            _ => Err(failed("the model generator flowtract-model printed no contracts".to_string())),
        },
        // the exit codes of the generator, as `docs` reads them: 2 and 3, it could not use the project
        Some(c @ (2 | 3)) => Err(Outcome::Input(format!("model generator refused the project (exit {}): {}", c, stderr))),
        Some(5) => Err(failed(format!("model generator failed (exit 5): {}", stderr))),
        Some(c) => Err(failed(format!("model generator ended abnormally (exit {}): {}", c, stderr))),
        None => Err(failed(format!("model generator {}: {}", bounded::without_code(&status), stderr))),
    }
}

/// The modules of a project that are built and loaded for the declared schemas: the modules of the
/// specification if the project has a `[verify]` table (what `verify`, `check` and `instruct` build first),
/// the root modules of the catalog otherwise.
pub(crate) fn schema_modules(settings: &flowtract_core::manifest::Manifest) -> Vec<String> {
    match &settings.verify {
        Some(verify) => verify.specification.clone(),
        None => settings.roots.clone(),
    }
}

/// An end the build of the project decided, as the outcome of `translate`.
pub(crate) fn refused(r: Refusal) -> Outcome {
    match r {
        // the word for the rule heads the message; the line of unusable input, which is a JSON object, has
        // the word and the path also as members of their own
        Refusal::Input(cause, told) if !cause.is_empty() => {
            let mut members = vec![("outcome", Value::s("input")), ("message", Value::s(&format!("{}: {}", cause, told.message))), ("cause", Value::s(cause))];
            if !told.path.is_empty() {
                members.push(("path", Value::s(&told.path)));
            }
            Outcome::Final { code: 3, stdout: None, stderr: format!("{}\n", obj(members).text()) }
        }
        Refusal::Input(_, told) => Outcome::Input(told.message),
        Refusal::Unsupported(cause, told) if !cause.is_empty() => Outcome::Final { code: 4, stdout: None, stderr: format!("{}: {}\n", cause, told.message) },
        Refusal::Unsupported(_, told) => Outcome::Final { code: 4, stdout: None, stderr: format!("{}\n", told.message) },
        Refusal::Other(o) => o,
    }
}

fn protocol(what: impl AsRef<str>) -> Outcome {
    protocol_of(TRANSLATOR, what)
}

/// A step of the Lean executable `who` that breaks the protocol: a failure of the tool.
pub(crate) fn protocol_of(who: &str, what: impl AsRef<str>) -> Outcome {
    failed(format!("the {} gave a step that cannot be used: {}", who, what.as_ref()))
}

fn text<'a>(v: &'a Value, key: &str) -> Result<&'a str, Outcome> {
    v.get(key).and_then(Value::str).ok_or_else(|| protocol(format!("no text {}", key)))
}

/// What this program observes of the analyzer module and of how it runs it (the member `bundle`).
pub(crate) fn bundle_document(bundle: &Bundle) -> Result<Value, Outcome> {
    let identity = bundle.identity(&ENGINE).map_err(|e| failed(e.to_string()))?;
    // read from the record of the compiler in the embedded machine code, not from a constant of this program
    let compiled_as = bundle.compiled_as().map_err(|e| failed(e.to_string()))?;
    Ok(obj(vec![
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
                ("machineCode", Value::s(flowtract_analyzer::MACHINE_CODE)),
                ("nanCanonicalization", Value::Bool(compiled_as.nan_canonicalization)),
            ]),
        ),
        (
            "machine",
            obj(vec![
                ("architecture", Value::s(flowtract_analyzer::ARCHITECTURE)),
                ("cpuFeatures", Value::Arr(compiled_as.cpu_features.iter().map(|f| Value::s(f)).collect())),
            ]),
        ),
    ]))
}

/// A document the model generator printed, as a value.
fn generated(what: &str, bytes: &[u8]) -> Result<Value, Outcome> {
    std::str::from_utf8(bytes)
        .map_err(|_| "not UTF-8".to_string())
        .and_then(value::parse)
        .map_err(|e| failed(format!("the model generator flowtract-model printed {} that cannot be used: {}", what, e)))
}

/// A constant of the project that was read as data: its name, its document and the SHA-256 of the bytes.
pub(crate) fn constant_document(what: &str, constant: &Option<String>, bytes: &[u8]) -> Result<Value, Outcome> {
    Ok(obj(vec![
        ("constant", Value::s(constant.as_deref().unwrap_or_default())),
        ("document", generated(what, bytes)?),
        ("sha256", Value::s(&sha256_hex(bytes))),
    ]))
}

/// The part of the hand-over document `flowtract-translate-input/2` that is the same in every round (without
/// its closing brace and without `responses`). `options` are the options of the pipeline as typed; `read`:
/// the description of the compiled artifacts (`read::stable_input_document`); `roots` as for `schemas`.
pub(crate) fn pipeline_head(options: &[(String, String)], tools: &Tools, run: &Run, bundle: &Bundle, read: Value, workspace: &Workspace, roots: &[String]) -> Result<String, Outcome> {
    let (schema_bytes, contract_bytes) = schemas(workspace, &tools.generator, run, roots)?;
    let schema_doc = generated("schemas", &schema_bytes)?;
    let settings = &workspace.settings;
    let contracts = match &contract_bytes {
        None => Value::Null,
        Some(bytes) => constant_document("contracts", &settings.contracts, bytes)?,
    };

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
        ("schemasConstant".into(), Value::s(settings.schemas.as_deref().unwrap_or_default())),
        ("contracts".into(), contracts),
        ("bundle".into(), bundle_document(bundle)?),
        ("descriptor".into(), Value::s(&hex(bundle.descriptor()))),
    ];
    // the part of the document that is the same in every round, written once
    let mut head_text = String::new();
    Value::Obj(head).write(&mut head_text);
    debug_assert!(head_text.ends_with('}'));
    head_text.pop();
    Ok(head_text)
}

/// The answers of the analyzer module to the requests of the rounds so far.
#[derive(Default)]
pub(crate) struct Answers {
    /// One JSON object per answered request, in the order asked.
    pub(crate) responses: Vec<String>,
    asked: HashSet<String>,
    /// The request each of `responses` answers.
    ids: Vec<String>,
    /// `roundsLeft` of the step `need` before.
    rounds_left: Option<u64>,
}

impl Answers {
    /// Runs the requests of a step `need` of the Lean executable `who` and appends the answers.
    pub(crate) fn answer(&mut self, who: &str, step: &Value, bundle: &Bundle, run: &Run) -> Result<(), Outcome> {
        let protocol = |what: String| protocol_of(who, what);
        let stated = match step.get("roundsLeft") {
            Some(Value::Num(n)) => n.parse::<u64>().map_err(|_| protocol("a step need whose roundsLeft is not a natural number".into()))?,
            _ => return Err(protocol("a step need without roundsLeft".into())),
        };
        // the rule of the specification: the value falls from one need to the next
        if let Some(before) = self.rounds_left.filter(|before| stated >= *before) {
            return Err(protocol(format!("a step need with roundsLeft {} after one with {}", stated, before)));
        }
        self.rounds_left = Some(stated);
        self.call(who, step, bundle, run)?;
        Ok(())
    }

    /// Runs the requests of a step, appends the answers and says how many they are.
    pub(crate) fn call(&mut self, who: &str, step: &Value, bundle: &Bundle, run: &Run) -> Result<usize, Outcome> {
        let protocol = |what: String| protocol_of(who, what);
        let text = |v: &Value, key: &str| v.get(key).and_then(Value::str).map(str::to_string).ok_or_else(|| protocol(format!("no text {}", key)));
        let requests = match step.get("requests") {
            Some(Value::Arr(r)) if !r.is_empty() => r,
            _ => return Err(protocol("a step need without a request".into())),
        };
        for r in requests {
            let (id, entry) = (text(r, "id")?, text(r, "entry")?);
            let payload = unhex(&text(r, "payload")?).ok_or_else(|| protocol(format!("the payload of request {} is not lower-case hex", id)))?;
            if !self.asked.insert(id.clone()) {
                return Err(protocol(format!("request {} is asked twice", id)));
            }
            if Instant::now() >= run.bounds.deadline {
                return Err(run.stopped(Stopped::Time));
            }
            let response = match bundle.call(&entry, &payload, &ENGINE).map_err(|e| failed(format!("request {}: {}", id, e)))? {
                Reply::Answer { status, payload } => obj(vec![("id", Value::s(&id)), ("status", num(status)), ("payload", Value::s(&hex(&payload)))]),
                Reply::Trap(t) => obj(vec![("id", Value::s(&id)), ("trap", Value::s(&t))]),
            };
            self.responses.push(response.text());
            self.ids.push(id);
        }
        Ok(requests.len())
    }

    /// Keeps the answers to the requests a conversation names as the ones its translation was made from.
    fn keep(&mut self, used: &HashSet<&str>) {
        let kept = std::mem::take(&mut self.ids).into_iter().zip(std::mem::take(&mut self.responses)).filter(|(id, _)| used.contains(id.as_str()));
        (self.ids, self.responses) = kept.unzip();
        self.asked = self.ids.iter().cloned().collect();
    }
}

/// The translation of the hand-over `head` in one conversation (`flowtract-translate --converse`; `--collect`: the answers
/// alone), described in `Translator.Assess`: the last step and the answers of the analyzer it was made from. `None`: it gave no translation, or did
/// not end normally; the rounds then begin from nothing, and what stands in the way of the target is said there. That the rounds are taken, and why, is said on
/// the standard error: they give the same result more slowly, and a conversation that breaks off has to be seen.
pub(crate) fn conversed(tools: &Tools, mode: &str, head: &str, bundle: &Arc<Bundle>, run: &Run) -> Result<Option<(Value, Answers)>, Outcome> {
    let document = format!("{},\"responses\":[]}}", head);
    let (cmd, bounds) = (bounded::command(&tools.translator, &[mode]), run.bounds);
    let (bundle, mine) = (bundle.clone(), run.clone());
    let talk = move |stdin, stdout| conversation(TRANSLATOR, STEP_SCHEMA, stdin, BufReader::new(stdout), document, &bundle, &mine);
    let why = match bounded::converse_lean(cmd, Some(&bounds), talk) {
        Ok(Watched::Stopped(Stopped::Time)) => return Err(run.stopped(Stopped::Time)),
        Ok(Watched::Stopped(_)) => "the conversation was stopped by the memory limit".to_string(),
        Ok(Watched::Exited { status, said: Some(Ok((step, mut answers))), .. }) if status.success() => {
            if step.get("kind").and_then(Value::str) == Some("rounds") {
                break_off(step.get("why").and_then(Value::str).unwrap_or("no reason was given"));
                return Ok(None);
            }
            let Some(Value::Arr(used)) = step.get("used") else { return Err(protocol("a translation from collected answers without the member used")) };
            answers.keep(&used.iter().filter_map(Value::str).collect());
            return Ok(Some((step, answers)));
        }
        Ok(Watched::Exited { said: Some(Err(Outcome::Failed(m) | Outcome::Input(m) | Outcome::Interrupted(m))), .. }) => m,
        Ok(Watched::Exited { status, .. }) => format!("the conversation ended with {}", status),
        Err(_) => "the translator could not be started".to_string(),
    };
    break_off(&why);
    Ok(None)
}

fn break_off(why: &str) {
    eprintln!("NOTE: the answers of the SQL analyzer are asked for in rounds, one process each, not in one conversation, because: {}", why.split_whitespace().collect::<Vec<_>>().join(" "));
}

fn translate_inner(options: &[(String, String)], tools: &Tools, run: &Run, gate: &Gate) -> Result<Outcome, Outcome> {
    // accepted by the translator: what this code needs of the command line
    let Some(project_dir) = values(options, "project").first().map(PathBuf::from) else {
        return Err(protocol("the command line was accepted without --project"));
    };
    let out = values(options, "out").first().map(PathBuf::from);
    let overwrite = values(options, "overwrite").first() == Some(&"yes");
    const NOTHING: &str = "nothing was translated";
    let mut inputs = Inputs {
        project: located(&project_dir),
        read: named_places(options),
        sources: located(&project_dir).into_iter().collect(),
    };

    // --- the inputs: the bundle, the compiled artifacts, and the project, which is built
    let bundle = bundle(tools)?;
    let looked = workspace::look(&project_dir).map_err(refused)?;
    inputs.read.extend(project_places(&looked.dir, &looked.settings));
    if looked.settings.schemas.is_none() {
        return Err(Outcome::Input(format!(
            "flowtract.toml of {} names no schemas constant ([catalog] schemas = \"<Lean constant>\"): the schemas of the external input tables are not declared",
            shown(&project_dir)
        )));
    }
    // under the lock of the build area: the sources are copied and the compiled artifacts read in the same
    // two passes, so that both are those of one moment
    let mut workspace = Workspace::open(&looked, run, NOTHING, Some(options)).map_err(refused)?;
    let Some(read) = workspace.sources.read.take() else {
        return Err(failed("the compiled artifacts were not read with the sources"));
    };
    inputs.read.extend(project_places(&looked.dir, &workspace.settings));
    inputs.add_packages(&looked.dir, &workspace.sources);
    let roots = schema_modules(&workspace.settings);
    workspace.build(&roots.iter().collect::<Vec<_>>(), "the modules that declare the schemas", run).map_err(refused)?;
    let head_text = pipeline_head(options, tools, run, &bundle, read, &workspace, &roots)?;

    // --- one conversation, or the rounds
    let bundle = Arc::new(bundle);
    let (mut made, mut answers) = match conversed(tools, "--converse", &head_text, &bundle, run)? {
        Some((step, answers)) => (Some(step), answers),
        None => (None, Answers::default()),
    };
    loop {
        let document = format!("{},\"responses\":[{}]}}", head_text, answers.responses.join(","));
        let step = match made.take() {
            Some(step) => step,
            None => ask(tools, &[], document.clone(), Some(run))?,
        };
        match text(&step, "kind")? {
            "need" => answers.answer(TRANSLATOR, &step, &bundle, run)?,
            "final" if tools.print_last_input => return Ok(Outcome::Delivered(document)),
            "final" => {
                let (code, stdout, stderr) = final_step(&step)?;
                if let Some(file) = step.get("file") {
                    let (name, content) = (text(file, "name")?, text(file, "content")?);
                    let Some(out) = out.as_deref().filter(|_| code == 0 && plain_name(name)) else {
                        return Err(protocol("a file to write that the invocation or the exit code does not allow, or whose name is not plain"));
                    };
                    let judge = Judge { who: TRANSLATOR, ask: &|document| exchange(&tools.translator, &["--write-effects", "translate"], TRANSLATOR, document, Some(&run.bounds), |by| run.stopped(by)), nothing: "nothing was written and the translation was not delivered" };
                    write_files(&[(out, &[(name.to_string(), content.to_string())])], overwrite, &inputs, &judge, gate)?;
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
