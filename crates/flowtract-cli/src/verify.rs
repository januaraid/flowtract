//! `flowtract verify`, `flowtract check`, `flowtract instruct`: the I/O around the Lean verifier.
//!
//! What this code does, in this order (where an end of the run is decided is said per step):
//! 1. takes the options as typed (pairs `--name value`) and asks the verifier
//!    (`flowtract-verify --check-options <operation>`) for the judgement of the command line. It answers the
//!    end of the run, which is printed as it is, or `proceed` with the resource limits of the run, the end to
//!    print when one of them stops it, and the plan: whether the proofs are built and loaded, whether a
//!    pipeline is translated and with which options, which modules of the formal package the semantics digest
//!    needs, and the files `--out` will receive as far as the command line names them. This first call is
//!    not bounded; the time it takes counts towards the time limit;
//! 2. reads `flowtract.toml` of the directory `--project` names. **A project without a usable `[verify]`
//!    table ends the run here, decided by this code: unusable input (3)**;
//! 3. with `--out` and file names known from the plan: asks whether the files may be written (step 9) before
//!    anything is run, so that a refused output does not come after a long run;
//! 4. takes the build area of Flowtract in the project (`area`: `<project>/.flowtract`, with the lock of
//!    the area held until the run ends), **removes `.flowtract/build` with everything in it** and makes it
//!    again with the new, empty directory of this run and the new, empty directory that is the artifact
//!    cache of every `lake` process of the run (`area::Area::begin`), and writes the lakefile of the area,
//!    the `lakefile.toml` of the project with the build directory of the package set to the directory of
//!    the run and the other output directories of the package (`area::OUTPUT_KEYS`) taken out, so that
//!    lake's defaults inside the build directory apply whatever the project names. Nothing an earlier run
//!    compiled of the project's own modules is used again (`area` says why). The build directory of the
//!    user, `<project>/.lake/build`, is neither read, changed nor removed by this code or by the `lake` it
//!    starts. **Decided by this code**: the project has a `lakefile.lean` — outside the supported range (4:
//!    a well-formed project in a form this version does not serve; `lake -f` with a Lean lakefile writes
//!    into `<project>/.lake`); it has no `lakefile.toml`, or one whose root table cannot be read —
//!    unusable input (3); it has no `lake-manifest.json` — unusable input (3, cause `manifestMissing`:
//!    `lake` would write one into the project, and this code lets nothing be written into the project
//!    outside the area; the user runs `lake update` once); `.flowtract`, `.flowtract/build`,
//!    `.flowtract/lock` or `.flowtract/lakefile.toml` exists and is not a real directory or file at that
//!    place (a symbolic link, a junction, something of another kind, or a path that resolves elsewhere) —
//!    unusable input (3, cause `buildAreaNotOwn`), and nothing is removed, built or verified; the area
//!    cannot be created or locked, or its build directory cannot be removed or made: failure (5);
//! 5. runs `lake -f .flowtract/lakefile.toml env` in the project directory and takes the variables it
//!    prints (the search path of the compiled modules, the toolchain) as the environment of the verifier
//!    and of the model generator. **Decided by this code**: `lake` cannot be started — failure (5; a
//!    required toolchain that is not installed is a problem of the execution environment); `lake env`
//!    fails — if `lake --version` fails in the project directory too, failure (5: the toolchain the project
//!    selects cannot be run); otherwise unusable input (3, cause `projectDoesNotBuild`: `lake` runs and
//!    cannot load the configuration of the project — its lakefile, its manifest, or a package it requires
//!    that is not there and cannot be fetched. A fetch that fails for a reason outside the project, such as
//!    the network, cannot be told apart from a project that names a package that does not exist, and ends
//!    with 3 too: what the project requires is not there for this run); the search path `lake` prints does
//!    not have the library directory of the run — failure (5: the generated lakefile did not do what it is
//!    for);
//! 6. **builds the Lean project into the directory of the run, in two phases**: first `lake -f
//!    .flowtract/lakefile.toml build +<module> ...` in the project directory for the modules of `[verify]
//!    specification` and for the modules of the formal package the plan names — the specification, without
//!    the proofs; then (step 7b), when the plan says so, the same for `[verify] proofs`. Every module of
//!    the project itself is compiled by this run from its source; no proof result is taken over either —
//!    the verifier asks the kernel about every theorem in every run. **Where every module was read from is
//!    not decided here but by the verifier** (`Verifier.Kernel.builtModules`: it is given the resolved
//!    directory of the run; the modules `[verify]` names and the modules that define the requirement systems, the
//!    statements, the assumptions and the evidence must be read from there; modules of the packages the
//!    project requires — the formal package, any other package — are read where `lake` found them).
//!    **Decided by this code**: the build ends with the status 1 to 255 — unusable input (3, cause
//!    `projectDoesNotBuild`), with what the build printed, unless a program of the build had reached the
//!    memory limit (Windows only, where the job object says so: `bounded`) — then the run ends as stopped
//!    by the memory limit (5): a compiler that was refused memory makes `lake` end with the status of a
//!    build that failed, and a resource limit is not a statement about the project; `lake` ends without a
//!    status or with another one (it was killed or crashed) — failure (5); after the first phase the
//!    directory of the run, empty when the run began, holds a compiled module (a file `.olean`) that is
//!    not one of the
//!    files the verifier reads as the specification — unusable input (3, cause `firstPhaseBuiltMore`: the
//!    first phase compiled more than the specification, so code of another module could have run before the
//!    record of step 7 was made). **That a module is compiled by `lake` in the area and not restored from
//!    lake's artifact cache**: `lake` is started with `LAKE_ARTIFACT_CACHE=false`,
//!    `LAKE_RESTORE_ARTIFACTS=false` and `LAKE_CACHE_DIR` naming the empty directory of step 4 (see `lake`
//!    for the variables of the caller that are not handed on and for those that are). A lakefile can
//!    switch the cache on for its own package against the first two; it cannot name the cache directory.
//!    This rests on how Lake 4.36 reads its settings; the verifier refuses another Lean than the one it was
//!    built with. Not built by the run unless `lake` finds them out of date, and taken as `lake` leaves
//!    them, in their own build directories: the compiled modules of the packages the project requires (the
//!    formal package of Flowtract, Mathlib, …) and of the Lean distribution — see the trust statements of
//!    the report. Not excluded: a build that itself puts files into the directory of the run (the lakefile
//!    and the sources of the project run code while they are built);
//! 7. **records what is read as the specification**: asks the verifier (`flowtract-verify
//!    --specification-files`, with the document of step 8 so far) which compiled files are read as the
//!    specification — the modules built in the first phase and the modules of the required packages they
//!    import — and computes the SHA-256 of each (`digests`). The verifier can end the run here
//!    (a project that cannot be loaded, a module from another place). For a pipeline: prepares the
//!    hand-over of `translate` as `translate` does (the same code, `translate::pipeline_head`, with
//!    the pipeline options the plan states, the modules of `[verify] specification` as what the model
//!    generator loads for the declared schemas, and the library directory of the run as the place of the
//!    compiled project: the declared schemas are read from the compiled specification this run built, not
//!    from the build directory of the user) — before any module of the proofs is built.
//!    7b. builds the proofs (the second phase of step 6). **Decided by this code**: one of the recorded
//!    files cannot be read or has other bytes — after the build of the proofs, before the verifier is
//!    started for the judgement, or after the verifier has given its final answer, before anything is
//!    printed or written — unusable input (3, cause `specificationChanged`): the build of the proofs (code
//!    a proof file runs while it is built), another program, or a source of the specification that was
//!    edited while the run was going on (the second phase then compiles it again) changed the compiled
//!    specification, no consistent verification is possible and nothing is judged (the class is the owner's decision of the
//!    tenth directive). This is a comparison of bytes computed at different moments; this code reads
//!    nothing of the files. The verifier, given the list again, checks that what it reads as
//!    the specification are those files and that the requirement systems, the statements and the
//!    assumptions come from them. A program that changes a file and puts the recorded bytes back between
//!    two of the three looks is not seen by this comparison: that is closed by the verifier, not here —
//!    its answer to `--specification-files` carries an identification of the declarations it loaded
//!    (`identity`), which this code hands back unread with every document of step 8, and the verifier that
//!    judges compares it with the identification of what it has itself loaded into its own memory
//!    (`Verifier.Facts.identity`, `Verifier.Kernel.loadOwn`). The comparison of bytes here is an early look;
//! 8. repeats: starts the verifier `flowtract-verify` with one document (`flowtract-verify-input/1`: operation,
//!    options as typed, name and version of this program, the `[verify]` table, the source directory, the
//!    resolved directory of the run in the build area, the list of the files of the specification and its identification of step 7, the
//!    translate document with the answers of the analyzer so far) and reads one step. `need`: the requests are
//!    run in the analyzer module (the same code as `translate`, `translate::Answers`). `final`: the exit code
//!    (0 to 5), the texts to print and the files to write;
//! 9. writes the files into the directory `--out` names: for every file the verifier is asked
//!    (`flowtract-verify --write-effects <operation>`, `Flowtract.Effects.writeEffect`) with whether
//!    `--overwrite yes` was typed and the content of the file that is there, if any; one answer `none` (a
//!    file that exists, is not a generated file as Flowtract wrote it — its first line does not carry the
//!    SHA-256 of the rest — and may not be replaced) and nothing is written at all: unusable input (3).
//!    The three files `instruct` writes are all generated files in that sense, so a second run replaces
//!    them while nobody has changed them. The path
//!    rules are those of `translate` (not the project directory itself, not a place the invocation reads; a
//!    directory inside the project is allowed — the generated goals module is meant to be written into the
//!    source directory of the project). Every file is first written completely under another name beside
//!    its place and then moved to its name, under the lock of the deadline (`bounded::write_once`). The
//!    moves are one after the other: if a move fails, the files moved before it stay (the message says how
//!    many);
//! 10. prints the texts as they are and ends with the exit code the verifier decided;
//! 11. an end this code decides itself (the bold places above, a protocol failure, a program that cannot be
//!    started) is worded by the verifier too (`flowtract-verify --shell-end <operation>`, given the kind —
//!    `usage`, `input`, `unsupported`, `failed` —, the message and, for some rules, a word for the rule, which
//!    becomes the member `cause` of the JSON end: `lakefileNotToml`, `manifestMissing` and `buildAreaNotOwn` (step 4), `projectDoesNotBuild` (steps 5,
//!    6 and 7b), `firstPhaseBuiltMore` (step 6), `specificationChanged` (step 7b)): the first line and, with `--format json`, the one
//!    document on the standard output with `schema`, `message`, `exit` and `reason`, as for the ends the
//!    verifier decides. Only if the verifier cannot be run for that either, this code prints the message
//!    itself — with `--format json` as the document `{"schema", "message", "exit", "reason": {"code",
//!    "text"}}` on the standard output, with the schema name of the operation and the codes `usage`,
//!    `unusableInput`, `unsupported`, `processingFailed` (the same names the verifier uses; they are repeated here for
//!    this one case).
//!
//! It decides nothing about the command line, the requirement systems, the evidence, a proof, a goal, a
//! digest or the report: the verifier runs the definitions of the formal specification and asks the Lean
//! kernel. Requests, payloads and reports are bytes and texts to this code. In the texts the verifier
//! prints, the resolved path of the project is replaced by the path as typed (the verifier is given resolved
//! paths). In what a failed build printed (`lake` names files by absolute paths), the spellings of the project
//! directory are replaced by the path as typed, and those of the Lean toolchain, of the package directories on
//! the search path and of the home directory of the caller by `<lean toolchain>`, `<package>` and `<home>`
//! (each as printed by the system, without the long-path prefix, with forward slashes and with doubled
//! backslashes, in any letter case). Any other absolute path a build prints — a directory the lakefile names,
//! a temporary directory, a path inside the text of a Lean message — is not replaced.
//!
//! Resource limits: as for `translate` (`bounded`): one deadline for the whole run, on every system; a
//! started program (`lake`, the model generator, the verifier) is killed at the deadline; the memory limit is
//! applied per started program on Windows and Linux only. Not bounded by the memory limit: the programs
//! `lake` itself starts (on Windows they are in the same job object and each of them has the limit plus one
//! eighth, and a build that fails after one of them reached the limit ends as stopped by the memory limit;
//! on Linux only `lake` itself is sampled), and this program. What `lake` started ends with it: on Windows
//! by the job object; on Linux and macOS `lake` is started in a process group of its own, which is killed
//! at a limit, at the end of `lake` and at a signal of the terminal or of the session (SIGINT, SIGQUIT,
//! SIGTERM, SIGHUP; `bounded`, whose head comment says which part of that code was compiled and run on a
//! Unix system and which was not) — not when this program itself is killed outright, and then a compiler
//! may go on and write into the directory of its run, which no later run reads.
//!
//! Run-time behaviour: `lake build` runs the build of the user's Lean project — its lakefile, and the
//! elaboration of its Lean files, which can run arbitrary code with the rights of the caller. Nothing here
//! restricts it (no sandbox). `lake` may fetch a toolchain or dependencies the project names if they are
//! missing; this program itself connects to nothing. The verifier loads the compiled modules as data and
//! evaluates no code of the project.

use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use flowtract_core::manifest;
use flowtract_core::read::sha256_hex;
use flowtract_core::value::{self, Value};

use crate::area::{self, Area, Fault};
use crate::bounded::{self, Bounds, Ended, Gate, Stopped};
use crate::read::{exchange_with, options_of};
use crate::translate::{failed, located, obj, pipeline_head, plain_name, protocol_of, values, Answers, Inputs, Run, Tools};
use crate::{as_typed, shown, Outcome};

/// What `verify`, `check` and `instruct` do and what they do not restrict, as stated in the usage text.
pub const VERIFY_BOUNDARY: &str = "verify, check, instruct: build the Lean project --project names with lake, into the build area of Flowtract inside the project (the directory .flowtract: lake -f .flowtract/lakefile.toml build of the modules flowtract.toml names under [verify], first the specification, then the proofs; .flowtract/lakefile.toml is the lakefile.toml of the project with its output directories set to a directory of the run inside .flowtract/build; the build directory .lake/build of the project is neither read nor changed; every run removes .flowtract/build and compiles the modules of the project from their sources, nothing an earlier run compiled of them is used again; a project with a lakefile.lean ends with 4, one without lake-manifest.json with 3 (run lake update once); a compiled specification that is not, when it is judged, the one the first phase gave ends the run with 3; building runs the build of the project, which can run arbitrary code of the project with the rights of the caller, and lake may fetch and build what the project requires), translate the compiled artifacts as translate does, and start the verifier flowtract-verify, expected beside this executable, which loads the compiled modules as data, asks the Lean kernel about the theorems the evidence names and decides everything by the definitions of the formal specification. verify --out writes its report, instruct --out writes the generated goals module, the work package and the instruction text; an existing file is replaced only with --overwrite yes or if it is a file Flowtract generated and nobody changed since (the first line of each of the three files of instruct carries the SHA-256 of the rest), never in the project directory itself or a place the invocation reads other than a source directory. The resource limits are enforced as stated for every operation. Exit code 0 of verify: the formal verification is established (every formal proposition of the requirement system proved, under the listed assumptions and outside premises; nothing confirmed on real data). Exit code 0 of check: no problem found, which is not a verification. Exit code 0 of instruct: the work package was delivered.";

const INPUT_SCHEMA: &str = "flowtract-verify-input/1";
const STEP_SCHEMA: &str = "flowtract-verify-step/1";
const VERIFIER: &str = "verifier flowtract-verify";

/// Where the parts of Flowtract that these operations start are.
#[derive(Debug, Clone)]
pub struct VerifyTools {
    /// The Lean verifier `flowtract-verify`.
    pub verifier: PathBuf,
    /// The model generator and the analyzer bundle, as for `translate` (the translator is not started).
    pub pipeline: Tools,
}

fn protocol(what: impl AsRef<str>) -> Outcome {
    protocol_of(VERIFIER, what)
}

fn text<'a>(v: &'a Value, key: &str) -> Result<&'a str, Outcome> {
    v.get(key).and_then(Value::str).ok_or_else(|| protocol(format!("no text {}", key)))
}

fn flag(v: &Value, key: &str) -> Result<bool, Outcome> {
    match v.get(key) {
        Some(Value::Bool(b)) => Ok(*b),
        _ => Err(protocol(format!("no flag {}", key))),
    }
}

fn texts(v: &Value, key: &str) -> Result<Vec<String>, Outcome> {
    match v.get(key) {
        Some(Value::Arr(xs)) => xs.iter().map(|x| x.str().map(str::to_string).ok_or_else(|| protocol(format!("{} is not a list of texts", key)))).collect(),
        _ => Err(protocol(format!("no list {}", key))),
    }
}

/// An end of a run as the verifier states it: exit code, texts, files.
struct End {
    code: i32,
    stdout: String,
    stderr: String,
    files: Vec<(String, String)>,
}

fn end_of(step: &Value) -> Result<End, Outcome> {
    let code = match step.get("exit") {
        Some(Value::Num(n)) => match n.as_str() {
            "0" => 0,
            "1" => 1,
            "2" => 2,
            "3" => 3,
            "4" => 4,
            "5" => 5,
            other => return Err(protocol(format!("exit code {}", other))),
        },
        _ => return Err(protocol("no exit code")),
    };
    let files = match step.get("files") {
        Some(Value::Arr(fs)) => fs.iter().map(|f| Ok((text(f, "name")?.to_string(), text(f, "content")?.to_string()))).collect::<Result<Vec<_>, Outcome>>()?,
        _ => return Err(protocol("no list of files")),
    };
    Ok(End { code, stdout: text(step, "stdout")?.to_string(), stderr: text(step, "stderr")?.to_string(), files })
}

fn step_of(answer: &str) -> Result<Value, Outcome> {
    let step = value::parse(answer).map_err(|e| protocol(&e))?;
    if step.get("schema").and_then(Value::str) != Some(STEP_SCHEMA) {
        return Err(protocol(format!("its schema is not {}", STEP_SCHEMA)));
    }
    Ok(step)
}

/// What the command line decides besides the limits.
struct Plan {
    pipeline: bool,
    proofs: bool,
    translate_options: Vec<(String, String)>,
    semantics_modules: Vec<String>,
    files: Vec<String>,
}

/// One call of the verifier.
fn ask(tools: &VerifyTools, args: &[&str], environment: &[(String, String)], document: String, run: Option<&Run>) -> Result<String, Outcome> {
    let stopped = |by| run.map(|r| r.stopped(by)).unwrap_or_else(|| failed("a program was stopped without a limit"));
    let mut cmd = bounded::command(&tools.verifier, args);
    cmd.envs(environment.iter().map(|(k, v)| (k, v)));
    exchange_with(cmd, VERIFIER, document, run.map(|r| &r.bounds), stopped)
}

/// The names of the documents of the three operations, for the one case in which this code prints an end
/// without the verifier (step 11 of the head comment).
fn schema_of(operation: &str) -> &'static str {
    match operation {
        "verify" => "flowtract-verify-output/2",
        "check" => "flowtract-check-output/2",
        _ => "flowtract-instruct-output/1",
    }
}

/// An end this code decided, worded by the verifier (step 11); `options` as typed, as far as they are pairs.
fn shell_end(operation: &str, options: &[(String, String)], tools: &VerifyTools, o: Outcome) -> Outcome {
    shell_end_because(operation, options, tools, o, "")
}

/// As `shell_end`, with the word for the rule of this code that ended the run (`cause` of the JSON end; the
/// words are listed in the head comment, step 11). The answer is a final end, which `shell_end` leaves as
/// it is.
fn shell_end_because(operation: &str, options: &[(String, String)], tools: &VerifyTools, o: Outcome, cause: &str) -> Outcome {
    let (kind, code, message) = match &o {
        Outcome::Usage(m) => ("usage", "usage", m.clone()),
        Outcome::Input(m) => ("input", "unusableInput", m.clone()),
        Outcome::Failed(m) | Outcome::Interrupted(m) => ("failed", "processingFailed", m.clone()),
        _ => return o,
    };
    worded(operation, options, tools, o, (kind, code, message), cause)
}

/// An end outside the supported range (4) that this code decided, worded by the verifier as the others.
fn unsupported_end(operation: &str, options: &[(String, String)], tools: &VerifyTools, message: String, cause: &str) -> Outcome {
    let o = Outcome::Final { code: 4, stdout: None, stderr: format!("{}\n", message) };
    worded(operation, options, tools, o, ("unsupported", "unsupported", message), cause)
}

fn worded(operation: &str, options: &[(String, String)], tools: &VerifyTools, o: Outcome, (kind, code, message): (&str, &str, String), cause: &str) -> Outcome {
    let exit = crate::exit_code(&o);
    let document = obj(vec![("options", pairs(options)), ("kind", Value::s(kind)), ("message", Value::s(&message)), ("cause", Value::s(cause))]);
    let worded = ask(tools, &["--shell-end", operation], &[], document.text(), None).and_then(|a| step_of(&a)).and_then(|s| end_of(&s));
    match worded {
        Ok(end) if end.code == exit && end.files.is_empty() => Outcome::Final { code: exit, stdout: Some(end.stdout), stderr: end.stderr },
        _ if values(options, "format").first() == Some(&"json") => {
            let mut members = vec![("schema", Value::s(schema_of(operation))), ("message", Value::s(&message))];
            if operation == "verify" {
                members.push(("established", Value::Bool(false)));
            }
            members.push(("exit", Value::Num(exit.to_string())));
            members.push(("reason", obj(vec![("code", Value::s(code)), ("text", Value::s(&message))])));
            if !cause.is_empty() {
                members.push(("cause", Value::s(cause)));
            }
            Outcome::Final { code: exit, stdout: Some(format!("{}\n", obj(members).text())), stderr: format!("{}\n", message) }
        }
        _ => match o {
            // without the verifier and without --format json: the message, with the exit code of its kind
            Outcome::Usage(m) | Outcome::Input(m) | Outcome::Failed(m) | Outcome::Interrupted(m) if !cause.is_empty() => Outcome::Final { code: exit, stdout: None, stderr: format!("{}\n", m) },
            o => o,
        },
    }
}

fn pairs(options: &[(String, String)]) -> Value {
    Value::Arr(options.iter().map(|(k, v)| Value::Arr(vec![Value::s(k), Value::s(v)])).collect())
}

/// Step 1.
fn command_line(operation: &str, options: &[(String, String)], tools: &VerifyTools, started: Instant) -> Result<(Run, Plan), Outcome> {
    let first = ask(tools, &["--check-options", operation], &[], pairs(options).text(), None).map_err(|o| match o {
        // the first program started is the verifier, a Lean program that needs the libraries of the toolchain
        Outcome::Failed(m) => {
            let lake = match Command::new("lake").arg("--version").output() {
                Ok(_) => "`lake` can be started from this PATH, so the toolchain on it may be another one than the verifier needs",
                Err(_) => "`lake` cannot be started from this PATH either",
            };
            failed(format!(
                "{}. The verifier is a Lean program: it loads the shared libraries of the Lean toolchain, and a missing library ends it before it prints anything (on Windows with the exit code -1073741515, which is 0xC0000135, a DLL that was not found). On Windows the directory `bin` of the toolchain itself has to be on the PATH of the caller: the output of `lean --print-prefix` followed by `\\bin` (the directory of the launchers of elan, `.elan\\bin`, is not enough). On Linux and macOS the directory `lib/lean` under `lean --print-prefix` has to be on the library path (LD_LIBRARY_PATH, DYLD_LIBRARY_PATH) unless the executables find it by themselves. {}. Nothing was built and nothing was verified",
                m.trim_end_matches([':', ' ']),
                lake
            ))
        }
        other => other,
    })?;
    let checked = step_of(&first)?;
    match text(&checked, "kind")? {
        "proceed" => {}
        "final" => {
            let end = end_of(&checked)?;
            return Err(Outcome::Final { code: end.code, stdout: Some(end.stdout), stderr: end.stderr });
        }
        other => return Err(protocol(format!("kind {} for the command line", other))),
    }
    let limit = |name: &str| match checked.get("limits").and_then(|l| l.get(name)) {
        Some(Value::Num(n)) => n.parse::<u64>().map_err(|_| protocol(format!("limit {} is not a natural number", name))),
        _ => Err(protocol(format!("no limit {}", name))),
    };
    let (seconds, megabytes) = (limit("timeSeconds")?, limit("memoryMegabytes")?);
    let stopped_end = |name: &str| -> Result<(i32, String, String), Outcome> {
        let stated = checked.get("interrupted").and_then(|i| i.get(name)).ok_or_else(|| protocol(format!("no end for the {} limit", name)))?;
        let end = end_of(stated)?;
        if !end.files.is_empty() || end.code != 5 {
            return Err(protocol("an interrupted run with a file to write or an exit code other than 5"));
        }
        Ok((end.code, end.stdout, end.stderr))
    };
    let plan = checked.get("plan").ok_or_else(|| protocol("no plan"))?;
    let option_text = |v: &Value| v.str().map(str::to_string).ok_or_else(|| protocol("an option that is not text"));
    let translate_options = match plan.get("translateOptions") {
        Some(Value::Arr(xs)) => xs
            .iter()
            .map(|x| match x {
                Value::Arr(p) if p.len() == 2 => Ok((option_text(&p[0])?, option_text(&p[1])?)),
                _ => Err(protocol("an option that is not a pair")),
            })
            .collect::<Result<Vec<_>, Outcome>>()?,
        _ => return Err(protocol("no pipeline options")),
    };
    let plan = Plan { pipeline: flag(plan, "pipeline")?, proofs: flag(plan, "proofs")?, translate_options, semantics_modules: texts(plan, "semanticsModules")?, files: texts(plan, "files")? };
    let deadline = started.checked_add(Duration::from_secs(seconds)).ok_or_else(|| protocol("a time limit that cannot be applied"))?;
    Ok((Run { bounds: Bounds { deadline, memory: megabytes.saturating_mul(1 << 20) }, on_time: stopped_end("time")?, on_memory: stopped_end("memory")? }, plan))
}

/// `flowtract verify`, `flowtract check`, `flowtract instruct` (`operation` is that word).
pub fn verify(operation: &str, args: &[String], tools: &VerifyTools) -> Outcome {
    let started = Instant::now();
    let options = match options_of(operation, args) {
        Ok(o) => o,
        Err(o) => {
            // the options are not pairs: what can be read of them as pairs still says how the end is printed
            let typed: Vec<(String, String)> = args.windows(2).filter_map(|w| w[0].strip_prefix("--").map(|k| (k.to_string(), w[1].clone()))).filter(|(k, _)| k == "format" || k == "target").collect();
            return shell_end(operation, &typed, tools, o);
        }
    };
    let (run, plan) = match command_line(operation, &options, tools, started) {
        Ok(r) => r,
        Err(o) => return shell_end(operation, &options, tools, o),
    };
    let (on_time, deadline) = (run.stopped(Stopped::Time), run.bounds.deadline);
    let (tools_in, operation_in, options_in) = (tools.clone(), operation.to_string(), options.clone());
    let ended = bounded::within(deadline, "verification", on_time, move |gate| match inner(&operation_in, &options_in, &tools_in, &run, &plan, gate) {
        Ok(o) | Err(o) => o,
    });
    shell_end(operation, &options, tools, ended)
}

/// `said` with every spelling of each place replaced by its name (ASCII letter case ignored): the path as
/// the system prints it, without the long-path prefix, with forward slashes, and with doubled backslashes.
/// Where several places match, the longest spelling is taken (the project inside the home directory is
/// named as the project).
fn without_places(said: &str, places: &[(PathBuf, String)]) -> String {
    let mut spellings: Vec<(String, &str)> = Vec::new();
    for (place, name) in places {
        let printed = place.display().to_string();
        let plain = printed.strip_prefix(r"\\?\").unwrap_or(&printed).trim_end_matches(['\\', '/']).to_string();
        if plain.len() < 4 {
            continue;
        }
        for spelling in [printed.clone(), plain.clone(), plain.replace('\\', "/"), plain.replace('\\', "\\\\")] {
            spellings.push((spelling.to_ascii_lowercase(), name));
        }
    }
    spellings.sort_by(|a, b| b.0.len().cmp(&a.0.len()));
    spellings.dedup();
    let lower = said.to_ascii_lowercase();
    let mut out = String::new();
    let mut at = 0;
    while at < said.len() {
        match spellings.iter().find(|(s, _)| lower[at..].starts_with(s.as_str())) {
            Some((s, name)) => {
                out.push_str(name);
                at += s.len();
            }
            None => {
                let c = said[at..].chars().next().unwrap_or(' ');
                out.push(c);
                at += c.len_utf8();
            }
        }
    }
    out
}

/// Variables of the caller that are not handed on to `lake`: search paths for compiled modules and sources
/// that are not the project's (lake computes its own from the lakefile), the override of the source
/// revision lake writes into its traces, and the settings of a remote artifact cache.
const NOT_HANDED_ON: [&str; 7] = ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_GITHASH", "LAKE_CACHE_KEY", "LAKE_CACHE_ARTIFACT_ENDPOINT", "LAKE_CACHE_REVISION_ENDPOINT", "LAKE_CACHE_SERVICE"];

/// A started program of the Lean toolchain, to its end: status, standard output, standard error, and
/// whether a program it started had reached the memory limit (`bounded::Ended::Exited`).
///
/// The environment is the caller's, except: the variables `NOT_HANDED_ON` are removed;
/// `LAKE_ARTIFACT_CACHE=false` and `LAKE_RESTORE_ARTIFACTS=false`; `LAKE_CACHE_DIR` is the directory
/// `cache`, which the run made new and empty inside the build directory of the area (`area::Area::begin`). A lakefile can switch the artifact cache of its own package on against the first two
/// (`enableArtifactCache`, `restoreAllArtifacts`: Lake 4.36 asks the package before the environment); it
/// cannot name the directory of the cache, which Lake takes from `LAKE_CACHE_DIR` alone when that is set
/// and not empty (`Lake.Env.compute`, `computeLakeCache`). So whatever the lakefile says, the only cache a
/// module of the project can be restored from is a directory that was empty when the run began. Kept as
/// the caller set them: `PATH` and what selects the toolchain (`ELAN_*`, `LEAN_SYSROOT`, `LEAN`, `LAKE`,
/// `LAKE_HOME`, `LEAN_CC`, `LEAN_AR`; the verifier compares the Lean distribution that results with its
/// own), `LAKE_PKG_URL_MAP`, `LAKE_NO_CACHE`, `LAKE_CONFIG` and `RESERVOIR_*` (where and how lake fetches
/// the packages the project requires, which are taken as found), and everything lake does not read.
fn lake(dir: &Path, args: &[String], run: &Run, cache: &Path) -> Result<(Option<i32>, String, String, bool), Outcome> {
    let (status, stdout, stderr, over_memory) = lake_status(dir, args, run, cache)?;
    Ok((status.code(), stdout, stderr, over_memory))
}

/// `lake` with the status as the system gave it (for the message of a `lake` that ended without an exit code).
fn lake_status(dir: &Path, args: &[String], run: &Run, cache: &Path) -> Result<(std::process::ExitStatus, String, String, bool), Outcome> {
    let mut cmd = Command::new("lake");
    cmd.current_dir(dir).args(args);
    for name in NOT_HANDED_ON {
        cmd.env_remove(name);
    }
    cmd.env("LAKE_ARTIFACT_CACHE", "false").env("LAKE_RESTORE_ARTIFACTS", "false").env("LAKE_CACHE_DIR", cache);
    let ended = bounded::run(cmd, Vec::new(), Some(&run.bounds)).map_err(|e| {
        failed(format!(
            "the Lean build tool lake could not be started ({}): the Lean toolchain has to be installed and on the PATH of the caller; nothing was built and nothing was verified",
            e
        ))
    })?;
    match ended {
        Ended::Exited { status, stdout, stderr, over_memory, .. } => Ok((status, String::from_utf8_lossy(&stdout).into_owned(), String::from_utf8_lossy(&stderr).into_owned(), over_memory)),
        Ended::Stopped(by) => Err(run.stopped(by)),
    }
}

/// The SHA-256 of each file, in the order given; `None` for a file that cannot be read. Bytes only: this
/// code compares what it computed at two moments and reads nothing of a file.
fn digests(files: &[PathBuf]) -> Vec<Option<String>> {
    let workers = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1).clamp(1, 8);
    let size = files.len().div_ceil(workers).max(1);
    std::thread::scope(|scope| {
        let started: Vec<_> = files.chunks(size).map(|part| scope.spawn(move || part.iter().map(|f| fs::read(f).ok().map(|b| sha256_hex(&b))).collect::<Vec<_>>())).collect();
        started.into_iter().flat_map(|t| t.join().unwrap_or_default()).collect()
    })
}

/// The most of a file that is there that is read for the judgement of the write.
const EXISTING_LIMIT: u64 = 64 << 20;

/// The content of a file that is there, for the judgement of the write: all of it (whether a generated
/// file was changed since it was written is decided from its first line and all the rest). A file larger
/// than `EXISTING_LIMIT` or one that is not UTF-8 is handed over as a text that is no generated file.
fn existing_content(file: &Path) -> std::io::Result<String> {
    if fs::metadata(file)?.len() > EXISTING_LIMIT {
        return Ok(String::new());
    }
    let mut bytes = Vec::new();
    fs::File::open(file)?.read_to_end(&mut bytes)?;
    Ok(String::from_utf8(bytes).unwrap_or_default())
}

/// Where the files go and whether each name is free (`true`) or holds a file that is replaced (`false`).
/// Nothing is written here.
fn permitted(operation: &str, out: &Path, names: &[String], overwrite: bool, inputs: &Inputs, tools: &VerifyTools, run: &Run) -> Result<(PathBuf, Vec<bool>), Outcome> {
    let refused = |what: String| Outcome::Input(format!("{}: nothing was written and nothing was delivered", what));
    let Some(dir) = located(out) else {
        return Err(refused(format!("output directory {} cannot be located", out.display())));
    };
    if inputs.project.as_ref() == Some(&dir) {
        return Err(refused(format!("output directory {} is the project directory, which this invocation reads; inputs are never written (a directory inside it can be named)", out.display())));
    }
    let mut existing = Vec::new();
    for name in names {
        if !plain_name(name) {
            return Err(protocol("a file to write whose name is not plain"));
        }
        let file = dir.join(name);
        let target = located(&file).unwrap_or_else(|| file.clone());
        if inputs.read.iter().any(|r| dir.starts_with(r) || target.starts_with(r)) {
            return Err(refused(format!(
                "output directory {} is, or is inside, a place this invocation reads (a path --compiled... names, flowtract.toml, the library directory, the .lake directory or the build area .flowtract of the project), or the file {} in it is; inputs are never written",
                out.display(),
                name
            )));
        }
        existing.push(match fs::symlink_metadata(&file) {
            Err(_) => Value::Null,
            Ok(m) if m.is_file() => Value::s(&existing_content(&file).map_err(|e| refused(format!("the file {} in the output directory {} cannot be read: {}", name, out.display(), e)))?),
            Ok(_) => return Err(refused(format!("{} in the output directory {} exists and is not a regular file", name, out.display()))),
        });
    }
    let document = obj(vec![
        ("overwrite", Value::Bool(overwrite)),
        ("files", Value::Arr(names.iter().zip(existing).map(|(n, e)| obj(vec![("name", Value::s(n)), ("existing", e)])).collect())),
    ]);
    let answer = value::parse(&ask(tools, &["--write-effects", operation], &[], document.text(), Some(run))?).map_err(|e| protocol(&e))?;
    let effects = match answer.get("effects") {
        Some(Value::Arr(es)) if es.len() == names.len() => es,
        _ => return Err(protocol("no effect per file")),
    };
    let mut free = Vec::new();
    for (name, e) in names.iter().zip(effects) {
        if text(e, "name")? != name {
            return Err(protocol("an effect for another file"));
        }
        match text(e, "effect")? {
            "create" => free.push(true),
            "replace" | "replaceGenerated" => free.push(false),
            "none" => {
                return Err(refused(format!(
                    "the file {} exists in the output directory {} and is not a file Flowtract generated, or it was changed since Flowtract wrote it (its first line does not carry the SHA-256 of the rest); nothing of it is replaced without --overwrite yes",
                    name,
                    out.display()
                )))
            }
            other => return Err(protocol(format!("effect {}", other))),
        }
    }
    Ok((dir, free))
}

/// Writes the files: each completely under another name, then all moved to their names.
fn write_files(operation: &str, out: &Path, files: &[(String, String)], overwrite: bool, inputs: &Inputs, tools: &VerifyTools, run: &Run, gate: &Gate) -> Result<(), Outcome> {
    let names: Vec<String> = files.iter().map(|(n, _)| n.clone()).collect();
    let (dir, free) = permitted(operation, out, &names, overwrite, inputs, tools, run)?;
    bounded::write_once(gate, || {
        match fs::symlink_metadata(&dir) {
            Ok(m) if m.is_dir() => {}
            Ok(_) => return Err(Outcome::Input(format!("output {} exists and is not a directory: nothing was written and nothing was delivered", out.display()))),
            Err(_) => fs::create_dir_all(&dir).map_err(|e| failed(format!("output directory {}: {}", out.display(), e)))?,
        }
        let beside = |name: &str| dir.join(format!(".{}.{}.new", name, std::process::id()));
        let clean = || {
            for (name, _) in files {
                let _ = fs::remove_file(beside(name));
            }
        };
        for (name, content) in files {
            let written = fs::OpenOptions::new().write(true).create_new(true).open(beside(name)).and_then(|mut f| f.write_all(content.as_bytes()).and_then(|_| f.sync_all()));
            if let Err(e) = written {
                clean();
                return Err(failed(format!("output file {} in {}: {}; no file of this run was put in place", name, out.display(), e)));
            }
        }
        // a name that was free must still be free
        for ((name, _), free) in files.iter().zip(&free) {
            if *free && fs::symlink_metadata(dir.join(name)).is_ok() {
                clean();
                return Err(Outcome::Input(format!("the file {} appeared in the output directory {} during the run: nothing was written and nothing was delivered", name, out.display())));
            }
        }
        for (at, (name, _)) in files.iter().enumerate() {
            if let Err(e) = fs::rename(beside(name), dir.join(name)) {
                clean();
                return Err(failed(format!("output file {} in {}: {}; {} of {} files of this run were put in place before", name, out.display(), e, at, files.len())));
            }
        }
        Ok(())
    })
}

fn inner(operation: &str, options: &[(String, String)], tools: &VerifyTools, run: &Run, plan: &Plan, gate: &Gate) -> Result<Outcome, Outcome> {
    let Some(typed) = values(options, "project").first().map(PathBuf::from) else {
        return Err(protocol("the command line was accepted without --project"));
    };
    let out = values(options, "out").first().map(PathBuf::from);
    let overwrite = values(options, "overwrite").first() == Some(&"yes");

    // --- the project
    let cannot = |what: &str, e: std::io::Error| Outcome::Input(format!("{} {}: {}", what, shown(&typed), e));
    let dir = typed.canonicalize().map_err(|e| cannot("project directory", e))?;
    let manifest_text = fs::read_to_string(dir.join("flowtract.toml")).map_err(|e| cannot("flowtract.toml of", e))?;
    let manifest = manifest::parse(&manifest_text).map_err(Outcome::Input)?;
    let Some(config) = manifest.verify.clone() else {
        return Err(Outcome::Input(format!(
            "flowtract.toml of {} has no [verify] table (systems, evidence, specification, proofs, goals): the requirement systems and the evidence of the project are not named",
            shown(&typed)
        )));
    };
    let mut inputs = Inputs {
        project: Some(dir.clone()),
        read: options.iter().filter(|(k, _)| matches!(k.as_str(), "compiled" | "compiled-incremental" | "compiled-full-refresh")).filter_map(|(_, v)| located(Path::new(v))).collect(),
    };
    inputs.read.extend([dir.join("flowtract.toml"), dir.join(&manifest.lib), dir.join(".lake"), dir.join(area::AREA)].iter().filter_map(|x| located(x)));

    // --- the output, before anything is run
    if let (Some(out), false) = (&out, plan.files.is_empty()) {
        permitted(operation, out, &plan.files, overwrite, &inputs, tools, run)?;
    }

    // --- the lakefile of the project, and the one of the area
    let because = |cause: &str, o: Outcome| shell_end_because(operation, options, tools, o, cause);
    if fs::symlink_metadata(dir.join("lakefile.lean")).is_ok() {
        return Err(unsupported_end(
            operation,
            options,
            tools,
            format!(
                "the Lean project {} is configured by a lakefile.lean: this version builds a project into its own build area by a copy of lakefile.toml in which the build directory is set, and has no such way for a lakefile written in Lean (lake would also write its compiled form into the .lake directory of the project). A project that is verified needs a lakefile.toml (the packages it requires may have a lakefile.lean); nothing was built and nothing was verified",
                shown(&typed)
            ),
            "lakefileNotToml",
        ));
    }
    let user_lakefile = fs::read_to_string(dir.join("lakefile.toml")).map_err(|e| Outcome::Input(format!("lakefile.toml of the Lean project {}: {}; nothing was built and nothing was verified", shown(&typed), e)))?;
    // read once with a name that stands for the directory of the run: whether the root table can be read
    if area::generated_lakefile(&user_lakefile, area::BUILD_DIR).is_none() {
        return Err(Outcome::Input(format!("lakefile.toml of the Lean project {} cannot be read as TOML far enough to set the build directory (a string or a bracket of its root table does not end, or a key has an escape TOML does not have); nothing was built and nothing was verified", shown(&typed))));
    }
    // lake writes a manifest that is not there into the project: nothing is started without one
    if !dir.join("lake-manifest.json").is_file() {
        return Err(because(
            "manifestMissing",
            Outcome::Input(format!(
                "the Lean project {} has no lake-manifest.json: lake would resolve the packages the project requires anew and write that file into the project, and Flowtract writes nothing into a project outside its build area {} and does not choose the versions of the packages. Run `lake update` in the project once (it writes lake-manifest.json; keep the file with the project) and run this command again; nothing was built and nothing was verified",
                shown(&typed),
                area::AREA
            )),
        ));
    }

    // --- the build area: locked; its build directory removed and made again, with the directory of this run
    let of_area = |f: Fault| match f {
        Fault::Input(m) => because("buildAreaNotOwn", Outcome::Input(m)),
        Fault::Failed(m) => failed(m),
    };
    let mut build_area = Area::open(&dir, &shown(&typed)).map_err(of_area)?;
    build_area.begin(|run_directory| area::generated_lakefile(&user_lakefile, run_directory).unwrap_or_default(), &shown(&typed)).map_err(of_area)?;
    let build_area = build_area;
    let own_build = build_area.run.clone();
    let with_lakefile = |args: &[String]| -> Vec<String> {
        let mut all = vec!["-f".to_string(), format!("{}/lakefile.toml", area::AREA)];
        all.extend(args.iter().cloned());
        all
    };

    // --- the environment of the project
    let cache = build_area.cache.as_path();
    let (status, printed, stderr, over_memory) = lake(&dir, &with_lakefile(&["env".to_string()]), run, cache)?;
    if status != Some(0) {
        if over_memory {
            return Err(run.stopped(Stopped::Memory));
        }
        let said = as_typed(stderr.trim(), &[(&dir, &typed)]);
        // does the toolchain the project selects run at all?
        return Err(match lake(&dir, &["--version".to_string()], run, cache)? {
            (Some(0), _, _, _) => because(
                "projectDoesNotBuild",
                Outcome::Input(format!("lake cannot load the configuration of the Lean project {} (lake env failed; its lakefile.toml, its manifest or a package it requires cannot be used, or a package that is not there could not be fetched): nothing was built and nothing was verified. What lake printed:\n{}", shown(&typed), said)),
            ),
            _ => failed(format!("lake env failed in the project {}, and lake --version fails there too (the Lean toolchain the project selects cannot be run): {}", shown(&typed), said)),
        });
    }
    let environment: Vec<(String, String)> = printed.lines().filter_map(|l| l.split_once('=')).filter(|(k, _)| !k.is_empty() && k.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')).map(|(k, v)| (k.to_string(), v.to_string())).collect();
    let variable = |name: &str| environment.iter().find(|(k, _)| k == name).map(|(_, v)| v.clone()).unwrap_or_default();
    let search: Vec<PathBuf> = std::env::split_paths(&variable("LEAN_PATH")).filter(|p| !p.as_os_str().is_empty()).collect();
    // the library directory of the run, where the project's own modules are built and read
    let own_lib = own_build.join("lib").join("lean");
    if !search.iter().any(|entry| located(entry).as_ref() == Some(&own_lib)) {
        return Err(failed(format!(
            "lake does not build the Lean project {} into the build area of Flowtract (the search path of lake env does not have the directory lib/lean of the directory of this run in {}): the lakefile generated for the area did not set the output directories; nothing was built and nothing was verified",
            shown(&typed),
            area::BUILD_DIR
        )));
    }

    // --- the build, one phase
    let build = |modules: &[&String], phase: &str| -> Result<(), Outcome> {
        let mut build = vec!["build".to_string()];
        build.extend(modules.iter().map(|m| format!("+{}", m)));
        let (ended, stdout, stderr, over_memory) = lake_status(&dir, &with_lakefile(&build), run, cache)?;
        let status = ended.code();
        if status == Some(0) {
            return Ok(());
        }
        if over_memory {
            // a compiler that was refused memory makes lake end like a build that failed: a limit, not the input
            return Err(run.stopped(Stopped::Memory));
        }
        // the directories of the run have names of their own in every run: named by what they are
        let in_area = |what: &str| format!("{}/{}/<{} of this run>", shown(&typed).trim_end_matches(['/', '\\']), area::BUILD_DIR, what);
        let mut places = vec![(dir.clone(), shown(&typed)), (PathBuf::from(variable("LEAN_SYSROOT")), "<lean toolchain>".to_string()), (cache.to_path_buf(), in_area("cache")), (own_build.clone(), in_area("directory"))];
        for entry in &search {
            // a package directory: the entry without the build directory lake puts the library in
            let Some(package) = entry.ancestors().find(|a| a.file_name().is_some_and(|n| n == ".lake" || n == area::AREA)).and_then(Path::parent) else {
                continue;
            };
            places.push((package.to_path_buf(), "<package>".to_string()));
            if let Ok(resolved) = package.canonicalize() {
                places.push((resolved, "<package>".to_string()));
            }
        }
        for home in ["USERPROFILE", "HOME"].iter().filter_map(std::env::var_os) {
            places.push((PathBuf::from(home), "<home>".to_string()));
        }
        let said = without_places(format!("{}\n{}", stdout.trim(), stderr.trim()).trim(), &places);
        let command = format!("lake -f {}/lakefile.toml {}", area::AREA, build.join(" "));
        match status {
            // lake says that the build failed: what it was given does not build
            Some(1..=255) => {
                Err(because(
                    "projectDoesNotBuild",
                    Outcome::Input(format!(
                        "the Lean project {} does not build ({}: {}; exit {}): nothing was verified. If the generated goals module is older than the requirements or the compiled artifacts, write it again with flowtract instruct. What the build printed:\n{}",
                        shown(&typed),
                        phase,
                        command,
                        status.map(|c| c.to_string()).unwrap_or_else(|| "none".into()),
                        said
                    )),
                ))
            }
            // lake did not end by itself with a status of its own (killed, crashed)
            _ => Err(failed(format!(
                "the Lean build tool lake ended abnormally while it built the Lean project {} ({}: {}; status {}): nothing was verified. What it printed:\n{}",
                shown(&typed),
                phase,
                command,
                status.map(|c| c.to_string()).unwrap_or_else(|| format!("none: it {}", bounded::without_code(&ended))),
                said
            ))),
        }
    };

    // --- the first phase: the specification, without the proofs
    let mut first: Vec<&String> = config.specification.iter().collect();
    first.extend(&plan.semantics_modules);
    build(&first, "the first phase, the modules of the specification")?;
    // the files of the directory of the run after the first phase, before any module of the proofs is built
    let Some(after_first) = area::files_of(&own_build) else {
        return Err(failed(format!("the build area {} of the Lean project {} could not be read after the first phase of the build; nothing was verified", area::AREA, shown(&typed))));
    };

    // --- the documents
    let typed_src = typed.join(&manifest.src);
    let src = dir.join(&manifest.src).canonicalize().map_err(|e| Outcome::Input(format!("sources {}: {}", shown(&typed_src), e)))?;
    let list = |xs: &[String]| Value::Arr(xs.iter().map(|x| Value::s(x)).collect());
    let mut prefix = String::new();
    obj(vec![
        ("schema", Value::s(INPUT_SCHEMA)),
        ("operation", Value::s(operation)),
        ("options", pairs(options)),
        ("tool", obj(vec![("name", Value::s("flowtract")), ("version", Value::s(env!("CARGO_PKG_VERSION")))])),
        (
            "project",
            obj(vec![
                ("systems", Value::s(&config.systems)),
                ("evidence", Value::s(&config.evidence)),
                ("specification", list(&config.specification)),
                ("proofs", list(&config.proofs)),
                ("goals", Value::s(&config.goals)),
                ("src", Value::s(&shown(&src))),
                ("build", Value::s(&shown(&own_build))),
            ]),
        ),
    ])
    .write(&mut prefix);
    prefix.pop();
    // the verifier was given resolved paths; what it says names the project as the caller typed it
    let said = |t: String| as_typed(&t, &[(&src, &typed_src), (&dir, &typed)]);
    let ended = |end: End| Outcome::Final { code: end.code, stdout: Some(said(end.stdout)), stderr: said(end.stderr) };

    // --- the compiled files that are read as the specification, and their bytes now (before any module
    // of the proofs is built): the verifier lists them, this code hashes them
    let listed = step_of(&ask(tools, &["--specification-files"], &environment, format!("{}}}", prefix), Some(run))?)?;
    let specification = match text(&listed, "kind")? {
        "files" => listed.get("files").ok_or_else(|| protocol("no list of the files of the specification"))?,
        "final" => {
            let end = end_of(&listed)?;
            return Ok(ended(end));
        }
        other => return Err(protocol(format!("kind {} for the files of the specification", other))),
    };
    let mut files: Vec<PathBuf> = Vec::new();
    match specification {
        Value::Arr(modules) => {
            for m in modules {
                files.extend(texts(m, "paths")?.into_iter().map(PathBuf::from));
            }
        }
        _ => return Err(protocol("the files of the specification are not a list")),
    }
    // the first phase compiled nothing but what is read as the specification: a compiled module in the
    // directory of the run, which was empty when the run began, is one of the listed files
    let listed_files: Vec<PathBuf> = files.iter().filter_map(|f| f.canonicalize().ok()).collect();
    let more = after_first.iter().find(|path| path.rsplit('/').next().is_some_and(|n| [".olean", ".olean.server", ".olean.private"].iter().any(|e| n.ends_with(e))) && !listed_files.contains(&own_build.join(path.replace('/', std::path::MAIN_SEPARATOR_STR))));
    if let Some(path) = more {
        return Err(because(
            "firstPhaseBuiltMore",
            Outcome::Input(format!(
                "the first phase of the build of the Lean project {}, in which only the modules of the specification are asked for, compiled a module that the specification does not import ({} in the build area). The proofs and every other module must be built after the specification and separately; a lakefile that makes lake build more than was asked for (extra targets of the package) cannot be verified; nothing was verified",
                shown(&typed),
                path
            )),
        ));
    }
    let recorded = digests(&files);
    let unchanged = |when: &str| -> Result<(), Outcome> {
        if recorded.iter().all(Option::is_some) && digests(&files) == recorded {
            return Ok(());
        }
        Err(because(
            "specificationChanged",
            Outcome::Input(format!(
                "a compiled file that is read as the specification of the Lean project {} (a module of [verify] specification, a module of the project it imports, or a module of a package the project requires, the formal package of Flowtract among them) cannot be read or does not have the bytes it had after the first phase of the build, in which the specification alone was built ({}). Something changed the compiled specification during the run: a source file of the specification that was changed while the run was going on (the build of the proofs then compiles it again; run the command again), the build of the proofs itself (code that a proof file runs while it is built), or another program; nothing was verified",
                shown(&typed),
                when
            )),
        ))
    };
    let specification = specification.text();
    // the identification of what is read as the specification, computed by the verifier from the modules it
    // loaded just now: a text this code hands back as it is
    let identity = Value::s(text(&listed, "identity")?).text();

    // --- for a pipeline: the hand-over of translate (the model generator reads the declared schemas from
    // the compiled specification, before the proofs are built)
    let pipeline = if plan.pipeline {
        let (head, bundle, project_reads) = pipeline_head(&plan.translate_options, &tools.pipeline, run, &typed, Some(&config.specification), &environment, Some(&own_lib))?;
        inputs.read.extend(project_reads);
        Some((head, bundle))
    } else {
        None
    };

    // --- the second phase: the proofs (with the generated goals module they import)
    if plan.proofs {
        let second: Vec<&String> = config.proofs.iter().collect();
        build(&second, "the second phase, the modules of the proofs")?;
    }
    unchanged("looked at after the build of the proofs, before the verifier was started")?;

    // --- the loop
    let mut answers = Answers::default();
    loop {
        let document = match &pipeline {
            Some((head, _)) => format!("{},\"specificationFiles\":{},\"specificationIdentity\":{},\"translate\":{},\"responses\":[{}]}}}}", prefix, specification, identity, head, answers.responses.join(",")),
            None => format!("{},\"specificationFiles\":{},\"specificationIdentity\":{}}}", prefix, specification, identity),
        };
        let step = step_of(&ask(tools, &[], &environment, document, Some(run))?)?;
        match (text(&step, "kind")?, &pipeline) {
            ("need", Some((_, bundle))) => answers.answer(VERIFIER, &step, bundle, run)?,
            ("final", _) => {
                let end = end_of(&step)?;
                // what the verifier read as the specification still has the bytes of the first phase
                unchanged("looked at after the verifier had read the project")?;
                if !end.files.is_empty() {
                    let Some(out) = out.as_deref() else {
                        return Err(protocol("files to write without --out"));
                    };
                    write_files(operation, out, &end.files, overwrite, &inputs, tools, run, gate)?;
                }
                return Ok(ended(end));
            }
            (other, _) => return Err(protocol(format!("kind {}", other))),
        }
    }
}
