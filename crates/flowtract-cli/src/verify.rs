//! `flowtract verify`, `flowtract check`, `flowtract instruct`: the I/O around the Lean verifier.
//!
//! What this code does, in this order (where an end of the run is decided is said per step):
//! 1. takes the options as typed (pairs `--name value`) and asks the verifier
//!    (`flowtract-verify --check-options <operation>`) for the judgement of the command line. It answers the
//!    end of the run, which is printed as it is, or `proceed` with the resource limits of the run, the end to
//!    print when one of them stops it, and the plan: whether the proofs are built and loaded, whether a
//!    pipeline is translated and with which options, which modules of the formal package the semantics digest
//!    needs, and the files `--out` and `--save-result` will receive as far as the command line names them. This first call is
//!    not bounded; the time it takes counts towards the time limit;
//! 2. reads `flowtract.toml` of the directory `--project` names. **A project without a usable `[verify]`
//!    table ends the run here, decided by this code: unusable input (3)**;
//! 3. with `--out` or `--save-result` and file names known from the plan: asks whether the files may be written (step 9) before
//!    anything is run, so that a refused output does not come after a long run;
//! 4. (nothing the run judges is read before step 5 has the lock of the build area: until the confirmation
//!    review of this design the compiled artifacts were read here, before the lock was waited for, and a
//!    run that had waited judged new proofs against an old artifact);
//! 5. **takes the build area — waiting for its lock while another run of the project is going on —, copies
//!    the sources and, for a pipeline, reads the compiled artifacts in the same two passes** (`area::Area::fill`:
//!    sources and artifacts are one consistent content, that of one moment; they are not read again later;
//!    sources or artifacts that keep changing while they are read — unusable input, 3, cause
//!    `sourcesChanging`) **and asks `lake` for the environment** (`workspace`, the code
//!    `translate` uses too: `Workspace::open`; the ends it decides — `lakefileNotToml` (4), no lakefile,
//!    `manifestMissing`, `buildAreaNotOwn`, `sourcesNotCopied`, `sourcesChanging`, `projectDoesNotBuild` for
//!    a failing `lake env` (3), failures of the area and of `lake` (5) — are listed in its head). From here
//!    on this code reads only the copy: `flowtract.toml` is read again from it, and a copy without a
//!    `[verify]` table ends the run as in step 2. The build directory of the user, `<project>/.lake/build`,
//!    is neither read, changed nor removed by this code or by the `lake` it starts; nothing an earlier run
//!    compiled of the project's own modules or of a package named by a local path is used again (`area`
//!    says why);
//! 6. **builds the copy in two phases** (`Workspace::build`): first `lake build +<module> ...` in the copy of
//!    the project for the modules of `[verify] specification` and for the modules of the formal package the
//!    plan names — the specification, without the proofs; then (step 7b), when the plan says so, the same
//!    for `[verify] proofs`. No proof result is taken over either — the verifier asks the kernel about every
//!    theorem in every run. **Where every module was read from is not decided here but by the verifier**
//!    (`Verifier.Kernel.builtModules`: it is given the build directory of the copy of the project, the
//!    directory of the run and the directories that are used as found; the modules `[verify]` names and the
//!    modules that define the requirement systems, the statements, the assumptions and the evidence must be
//!    read from the first, every other module that is not of the Lean distribution from the second or from
//!    one of the third). **Decided by this code**, beside the ends of a build (`workspace`): after the first
//!    phase the build directory of the copy of the project or of a copied package, which did not exist when
//!    the run began, holds a compiled module (a file `.olean`) that is not one of the files the verifier
//!    reads as the specification — unusable input (3, cause `firstPhaseBuiltMore`: the first phase compiled
//!    more than the specification, so code of another module could have run before the record of step 7 was
//!    made). That a module is compiled by `lake` and not restored from lake's artifact cache: see
//!    `workspace::lake`. Not excluded: a build that itself puts files into the directory of the run (the
//!    lakefile and the sources of the project run code while they are built);
//! 7. **records what is read as the specification**: asks the verifier (`flowtract-verify
//!    --specification-files`, with the document of step 8 so far) which compiled files are read as the
//!    specification — the modules built in the first phase and the modules of the required packages they
//!    import — and computes the SHA-256 of each (`digests`). The verifier can end the run here
//!    (a project that cannot be loaded, a module from another place). For a pipeline: prepares the
//!    hand-over of `translate` as `translate` does (the same code, `translate::pipeline_head`, with
//!    the pipeline options the plan states, the artifacts read in step 4, and the modules of `[verify]
//!    specification` as what the model generator loads for the declared schemas, from the build of the copy:
//!    the declared schemas are read from the compiled specification this run built, not from the build
//!    directory of the user) — before any module of the proofs is built.
//!    7b. builds the proofs (the second phase of step 6). **Decided by this code**: one of the recorded
//!    files cannot be read or has other bytes — after the build of the proofs, before the verifier is
//!    started for the judgement, or after the verifier has given its final answer, before anything is
//!    printed or written — unusable input (3, cause `specificationChanged`): the build of the proofs (code
//!    a proof file runs while it is built), another program, or a source of a package that is not copied
//!    (the formal package) that was edited while the run was going on changed the compiled specification
//!    (an edit of a source of the project is not seen by the run at all: it builds its copy), no consistent
//!    verification is possible and nothing is judged (the class is the owner's decision of the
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
//!    options as typed, name and version of this program, the `[verify]` table, the source directory and the
//!    build directory of the copy of the project, the directory of the run, the directories used as found, the list of the files of the specification and its identification of step 7, the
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
//!    becomes the member `cause` of the JSON end: `sourcesChanging` (steps 4 and 5), `lakefileNotToml`, `manifestMissing`, `buildAreaNotOwn`,
//!    `sourcesNotCopied`, `namedPathNotFollowed`, `namedPathAccessDenied`, `namedPathNotUsable` and `formalPackageNotOfThisTool` (step 5), `projectDoesNotBuild` (steps 5,
//!    6 and 7b), `firstPhaseBuiltMore` (step 6), `specificationChanged` (step 7b); and, for some ends, the path the end
//!    is about, which becomes the member `path`: as the caller would write it, `area::Told`): the first line and, with `--format json`, the one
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

use flowtract_core::read::sha256_hex;
use flowtract_core::value::{self, Value};

use crate::area::{self, Told};
use crate::bounded::{self, Bounds, Gate, Stopped};
use crate::read::{exchange_with, options_of};
use crate::translate::{bundle, failed, located, obj, pipeline_head, plain_name, project_places, protocol_of, values, Answers, Inputs, Run, Tools};
use crate::workspace::{self, Refusal, Workspace};
use crate::{shown, Outcome};

/// What `verify`, `check` and `instruct` do and what they do not restrict, as stated in the usage text.
pub const VERIFY_BOUNDARY: &str = "verify, check, instruct: build the Lean project --project names with lake, in the build area of Flowtract inside the project (the directory .flowtract: every run takes the lock of the area, waiting while another run of the project is going on, removes .flowtract/build, copies into it the sources of the project and of every package lake-manifest.json names by a local path as they are then — directories named .lake, .flowtract and .git are left out, and no link is followed: a symbolic link or junction there that leads to a file or a directory ends the run with 3 — and runs lake build in the copy for the modules flowtract.toml names under [verify], first the specification, then the proofs; what is verified is the content of that copy, also when a source is edited while the run is going on; nothing an earlier run compiled of the project or of those packages is used again; packages pinned to a git revision are used as lake finds them, each in its directory of the packages directory of the project, and so is the formal package of Flowtract; the build directory .lake/build of the project is neither read nor changed; the compiled Dataform or dbt artifacts are read under the same lock, in the same two readings as the sources, so that sources and artifacts are those of one moment (every file is read twice and must be the same file with the same bytes, size and times at both readings; not seen: a write through a memory mapping that is undone between the readings, times that are set back; links at or above the paths the caller names (--project, every --compiled option) and above the directory of a package named by a local path are followed: all these paths are resolved in one step after the run has the lock, the entries on the way to each (of a link: which entry it is, its times and its target; of any other entry: which entry it is) are taken then and again after everything was read twice and must be the same, and a project path that leads to another directory than when the run began ends the run with 3; a path whose way through a link this program cannot take itself ends the run with 3; not seen: a link on the way that is pointed elsewhere and pointed back in quick succession between the two looks (on Windows the change time of a junction follows such a change with a lag), and a directory on the way that is no link and is exchanged by renames and exchanged back in between; what is looked at before the lock is taken — whether the project has a flowtract.toml with a [verify] table, a lakefile.toml and a manifest, and where its build area is — only ends a run early and is looked at again in the copy); a project with a lakefile.lean ends with 4, and so does a project that names by a local path a package that has a lakefile.lean or for which the manifest names another configuration file than lakefile.toml; a project without lake-manifest.json ends with 3 (run lake update once), sources or artifacts that keep changing while they are read with 3 (a file inside the project that a program keeps writing has this effect); a compiled specification that is not, when it is judged, the one the first phase gave ends the run with 3; building runs the build of the project, which can run arbitrary code of the project with the rights of the caller, and lake may fetch and build what the project requires), translate the compiled artifacts as translate does, and start the verifier flowtract-verify, expected beside this executable, which loads the compiled modules as data, asks the Lean kernel about the theorems the evidence names and decides everything by the definitions of the formal specification. verify --out writes its report, verify --save-result <dir> writes the result of the run into one file <target>.flowtract-result.json there, made for keeping it in the repository and reviewing it (the same bytes for the same input; no time, no path of this machine), also when the verification is not established, but only if the run has a report, with the path and SHA-256 of every source file the run copied; the directory must lie outside the Lean project and outside every package it requires by a local path (otherwise the run ends with 3 before anything is run), so that a saved result is never among the sources of a later run; saving does not change the verdict and never turns an end into 0, but a refused place ends the run with 3 and a document that cannot be made or a file that cannot be written with 5, as for --out; nothing is saved without this option; WARNING: that file contains the compiled SQL of the target and of its dependency closure with every literal, table and column names, requirement texts, the names of nodes that were not analysed and the data of counterexamples, which can be confidential, and whether it is committed, shared or published is the decision of the user; a saved result is never an input of verify, docs --results shows it; instruct --out writes the generated goals module, the work package and the instruction text; an existing file is replaced only with --overwrite yes or if it is a file Flowtract generated and nobody changed since (the first line of a saved result and of each of the three files of instruct carries the SHA-256 of the rest), never in the project directory itself or a place the invocation reads other than a source directory. The resource limits are enforced as stated for every operation. Exit code 0 of verify: the formal verification is established (every formal proposition of the requirement system proved, under the listed assumptions and outside premises; nothing confirmed on real data). Exit code 0 of check: no problem found, which is not a verification. Exit code 0 of instruct: the work package was delivered.";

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
    /// The files for `--save-result`.
    saved: Vec<(String, String)>,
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
    let files = |key: &str| match step.get(key) {
        Some(Value::Arr(fs)) => fs.iter().map(|f| Ok((text(f, "name")?.to_string(), text(f, "content")?.to_string()))).collect::<Result<Vec<_>, Outcome>>(),
        _ => Err(protocol(format!("no list {}", key))),
    };
    Ok(End { code, stdout: text(step, "stdout")?.to_string(), stderr: text(step, "stderr")?.to_string(), files: files("files")?, saved: files("saved")? })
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
    /// The names of the files `--save-result` can receive.
    saved: Vec<String>,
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
        "verify" => "flowtract-verify-output/3",
        "check" => "flowtract-check-output/3",
        _ => "flowtract-instruct-output/1",
    }
}

/// An end this code decided, worded by the verifier (step 11); `options` as typed, as far as they are pairs.
fn shell_end(operation: &str, options: &[(String, String)], tools: &VerifyTools, o: Outcome) -> Outcome {
    shell_end_because(operation, options, tools, o, "", "")
}

/// As `shell_end`, with the word for the rule of this code that ended the run (`cause` of the JSON end; the
/// words are listed in the head comment, step 11) and the path the end is about (`path` of the JSON end,
/// `area::Told::path`; empty: none). The answer is a final end, which `shell_end` leaves as
/// it is.
fn shell_end_because(operation: &str, options: &[(String, String)], tools: &VerifyTools, o: Outcome, cause: &str, path: &str) -> Outcome {
    let (kind, code, message) = match &o {
        Outcome::Usage(m) => ("usage", "usage", m.clone()),
        Outcome::Input(m) => ("input", "unusableInput", m.clone()),
        Outcome::Failed(m) | Outcome::Interrupted(m) => ("failed", "processingFailed", m.clone()),
        _ => return o,
    };
    worded(operation, options, tools, o, (kind, code, message), cause, path)
}

/// An end outside the supported range (4) that this code decided, worded by the verifier as the others.
fn unsupported_end(operation: &str, options: &[(String, String)], tools: &VerifyTools, told: Told, cause: &str) -> Outcome {
    let Told { message, path } = told;
    let o = Outcome::Final { code: 4, stdout: None, stderr: format!("{}\n", message) };
    worded(operation, options, tools, o, ("unsupported", "unsupported", message), cause, &path)
}

fn worded(operation: &str, options: &[(String, String)], tools: &VerifyTools, o: Outcome, (kind, code, message): (&str, &str, String), cause: &str, path: &str) -> Outcome {
    let exit = crate::exit_code(&o);
    let document = obj(vec![("options", pairs(options)), ("kind", Value::s(kind)), ("message", Value::s(&message)), ("cause", Value::s(cause)), ("path", Value::s(path))]);
    let worded = ask(tools, &["--shell-end", operation], &[], document.text(), None).and_then(|a| step_of(&a)).and_then(|s| end_of(&s));
    match worded {
        Ok(end) if end.code == exit && end.files.is_empty() && end.saved.is_empty() => Outcome::Final { code: exit, stdout: Some(end.stdout), stderr: end.stderr },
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
            if !path.is_empty() {
                members.push(("path", Value::s(path)));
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
        if !end.files.is_empty() || !end.saved.is_empty() || end.code != 5 {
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
    let plan = Plan { pipeline: flag(plan, "pipeline")?, proofs: flag(plan, "proofs")?, translate_options, semantics_modules: texts(plan, "semanticsModules")?, files: texts(plan, "files")?, saved: texts(plan, "saved")? };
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

/// **A saved result is never put among the sources `verify` copies and builds**: the directory `--save-result`
/// names must not be, or lie inside, the directory `sources` (resolved; `what` says what it is). Refused as
/// unusable input before anything is written. Inside a directory that is not copied (`.lake`, `.git`) it is
/// refused all the same: the simpler rule.
fn not_in_sources(dir: &Path, sources: &Path, what: &str, project: &Path) -> Result<(), Outcome> {
    match located(dir) {
        Some(at) if at.starts_with(sources) => Err(Outcome::Input(format!(
            "--save-result {} is, or is inside, {}: a saved result there would be among the sources that the next run of verify copies and builds, and it must never be part of what is verified; the saved result would also differ from the sources it records. What to do: name a directory outside the Lean project {} and outside the packages it requires by a local path (for example a directory flowtract-results beside it); nothing was written and nothing was verified",
            dir.display(),
            what,
            shown(project)
        ))),
        _ => Ok(()),
    }
}

/// The files for one directory: the directory as typed, and name and content of each.
type Place<'a> = (&'a Path, &'a [(String, String)]);

/// Writes the files of every place: all are judged first, then each is written completely under another
/// name, then all are moved to their names.
fn write_files(operation: &str, places: &[Place], overwrite: bool, inputs: &Inputs, tools: &VerifyTools, run: &Run, gate: &Gate) -> Result<(), Outcome> {
    // (directory as typed, directory, name, content, whether the name was free)
    let mut files: Vec<(&Path, PathBuf, &String, &String, bool)> = Vec::new();
    for (out, of) in places {
        let names: Vec<String> = of.iter().map(|(n, _)| n.clone()).collect();
        let (dir, free) = permitted(operation, out, &names, overwrite, inputs, tools, run)?;
        files.extend(of.iter().zip(free).map(|((n, c), f)| (*out, dir.clone(), n, c, f)));
    }
    bounded::write_once(gate, || {
        for (out, dir, ..) in &files {
            match fs::symlink_metadata(dir) {
                Ok(m) if m.is_dir() => {}
                Ok(_) => return Err(Outcome::Input(format!("output {} exists and is not a directory: nothing was written and nothing was delivered", out.display()))),
                Err(_) => fs::create_dir_all(dir).map_err(|e| failed(format!("output directory {}: {}", out.display(), e)))?,
            }
        }
        let beside = |dir: &Path, name: &str| dir.join(format!(".{}.{}.new", name, std::process::id()));
        let clean = || {
            for (_, dir, name, ..) in &files {
                let _ = fs::remove_file(beside(dir, name));
            }
        };
        for (out, dir, name, content, _) in &files {
            let written = fs::OpenOptions::new().write(true).create_new(true).open(beside(dir, name)).and_then(|mut f| f.write_all(content.as_bytes()).and_then(|_| f.sync_all()));
            if let Err(e) = written {
                clean();
                return Err(failed(format!("output file {} in {}: {}; no file of this run was put in place", name, out.display(), e)));
            }
        }
        // a name that was free must still be free
        for (out, dir, name, _, free) in &files {
            if *free && fs::symlink_metadata(dir.join(name)).is_ok() {
                clean();
                return Err(Outcome::Input(format!("the file {} appeared in the output directory {} during the run: nothing was written and nothing was delivered", name, out.display())));
            }
        }
        for (at, (out, dir, name, ..)) in files.iter().enumerate() {
            if let Err(e) = fs::rename(beside(dir, name), dir.join(name)) {
                clean();
                return Err(failed(format!("output file {} in {}: {}; {} of {} files of this run were put in place before", name, out.display(), e, at, files.len())));
            }
        }
        Ok(())
    })
}

fn inner(operation: &str, options: &[(String, String)], tools: &VerifyTools, run: &Run, plan: &Plan, gate: &Gate) -> Result<Outcome, Outcome> {
    const NOTHING: &str = "nothing was verified";
    const HINT: &str = " If the generated goals module is older than the requirements or the compiled artifacts, write it again with flowtract instruct.";
    let Some(typed) = values(options, "project").first().map(PathBuf::from) else {
        return Err(protocol("the command line was accepted without --project"));
    };
    let out = values(options, "out").first().map(PathBuf::from);
    let save = values(options, "save-result").first().map(PathBuf::from);
    let overwrite = values(options, "overwrite").first() == Some(&"yes");
    let because = |cause: &str, o: Outcome| shell_end_because(operation, options, tools, o, cause, "");
    let refused = |r: Refusal| match r {
        Refusal::Input(cause, told) => shell_end_because(operation, options, tools, Outcome::Input(told.message), cause, &told.path),
        Refusal::Unsupported(cause, told) => unsupported_end(operation, options, tools, told, cause),
        Refusal::Other(o) => o,
    };
    let no_table = || {
        Outcome::Input(format!(
            "flowtract.toml of {} has no [verify] table (systems, evidence, specification, proofs, goals): the requirement systems and the evidence of the project are not named",
            shown(&typed)
        ))
    };

    // --- the project, as it lies there
    let looked = workspace::look(&typed).map_err(refused)?;
    if looked.settings.verify.is_none() {
        return Err(no_table());
    }
    let mut inputs = Inputs {
        project: Some(looked.dir.clone()),
        read: options.iter().filter(|(k, _)| matches!(k.as_str(), "compiled" | "compiled-incremental" | "compiled-full-refresh")).filter_map(|(_, v)| located(Path::new(v))).collect(),
    };
    inputs.read.extend(project_places(&looked.dir, &looked.settings));

    // --- the output, before anything is run
    if let (Some(out), false) = (&out, plan.files.is_empty()) {
        permitted(operation, out, &plan.files, overwrite, &inputs, tools, run)?;
    }
    if let (Some(dir), false) = (&save, plan.saved.is_empty()) {
        not_in_sources(dir, &looked.dir, "the Lean project", &typed)?;
        permitted(operation, dir, &plan.saved, overwrite, &inputs, tools, run)?;
    }

    // --- the build area: locked (after waiting for another run), cleared; then the sources are copied
    // and, for a pipeline, the compiled artifacts read, in the same two passes: one moment for everything
    // the run judges. From here on the copy is what is read
    let mut workspace = Workspace::open(&looked, run, NOTHING, plan.pipeline.then_some(plan.translate_options.as_slice())).map_err(refused)?;
    let read = workspace.sources.read.take();
    // the places of the project as its flowtract.toml of the copy names them
    inputs.read.extend(project_places(&looked.dir, &workspace.settings));
    let (manifest, environment) = (&workspace.settings, &workspace.environment);
    let Some(config) = manifest.verify.clone() else {
        return Err(no_table());
    };
    let own_build = workspace.own_build.clone();
    // a saved result is never among the sources a later run copies: not inside a package named by a local
    // path either (the project itself was looked at before anything was run)
    if let (Some(dir), false) = (&save, plan.saved.is_empty()) {
        for package in &workspace.sources.packages {
            if let Some(original) = located(&looked.dir.join(&package.written)) {
                not_in_sources(dir, &original, &format!("the package in {}, which the project requires by a local path", package.written), &typed)?;
            }
        }
    }

    // --- the first phase: the specification, without the proofs
    let mut first: Vec<&String> = config.specification.iter().collect();
    first.extend(&plan.semantics_modules);
    workspace.build(&first, "the first phase, the modules of the specification", HINT, run).map_err(refused)?;
    // the compiled modules this run has built after the first phase, before any module of the proofs is
    // built: in the build directory of the copy of the project and of every copied package
    let mut after_first: Vec<(PathBuf, String)> = Vec::new();
    for build in std::iter::once(own_build.clone()).chain(workspace.sources.packages.iter().map(|p| p.copy.join(".lake").join("build"))) {
        if fs::symlink_metadata(&build).is_err() {
            continue;
        }
        let Some(files) = area::files_of(&build) else {
            return Err(failed(format!("the build area {} of the Lean project {} could not be read after the first phase of the build; nothing was verified", area::AREA, shown(&typed))));
        };
        after_first.extend(files.into_iter().map(|f| (build.clone(), f)));
    }

    // --- the documents
    let typed_src = typed.join(&manifest.src);
    let src = workspace.sources.project.join(&manifest.src).canonicalize().map_err(|e| Outcome::Input(format!("sources {}: {}", shown(&typed_src), e)))?;
    let places = |xs: &[PathBuf]| Value::Arr(xs.iter().map(|x| Value::s(&shown(x))).collect());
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
                ("run", Value::s(&shown(&workspace.run_dir))),
                ("asFound", Value::Arr(workspace.sources.as_found.iter().map(|f| Value::s(&shown(&f.dir))).collect())),
                ("asFoundNames", Value::Arr(workspace.sources.as_found.iter().map(|f| Value::s(&f.name)).collect())),
                ("formal", places(&workspace.sources.formal)),
                (
                    "sources",
                    Value::Arr(workspace.sources.files.iter().map(|f| obj(vec![("place", Value::s(&f.place)), ("path", Value::s(&f.path)), ("sha256", Value::s(&f.sha256))])).collect()),
                ),
            ]),
        ),
    ])
    .write(&mut prefix);
    prefix.pop();
    // the verifier was given places of the copy; what it says names the project as the caller typed it
    let said = |t: String| workspace.typed_places(&t);
    let ended = |end: End| Outcome::Final { code: end.code, stdout: Some(said(end.stdout)), stderr: said(end.stderr) };

    // --- the compiled files that are read as the specification, and their bytes now (before any module
    // of the proofs is built): the verifier lists them, this code hashes them
    let listed = step_of(&ask(tools, &["--specification-files"], environment, format!("{}}}", prefix), Some(run))?)?;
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
    let more = after_first.iter().find(|(build, path)| path.rsplit('/').next().is_some_and(|n| [".olean", ".olean.server", ".olean.private"].iter().any(|e| n.ends_with(e))) && !listed_files.contains(&build.join(path.replace('/', std::path::MAIN_SEPARATOR_STR))));
    if let Some((_, path)) = more {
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
                "a compiled file that is read as the specification of the Lean project {} (a module of [verify] specification, a module of the project it imports, or a module of a package the project requires, the formal package of Flowtract among them) cannot be read or does not have the bytes it had after the first phase of the build, in which the specification alone was built ({}). Something changed the compiled specification during the run: the build of the proofs itself (code that a proof file runs while it is built), a source of a package that is not copied (the formal package of Flowtract) that was changed while the run was going on, or another program. A source of the project that is edited during the run is not the cause: the run builds the copy of the sources it took when it began; nothing was verified",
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
    let pipeline = match read {
        Some(read) => {
            let bundle = bundle(&tools.pipeline)?;
            let head = pipeline_head(&plan.translate_options, &tools.pipeline, run, &bundle, read, &workspace, &config.specification)?;
            Some((head, bundle))
        }
        None => None,
    };

    // --- the second phase: the proofs (with the generated goals module they import)
    if plan.proofs {
        let second: Vec<&String> = config.proofs.iter().collect();
        workspace.build(&second, "the second phase, the modules of the proofs", HINT, run).map_err(refused)?;
    }
    unchanged("looked at after the build of the proofs, before the verifier was started")?;

    // --- the loop
    let mut answers = Answers::default();
    loop {
        let document = match &pipeline {
            Some((head, _)) => format!("{},\"specificationFiles\":{},\"specificationIdentity\":{},\"translate\":{},\"responses\":[{}]}}}}", prefix, specification, identity, head, answers.responses.join(",")),
            None => format!("{},\"specificationFiles\":{},\"specificationIdentity\":{}}}", prefix, specification, identity),
        };
        let step = step_of(&ask(tools, &[], environment, document, Some(run))?)?;
        match (text(&step, "kind")?, &pipeline) {
            ("need", Some((_, bundle))) => answers.answer(VERIFIER, &step, bundle, run)?,
            ("final", _) => {
                let end = end_of(&step)?;
                // what the verifier read as the specification still has the bytes of the first phase
                unchanged("looked at after the verifier had read the project")?;
                let mut places: Vec<Place> = Vec::new();
                for (named, files, what) in [(&out, &end.files, "--out"), (&save, &end.saved, "--save-result")] {
                    match named {
                        _ if files.is_empty() => {}
                        Some(dir) => places.push((dir, files)),
                        None => return Err(protocol(format!("files to write without {}", what))),
                    }
                }
                if !places.is_empty() {
                    write_files(operation, &places, overwrite, &inputs, tools, run, gate)?;
                }
                return Ok(ended(end));
            }
            (other, _) => return Err(protocol(format!("kind {}", other))),
        }
    }
}
