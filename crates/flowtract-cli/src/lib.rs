//! I/O shell of Flowtract: command line, files, processes.
//!
//! `docs` generates the catalog data of one project. The display model is computed by
//! the Lean generator (`flowtract-model`), which runs the definitions of the formal
//! specification; this crate starts it, reads the model and writes the parts
//! `flowtract-core` regroups it into. `docs-site` assembles catalog data of several
//! projects into a site; it reads generated data only and runs nothing. `read` (module
//! `read`) hands compiled artifacts of Dataform or dbt to the Lean reader
//! (`flowtract-read`) and reports its answer; what it does and its trust boundary are
//! stated there.
//!
//! Trust boundary of `docs`: running the generator means letting the Lean runtime load the compiled
//! modules of the project given. This program provides no sandbox and does not restrict
//! what Lean code of the project can do when it is built or loaded, and it claims no
//! isolation. Running it only
//! on trusted projects, or inside an isolation prepared by the user or their organization,
//! is the user's responsibility; the usage text (`TRUST_BOUNDARY`) says so. What this program
//! itself does: it never writes to its inputs, writes only into the named output directory, replaces
//! an earlier catalog only on request, and makes no network access. `read` writes no file at all.
//!
//! Resource limits (`--time-limit`, `--memory-limit` of the specification) are enforced for `read`,
//! `translate` and `docs` by one mechanism (module `bounded`, which says what is enforced on which
//! operating system; the usage text `LIMITS_BOUNDARY` says the same). `docs-site` has no such option in
//! the specification and none here. For `docs`: one deadline for the whole run; the model generator is
//! killed at the deadline or at the memory limit (the file it was writing is removed), everything else is
//! given up at the deadline, and the catalog is written under the lock of the deadline. A run that a limit
//! stops ends with exit code 5 and leaves an earlier catalog in the output directory as it was: the files
//! of the new catalog are first written completely under temporary names, and only then the earlier files
//! are removed and the new ones moved to their names. (Not covered: an output directory that did not exist
//! is created before the generator runs and stays, empty, when the run is stopped.)
//!
//! Messages name a directory as the caller typed it, never the resolved path (which the caller did not
//! write and which shows more of the machine than the caller named); so do the paths in the answer of
//! `docs` and `docs-site`.

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::time::Instant;

use flowtract_core::{catalog, manifest, site, value};

mod output;
pub mod read;
mod area;
mod import;
pub use import::import_bq_schema;
mod saved;
mod bounded;
mod stamp;
mod toolchain;
pub mod translate;
pub use bounded::LIMITS_BOUNDARY;
use bounded::{Ended, Gate, Limits, Stopped, Written, DEFAULT_LIMITS};
pub use read::{read, read_input, READ_BOUNDARY};
pub use translate::{build_record, translate, Tools, BUILD_RECORD_SCHEMA, TRANSLATE_BOUNDARY};
pub mod verify;
mod workspace;
pub use verify::{verify, VerifyTools, VERIFY_BOUNDARY};

/// Outcome of an operation; `exit_code` as in `Flowtract.Cli.exitCode`.
///
/// `Failed` is a failure of Flowtract's own processing (`Outcome.failed` of the
/// specification, exit code 5). It is used only where the failure is unambiguously not a
/// matter of the input: the model generator could not be started, reported a failure of
/// its own processing (its exit code 5), ended without an exit code or with a code it does
/// not define, the model it reported as written cannot be read, cannot be parsed or has
/// not the form of a display model of this version (the model is the generator's own
/// output), a worker thread failed, or writing into the prepared output directory failed.
/// Everything else that is not a usage error stays `Input`; where the cause cannot be
/// told (for example a generator that is not where it is expected), it is `Input` too.
/// Catalog data given to `docs-site` is input: malformed data there is `Input`.
///
/// `Interrupted` is a run that a resource limit stopped (`Outcome.interrupted` of the specification,
/// exit code 5, as for `Failed`): nothing was delivered, and nothing is said about the input. (A run of
/// `translate` a limit stops is a `Final` with the end the translator stated.)
///
/// A required toolchain that is not installed is a problem of the execution environment
/// and is `Failed` (exit code 5; owner decision 2026-12-12, fifth directive). The toolchain
/// the Lean programs of Flowtract need is the one they were built with (module `toolchain`);
/// `docs` names it to the generator, so that nothing looks for, or fetches, the toolchain
/// the project names. A project compiled with another version is refused by the generator as
/// not usable (its compiled modules have another header).
///
/// `Answered` is the outcome of `read`: the Lean reader computed the outcome and its exit
/// code (`Cli.exitCode`: 0 delivered, 2 wrong use, 3 input not usable, 4 unsupported), and
/// this program passes both on unchanged; `text` is the answer, printed on standard output
/// whatever the code. For `read`, a reader that cannot be started (also one that is not
/// where it is expected), ends with a status other than 0 or does not answer in the form
/// of this version is `Failed`: the reader is a part of Flowtract, and nothing was said
/// about the input.
#[derive(Debug)]
pub enum Outcome {
    Delivered(String),
    Usage(String),
    Input(String),
    Failed(String),
    Interrupted(String),
    Answered { code: i32, text: String },
    /// The outcome of `translate`: the Lean translator decided the exit code and both texts, which are
    /// printed as they are (nothing added, no line end).
    Final { code: i32, stdout: Option<String>, stderr: String },
}

pub fn exit_code(o: &Outcome) -> i32 {
    match o {
        Outcome::Delivered(_) => 0,
        Outcome::Usage(_) => 2,
        Outcome::Input(_) => 3,
        Outcome::Failed(_) | Outcome::Interrupted(_) => 5,
        Outcome::Answered { code, .. } | Outcome::Final { code, .. } => *code,
    }
}

/// The trust boundary of `docs`, as stated in the usage text.
pub const TRUST_BOUNDARY: &str = "Trust boundary: generating the catalog runs the model generator, which loads the compiled Lean modules of the project given. Flowtract provides no sandbox and does not restrict what Lean code of the project can do when it is built or loaded. With --results it also asks lake whether the compiled modules are up to date with their sources (lake build --no-build: nothing is built and nothing is fetched; lake reads the lakefile and may leave a file .trace.nobuild beside the record of a module that is not up to date). Run it only on projects you trust, or inside an isolation that you or your organization prepare.";

#[derive(Debug, Default, Clone)]
pub struct DocsArgs {
    pub requirements: Option<PathBuf>,
    pub out: Option<PathBuf>,
    pub baseline: Option<PathBuf>,
    pub overwrite: bool,
    /// `--time-limit`, in seconds; without it the default of the specification.
    pub time_limit: Option<u64>,
    /// `--memory-limit`, in megabytes; without it the default of the specification.
    pub memory_limit: Option<u64>,
    /// An option that serves the showing of saved verification results was given (`saved::OPTIONS`).
    pub saved: bool,
    /// Every option of `docs` as typed (name without `--`, value): what the verifier judges when `saved`.
    pub typed: Vec<(String, String)>,
}

/// Options of `docs`. `extra`: options only the caller knows, each taking one value.
pub fn parse_docs(args: &[String], extra: &[&str]) -> Result<(DocsArgs, Vec<(String, String)>), Outcome> {
    let mut a = DocsArgs::default();
    let mut rest = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let key = args[i].as_str();
        let Some(value) = args.get(i + 1) else {
            return Err(Outcome::Usage(format!("option {} needs a value", key)));
        };
        if let (Some(name), false) = (key.strip_prefix("--"), extra.contains(&key)) {
            a.typed.push((name.to_string(), value.clone()));
        }
        let dup = |set: bool| if set { Err(Outcome::Usage(format!("option {} is given twice", key))) } else { Ok(()) };
        match key {
            "--requirements" => {
                dup(a.requirements.is_some())?;
                a.requirements = Some(PathBuf::from(value));
            }
            "--out" => {
                dup(a.out.is_some())?;
                a.out = Some(PathBuf::from(value));
            }
            "--baseline" => {
                dup(a.baseline.is_some())?;
                a.baseline = Some(PathBuf::from(value));
            }
            "--overwrite" => {
                if value != "yes" {
                    return Err(Outcome::Usage("--overwrite takes the value yes".into()));
                }
                dup(a.overwrite)?;
                a.overwrite = true;
            }
            "--project" => {
                return Err(Outcome::Input(format!(
                    "option {} is not available in this version: the catalog of a Lean project is generated without a data-pipeline project",
                    key
                )));
            }
            // which of them go together, and their values, are judged by the verifier (`Cli.parse`)
            k if k.strip_prefix("--").is_some_and(|k| saved::OPTIONS.contains(&k)) => a.saved = true,
            // The resource limits (`Flowtract.Cli.parseLimit`: a positive decimal number; another value
            // is wrong use, `Flowtract.Cli.valueOk`).
            "--time-limit" | "--memory-limit" => {
                let slot = if key == "--time-limit" { &mut a.time_limit } else { &mut a.memory_limit };
                dup(slot.is_some())?;
                let Some(n) = bounded::limit_value(value) else {
                    return Err(Outcome::Usage(format!("{} takes a positive whole number ({})", key, if key == "--time-limit" { "seconds" } else { "megabytes" })));
                };
                *slot = Some(n);
            }
            k if extra.contains(&k) => {
                if rest.iter().any(|(x, _): &(String, String)| x == k) {
                    return Err(Outcome::Usage(format!("option {} is given twice", k)));
                }
                rest.push((k.to_string(), value.clone()));
            }
            k => return Err(Outcome::Usage(format!("unknown option {}", k))),
        }
        i += 2;
    }
    if a.requirements.is_none() || a.out.is_none() {
        return Err(Outcome::Usage(format!("docs needs --requirements <dir> and --out <dir>. {}", TRUST_BOUNDARY)));
    }
    Ok((a, rest))
}

const MARKER: &str = ".flowtract-catalog";
const MODEL: &str = ".flowtract-model.json";

fn input<T>(r: std::io::Result<T>, what: &str, p: &Path) -> Result<T, Outcome> {
    r.map_err(|e| Outcome::Input(format!("{} {}: {}", what, p.display(), e)))
}

/// An I/O error of Flowtract's own processing, after the inputs were accepted.
fn failed<T>(r: std::io::Result<T>, what: &str, p: &Path) -> Result<T, Outcome> {
    r.map_err(|e| Outcome::Failed(format!("{} {}: {}", what, p.display(), e)))
}

pub(crate) struct Project {
    /// The directory as the caller typed it.
    pub(crate) typed: PathBuf,
    pub(crate) dir: PathBuf,
    pub(crate) manifest: manifest::Manifest,
    pub(crate) lib: PathBuf,
    pub(crate) src: PathBuf,
}

pub(crate) fn project(dir: &Path) -> Result<Project, Outcome> {
    // messages name the directory as the caller wrote it, never the resolved path (which the caller did
    // not write and which shows more of the machine than the caller named)
    let typed = dir;
    let dir = input(dir.canonicalize(), "requirements directory", typed)?;
    let text = input(fs::read_to_string(dir.join("flowtract.toml")), "manifest", &typed.join("flowtract.toml"))?;
    let m = manifest::parse(&text).map_err(Outcome::Input)?;
    let sub = |rel: &str, what: &str| -> Result<PathBuf, Outcome> {
        let p = input(dir.join(rel).canonicalize(), what, &typed.join(rel))?;
        if !p.starts_with(&dir) {
            return Err(Outcome::Input(format!("{} {} is outside the requirements directory", what, typed.join(rel).display())));
        }
        Ok(p)
    };
    let lib = sub(&m.lib, "compiled modules")?;
    let src = sub(&m.src, "sources")?;
    Ok(Project { typed: typed.to_path_buf(), dir, manifest: m, lib, src })
}

/// A path as the user writes it (without the long-path prefix of Windows).
pub(crate) fn shown(p: &Path) -> String {
    let s = p.display().to_string();
    s.strip_prefix(r"\\?\").map(str::to_string).unwrap_or(s)
}

/// What a program that was given resolved paths said, with each resolved directory named as the caller
/// typed it (`places`: resolved, typed): the resolved path is not something the caller wrote.
pub(crate) fn as_typed(said: &str, places: &[(&Path, &Path)]) -> String {
    let mut said = said.to_string();
    for (resolved, typed) in places {
        let (resolved, typed) = (resolved.display().to_string(), shown(typed));
        let plain = resolved.strip_prefix(r"\\?\").unwrap_or(&resolved);
        // (inside a JSON document a backslash is written twice)
        let twice = |p: &str| p.replace('\\', r"\\");
        for (from, to) in [(resolved.as_str(), typed.clone()), (plain, typed.clone()), (twice(&resolved).as_str(), twice(&typed)), (twice(plain).as_str(), twice(&typed))] {
            said = said.replace(from, &to);
        }
    }
    said
}

/// An input directory: as the caller typed it (for the messages), and where it is.
struct Place<'a> {
    typed: &'a Path,
    dir: &'a Path,
}

/// The output directory of a run.
struct Out {
    /// As the caller typed it: what messages and the answer name.
    typed: PathBuf,
    /// Where it is.
    dir: PathBuf,
    /// The files of the catalog an earlier run wrote there, which this run replaces: removed when the new
    /// catalog is written, not before.
    earlier: Vec<PathBuf>,
}

/// The beginning of the first line of the record of a catalog (`Flowtract.Effects.textMarking`); the SHA-256 of
/// the rest of the record follows.
const RECORD_MARK: &str = "GENERATED BY FLOWTRACT. Replaced by the next run while nobody has changed it (a changed file is replaced only with --overwrite yes). Content: ";

/// The record of the files of a catalog, one name per line, as a generated file.
fn record_of(names: &str) -> String {
    format!("{}{}\n{}", RECORD_MARK, flowtract_core::read::sha256_hex(names.as_bytes()), names)
}

/// The names in the record of a catalog; `None`: it is not as Flowtract wrote it, or has a name that is no path of
/// plain names. This is `Flowtract.Effects.recordedFiles` written a second time, because the catalog operations
/// start no Lean program that could run it before the output directory is looked at; scripts/check_translate.py
/// gives both the same texts (`flowtract-dev catalog-record`).
fn catalog_record(record: &str) -> Option<Vec<String>> {
    let (line, names) = record.split_once('\n')?;
    (line.strip_prefix(RECORD_MARK)? == flowtract_core::read::sha256_hex(names.as_bytes())).then_some(())?;
    let names: Vec<String> = names.split('\n').filter(|n| !n.is_empty()).map(str::to_string).collect();
    names.iter().all(|n| n.split('/').all(translate::plain_name)).then_some(names)
}

/// For developers (`flowtract-dev catalog-record`): what `catalog_record` reads from each text of the JSON array
/// on the standard input.
pub fn catalog_records() -> Outcome {
    use std::io::Read;
    let mut text = String::new();
    let read = std::io::stdin().read_to_string(&mut text).map_err(|e| e.to_string()).and_then(|_| value::parse(&text));
    let records = match read {
        Ok(value::Value::Arr(records)) => records,
        _ => return Outcome::Usage("catalog-record reads a JSON array of texts from the standard input".into()),
    };
    let names = |r: &value::Value| r.str().and_then(catalog_record).map_or(value::Value::Null, |ns| value::Value::Arr(ns.iter().map(|n| value::Value::s(n)).collect()));
    Outcome::Delivered(value::Value::Arr(records.iter().map(names).collect()).text())
}

/// Whether the file `rel` of the output directory `dir` (resolved) lies there without a link on the way, as far as
/// the directories exist.
fn stays(dir: &Path, rel: &str) -> bool {
    let parent = dir.join(rel);
    let mut above = parent.ancestors().skip(1).take_while(|a| *a != dir);
    above.all(|a| a.canonicalize().map_or(fs::symlink_metadata(a).is_err(), |real| real == a))
}

/// The output directory, checked and — if it did not exist — created: new, empty, or a catalog written
/// earlier that the invocation allows to replace. Never a directory with other content, and never a
/// directory that is or contains an input. Nothing that exists is changed here.
fn prepare_out(out: &Path, overwrite: bool, inputs: &[Place]) -> Result<Out, Outcome> {
    // Where the output would be, before anything is created: the nearest existing
    // ancestor, resolved, and the rest of the path below it.
    {
        let mut base = out.to_path_buf();
        let mut rest: Vec<std::ffi::OsString> = Vec::new();
        while !base.exists() {
            match (base.file_name().map(|n| n.to_os_string()), base.parent().map(|p| p.to_path_buf())) {
                (Some(n), Some(p)) => {
                    rest.push(n);
                    base = if p.as_os_str().is_empty() { PathBuf::from(".") } else { p };
                }
                _ => return Err(Outcome::Input(format!("output directory {} cannot be located", out.display()))),
            }
        }
        let mut at = input(base.canonicalize(), "output directory", out)?;
        for n in rest.iter().rev() {
            if n == ".." || n == "." {
                return Err(Outcome::Input(format!("output directory {} cannot be located", out.display())));
            }
            at.push(n);
        }
        for i in inputs {
            if output::inside(&at, i.dir) {
                return Err(Outcome::Input(format!(
                    "output directory {} is inside an input directory {}: inputs are never written",
                    out.display(),
                    i.typed.display()
                )));
            }
        }
    }
    if out.exists() {
        let canon = input(out.canonicalize(), "output directory", out)?;
        for i in inputs {
            if output::inside(i.dir, &canon) {
                return Err(Outcome::Input(format!(
                    "output directory {} is or contains an input directory {}",
                    out.display(),
                    i.typed.display()
                )));
            }
        }
        if !canon.is_dir() {
            return Err(Outcome::Input(format!("output {} exists and is not a directory", out.display())));
        }
        let empty = input(fs::read_dir(&canon), "output directory", out)?.next().is_none();
        let mut earlier = Vec::new();
        if !empty {
            let marker = canon.join(MARKER);
            let Ok(list) = fs::read_to_string(&marker) else {
                return Err(Outcome::Input(format!(
                    "output directory {} exists, is not empty and is not a catalog written by flowtract: nothing is written into it",
                    out.display()
                )));
            };
            if !overwrite {
                return Err(Outcome::Input(format!(
                    "output directory {} already holds a catalog; replace it with --overwrite yes",
                    out.display()
                )));
            }
            // exactly the files the earlier run wrote: what it recorded, as it recorded it
            let Some(names) = catalog_record(&list) else {
                return Err(Outcome::Input(format!(
                    "the record of the earlier catalog, {} in the output directory {}, is not as Flowtract wrote it (its first line does not carry the SHA-256 of the rest, or it names something that is no file of a catalog; an earlier development version wrote it in another form): which files belong to the catalog is not known, so nothing was removed or written. What to do: name an empty or new directory, or remove the earlier catalog yourself",
                    MARKER,
                    out.display()
                )));
            };
            // every place is really inside the output directory: no link of the earlier catalog is followed
            if let Some(name) = names.iter().find(|n| !stays(&canon, n)) {
                return Err(Outcome::Input(format!(
                    "the earlier catalog in the output directory {} has a link on the way to its file {}: what the link leads to is not a file of this catalog, so nothing was removed or written. What to do: name an empty or new directory, or remove the link",
                    out.display(),
                    name
                )));
            }
            earlier.extend(names.iter().map(PathBuf::from));
            earlier.push(PathBuf::from(MARKER));
        }
        Ok(Out { typed: out.to_path_buf(), dir: canon, earlier })
    } else {
        input(fs::create_dir_all(out), "output directory", out)?;
        Ok(Out { typed: out.to_path_buf(), dir: input(out.canonicalize(), "output directory", out)?, earlier: Vec::new() })
    }
}

fn json_str(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

/// Labels under which the caller identifies what the catalog is made from. They are
/// shown as given and decide nothing.
#[derive(Debug, Default, Clone)]
pub struct Labels {
    pub revision: Option<String>,
    pub baseline_revision: Option<String>,
}

fn label(name: &str, v: &Option<String>) -> Result<String, Outcome> {
    match v {
        None => Ok(String::new()),
        Some(s) if !s.is_empty() && s.len() <= 100 && s.chars().all(|c| c.is_ascii_graphic()) => Ok(s.clone()),
        Some(_) => Err(Outcome::Usage(format!("{} takes 1 to 100 printable ASCII characters without spaces", name))),
    }
}

/// What a stopped run of `docs` did not deliver.
const NO_CATALOG: &str = "no catalog was written, and an earlier catalog in the output directory is as it was";

/// What `docs --results` prints when the catalog was written with saved results.
pub const SAVED_WARNING: &str = "the catalog contains the saved verification results it was given (results.json): the compiled SQL of their targets and closures with every literal, table and column names, requirement texts and the data of counterexamples, which can be confidential, and a page assembled from it with docs-site contains them too; whether the catalog or the page is shared or published is your decision";

/// The catalog of the Lean project in `args.requirements`, written to `args.out`.
/// Starts the generator, which loads the compiled Lean modules of the project; nothing
/// here restricts what Lean code of the project can do (see `TRUST_BOUNDARY`). The run is
/// under the resource limits of `args` (`bounded`).
///
/// `verifier`: the program that reads saved verification results (`--results`) and compares them with the
/// project (`saved`); it is started only if an option for them is given.
pub fn docs(args: &DocsArgs, labels: &Labels, generator: &Path, verifier: &Path) -> Outcome {
    let started = Instant::now();
    let limits = Limits { seconds: args.time_limit.unwrap_or(DEFAULT_LIMITS.seconds), megabytes: args.memory_limit.unwrap_or(DEFAULT_LIMITS.megabytes) };
    let (args, labels, generator, verifier) = (args.clone(), labels.clone(), generator.to_path_buf(), verifier.to_path_buf());
    let deadline = limits.bounds(started).deadline;
    bounded::within(deadline, "generating the catalog", limits.interrupted(Stopped::Time, NO_CATALOG), move |gate| {
        match docs_inner(&args, &labels, (&generator, &verifier), &limits, started, gate) {
            Ok(o) | Err(o) => o,
        }
    })
}

/// The directories of the compiled modules of the packages `lake-manifest.json` names, where lake builds them
/// by default, if they are there. The catalog shows a project as it was built and builds nothing, so these are
/// used as found; a manifest that is missing or cannot be read names none, and a module that is then not found
/// is reported by the generator.
fn package_libs(project: &Path) -> Vec<PathBuf> {
    let Some(m) = fs::read_to_string(project.join("lake-manifest.json")).ok().and_then(|t| value::parse(&t).ok()) else {
        return Vec::new();
    };
    let text = |v: &value::Value, k: &str| v.get(k).and_then(value::Value::str).map(str::to_string);
    let fetched = text(&m, "packagesDir").unwrap_or_else(|| ".lake/packages".into());
    m.get("packages")
        .map(value::Value::arr)
        .unwrap_or(&[])
        .iter()
        .filter_map(|p| match text(p, "type").as_deref() {
            Some("path") => Some(project.join(text(p, "dir")?)),
            Some("git") => {
                let dir = project.join(&fetched).join(text(p, "name")?.trim_matches(|c| c == '\u{ab}' || c == '\u{bb}'));
                Some(match text(p, "subDir") {
                    Some(s) => dir.join(s),
                    None => dir,
                })
            }
            _ => None,
        })
        .map(|d| d.join(".lake/build/lib/lean"))
        .filter(|d| d.is_dir())
        .collect()
}

fn docs_inner(args: &DocsArgs, labels: &Labels, (generator, verifier): (&Path, &Path), limits: &Limits, started: Instant, gate: &Gate) -> Result<Outcome, Outcome> {
    let revision = label("--revision", &labels.revision)?;
    let baseline_revision = label("--baseline-revision", &labels.baseline_revision)?;
    if !baseline_revision.is_empty() && args.baseline.is_none() {
        return Err(Outcome::Usage("--baseline-revision names the revision of the baseline; it needs --baseline <dir>".into()));
    }
    let p = project(args.requirements.as_deref().unwrap())?;
    let baseline = match &args.baseline {
        Some(b) => Some(project(b)?),
        None => None,
    };
    if !generator.is_file() {
        return Err(Outcome::Input(format!("model generator not found: {}", generator.display())));
    }
    let mut inputs = vec![Place { typed: &p.typed, dir: &p.dir }];
    if let Some(b) = &baseline {
        inputs.push(Place { typed: &b.typed, dir: &b.dir });
    }
    // the saved results and what they are compared with are read before anything is written, and are inputs:
    // the output is never written into them
    let saved_results = match args.saved {
        true => Some(saved::results(&p, &args.typed, verifier, &limits.bounds(started), |by| limits.interrupted(by, NO_CATALOG))?),
        false => None,
    };
    let named: Vec<(PathBuf, PathBuf)> = args
        .typed
        .iter()
        .filter(|(k, _)| k == "results" || k.starts_with("compiled"))
        .filter_map(|(_, v)| Path::new(v).canonicalize().ok().map(|d| (PathBuf::from(v), d)))
        .collect();
    inputs.extend(named.iter().map(|(typed, dir)| Place { typed, dir }));
    // the places the projects name, where they really are: a link can lead them out of the project
    let mut led: Vec<(&Path, PathBuf)> = Vec::new();
    for q in std::iter::once(&p).chain(&baseline) {
        led.extend([q.lib.clone(), q.src.clone()].into_iter().chain(package_libs(&q.dir)).filter_map(|d| Some((q.typed.as_path(), d.canonicalize().ok()?))));
    }
    inputs.extend(led.iter().map(|(typed, dir)| Place { typed, dir }));
    let out = prepare_out(args.out.as_deref().unwrap(), args.overwrite, &inputs)?;

    // the display model, computed by the Lean definitions
    let model_file = out.dir.join(MODEL);
    let model_typed = out.typed.join(MODEL);
    // by its full path: a relative one would be resolved differently per platform once
    // the generator is started in another directory
    let typed_generator = generator;
    let generator = input(generator.canonicalize(), "model generator", generator)?;
    let mut cmd = Command::new(&generator);
    cmd.current_dir(&p.dir);
    toolchain::as_sysroot(&mut cmd);
    for r in &p.manifest.roots {
        cmd.arg("--root").arg(r);
    }
    // a project that names no index: the requirement systems `flowtract verify` reads, if it names them
    let mut indexes = p.manifest.indexes.clone();
    if let (true, Some(v)) = (indexes.is_empty(), &p.manifest.verify) {
        indexes.push(manifest::Index { constant: v.systems.clone(), group: "requirements".into(), title: Some("要件".into()) });
        for m in &v.specification {
            cmd.arg("--import").arg(m);
        }
    }
    for i in &indexes {
        cmd.arg("--index").arg(format!("{}={}", i.constant, i.group));
    }
    if let Some(t) = &p.manifest.targets {
        cmd.arg("--targets").arg(t);
    }
    if let Some(g) = &p.manifest.goals {
        cmd.arg("--goals").arg(g);
    }
    if let Some(c) = &p.manifest.project {
        cmd.arg("--project").arg(c);
    }
    // the declared schemas of the external input tables: a premise of the requirements, so that the
    // difference shows a change of them
    if let Some(c) = &p.manifest.schemas {
        cmd.arg("--input-schemas").arg(c);
    }
    cmd.arg("--lib").arg(&p.lib).arg("--src").arg(&p.src).arg("--out").arg(&model_file);
    if let Some(b) = &baseline {
        cmd.arg("--baseline-lib").arg(&b.lib).arg("--baseline-src").arg(&b.src);
    }
    let mut packages = baseline.as_ref().map(|b| package_libs(&b.dir)).unwrap_or_default();
    for lib in &packages {
        cmd.arg("--baseline-path").arg(shown(lib));
    }
    for lib in package_libs(&p.dir) {
        cmd.arg("--path").arg(shown(&lib));
        packages.push(lib);
    }
    // the generator exists and the inputs were read: not being able to start it is a
    // failure of the processing
    let run = bounded::run_lean(cmd, Vec::new(), Some(&limits.bounds(started))).map_err(|e| Outcome::Failed(format!("the model generator {} {}", typed_generator.display(), e)))?;
    let (status, stderr) = match run {
        Ended::Exited { status, stderr, .. } => (status, stderr),
        Ended::Stopped(by) => {
            // what the generator had written of the model, if anything
            let _ = fs::remove_file(&model_file);
            return Err(limits.interrupted(by, NO_CATALOG));
        }
    };
    if !status.success() {
        let _ = fs::remove_file(&model_file);
        // the generator was given resolved paths; what it says names the directories as the caller did
        let mut places: Vec<(&Path, &Path)> = vec![(&out.dir, &out.typed), (&p.dir, &p.typed)];
        if let Some(b) = &baseline {
            places.push((&b.dir, &b.typed));
        }
        // (after those: a package inside the project is named below it)
        places.extend(packages.iter().map(|lib| (lib.as_path(), Path::new("<the compiled modules of a required package>"))));
        let stderr = as_typed(String::from_utf8_lossy(&stderr).trim(), &places);
        return Err(match status.code() {
            // The exit codes `formal/Generator/Main.lean` defines: 3, it could not use the
            // project (modules not loadable, extraction refused, content this version does
            // not write); 2, it refused its arguments, which are built from the manifest.
            Some(c @ (2 | 3)) => {
                let hint = if stderr.contains("unknown module prefix") || stderr.contains("object file") {
                    ". The catalog is made from the compiled modules of the project and of the packages it requires: run `lake build` in the project first; if a package is built into another directory than lake's default one, run the command as `lake env flowtract docs ...` in the project"
                } else {
                    ""
                };
                Outcome::Input(format!("model generator refused the project (exit {}): {}{}", c, stderr, hint))
            }
            // 5: the generator's own processing failed or its environment is missing (Lean
            // toolchain not installed or distribution not loadable, the model not writable,
            // an internal error after the project was read). Not unusable input: a
            // toolchain that is not installed is a problem of the execution environment
            // (decided: exit code 5).
            Some(5) => Outcome::Failed(format!("model generator failed (exit 5): {}", stderr)),
            // Any other code is not one the generator defines (a crash); no code means it
            // was ended from outside.
            Some(c) => Outcome::Failed(format!("model generator ended abnormally (exit {}): {}", c, stderr)),
            None => Outcome::Failed(format!("model generator {}: {}", bounded::without_code(&status), stderr)),
        });
    }
    let text = fs::read_to_string(&model_file);
    let _ = fs::remove_file(&model_file);
    let text = failed(text, "model", &model_typed)?;

    let id = p.manifest.id.clone().unwrap_or_else(|| p.manifest.roots.first().map(|r| r.to_lowercase().replace('.', "-")).unwrap_or_default());
    let opts = catalog::Options {
        id,
        revision,
        baseline_revision,
        title: p.manifest.title.clone().unwrap_or_else(|| p.manifest.roots.join(", ")),
        about: p.manifest.about.clone().unwrap_or_default(),
        groups: indexes.iter().map(|i| (i.group.clone(), i.title.clone().unwrap_or_else(|| i.group.clone()))).collect(),
        made: vec![
            ("generator".into(), "flowtract-model".into()),
            ("compared".into(), if baseline.is_some() { "yes".into() } else { "no".into() }),
        ],
        saved_status: saved_results.as_ref().map(|r| r.1.clone()),
        saved_results: saved_results.map(|r| r.0),
    };
    let with_saved = opts.saved_results.is_some();
    // on this thread: it is the worker of the run, with a large stack (`bounded::within`).
    // The model is the output of the generator, which reported it as written: a model
    // that cannot be parsed or has not the expected form is a failure of the
    // processing, not of the project given
    let files = value::parse(&text)
        .and_then(|model| catalog::split(model, &opts))
        .map_err(|e| Outcome::Failed(format!("the model written by the generator is malformed: {}", e)))?;
    let bytes = write_all(&out, &files, gate)?;
    if with_saved {
        eprintln!("WARNING: {}", SAVED_WARNING);
    }
    Ok(Outcome::Delivered(format!(
        "{{\"operation\":\"docs\",\"outcome\":\"delivered\",\"out\":{},\"entry\":{},\"files\":{},\"bytes\":{},\"compared\":{}}}",
        json_str(&shown(&out.typed)),
        json_str(&shown(&out.typed.join("catalog.json"))),
        files.len(),
        bytes,
        baseline.is_some()
    )))
}

/// Writes the files into the prepared output directory, records their names and removes the catalog an
/// earlier run wrote there. Under the lock of the deadline (`bounded::write_once`): a run the time limit
/// stopped writes nothing, and a write that has begun is completed.
///
/// Order: 1. every new file, and the record of their names, completely under a temporary name beside its
/// place — an error up to here removes the temporary files and leaves the directory as it was, an earlier
/// catalog included; 2. the files of the earlier catalog are removed, by name; 3. the new files are moved to
/// their names (never over an existing file), the record last. The inputs were accepted and the directory
/// was prepared: an error is a failure of the processing (exit code 5); after an error in step 2 or 3 the
/// directory may hold an incomplete catalog without the record of its files. The files are not forced to
/// the disk before the run ends (a power failure is not what the lock is about).
fn write_all(out: &Out, files: &[(String, String)], gate: &Gate) -> Result<usize, Outcome> {
    bounded::write_once(gate, || {
        let mut list = String::new();
        let mut bytes = 0usize;
        for (rel, content) in files {
            bytes += content.len();
            list.push_str(rel);
            list.push('\n');
        }
        let record = record_of(&list);
        // (temporary name, final name, name for the messages)
        let mut moves: Vec<(PathBuf, PathBuf, PathBuf)> = Vec::new();
        let mut made: Vec<PathBuf> = Vec::new();
        let written = files.iter().map(|(rel, content)| (rel.as_str(), content.as_str())).chain([(MARKER, record.as_str())]).try_for_each(|(rel, content)| {
            let (path, typed) = (out.dir.join(rel), out.typed.join(rel));
            let (Some(dir), Some(name)) = (path.parent(), path.file_name()) else {
                return Err(Outcome::Failed(format!("output file {}: not a file name", typed.display())));
            };
            if !stays(&out.dir, rel) {
                return Err(Outcome::Input(format!("output file {}: a link is on the way to it in the output directory; nothing was removed or written", typed.display())));
            }
            if !dir.is_dir() {
                failed(fs::create_dir_all(dir), "output directory", typed.parent().unwrap_or(&typed))?;
                made.push(dir.to_path_buf());
            }
            let mut temporary = std::ffi::OsString::from(".");
            temporary.push(name);
            temporary.push(format!(".{}.new", std::process::id()));
            let temporary = dir.join(temporary);
            // create, never replace
            let created = fs::OpenOptions::new().write(true).create_new(true).open(&temporary);
            moves.push((temporary, path, typed));
            let (_, _, typed) = moves.last().unwrap();
            failed(created.and_then(|mut f| f.write_all(content.as_bytes())), "output file", typed)
        });
        if let Err(e) = written {
            for (temporary, _, _) in &moves {
                let _ = fs::remove_file(temporary);
            }
            // the directories made for them, if nothing else is in them
            for dir in made.iter().rev() {
                let _ = fs::remove_dir(dir);
            }
            return Err(e);
        }
        for rel in &out.earlier {
            let _ = fs::remove_file(out.dir.join(rel));
        }
        for (temporary, path, typed) in &moves {
            // what was there before has been removed, by name: a file that is still there is not replaced
            if fs::symlink_metadata(path).is_ok() {
                return Err(Outcome::Failed(format!("output file {}: exists and was not written by the earlier run", typed.display())));
            }
            failed(fs::rename(temporary, path), "output file", typed)?;
        }
        Ok(bytes)
    })
}

#[derive(Debug, Default)]
pub struct SiteArgs {
    pub catalogs: Option<PathBuf>,
    pub out: Option<PathBuf>,
    pub overwrite: bool,
}

pub fn parse_site(args: &[String]) -> Result<SiteArgs, Outcome> {
    let mut a = SiteArgs::default();
    let mut i = 0;
    while i < args.len() {
        let key = args[i].as_str();
        let Some(value) = args.get(i + 1) else {
            return Err(Outcome::Usage(format!("option {} needs a value", key)));
        };
        let dup = |set: bool| if set { Err(Outcome::Usage(format!("option {} is given twice", key))) } else { Ok(()) };
        match key {
            "--catalogs" => {
                dup(a.catalogs.is_some())?;
                a.catalogs = Some(PathBuf::from(value));
            }
            "--out" => {
                dup(a.out.is_some())?;
                a.out = Some(PathBuf::from(value));
            }
            "--overwrite" => {
                if value != "yes" {
                    return Err(Outcome::Usage("--overwrite takes the value yes".into()));
                }
                dup(a.overwrite)?;
                a.overwrite = true;
            }
            k => return Err(Outcome::Usage(format!("unknown option {}", k))),
        }
        i += 2;
    }
    if a.catalogs.is_none() || a.out.is_none() {
        return Err(Outcome::Usage("docs-site needs --catalogs <dir> and --out <dir>".into()));
    }
    Ok(a)
}

/// The name of the self-contained page in the output directory.
pub const SINGLE: &str = "flowtract-catalog.html";

/// The self-contained page from the catalog data in the subdirectories of `args.catalogs`. Reads
/// generated data only: no Lean code is loaded or run, nothing is published.
pub fn docs_site(args: &SiteArgs) -> Outcome {
    match docs_site_inner(args) {
        Ok(o) | Err(o) => o,
    }
}

fn docs_site_inner(args: &SiteArgs) -> Result<Outcome, Outcome> {
    let typed_root = args.catalogs.as_deref().unwrap();
    let root = input(typed_root.canonicalize(), "catalogs directory", typed_root)?;
    // (where it is, as the caller would write it)
    let mut dirs: Vec<(PathBuf, PathBuf)> = Vec::new();
    for e in input(fs::read_dir(&root), "catalogs directory", typed_root)? {
        let e = input(e, "catalogs directory", typed_root)?;
        let p = e.path();
        if p.is_dir() {
            dirs.push((p, typed_root.join(e.file_name())));
        }
    }
    dirs.sort();
    if dirs.is_empty() {
        return Err(Outcome::Input(format!("no catalog data in {}: a subdirectory per project is expected", typed_root.display())));
    }
    let mut projects = Vec::new();
    // where everything that is read really is: the directory of a project, or one inside it, can be a link
    let mut places: Vec<PathBuf> = vec![root.clone()];
    for (d, typed) in &dirs {
        // exactly the files the earlier `docs` run recorded
        let marker = d.join(MARKER);
        let list = fs::read_to_string(&marker).map_err(|_| {
            Outcome::Input(format!("{} is not catalog data written by flowtract docs", typed.display()))
        })?;
        let mut files = Vec::new();
        let Some(names) = catalog_record(&list) else {
            return Err(Outcome::Input(format!("the record {} of the catalog data in {} is not as Flowtract wrote it, or an earlier development version wrote it in another form: generate the catalog data again with flowtract docs", MARKER, typed.display())));
        };
        for rel in names {
            let text = input(fs::read_to_string(d.join(&rel)), "catalog data", &typed.join(&rel))?;
            let real = input(d.join(&rel).canonicalize(), "catalog data", &typed.join(&rel))?;
            if let Some(dir) = real.parent().filter(|dir| !places.iter().any(|p| p == dir)) {
                places.push(dir.to_path_buf());
            }
            files.push((rel, text));
        }
        projects.push(site::Project { files });
    }
    let out = prepare_out(args.out.as_deref().unwrap(), args.overwrite, &places.iter().map(|dir| Place { typed: typed_root, dir }).collect::<Vec<_>>())?;
    let worker = std::thread::Builder::new().stack_size(1 << 28).spawn(move || site::assemble(&projects));
    let s = match worker.map(|h| h.join()) {
        Ok(Ok(Ok(v))) => v,
        Ok(Ok(Err(e))) => return Err(Outcome::Input(e)),
        _ => return Err(Outcome::Failed("assembling the page failed: the worker thread did not end normally".into())),
    };
    let (projects, parts, plain) = (s.projects, s.parts, s.plain);
    // no resource limit for this operation: a lock that no deadline closes
    let bytes = write_all(&out, &[(SINGLE.to_string(), s.single)], &Arc::new(Mutex::new(Written::NotYet)))?;
    Ok(Outcome::Delivered(format!(
        "{{\"operation\":\"docs-site\",\"outcome\":\"delivered\",\"out\":{},\"page\":{},\"projects\":{},\"parts\":{},\"dataBytes\":{},\"pageBytes\":{}}}",
        json_str(&shown(&out.typed)),
        json_str(&shown(&out.typed.join(SINGLE))),
        projects,
        parts,
        plain,
        bytes
    )))
}

/// Prints the outcome (result on standard output, messages on standard error) and
/// gives the exit code.
pub fn finish(o: Outcome) -> i32 {
    let code = exit_code(&o);
    match o {
        Outcome::Delivered(json) => println!("{}", json),
        Outcome::Answered { text, .. } => println!("{}", text),
        Outcome::Final { stdout, stderr, .. } => {
            // verbatim; a text that cannot be written (a closed pipe) is not reported a second time
            let _ = std::io::stdout().write_all(stdout.unwrap_or_default().as_bytes());
            let _ = std::io::stderr().write_all(stderr.as_bytes());
        }
        Outcome::Usage(m) => eprintln!("{{\"outcome\":\"usage\",\"message\":{}}}", json_str(&m)),
        Outcome::Input(m) => eprintln!("{{\"outcome\":\"input\",\"message\":{}}}", json_str(&m)),
        Outcome::Failed(m) => eprintln!("{{\"outcome\":\"failed\",\"message\":{}}}", json_str(&m)),
        Outcome::Interrupted(m) => eprintln!("{{\"outcome\":\"interrupted\",\"message\":{}}}", json_str(&m)),
    }
    code
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The resolved path is named as typed, also where it stands in a JSON document.
    #[test]
    fn a_resolved_path_is_named_as_typed() {
        let (resolved, typed) = (Path::new(r"\\?\C:\a b\p"), Path::new(r"..\p"));
        for (said, named) in [(r"C:\a b\p\x", r"..\p\x"), (r"\\?\C:\a b\p\x", r"..\p\x"), (r#"{"m":"C:\\a b\\p\\x"}"#, r#"{"m":"..\\p\\x"}"#), (r"D:\x", r"D:\x")] {
            assert_eq!(as_typed(said, &[(resolved, typed)]), named);
        }
    }

    /// A record is read back as written, and nothing of a record a person changed is taken.
    #[test]
    fn only_an_unchanged_record_names_files() {
        let record = record_of("catalog.json\ndecl/3.json\n");
        assert_eq!(catalog_record(&record), Some(vec!["catalog.json".to_string(), "decl/3.json".to_string()]));
        assert_eq!(catalog_record(&format!("{}notes.txt\n", record)), None);
        assert_eq!(catalog_record("catalog.json\nnotes.txt\n"), None);
        for name in ["../notes.txt", "/etc/hosts", "a//b", "C:/x", "a\\b", "."] {
            assert_eq!(catalog_record(&record_of(&format!("{}\n", name))), None, "{}", name);
        }
    }
}
