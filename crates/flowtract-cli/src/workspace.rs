//! The build of the Lean project of a run: what `verify`, `check`, `instruct` and `translate` share.
//!
//! All four read compiled Lean modules of the project the caller names — the requirement systems, the
//! proofs, the declared schemas. None of them reads a build the user made: each takes the build area of
//! Flowtract in the project (`area`), waits for its lock, copies the sources as they are then, and has
//! `lake` compile the copy. So what a run reads is the compilation of one consistent content of the
//! sources, made by that run. The compiled Dataform or dbt artifacts of the run are read in the same two
//! passes as the sources (`area::Area::fill`), so that sources and artifacts are those of one moment: until
//! the confirmation review of that design the artifacts were read before the lock was waited for, and a
//! run that had waited for another run judged new sources against old artifacts.
//!
//! In this order (`look`, then `open`, then `build` once or twice):
//! 1. `look` — the project as it lies there, before anything is created: its `flowtract.toml` is read (for
//!    the refusals of the callers that need no build; what the run judges is read again from the copy);
//!    **decided by this code**: the project has a `lakefile.lean` — outside the supported range (4, cause
//!    `lakefileNotToml`: the copy is built with a `lakefile.toml` in which the output directories are taken
//!    out and the packages directory is set, and there is no such edit for a lakefile written in Lean); it
//!    has no `lakefile.toml`, or one whose root table cannot be read — unusable input (3); it has no
//!    `lake-manifest.json` — unusable input (3, cause `manifestMissing`: `lake` would resolve the packages
//!    anew, and Flowtract does not choose the versions of the packages; the user runs `lake update` once);
//! 2. `open` — takes the build area (`area::Area::open`, with the lock held until the run ends), removes
//!    `.flowtract/build` and makes the directories of the run (`begin`), copies the sources and reads the
//!    compiled artifacts (`fill`) and
//!    looks at the copy as in step 1: **from here on only the copy is read** (`flowtract.toml`, the
//!    lakefile, the manifest and the sources are those of the copy). **Decided by this code**: the area is
//!    not Flowtract's own — unusable input (3, `buildAreaNotOwn`); the sources cannot be copied — unusable
//!    input (3, `sourcesNotCopied`); they keep changing while they are copied — unusable input (3,
//!    `sourcesChanging`); a package named by a local path is configured by a `lakefile.lean` — outside the
//!    supported range (4, `lakefileNotToml`); a package named like the formal package is not configured as
//!    the formal package is — unusable input (3, `formalPackageNotOfThisTool`); a package at a fixed revision is not
//!    there, is no repository of its own or is at another revision than the manifest names — unusable input (3,
//!    `packageNotAsPinned`: `packages`); the area cannot be created, locked or cleared — failure (5). Then `lake env` is
//!    run in the copy of the project and the variables it prints are taken as the environment of the Lean
//!    programs of the run. `lake` cannot be started — failure (5); `lake env` fails — if `lake --version`
//!    fails there too, failure (5: the toolchain the project selects cannot be run), otherwise unusable
//!    input (3, `projectDoesNotBuild`: `lake` cannot load the configuration of the project); the search path does not have the library directory of the
//!    copy — failure (5);
//! 3. `build` — `lake build +<module> ...` in the copy of the project. How the run ends when the build has
//!    ended is the rule `Flowtract.Cli.buildOutcome` of the formal specification, written a second time here (two
//!    constants); which case it is is found here: a limit that was identified — this program stopped the build, or the build
//!    failed and the system says that a program of it had reached the memory limit — is an interruption (5);
//!    otherwise the status 1 to 255 is unusable input (3, `projectDoesNotBuild`), with what the build printed,
//!    and `lake` without a status of its own is a failure (5). Which limits can be identified differs by
//!    system (`bounded`). If the output of a failed build speaks of memory, the message says so as a guess and
//!    the class stays 3: a text of the output is no observation of a limit (code of the project can print it).
//!
//! In what `lake` prints, the copy of the project is named as the project the caller typed and the copy of
//! a package as the directory the manifest names (the line numbers are those of the sources, except in the
//! lakefile of the project, which has one more line at its head); the Lean toolchain, other package
//! directories and the home directory of the caller are named `<lean toolchain>`, `<package>` and `<home>`.

use std::fs;
use std::path::{Path, PathBuf};

use flowtract_core::manifest;
use flowtract_core::value::{self, Value};

use crate::area::{self, about, below, Area, Fault, Sources, Told};
use crate::bounded::{self, Bounds, Ended, Stopped};
use crate::packages::{self, Lake};
use crate::translate::{failed, located, Run};
use crate::{as_typed, shown, Outcome};

/// What stands between the words of a refused build and what the build printed.
pub(crate) const BUILD_SAID: &str = " What the build printed:\n";

/// An end of the run this code decides.
pub(crate) enum Refusal {
    /// Unusable input (3), with the word for the rule (empty: none).
    Input(&'static str, Told),
    /// Outside the supported range (4), with the word for the rule.
    Unsupported(&'static str, Told),
    /// Any other end: a failure, a run a limit stopped.
    Other(Outcome),
}

impl From<Outcome> for Refusal {
    fn from(o: Outcome) -> Refusal {
        Refusal::Other(o)
    }
}

/// A project as it lies there (step 1).
pub(crate) struct Looked {
    /// The directory as the caller typed it.
    pub(crate) typed: PathBuf,
    /// Where it is.
    pub(crate) dir: PathBuf,
    /// Its `flowtract.toml`.
    pub(crate) settings: manifest::Manifest,
}

/// What `flowtract.toml` in `dir` says; `typed` is the project as the caller typed it.
fn settings(dir: &Path, typed: &Path) -> Result<manifest::Manifest, Refusal> {
    let text = fs::read_to_string(dir.join("flowtract.toml")).map_err(|e| Refusal::Input("", about(below(&shown(typed), "flowtract.toml"), format!("flowtract.toml of {}: {}", shown(typed), e))))?;
    manifest::parse(&text).map_err(|e| Refusal::Input("", about(below(&shown(typed), "flowtract.toml"), e)))
}

/// The refusals of step 1 about the files of lake of the project in `dir`; `nothing`: what the run did not
/// do ("nothing was verified").
fn lake_files(dir: &Path, typed: &Path, nothing: &str) -> Result<(), Refusal> {
    if fs::symlink_metadata(dir.join("lakefile.lean")).is_ok() {
        return Err(Refusal::Unsupported(
            "lakefileNotToml",
            about(
                below(&shown(typed), "lakefile.lean"),
                format!(
                    "{} configures the Lean project in Lean. Why this is outside the supported range: every run builds a copy of the project with a lakefile.toml, in which Flowtract takes out the output directories and sets the packages directory, and it has no such way for a lakefile written in Lean. What to do: give the project a lakefile.toml instead (`lake translate-config toml` in the directory of the project writes one; what the lakefile.lean computes in Lean is lost, so compare the two) and remove the lakefile.lean; then {}. A package the project requires by a local path needs a lakefile.toml too; one it requires at a fixed revision of a repository may have a lakefile.lean. Nothing was built and {}",
                    below(&shown(typed), "lakefile.lean"),
                    packages::advice(dir, Lake::Update),
                    nothing
                ),
            ),
        ));
    }
    let lakefile = fs::read_to_string(dir.join("lakefile.toml")).map_err(|e| {
        let at = below(&shown(typed), "lakefile.toml");
        let message = format!("{} cannot be read ({}): a Lean project that Flowtract builds is configured by this file. What to do: name the directory that has it with --project, or write it (the name of the project, its [[lean_lib]] and the [[require]] of the formal package of Flowtract); then {}; nothing was built and {}", at, e, packages::advice(dir, Lake::Update), nothing);
        Refusal::Input("", about(at, message))
    })?;
    if area::generated_lakefile(&lakefile, Some("")).is_none() {
        return Err(Refusal::Input(
            "",
            about(
                below(&shown(typed), "lakefile.toml"),
                format!(
                    "lakefile.toml of the Lean project {} cannot be read as TOML far enough to take out the output directories (a string or a bracket of its root table does not end, or a key has an escape TOML does not have). What to do: correct the file and run this command again; nothing was built and {}",
                    shown(typed),
                    nothing
                ),
            ),
        ));
    }
    // lake writes a manifest that is not there: nothing is started without one
    if !dir.join("lake-manifest.json").is_file() {
        return Err(Refusal::Input(
            "manifestMissing",
            about(
                below(&shown(typed), "lake-manifest.json"),
                format!(
                    "{}/lake-manifest.json does not exist. Why the Lean project needs it: without it lake would resolve the packages the project requires anew, and Flowtract writes nothing into a project outside its build area {} and does not choose the versions of the packages. What to do: {}. Keep the file lake writes with the project, and run this command again; nothing was built and {}",
                    shown(typed),
                    area::AREA,
                    packages::advice(dir, Lake::Update),
                    nothing
                ),
            ),
        ));
    }
    Ok(())
}

/// Step 1, its first half: the project `typed` as it lies there, and its `flowtract.toml`. Nothing is
/// created. This is a look before the lock of the build area is held: the directory it resolves says
/// where the build area is, and what it reads only ends a run early; under the lock `Area::fill` resolves
/// the path again, ends the run if it leads elsewhere, and everything that is judged is read from the copy. (The second half, the files of lake, is looked at by `Workspace::open` before it creates
/// anything: the callers have refusals of their own between the two.)
pub(crate) fn look(typed: &Path) -> Result<Looked, Refusal> {
    let dir = typed.canonicalize().map_err(|e| Refusal::Input("", about(shown(typed), format!("project directory {}: {}", shown(typed), e))))?;
    let settings = settings(&dir, typed)?;
    Ok(Looked { typed: typed.to_path_buf(), dir, settings })
}

/// The copy of the sources of this run and the environment `lake` gives for it (step 2). The lock of the
/// build area is held while this value lives.
pub(crate) struct Workspace {
    _area: Area,
    /// The project as the caller typed it, and where it is.
    pub(crate) typed: PathBuf,
    dir: PathBuf,
    /// The copy.
    pub(crate) sources: Sources,
    /// `flowtract.toml` of the copy.
    pub(crate) settings: manifest::Manifest,
    /// The variables `lake env` printed in the copy of the project.
    pub(crate) environment: Vec<(String, String)>,
    /// The search path of the compiled modules among them.
    search: Vec<PathBuf>,
    /// The directory of the run in the build area, and the directory `lake` has as its artifact cache.
    pub(crate) run_dir: PathBuf,
    cache: PathBuf,
    /// The directory of the run as it is named to the caller.
    run_name: String,
    /// The build directory of the copy of the project, and the directory of its compiled modules.
    pub(crate) own_build: PathBuf,
    pub(crate) own_lib: PathBuf,
    nothing: String,
}

/// `said` with every spelling of each place replaced by its name (ASCII letter case ignored): the path as
/// the system prints it, without the long-path prefix, with forward slashes, and with doubled backslashes.
/// Where several places match, the longest spelling is taken (the project inside the home directory is
/// named as the project).
pub(crate) fn without_places(said: &str, places: &[(PathBuf, String)]) -> String {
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

/// What is known about the compiled modules `docs` reads of a project, for each fact why it does not hold or is not
/// known (`None`: it holds). What it is worth for a saved result is judged by `Flowtract.Verify.Saved.compiledIsPresent`.
pub(crate) struct Compiled {
    /// lake finds what it compiled up to date with the present sources.
    pub(crate) up_to_date: Option<String>,
    /// Every directory that is read is one lake compiles into (or, for the sources, reads), and no module lies
    /// compiled in two of them.
    pub(crate) directories: Option<String>,
    /// Nothing that is read changed from before lake was asked until all was read (`Seen`).
    pub(crate) unchanged: Option<String>,
}

impl Compiled {
    /// Why the compiled modules are not known to be those of the present sources: the first fact that does not hold.
    pub(crate) fn why(&self) -> Option<&str> {
        [&self.up_to_date, &self.directories, &self.unchanged].into_iter().flatten().next().map(String::as_str)
    }
}

/// A directory `docs` reads: where it is, whether it is read as one of the project itself (`lib`, `src`), whether it
/// holds sources, and how the user would call it. `called` can stand in the catalog and names no absolute path.
pub(crate) struct ReadFrom {
    pub(crate) at: PathBuf,
    pub(crate) own: bool,
    pub(crate) sources: bool,
    pub(crate) called: String,
}

/// The files `docs` reads as they are at one moment: of a compiled module and of a source of a root its size and the
/// time of its last change; with `--results` every file of the project and of its local packages with its content. An
/// error is part of the state.
#[derive(PartialEq)]
pub(crate) struct Seen {
    files: std::collections::BTreeMap<PathBuf, Option<(u64, std::time::SystemTime)>>,
    sources: Option<Result<Vec<(String, String, String)>, String>>,
}

impl Seen {
    /// `directories`: of the compiled modules. `sources`: files, or directories of files, of the sources.
    pub(crate) fn now(directories: &[PathBuf], sources: &[PathBuf], whole: Option<&[crate::area::SourcePlace]>) -> Seen {
        let mut files = std::collections::BTreeMap::new();
        let mut open: Vec<(PathBuf, bool)> = directories.iter().map(|d| (d.clone(), false)).chain(sources.iter().map(|s| (s.clone(), true))).collect();
        while let Some((at, source)) = open.pop() {
            if let Ok(entries) = fs::read_dir(&at) {
                for entry in entries {
                    let Ok(entry) = entry else {
                        files.insert(at.clone(), None);
                        continue;
                    };
                    let (path, name) = (entry.path(), entry.file_name().to_string_lossy().into_owned());
                    if entry.file_type().is_ok_and(|t| t.is_dir()) {
                        open.push((path, source));
                    } else if if source { name.ends_with(".lean") } else { name.contains(".olean") || name.ends_with(".ilean") } {
                        files.insert(path.clone(), moment(&path));
                    }
                }
            } else {
                files.insert(at.clone(), moment(&at));
            }
        }
        let sources = whole.map(|w| crate::area::present_files(w).map(|fs| fs.into_iter().map(|(f, _)| (f.place, f.path, f.sha256)).collect()));
        Seen { files, sources }
    }
}

fn moment(path: &Path) -> Option<(u64, std::time::SystemTime)> {
    let m = fs::metadata(path).ok()?;
    Some((m.len(), m.modified().ok()?))
}

/// What the fact `unchanged` says when it does not hold.
pub(crate) const CHANGED: &str = "files of the project were changed while the catalog was generated. What to do: generate the catalog again when nothing changes them";

/// **What is known about the compiled modules of the project `dir`**, for `docs`: whether they are up to date by
/// `lake build --no-build` for the modules named, in the project as the user has it. Nothing is built: lake
/// compares the sources, the settings and the imports with the build record (`.trace`) of every module the ones
/// named import, in the project and in the packages it names by a local path, and ends with an error at the
/// first that is not up to date (it may then leave a file `.trace.nobuild` beside that record; nothing else
/// is written in the project). Before it is asked, every package at a fixed revision must lie in the packages directory
/// at the revision the manifest names (`packages::faults`), and lake is told that they are there, by a list that
/// replaces the entries of the manifest and of `.lake/package-overrides.json` (`packages::entries`; a temporary file
/// outside the project, removed afterwards; it stays there when this program is killed): so lake runs no `git`, as in the copy the other commands build. The `lake`
/// started is the one in the toolchain of this program (`toolchain::own_lake`), never the launcher of elan, so
/// that no toolchain is fetched. The fact `unchanged` is left to the caller (`Seen`). A file a module
/// reads while it is compiled is not among what lake compares: what the answer is worth for a saved result is
/// judged by `Flowtract.Verify.Saved.compiledIsPresent`. The compiled modules lake speaks about are those of the
/// lakefile, which can be in another directory than the one `[catalog] lib` names: lake is asked for its directories
/// too (`lake env`, which prints them and compiles nothing), and every directory of `read` has to be one of them. A
/// module that was moved from the project to a package (or back) leaves its compiled file where it was: lake speaks of
/// the one it compiles now, and the generator reads the one it finds first; so a module that lies in two of the
/// directories is refused (`twice`).
pub(crate) fn compiled(dir: &Path, modules: &[String], read: &[ReadFrom], required: &[PathBuf], bounds: &Bounds, stopped: impl Fn(Stopped) -> Outcome) -> Result<Compiled, Outcome> {
    let not = |up_to_date: Option<String>, directories: Option<String>| Ok(Compiled { up_to_date, directories, unchanged: None });
    let unknown = |why: String| {
        let why = Some(format!("whether the compiled modules are those of the present sources could not be asked: {}", why));
        not(why.clone(), why)
    };
    let json = |file: &str| fs::read_to_string(dir.join(file)).map_err(|e| e.to_string()).and_then(|t| value::parse(&t));
    let Ok(manifest) = json("lake-manifest.json") else { return unknown("lake-manifest.json of the project cannot be read".into()) };
    let overrides = ".lake/package-overrides.json";
    let also = match dir.join(overrides).exists().then(|| json(overrides)) {
        None => Vec::new(),
        Some(Ok(v)) => v.get("packages").map(Value::arr).unwrap_or(&[]).to_vec(),
        Some(Err(_)) => return unknown(format!("{} of the project cannot be read", overrides)),
    };
    let (written, fetched) = (manifest.get("packagesDir").and_then(Value::str).unwrap_or(".lake/packages"), packages_dir(dir, &manifest));
    let pinned: Vec<packages::Pinned> = manifest.get("packages").map(Value::arr).unwrap_or(&[]).iter().filter(|p| p.get("type").and_then(Value::str) == Some("git")).map(|p| {
        let name = packages::name_of(p);
        packages::Pinned { dir: fetched.join(&name), name, rev: p.get("rev").and_then(Value::str).unwrap_or("").to_string() }
    }).collect();
    if let Some((_, why)) = packages::faults(dir, written, &pinned) {
        return unknown(format!("packages that lake-manifest.json names at a fixed revision cannot be used. {}; then generate the catalog again", why));
    }
    let told = match Temporary::new(&packages::entries(&manifest, &also, written).text()) {
        Ok(told) => told,
        Err(e) => return unknown(format!("the list of the packages for lake could not be written into the directory for temporary files ({})", e)),
    };
    let ask = |arguments: &[String]| -> Result<Result<(bool, String), String>, Outcome> {
        let mut cmd = match crate::toolchain::own_lake(dir) {
            Ok(cmd) => cmd,
            Err(why) => return Ok(Err(why.to_string())),
        };
        cmd.current_dir(dir).arg("--packages").arg(&told.0).args(arguments);
        for name in NOT_HANDED_ON.iter().chain(&["LAKE_PKG_URL_MAP"]) {
            cmd.env_remove(name);
        }
        packages::own_only(&mut cmd, Some(&fetched));
        // (3 of `lake build --no-build`: something is out of date)
        match bounded::run(cmd, Vec::new(), Some(bounds)).map(|ended| ended.limit_named(&[3])) {
            Err(e) => Ok(Err(format!("the Lean build tool lake could not be started ({})", e.kind()))),
            Ok(Ended::Stopped(by)) => Err(stopped(by)),
            Ok(Ended::Exited { status, stdout, .. }) => Ok(Ok((status.success(), String::from_utf8_lossy(&stdout).into_owned()))),
        }
    };
    let directories = match ask(&["env".to_string()])? {
        Err(why) => return unknown(why),
        Ok((true, said)) => other_directory(dir, read, required, &said),
        Ok((false, _)) => Some("lake did not say into which directories it compiles the project (lake env ended with an error)".to_string()),
    };
    // each module by itself (`+`): a name alone can be that of a library, which stands for more or for less
    let wanted: Vec<String> = ["build", "--no-build"].iter().map(|s| s.to_string()).chain(modules.iter().map(|m| format!("+{}", m))).collect();
    match ask(&wanted)? {
        Err(why) => unknown(why),
        Ok((true, _)) => not(None, directories),
        Ok((false, _)) => not(Some(format!("the compiled modules of the project are not known to be the compilation of the present sources (lake build --no-build does not find them up to date). What to do: {}; then generate the catalog again", packages::advice(dir, Lake::Modules))), directories),
    }
}

/// The first module that lies compiled in two of the directories `of` (each resolved), with the two.
fn twice(of: &[PathBuf]) -> Option<(String, &PathBuf, &PathBuf)> {
    let mut found: std::collections::BTreeMap<PathBuf, &PathBuf> = std::collections::BTreeMap::new();
    for (i, top) in of.iter().enumerate().filter(|(i, top)| !of[..*i].contains(top)) {
        let mut open = vec![top.clone()];
        while let Some(at) = open.pop() {
            for entry in fs::read_dir(&at).into_iter().flatten().flatten() {
                let path = entry.path();
                if entry.file_type().is_ok_and(|t| t.is_dir()) {
                    // one of the directories inside another is looked at by itself
                    if !of.contains(&path) {
                        open.push(path);
                    }
                } else if path.extension().is_some_and(|e| e == "olean") {
                    let Ok(module) = path.strip_prefix(top) else { continue };
                    if let Some(first) = found.insert(module.to_path_buf(), &of[i]) {
                        let name: Vec<String> = module.with_extension("").iter().map(|c| c.to_string_lossy().into_owned()).collect();
                        return Some((name.join("."), first, &of[i]));
                    }
                }
            }
        }
    }
    None
}

/// The first directory of `read` that is none of lake's, or the first module that is in two of them, in words; `said`: what `lake env` printed. lake names the
/// directories of the project and of its packages in one list, so a directory read as one of the project itself is also
/// refused when it lies in a package of `required` (one that does not contain the project). No path outside the project
/// is named: the words can stand in the catalog.
fn other_directory(dir: &Path, read: &[ReadFrom], required: &[PathBuf], said: &str) -> Option<String> {
    let listed = |name: &str| -> Option<Vec<PathBuf>> {
        let value = said.lines().find_map(|l| l.strip_prefix(name)?.strip_prefix('='))?;
        Some(std::env::split_paths(value).filter(|p| !p.as_os_str().is_empty()).map(|p| located(&dir.join(&p)).unwrap_or(p)).collect())
    };
    let (Some(compiled), Some(sources)) = (listed("LEAN_PATH"), listed("LEAN_SRC_PATH")) else {
        return Some("lake did not say into which directories it compiles the project (lake env names none)".to_string());
    };
    let home = located(dir).unwrap_or_else(|| dir.to_path_buf());
    let of_a_package = |at: &Path| required.iter().filter_map(|p| located(p)).any(|p| at.starts_with(&p) && !home.starts_with(&p));
    let inside = |of: &[PathBuf]| -> String {
        let own: Vec<String> = of.iter().filter_map(|p| p.strip_prefix(&home).ok()).filter(|p| !p.starts_with(".lake/packages") && !of_a_package(&home.join(p))).map(|p| if p.as_os_str().is_empty() { ".".to_string() } else { p.display().to_string().replace('\\', "/") }).collect();
        if own.is_empty() { "a directory outside the project".to_string() } else { own.join(", ") }
    };
    // what the generator can find a compiled module in, and what lake compiles into
    let all: Vec<PathBuf> = read.iter().filter(|r| !r.sources).map(|r| located(&r.at).unwrap_or_else(|| r.at.clone())).chain(compiled.iter().cloned()).collect();
    let Some(other) = read.iter().find(|r| {
        let at = located(&r.at).unwrap_or_else(|| r.at.clone());
        !(if r.sources { &sources } else { &compiled }).contains(&at) || (r.own && of_a_package(&at))
    }) else {
        let place = |p: &Path| p.strip_prefix(&home).map(|p| p.display().to_string().replace('\\', "/")).unwrap_or_else(|_| "a directory outside the project".to_string());
        return twice(&all).map(|(module, a, b)| format!("the compiled module {} lies in two of the directories that are read ({} and {}), so one of the two can be left over from before the module was moved, and be the one that is read. What to do: delete its compiled files (.olean, .ilean, .trace) in the directory of the project or package that has no source of it any more (others can follow); {}; then generate the catalog again", module, place(a), place(b), packages::advice(dir, Lake::Modules)));
    };
    Some(match other.sources {
        false => format!("the catalog reads the compiled modules in {}, and lake compiles this project into another directory ({}). What to do: let flowtract.toml name the directory lake compiles into, or unset LEAN_PATH if that names the other one; then generate the catalog again", other.called, inside(&compiled)),
        true => format!("the catalog reads the sources in {}, and lake compiles those of another directory ({}). What to do: let flowtract.toml name the directory of the sources lake compiles; then generate the catalog again", other.called, inside(&sources)),
    })
}

/// A new file in the directory of the system for temporary files, removed when this value goes (not when the program
/// is killed or interrupted: then the file stays; it has names and places of packages).
struct Temporary(PathBuf);

impl Temporary {
    fn new(text: &str) -> std::io::Result<Temporary> {
        let moment = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let at = std::env::temp_dir().join(format!("flowtract-packages-{:x}-{:x}.json", std::process::id(), moment));
        // only as a new file: nothing that is there, and no link, is written to
        let mut file = fs::OpenOptions::new().write(true).create_new(true).open(&at)?;
        let held = Temporary(at);
        std::io::Write::write_all(&mut file, text.as_bytes())?;
        Ok(held)
    }
}

impl Drop for Temporary {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

/// The packages directory of the project `dir` with the manifest `manifest` (resolved, if it is there).
fn packages_dir(dir: &Path, manifest: &Value) -> PathBuf {
    let at = dir.join(manifest.get("packagesDir").and_then(Value::str).unwrap_or(".lake/packages"));
    located(&at).unwrap_or(at)
}

/// A started program of the Lean toolchain, to its end: status, standard output, standard error, and
/// whether a program it started had reached the memory limit (`bounded::Ended::Exited`).
///
/// The environment is the caller's, except: the variables `NOT_HANDED_ON` are removed;
/// `LAKE_ARTIFACT_CACHE=false` and `LAKE_RESTORE_ARTIFACTS=false`; `LAKE_CACHE_DIR` is the directory
/// `cache`, which the run made new and empty inside the build directory of the area (`area::Area::begin`).
/// A lakefile can switch the artifact cache of its own package on against the first two
/// (`enableArtifactCache`, `restoreAllArtifacts`: Lake 4.36 asks the package before the environment); it
/// cannot name the directory of the cache, which Lake takes from `LAKE_CACHE_DIR` alone when that is set
/// and not empty (`Lake.Env.compute`, `computeLakeCache`). So whatever the lakefile says, the only cache a
/// module of the project can be restored from is a directory that was empty when the run began. Kept as
/// the caller set them: `PATH` and what selects the toolchain (`ELAN_*`, `LEAN_SYSROOT`, `LEAN`, `LAKE`,
/// `LAKE_HOME`, `LEAN_CC`, `LEAN_AR`; the verifier compares the Lean distribution that results with its
/// own), `LAKE_CONFIG`, and everything lake does not read. What keeps lake and `git` to the packages as
/// they are is set by `packages::own_only` (`packages`: the packages
/// directory of the project).
fn lake(dir: &Path, args: &[String], run: &Run, cache: &Path, packages: Option<&Path>) -> Result<(std::process::ExitStatus, String, String, bool), Outcome> {
    let mut cmd = crate::toolchain::lake_for_build(dir).map_err(|why| Outcome::Input(format!("{}; nothing was built", why)))?;
    cmd.current_dir(dir).args(args);
    for name in NOT_HANDED_ON {
        cmd.env_remove(name);
    }
    cmd.env("LAKE_ARTIFACT_CACHE", "false").env("LAKE_RESTORE_ARTIFACTS", "false").env("LAKE_CACHE_DIR", cache);
    packages::own_only(&mut cmd, packages);
    let ended = bounded::run(cmd, Vec::new(), Some(&run.bounds)).map_err(|e| {
        let long = shown(dir).chars().count();
        // ERROR_DIRECTORY, ERROR_FILENAME_EXCED_RANGE: Windows starts no program in a directory whose path has
        // MAX_PATH (260) characters or more, the closing separator and the end of the text counted
        failed(if cfg!(windows) && matches!(e.raw_os_error(), Some(267 | 206)) && long > 258 {
            format!("the Lean build tool lake could not be started in the directory of this run inside the build area {}: its path has {} characters, and Windows starts a program only in a directory whose path has at most 258 ({}). The Lean toolchain is not the reason. What to do: move the Lean project to a directory whose path is at least {} characters shorter (a link or a substituted drive does not help: the real path counts); nothing was built", area::AREA, long, e, long - 258)
        } else {
            format!("the Lean build tool lake could not be started ({}): the Lean toolchain has to be installed and on the PATH of the caller; nothing was built", e)
        })
    })?;
    match ended {
        Ended::Exited { status, stdout, stderr, over_memory, .. } => Ok((status, String::from_utf8_lossy(&stdout).into_owned(), String::from_utf8_lossy(&stderr).into_owned(), over_memory)),
        Ended::Stopped(by) => Err(run.stopped(by)),
    }
}

/// What the message of a failed build adds when its output speaks of memory.
const MEMORY_GUESS: &str = " Observed: the build failed, and no resource limit was seen to be reached. A guess, from the words of the output alone: the machine or a limit set outside Flowtract may have had too little memory for a compiler; if so, run it where more memory is free, or import less (a whole library such as Mathlib needs several gigabytes).";

/// Whether the output of a build has words with which a compiler, its runtime or the system say that memory
/// ran out.
fn speaks_of_memory(said: &str) -> bool {
    let said = said.to_ascii_lowercase();
    ["out of memory", "bad_alloc", "cannot allocate memory", "memory allocation failed", "insufficient memory"].iter().any(|w| said.contains(w))
}

/// The length of the longest path of which Lean says `failed to write '<path>': failed to create file`, with the
/// real path as Lean printed it; a relative one is taken from `dir`, where lake ran.
fn longest_unwritten(dir: &Path, raw: &str) -> Option<usize> {
    raw.lines()
        .filter_map(|line| line.split_once("failed to write '")?.1.split_once("': failed to create file"))
        .map(|(path, _)| shown(&dir.join(path)).chars().count())
        .max()
}

/// What the message of a failed build on Windows adds when Lean could not create a file with a long path. The
/// limit of Windows is 260 characters; Lean does not say why it failed, so this is a guess.
fn path_guess(dir: &Path, raw: &str) -> String {
    match longest_unwritten(dir, raw) {
        Some(n) if cfg!(windows) && n > 240 => format!(" Observed: Lean could not create a file whose path has {} characters. A guess, from this length alone: the limit of Windows for the length of a path (260 characters) is the cause; if so, move the Lean project to a directory with a shorter path (the real path counts, not a link or a substituted drive).", n),
        _ => String::new(),
    }
}

impl Workspace {
    /// Step 2. `nothing`: what the run did not do, for the messages ("nothing was verified"). `artifacts`:
    /// the options that name the compiled artifacts of the run, if it reads any — they are read under the
    /// lock, in the same two passes as the sources (`Sources::read`).
    pub(crate) fn open(looked: &Looked, run: &Run, nothing: &str, artifacts: Option<&[(String, String)]>) -> Result<Workspace, Refusal> {
        let (typed, dir) = (&looked.typed, &looked.dir);
        let of_area = |f: Fault| match f {
            Fault::Input(cause, told) => Refusal::Input(cause, about(told.path, format!("{} and {}", told.message, nothing))),
            Fault::Unsupported(cause, told) => Refusal::Unsupported(cause, about(told.path, format!("{} and {}", told.message, nothing))),
            Fault::Failed(m) => Refusal::Other(failed(format!("{} and {}", m, nothing))),
        };
        lake_files(dir, typed, nothing)?;
        // --- the build area: locked; its build directory removed and made again; the sources copied
        let mut build_area = Area::open(dir, &shown(typed)).map_err(of_area)?;
        build_area.begin(&shown(typed)).map_err(of_area)?;
        let sources = build_area.fill(dir, typed, &shown(typed), artifacts).map_err(of_area)?;
        // --- from here on the copy is what is read
        let settings = settings(&sources.project, typed)?;
        lake_files(&sources.project, typed, nothing)?;
        let own_build = sources.project.join(".lake").join("build");
        let own_lib = own_build.join("lib").join("lean");
        let mut workspace = Workspace {
            typed: typed.clone(),
            dir: dir.clone(),
            settings,
            environment: Vec::new(),
            search: Vec::new(),
            run_dir: build_area.run.clone(),
            cache: build_area.cache.clone(),
            run_name: build_area.run_name(),
            own_build,
            own_lib,
            nothing: nothing.to_string(),
            sources,
            _area: build_area,
        };

        // --- the environment of the project
        let (status, printed, stderr, over_memory) = lake(&workspace.sources.project, &["env".to_string()], run, &workspace.cache, workspace.sources.packages_dir.as_deref())?;
        if status.code() != Some(0) {
            if over_memory {
                return Err(run.build_over_memory().into());
            }
            let said = workspace.named(stderr.trim());
            // does the toolchain the project selects run at all?
            return Err(match lake(&workspace.sources.project, &["--version".to_string()], run, &workspace.cache, workspace.sources.packages_dir.as_deref())? {
                (version, _, _, _) if version.code() == Some(0) => Refusal::Input(
                    "projectDoesNotBuild",
                    format!("lake cannot load the configuration of the Lean project {} (lake env failed; its lakefile.toml, its manifest or a package it requires cannot be used): nothing was built and {}.{} What lake printed:\n{}", shown(typed), nothing, packages::before_lake_is_followed(dir, &said), said).into(),
                ),
                _ => failed(format!("lake env failed in the project {}, and lake --version fails there too (the Lean toolchain the project selects cannot be run): {}", shown(typed), said)).into(),
            });
        }
        workspace.environment = printed.lines().filter_map(|l| l.split_once('=')).filter(|(k, _)| !k.is_empty() && k.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')).map(|(k, v)| (k.to_string(), v.to_string())).collect();
        workspace.search = std::env::split_paths(&workspace.variable("LEAN_PATH")).filter(|p| !p.as_os_str().is_empty()).collect();
        // the library directory of the copy, where the project's own modules are built and read
        if !workspace.search.iter().any(|entry| located(entry).as_ref() == Some(&workspace.own_lib)) {
            return Err(failed(format!(
                "lake does not build the Lean project {} into the build area of Flowtract (the search path of lake env does not have the directory .lake/build/lib/lean of the copy of the project in {}): the lakefile written for the copy did not set the output directories; nothing was built and {}",
                shown(typed),
                area::BUILD_DIR,
                nothing
            ))
            .into());
        }
        // --- an archive of a compiled release in a package: lake would delete one it does not take for the right one
        // (it removes the file before it downloads another). lake says it itself, building nothing
        if let (Some(packages_dir), Ok(manifest)) = (&workspace.sources.packages_dir, fs::read_to_string(workspace.sources.project.join("lake-manifest.json")).map_err(|e| e.to_string()).and_then(|t| value::parse(&t))) {
            for (package, file) in packages::archives(&manifest, packages_dir) {
                let asked = ["build".to_string(), "--no-build".to_string(), format!("@{}:release", package)];
                // 3 (`Lake.noBuildCode`): it would have to fetch. Every other end, also one with an error (no tag, no
                // address, no such target), comes before the file is touched, or shows that the archive is the right one
                if lake(&workspace.sources.project, &asked, run, &workspace.cache, Some(packages_dir))?.0.code() == Some(3) {
                    return Err(Refusal::Input(
                        "releaseWouldBeReplaced",
                        format!(
                            "the package {} of the Lean project {} has an archive of a compiled release, .lake/{}, that lake does not take for the release of the package as it is now (the record beside it, {}.trace, is missing or is of another release). A build that needs the release would delete the file and download another one, and Flowtract neither downloads nor deletes anything in a package. What to do: move the file out of the directory .lake of the package (lake then builds the package from its sources, where the release is optional); or, where the package cannot do without the release, have lake fetch it: {}. Nothing was built and {}",
                            package,
                            shown(typed),
                            file,
                            file,
                            packages::advice(dir, Lake::Build),
                            nothing
                        )
                        .into(),
                    ));
                }
            }
        }
        Ok(workspace)
    }

    fn variable(&self, name: &str) -> String {
        self.environment.iter().find(|(k, _)| k == name).map(|(_, v)| v.clone()).unwrap_or_default()
    }

    /// The directory of a copied package as the caller knows it: the directory the manifest names, below
    /// the project as typed when it is relative.
    fn package_name(&self, written: &str) -> String {
        if Path::new(written).is_absolute() {
            written.to_string()
        } else {
            format!("{}/{}", shown(&self.typed).trim_end_matches(['/', '\\']), written)
        }
    }

    /// What a program that worked in the copy printed, with the places named as the head of this file says.
    pub(crate) fn named(&self, said: &str) -> String {
        // the directories of the run have names of their own in every run: named by what they are
        let project = shown(&self.typed).trim_end_matches(['/', '\\']).to_string();
        let in_area = |what: &str| format!("{}/{}/<{} of this run>", project, area::BUILD_DIR, what);
        let run_dir = in_area("directory");
        let mut places = vec![
            (self.sources.project.clone(), shown(&self.typed)),
            (self.sources.project.join(".lake"), format!("{}/project/.lake", run_dir)),
            (PathBuf::from(self.variable("LEAN_SYSROOT")), "<lean toolchain>".to_string()),
            (self.cache.clone(), in_area("cache")),
            (self.run_dir.clone(), run_dir.clone()),
        ];
        for package in &self.sources.packages {
            places.push((package.copy.clone(), self.package_name(&package.written)));
            let below = package.copy.strip_prefix(&self.run_dir).map(|p| p.to_string_lossy().replace('\\', "/")).unwrap_or_default();
            places.push((package.copy.join(".lake"), format!("{}/{}/.lake", run_dir, below)));
        }
        for entry in &self.search {
            if located(entry).is_some_and(|e| e.starts_with(&self.run_dir)) {
                continue;
            }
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
        without_places(said, &places)
    }

    /// What a Lean program of Flowtract that was given places of the copy said, with the copy of the
    /// project (and its source directory) named as the caller typed the project, and so the project itself
    /// and the packages used as found (`area::Found::name`).
    pub(crate) fn typed_places(&self, said: &str) -> String {
        let mut said = as_typed(said, &[(&self.sources.project, &self.typed)]);
        for package in &self.sources.packages {
            said = as_typed(&said, &[(&package.copy, Path::new(&self.package_name(&package.written)))]);
        }
        for found in &self.sources.as_found {
            said = as_typed(&said, &[(&found.dir, Path::new(&found.name))]);
        }
        as_typed(&said, &[(&self.dir, &self.typed)])
    }

    /// Step 3: one build of modules of the copy. `phase`: what is built, for the messages.
    pub(crate) fn build(&self, modules: &[&String], phase: &str, run: &Run) -> Result<(), Refusal> {
        let mut build = vec!["build".to_string()];
        build.extend(modules.iter().map(|m| format!("+{}", m)));
        let (ended, stdout, stderr, over_memory) = lake(&self.sources.project, &build, run, &self.cache, self.sources.packages_dir.as_deref())?;
        let status = ended.code();
        if status == Some(0) {
            return Ok(());
        }
        if over_memory {
            // a compiler that was refused memory makes lake end like a build that failed
            return Err(run.build_over_memory().into());
        }
        let raw = format!("{}\n{}", stdout.trim(), stderr.trim());
        let said = self.named(raw.trim());
        let command = format!("lake {}, in the copy of the sources in {}", build.join(" "), self.run_name);
        // lake ended by itself with a status that says that the build failed, or it did not (killed, crashed)
        Err(if matches!(status, Some(1..=255)) {
            Refusal::Input("projectDoesNotBuild", format!(
                    "the Lean project {} does not build ({}: {}; exit {}): {}.{}{}{}{}{}",
                    shown(&self.typed),
                    phase,
                    command,
                    status.map(|c| c.to_string()).unwrap_or_else(|| "none".into()),
                    self.nothing,
                    if speaks_of_memory(&said) { MEMORY_GUESS } else { "" },
                    path_guess(&self.sources.project, &raw),
                    packages::before_lake_is_followed(&self.dir, &said),
                    BUILD_SAID,
                    said
                ).into())
        } else {
            failed(format!(
                "the Lean build tool lake ended abnormally while it built the Lean project {} ({}: {}; status {}): {}. What it printed:\n{}",
                shown(&self.typed),
                phase,
                command,
                status.map(|c| c.to_string()).unwrap_or_else(|| format!("none: it {}", bounded::without_code(&ended))),
                self.nothing,
                said
            )).into()
        })
    }
}
