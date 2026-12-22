//! The Lean toolchain the Lean programs of Flowtract run with: finding it, and starting a program with its
//! shared libraries.
//!
//! `flowtract-read`, `flowtract-translate`, `flowtract-model` and `flowtract-verify` are linked against the
//! shared libraries of the Lean toolchain (formal/lakefile.toml), so that no archive of Flowtract contains the
//! Lean runtime or GMP. The user sets no search path for them: this code finds the toolchain and names its
//! directory to the loader of the operating system, for the started program only.
//!
//! **Which toolchain.** The one these programs were built with (`TOOLCHAIN`, the file formal/lean-toolchain of
//! the source) and no other, whatever the project given selects: the programs fit the libraries of one version
//! only. The toolchain a project selects is used for building the project (`lake`), and that it is the same one
//! is judged by the verifier (`Verifier.Kernel.distributionFault?`, which also compares the source revision the
//! loaded library states with the one the verifier was compiled with).
//!
//! **Where it is looked for**, in this order; the first directory that fits is used:
//! 1. the toolchains of elan (`$ELAN_HOME`, otherwise `.elan` in the home directory of the user);
//! 2. for every absolute directory of `PATH` that has a `lean`: the toolchains of the elan this launcher belongs
//!    to, and the toolchain this `lean` itself lies in.
//!
//! A directory fits if its `include/lean/version.h` states the version and it has the shared library. Nothing
//! is started and nothing is fetched for the search. If no directory fits, the program is not started, and the
//! message says how to install the toolchain (exit code 5, a problem of the environment).
//!
//! **A toolchain that is not installed yet** (`fetch_if_missing`). The operations that start `lake` in the Lean
//! project anyway (`verify`, `check`, `instruct`, `translate`, and `assess` with `--project`) first start `lake --version` for the toolchain
//! above: an elan on `PATH` then fetches it, as it does for every project that names a toolchain for the first
//! time, so that a fresh clone needs no step of its own. It runs under the limits of the command line, as a part
//! of the run. Whether the command line is right is judged by a Lean program, which cannot run before: so a
//! fetch is made only if `--project` names a directory with a `flowtract.toml`, and another mistake in the
//! command line is reported after it. If the toolchain is still missing afterwards, the run ends with what the
//! started program said. `read`, `docs`, `import-bq-schema` and `assess` without
//! `--project` start nothing through elan and fetch nothing:
//! `docs` names the toolchain to the programs it starts as `LEAN_SYSROOT` (`as_sysroot`), so that they do not
//! ask a `lean` for it, which could make elan fetch the toolchain the project names; and where `docs --results`
//! needs the answer of `lake`, it starts the `lake` that lies in the toolchain above (`own_lake`), and none if
//! the project names another toolchain.
//!
//! **A toolchain that is damaged.** A directory that states the version and lacks the library is named as such. A
//! program that ends in the way the loader of the system reports a library it could not load (`not_loaded`) is
//! reported as that, with what was seen and, apart from it, what it probably means.
//!
//! **The current directory is never searched for a library.**
//! * Windows: `SetDllDirectoryW` with the `bin` directory of the toolchain around the start of the program. The
//!   started program inherits the search order "its own directory, this directory, the system, `PATH`", in which
//!   the current directory does not occur (the default order has it before `PATH`).
//! * Linux (`LD_LIBRARY_PATH`) and macOS (`DYLD_LIBRARY_PATH`): the directory of the toolchain, followed by the
//!   absolute directories the variable had; an empty or relative entry, which would name the current directory
//!   or one below it, is dropped. Programs the started program starts inherit the variable.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus};
use std::sync::OnceLock;
use std::time::Instant;

use crate::bounded::{self, Ended};
use crate::Outcome;

/// The toolchain the Lean programs of this version are built with, as a `lean-toolchain` file names it.
const TOOLCHAIN_FILE: &str = include_str!("../../../formal/lean-toolchain");

fn toolchain_name() -> &'static str {
    TOOLCHAIN_FILE.trim()
}

/// Why a Lean program was not started.
#[derive(Debug)]
pub(crate) enum NotStarted {
    /// The toolchain was not found, or cannot be named to the loader.
    Toolchain(String),
    /// The program was started and the system could not load its libraries.
    Libraries(String),
    /// The operating system did not start the program.
    Program(std::io::Error),
}

impl From<std::io::Error> for NotStarted {
    fn from(e: std::io::Error) -> NotStarted {
        NotStarted::Program(e)
    }
}

impl std::fmt::Display for NotStarted {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            NotStarted::Toolchain(m) | NotStarted::Libraries(m) => write!(f, "could not be started: {}", m),
            NotStarted::Program(e) => write!(f, "could not be started (it is expected beside this executable): {}", e),
        }
    }
}

/// The directory of the shared libraries in a toolchain, and the library whose presence is looked at.
fn library(prefix: &Path) -> (PathBuf, &'static str) {
    if cfg!(windows) {
        (prefix.join("bin"), "libleanshared.dll")
    } else if cfg!(target_os = "macos") {
        (prefix.join("lib").join("lean"), "libleanshared.dylib")
    } else {
        (prefix.join("lib").join("lean"), "libleanshared.so")
    }
}

/// Does the toolchain at `prefix` state this version?
fn states(prefix: &Path, version: &str) -> bool {
    let stated = format!("#define LEAN_VERSION_STRING \"{}\"", version);
    std::fs::read_to_string(prefix.join("include").join("lean").join("version.h")).is_ok_and(|h| h.lines().any(|l| l.trim() == stated))
}

/// What the search of the head comment gives.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Found {
    /// The directory of the toolchain.
    Toolchain(PathBuf),
    /// Only a directory that states the version and lacks the shared library.
    WithoutLibrary,
    Nothing,
}

/// The search of the head comment.
fn search(name: &str, elan_home: Option<PathBuf>, path: &[PathBuf]) -> Found {
    let version = name.rsplit_once(":v").map_or(name, |(_, v)| v);
    // the name elan gives the directory of a toolchain
    let directory = name.replace('/', "--").replace(':', "---");
    let mut places: Vec<PathBuf> = elan_home.into_iter().filter(|h| h.is_absolute()).map(|h| h.join("toolchains").join(&directory)).collect();
    for d in path.iter().filter(|d| d.is_absolute()) {
        let lean = d.join(format!("lean{}", std::env::consts::EXE_SUFFIX));
        if !lean.is_file() {
            continue;
        }
        places.extend(d.parent().map(|home| home.join("toolchains").join(&directory)));
        // (without the prefix `\\?\`, which the loader of Windows does not take everywhere)
        let real = lean.canonicalize().map(|l| PathBuf::from(crate::shown(&l)));
        places.extend(real.ok().and_then(|l| Some(l.parent()?.parent()?.to_path_buf())));
    }
    let mut found = Found::Nothing;
    for prefix in places.into_iter().filter(|p| states(p, version)) {
        let (dir, library) = library(&prefix);
        if dir.join(library).is_file() {
            return Found::Toolchain(prefix);
        }
        found = Found::WithoutLibrary;
    }
    found
}

fn elan_home() -> Option<PathBuf> {
    match std::env::var_os("ELAN_HOME").filter(|h| !h.is_empty()) {
        Some(h) => Some(PathBuf::from(h)),
        None => std::env::home_dir().map(|h| h.join(".elan")),
    }
}

fn search_path() -> Vec<PathBuf> {
    std::env::var_os("PATH").map(|p| std::env::split_paths(&p).collect()).unwrap_or_default()
}

/// Why there is no toolchain to use.
struct Wrong {
    /// What is wrong and what to do.
    message: String,
    /// No such toolchain is there at all, so that elan would fetch it.
    missing: bool,
}

/// The toolchain; once found, it is not looked for again.
fn toolchain() -> Result<&'static Path, Wrong> {
    static FOUND: OnceLock<PathBuf> = OnceLock::new();
    if let Some(prefix) = FOUND.get() {
        return Ok(prefix);
    }
    let path = search_path();
    let wrong = match search(toolchain_name(), elan_home(), &path) {
        Found::Toolchain(prefix) => return Ok(FOUND.get_or_init(|| prefix)),
        Found::WithoutLibrary => {
            let message = format!("the Lean toolchain {}, whose shared libraries the programs of Flowtract use, was found without its shared library: it is not complete. {}", toolchain_name(), again());
            return Err(Wrong { message, missing: false });
        }
        Found::Nothing => format!("the Lean toolchain {}, whose shared libraries the programs of Flowtract use, is not installed (looked for among the toolchains of elan and for a `lean` of this version on PATH)", toolchain_name()),
    };
    let elan = format!("elan{}", std::env::consts::EXE_SUFFIX);
    let has_elan = elan_home().into_iter().map(|h| h.join("bin")).chain(path).any(|d| d.join(&elan).is_file());
    let first = if has_elan { "" } else { " elan, the manager of Lean toolchains, was not found either: install it first (https://github.com/leanprover/elan)." };
    Err(Wrong { message: format!("{}.{} Install the toolchain once with `elan toolchain install {}`", wrong, first, toolchain_name()), missing: true })
}

/// How a damaged toolchain is installed again.
fn again() -> String {
    format!("Install it again: `elan toolchain uninstall {0}`, then `elan toolchain install {0}`", toolchain_name())
}

/// Has elan fetch the toolchain if it is not installed (head comment): `Err` is the end of the run. `options`:
/// the options as typed, of a run that began at `started`; `nothing`: what a stopped run did not do.
pub(crate) fn fetch_if_missing(options: &[(String, String)], started: Instant, nothing: &str) -> Result<(), Outcome> {
    let project = options.iter().find(|(k, _)| k == "project").is_some_and(|(_, p)| Path::new(p).join("flowtract.toml").is_file());
    if !project || !toolchain().is_err_and(|w| w.missing) {
        return Ok(());
    }
    let limits = crate::read::limits_of(options);
    let mut lake = Command::new("lake");
    // (the variable by which elan is told the toolchain; a `lake` that is not a launcher of elan ignores it)
    lake.arg("--version").env("ELAN_TOOLCHAIN", toolchain_name());
    eprintln!("the Lean toolchain {} is not installed: `lake` is started for it, through which elan fetches a toolchain (this can take some minutes)", toolchain_name());
    let ended = bounded::run(lake, Vec::new(), Some(&limits.bounds(started)));
    let Err(wrong) = toolchain() else {
        return Ok(());
    };
    let seen = match ended {
        Ok(Ended::Stopped(by)) => return Err(limits.interrupted(by, &format!("while the Lean toolchain {} was being fetched: {}", toolchain_name(), nothing))),
        Err(e) => format!("`lake`, through which elan would fetch it, could not be started ({})", e),
        Ok(Ended::Exited { status, stderr, .. }) => {
            let end = status.code().map_or_else(|| bounded::without_code(&status), |c| format!("ended with {}", c));
            format!("`lake --version` was started so that elan fetches it, and {}; it said: {}", end, last_lines(&stderr))
        }
    };
    Err(Outcome::Failed(format!("{}. What was tried: {}; {}", wrong.message, seen, nothing)))
}

/// The last lines a program wrote, without the home directory of the user.
fn last_lines(said: &[u8]) -> String {
    let said = String::from_utf8_lossy(said);
    let lines: Vec<&str> = said.split(['\n', '\r']).map(str::trim).filter(|l| !l.is_empty()).collect();
    let text = lines[lines.len().saturating_sub(6)..].join(" / ");
    if text.is_empty() {
        return "(nothing)".into();
    }
    match std::env::home_dir().map(|h| crate::shown(&h)).filter(|h| h.len() > 3) {
        Some(home) => text.replace(&home, "<home>"),
        None => text,
    }
}

fn libraries() -> Result<PathBuf, NotStarted> {
    toolchain().map(|prefix| library(prefix).0).map_err(|w| NotStarted::Toolchain(w.message))
}

/// The `lake` of the toolchain itself (never the launcher of elan, which fetches what is missing), for the
/// project `dir`; it finds the `lean` of the same toolchain. `Err`: why it is not started — the toolchain is not
/// there, or `lean-toolchain` of the project names another one.
pub(crate) fn own_lake(dir: &Path) -> Result<Command, String> {
    let named = std::fs::read_to_string(dir.join("lean-toolchain")).ok().map(|t| t.trim().to_string()).filter(|t| !t.is_empty());
    if let Some(named) = named.filter(|n| n != toolchain_name()) {
        return Err(format!(
            "lean-toolchain of the project names {}, and this version of Flowtract reads compiled modules of {} only: nothing was started and nothing was fetched. Name {} there (installed once with `elan toolchain install {}`), compile the project again and verify again",
            named,
            toolchain_name(),
            toolchain_name(),
            toolchain_name()
        ));
    }
    let prefix = toolchain().map_err(|w| w.message)?;
    let bin = prefix.join("bin");
    let own_lake = bin.join(format!("lake{}", std::env::consts::EXE_SUFFIX));
    let mut cmd = Command::new(&own_lake);
    let path = std::env::join_paths(std::iter::once(bin).chain(search_path())).map_err(|e| format!("the path of the Lean toolchain {} cannot be named on PATH ({})", toolchain_name(), e))?;
    cmd.env("PATH", path).env("LEAN_SYSROOT", prefix);
    for other in ["LAKE", "LAKE_HOME", "LEAN", "LAKE_OVERRIDE_LEAN", "ELAN_TOOLCHAIN"] {
        cmd.env_remove(other);
    }
    Ok(cmd)
}

/// Names the toolchain to a Lean program that looks for one, so that it does not ask a `lean` (head comment). If
/// the toolchain was not found, the program is not started anyway (`spawn`).
pub(crate) fn as_sysroot(cmd: &mut Command) {
    if let Ok(prefix) = toolchain() {
        cmd.env("LEAN_SYSROOT", prefix);
    }
}

/// Did the program end in the way the loader of the system ends a program whose libraries cannot be loaded?
pub(crate) fn not_loaded(status: &ExitStatus, stderr: &[u8]) -> Option<NotStarted> {
    let said = String::from_utf8_lossy(stderr);
    let said = said.trim();
    let loader = match status.code() {
        // STATUS_DLL_NOT_FOUND, STATUS_INVALID_IMAGE_FORMAT, STATUS_ENTRYPOINT_NOT_FOUND, STATUS_ORDINAL_NOT_FOUND and,
        // for an empty or zeroed file, STATUS_INVALID_FILE_FOR_SECTION, STATUS_INVALID_IMAGE_NOT_MZ
        Some(c) if cfg!(windows) => matches!(c as u32, 0xC000_0135 | 0xC000_007B | 0xC000_0139 | 0xC000_0138 | 0xC000_0020 | 0xC000_012F),
        Some(c) => c == 127 && (said.contains("error while loading shared libraries") || said.contains("symbol lookup error")),
        None => said.starts_with("dyld"),
    };
    let end = status.code().map_or_else(|| bounded::without_code(status), |c| format!("ended with {}", c));
    let end = if said.is_empty() { end } else { format!("{} and said: {}", end, last_lines(stderr)) };
    loader.then(|| {
        NotStarted::Libraries(format!(
            "it {}, which is how the system reports that a library of the program could not be loaded. The program uses the shared libraries of the Lean toolchain {}, which was found; probably its files are damaged. {}",
            end,
            toolchain_name(),
            again()
        ))
    })
}

/// Starts a Lean program of Flowtract with the shared libraries of the toolchain.
pub(crate) fn spawn(cmd: &mut Command) -> Result<Child, NotStarted> {
    let dir = libraries()?;
    name_libraries(cmd, &dir)?;
    Ok(with_directory(Some(&dir), || cmd.spawn())?)
}

/// Starts any other program. (On Windows the directory of the libraries belongs to this process while a Lean
/// program is being started; a program started by another thread must not inherit it.)
pub(crate) fn spawn_other(cmd: &mut Command) -> std::io::Result<Child> {
    with_directory(None, || cmd.spawn())
}

/// The value of the library path variable: `dir`, then the absolute directories of `before`.
#[cfg_attr(windows, allow(dead_code))]
fn library_path(dir: &Path, before: Option<OsString>) -> Result<OsString, NotStarted> {
    let kept: Vec<PathBuf> = before.map(|b| std::env::split_paths(&b).filter(|d| d.is_absolute()).collect()).unwrap_or_default();
    std::env::join_paths(std::iter::once(dir.to_path_buf()).chain(kept))
        .map_err(|_| NotStarted::Toolchain("the path of the Lean toolchain contains the character that separates the entries of a search path, so its libraries cannot be named to the system; install the toolchain at another place (ELAN_HOME)".into()))
}

#[cfg(windows)]
fn name_libraries(_cmd: &mut Command, _dir: &Path) -> Result<(), NotStarted> {
    Ok(())
}

#[cfg(not(windows))]
fn name_libraries(cmd: &mut Command, dir: &Path) -> Result<(), NotStarted> {
    let variable = if cfg!(target_os = "macos") { "DYLD_LIBRARY_PATH" } else { "LD_LIBRARY_PATH" };
    // what the caller of this code set for the program, otherwise what this process has
    let set = cmd.get_envs().find(|(k, _)| *k == variable).map(|(_, v)| v.map(OsString::from));
    let value = library_path(dir, set.unwrap_or_else(|| std::env::var_os(variable)))?;
    cmd.env(variable, value);
    Ok(())
}

#[cfg(windows)]
fn with_directory<T>(dir: Option<&Path>, start: impl FnOnce() -> std::io::Result<T>) -> std::io::Result<T> {
    use std::os::windows::ffi::OsStrExt;
    use std::sync::{Mutex, PoisonError};
    use windows_sys::Win32::System::LibraryLoader::SetDllDirectoryW;
    static STARTING: Mutex<()> = Mutex::new(());
    let _one_at_a_time = STARTING.lock().unwrap_or_else(PoisonError::into_inner);
    let Some(dir) = dir else {
        return start();
    };
    let wide: Vec<u16> = dir.as_os_str().encode_wide().chain(std::iter::once(0)).collect();
    // SAFETY: a text that ends with 0 and lives until after the call; the result is checked.
    if unsafe { SetDllDirectoryW(wide.as_ptr()) } == 0 {
        return Err(std::io::Error::last_os_error());
    }
    let started = start();
    // SAFETY: the null pointer restores the default search order of this process.
    unsafe { SetDllDirectoryW(std::ptr::null()) };
    started
}

#[cfg(not(windows))]
fn with_directory<T>(_dir: Option<&Path>, start: impl FnOnce() -> std::io::Result<T>) -> std::io::Result<T> {
    start()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The search on directories made for it: a toolchain of another version, one without the library, the
    /// one looked for, at each place it may be found.
    #[test]
    fn finds_the_toolchain_of_this_version_only() {
        let work = std::env::temp_dir().join(format!("flowtract-toolchain-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&work);
        std::fs::create_dir_all(&work).unwrap();
        let work = PathBuf::from(crate::shown(&work.canonicalize().unwrap()));
        let write = |p: PathBuf, text: &str| {
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, text).unwrap();
        };
        let make = |prefix: &Path, version: &str, with_library: bool| {
            write(prefix.join("include/lean/version.h"), &format!("#pragma once\n#define LEAN_VERSION_STRING \"{}\"\n", version));
            write(prefix.join("bin").join(format!("lean{}", std::env::consts::EXE_SUFFIX)), "");
            let (dir, name) = library(prefix);
            if with_library {
                write(dir.join(name), "");
            }
            Found::Toolchain(prefix.to_path_buf())
        };
        let name = "leanprover/lean4:v1.2.3";
        let directory = "leanprover--lean4---v1.2.3";
        let good = make(&work.join("elan/toolchains").join(directory), "1.2.3", true);
        make(&work.join("wrong/toolchains").join(directory), "1.2.4", true);
        make(&work.join("partial/toolchains").join(directory), "1.2.3", false);
        let own = make(&work.join("own"), "1.2.3", true);
        make(&work.join("other"), "1.2.30", true);
        write(work.join("elan/bin").join(format!("lean{}", std::env::consts::EXE_SUFFIX)), "");

        let find = |home: Option<&str>, path: &[&str]| search(name, home.map(|h| work.join(h)), &path.iter().map(|p| work.join(p)).collect::<Vec<_>>());
        assert_eq!(find(Some("elan"), &["own/bin"]), good.clone(), "the toolchains of elan come first");
        assert_eq!(find(Some("wrong"), &[]), Found::Nothing, "another version under the name");
        assert_eq!(find(Some("partial"), &[]), Found::WithoutLibrary, "no shared library");
        assert_eq!(find(Some("none"), &["elan/bin"]), good, "the launcher of elan on PATH");
        assert_eq!(find(None, &["other/bin", "own/bin"]), own.clone(), "a toolchain on PATH, another version before it");
        assert_eq!(find(Some("partial"), &["own/bin"]), own, "a complete toolchain after an incomplete one");
        assert_eq!(find(None, &["other/bin"]), Found::Nothing);
        assert_eq!(search(name, Some(PathBuf::from("elan")), &[PathBuf::from("."), PathBuf::new()]), Found::Nothing, "relative places are not looked at");
        let _ = std::fs::remove_dir_all(&work);
    }

    /// An empty or relative entry of a library path names the current directory or a place below it.
    #[test]
    fn library_path_names_absolute_directories_only() {
        let (a, b) = if cfg!(windows) { (r"C:\lean", r"C:\mine") } else { ("/lean", "/mine") };
        let before = std::env::join_paths(["", ".", "lib", b]).unwrap();
        let value = library_path(Path::new(a), Some(before)).unwrap();
        assert_eq!(std::env::split_paths(&value).collect::<Vec<_>>(), [PathBuf::from(a), PathBuf::from(b)]);
        assert_eq!(library_path(Path::new(a), Some(OsString::new())).unwrap(), OsString::from(a));
    }
}
