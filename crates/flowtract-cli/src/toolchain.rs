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
//! project anyway (`verify`, `check`, `instruct`, `translate`) first start `lake --version` for the toolchain
//! above: an elan on `PATH` then fetches it, as it does for every project that names a toolchain for the first
//! time, so that a fresh clone needs no step of its own. `read` and `docs` start no `lake` and fetch nothing.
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
use std::process::{Child, Command};
use std::sync::OnceLock;
use std::time::Instant;

use crate::bounded;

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
            NotStarted::Toolchain(m) => write!(f, "could not be started: {}", m),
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

/// The directory of the shared libraries of the toolchain at `prefix`, if it is the one looked for.
fn fits(prefix: &Path, version: &str) -> Option<PathBuf> {
    let header = std::fs::read_to_string(prefix.join("include").join("lean").join("version.h")).ok()?;
    let stated = format!("#define LEAN_VERSION_STRING \"{}\"", version);
    let (dir, name) = library(prefix);
    (header.lines().any(|l| l.trim() == stated) && dir.join(name).is_file()).then_some(dir)
}

/// The search of the head comment.
fn search(name: &str, elan_home: Option<PathBuf>, path: &[PathBuf]) -> Option<PathBuf> {
    let version = name.rsplit_once(":v").map_or(name, |(_, v)| v);
    // the name elan gives the directory of a toolchain
    let directory = name.replace('/', "--").replace(':', "---");
    let of_elan = |home: &Path| fits(&home.join("toolchains").join(&directory), version);
    if let Some(dir) = elan_home.filter(|h| h.is_absolute()).and_then(|h| of_elan(&h)) {
        return Some(dir);
    }
    path.iter().filter(|d| d.is_absolute()).find_map(|d| {
        let lean = d.join(format!("lean{}", std::env::consts::EXE_SUFFIX));
        if !lean.is_file() {
            return None;
        }
        // (without the prefix `\\?\`, which the loader of Windows does not take everywhere)
        let real = PathBuf::from(crate::shown(&lean.canonicalize().ok()?));
        let launcher = d.parent().and_then(of_elan);
        launcher.or_else(|| fits(real.parent()?.parent()?, version))
    })
}

/// The directory of the shared libraries; once found, it is not looked for again.
fn find() -> Option<&'static Path> {
    static FOUND: OnceLock<PathBuf> = OnceLock::new();
    if let Some(dir) = FOUND.get() {
        return Some(dir);
    }
    let home = match std::env::var_os("ELAN_HOME").filter(|h| !h.is_empty()) {
        Some(h) => Some(PathBuf::from(h)),
        None => std::env::home_dir().map(|h| h.join(".elan")),
    };
    let path: Vec<PathBuf> = std::env::var_os("PATH").map(|p| std::env::split_paths(&p).collect()).unwrap_or_default();
    let dir = search(toolchain_name(), home, &path)?;
    Some(FOUND.get_or_init(|| dir))
}

/// Has elan fetch the toolchain if it is not installed (head comment). Whatever comes of it, the next start of a
/// Lean program says whether the toolchain is there.
pub(crate) fn fetch_if_missing() {
    if find().is_some() {
        return;
    }
    eprintln!("the Lean toolchain {} is not installed; elan is asked for it (this can take some minutes)", toolchain_name());
    let mut lake = Command::new("lake");
    // (the variable by which elan is told the toolchain; a `lake` that is not a launcher of elan ignores it)
    lake.arg("--version").env("ELAN_TOOLCHAIN", toolchain_name());
    let _ = bounded::run(lake, Vec::new(), Some(&bounded::DEFAULT_LIMITS.bounds(Instant::now())));
}

fn libraries() -> Result<&'static Path, NotStarted> {
    find().ok_or_else(|| {
        NotStarted::Toolchain(format!(
            "the Lean toolchain {0}, whose shared libraries the programs of Flowtract use, is not installed (looked for among the toolchains of elan and for a `lean` of this version on PATH). Install it once with `elan toolchain install {0}`; `lake build` in a Lean project whose file lean-toolchain names it installs it too",
            toolchain_name()
        ))
    })
}

/// Starts a Lean program of Flowtract with the shared libraries of the toolchain.
pub(crate) fn spawn(cmd: &mut Command) -> Result<Child, NotStarted> {
    let dir = libraries()?;
    name_libraries(cmd, dir)?;
    Ok(with_directory(Some(dir), || cmd.spawn())?)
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
            dir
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
        assert_eq!(find(Some("elan"), &["own/bin"]), Some(good.clone()), "the toolchains of elan come first");
        assert_eq!(find(Some("wrong"), &[]), None, "another version under the name");
        assert_eq!(find(Some("partial"), &[]), None, "no shared library");
        assert_eq!(find(Some("none"), &["elan/bin"]), Some(good), "the launcher of elan on PATH");
        assert_eq!(find(None, &["other/bin", "own/bin"]), Some(own), "a toolchain on PATH, another version before it");
        assert_eq!(find(None, &["other/bin"]), None);
        assert_eq!(search(name, Some(PathBuf::from("elan")), &[PathBuf::from("."), PathBuf::new()]), None, "relative places are not looked at");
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
