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
//!    to, and the toolchain this `lean` itself lies in;
//! 3. Flowtract's own place, where `flowtract setup` puts one (`own_place`).
//!
//! A directory fits if its `include/lean/version.h` states the version and it has the shared library. Nothing
//! is started and nothing is fetched for the search. If no directory fits, the program is not started, and the
//! message names `flowtract setup` and says how to install the toolchain by hand (exit code 5, a problem of the
//! environment). `flowtract setup` (`crate::provision`) is the only operation that has it fetched.
//!
//! **The `lake` of this toolchain** (`own_lake`) is started, instead of the one on `PATH`, where the toolchain is
//! Flowtract's own or `PATH` has no `lake` (`lake_for_build`), and always where `docs --results` needs the answer
//! of `lake`: it is never the launcher of elan, and it is not started if the project names another toolchain.
//! `docs` names the toolchain to the programs it starts as `LEAN_SYSROOT` (`as_sysroot`), so that they do not ask
//! a `lean` for it, which could make elan fetch the toolchain the project names.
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

use crate::bounded;

/// The toolchain the Lean programs of this version are built with, as a `lean-toolchain` file names it.
const TOOLCHAIN_FILE: &str = include_str!("../../../formal/lean-toolchain");

pub(crate) fn toolchain_name() -> &'static str {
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

/// The name elan gives the directory of a toolchain, and the name of the directory in Flowtract's own place.
fn directory_of(name: &str) -> String {
    name.replace('/', "--").replace(':', "---")
}

/// The search of the head comment. `own`: Flowtract's own place for it.
fn search(name: &str, elan_home: Option<PathBuf>, path: &[PathBuf], own: Option<PathBuf>) -> Found {
    let version = name.rsplit_once(":v").map_or(name, |(_, v)| v);
    let directory = directory_of(name);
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
    places.extend(own);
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

/// The directory of Flowtract's own files for the user, where `flowtract setup` puts the toolchain: the
/// environment variable `FLOWTRACT_HOME`, otherwise `.local/share/flowtract` in the home directory, on every system (not
/// the local application data of Windows: a program from a packaged application writes there into a copy that
/// other programs do not see). The install scripts use the same directory. `Err`: why there is none.
pub(crate) fn flowtract_home() -> Result<PathBuf, String> {
    let set = |name: &str| std::env::var_os(name).filter(|v| !v.is_empty()).map(PathBuf::from);
    if let Some(home) = set("FLOWTRACT_HOME") {
        return if home.is_absolute() { Ok(home) } else { Err("the environment variable FLOWTRACT_HOME does not name an absolute path".into()) };
    }
    let base = std::env::home_dir().map(|h| h.join(".local").join("share"));
    base.filter(|b| b.is_absolute()).map(|b| b.join("flowtract")).ok_or_else(|| "the environment names no home directory of the user".into())
}

/// Where `flowtract setup` puts the toolchain.
pub(crate) fn own_place(home: &Path) -> PathBuf {
    home.join("toolchains").join(directory_of(toolchain_name()))
}

/// Are `a` and `b` the same directory (also when one is reached by another name)?
pub(crate) fn same_place(a: &Path, b: &Path) -> bool {
    a == b || a.canonicalize().is_ok_and(|a| b.canonicalize().is_ok_and(|b| a == b))
}

/// Do the `lean` and the `lake` in the toolchain itself start and name this version (`--version`)? The search
/// (head comment) starts nothing; `flowtract setup` asks this before it calls a toolchain ready. `Err`: a limit of
/// the run stopped the question, so it has no answer.
pub(crate) fn starts(prefix: &Path, bounds: &bounded::Bounds) -> Result<bool, bounded::Stopped> {
    let version = toolchain_name().rsplit_once(":v").map_or(toolchain_name(), |(_, v)| v);
    for name in ["lean", "lake"] {
        let inside = prefix.join("bin").join(format!("{}{}", name, std::env::consts::EXE_SUFFIX));
        let mut cmd = Command::new(&inside);
        cmd.arg("--version");
        for variable in ["LEAN_SYSROOT", "LEAN_PATH", "LAKE", "LAKE_HOME", "LEAN", "LAKE_OVERRIDE_LEAN", "ELAN_TOOLCHAIN"] {
            cmd.env_remove(variable);
        }
        match bounded::run(cmd, Vec::new(), Some(bounds)).map(|ended| ended.limit_named(&[])) {
            // (its answer too: macOS hands an empty file to the shell, which ends with 0)
            Ok(bounded::Ended::Exited { status, stdout, .. }) if status.success() && String::from_utf8_lossy(&stdout).contains(version) => {}
            Ok(bounded::Ended::Stopped(limit)) => return Err(limit),
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// The program elan, and the directory it keeps this toolchain in, if there is one (whatever its state).
pub(crate) fn elan() -> (Option<PathBuf>, Option<PathBuf>) {
    let name = format!("elan{}", std::env::consts::EXE_SUFFIX);
    let home = elan_home().filter(|h| h.is_absolute());
    let program = home.iter().map(|h| h.join("bin")).chain(search_path().into_iter().filter(|d| d.is_absolute())).map(|d| d.join(&name)).find(|p| p.is_file());
    let held = home.map(|h| h.join("toolchains").join(directory_of(toolchain_name()))).filter(|d| d.symlink_metadata().is_ok());
    (program, held)
}

fn look() -> Found {
    search(toolchain_name(), elan_home(), &search_path(), flowtract_home().ok().map(|h| own_place(&h)))
}

/// The toolchain as it is found now (`flowtract setup` looks before and after it acts).
pub(crate) fn found_now() -> Option<PathBuf> {
    match look() {
        Found::Toolchain(prefix) => Some(prefix),
        _ => None,
    }
}

/// The toolchain; once found, it is not looked for again. `Err`: what is wrong and what to do.
fn toolchain() -> Result<&'static Path, String> {
    static FOUND: OnceLock<PathBuf> = OnceLock::new();
    if let Some(prefix) = FOUND.get() {
        return Ok(prefix);
    }
    match look() {
        Found::Toolchain(prefix) => Ok(FOUND.get_or_init(|| prefix)),
        Found::WithoutLibrary => Err(format!("the Lean toolchain {}, whose shared libraries the programs of Flowtract use, was found without its shared library: it is not complete. {}", toolchain_name(), again())),
        Found::Nothing => Err(format!(
            "the Lean toolchain {0}, whose shared libraries the programs of Flowtract use, is not installed (looked for among the toolchains of elan, for a `lean` of this version on PATH, and where `flowtract setup` puts it). Run `flowtract setup` once: it has the toolchain fetched and changes nothing else (`flowtract setup --plan yes` only shows what it would do). By hand, with elan (https://github.com/leanprover/elan): `elan toolchain install {0}`{1}",
            toolchain_name(),
            // (without this the place of `flowtract setup` would have been left out without a word)
            flowtract_home().err().map_or(String::new(), |e| format!(". Not looked at was the place where `flowtract setup` puts it, because {}: give FLOWTRACT_HOME an absolute path", e))
        )),
    }
}

/// How a damaged toolchain is installed again.
fn again() -> String {
    format!("Install it again: `flowtract setup`; if elan installed it: `elan toolchain uninstall {0}`, then `elan toolchain install {0}`", toolchain_name())
}

/// The last lines a program wrote, without the home directory of the user.
pub(crate) fn last_lines(said: &[u8]) -> String {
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
    toolchain().map(|prefix| library(prefix).0).map_err(NotStarted::Toolchain)
}

/// The `lake` of the toolchain itself (never the launcher of elan, which fetches what is missing), for the
/// project `dir`; it finds the `lean` of the same toolchain. `Err`: why it is not started — the toolchain is not
/// there, or `lean-toolchain` of the project names another one.
pub(crate) fn own_lake(dir: &Path) -> Result<Command, String> {
    let named = std::fs::read_to_string(dir.join("lean-toolchain")).ok().map(|t| t.trim().to_string()).filter(|t| !t.is_empty());
    if let Some(named) = named.filter(|n| n != toolchain_name()) {
        return Err(format!(
            "lean-toolchain of the project names {}, and this version of Flowtract reads compiled modules of {} only: nothing was started and nothing was fetched. Name {} there, compile the project again and verify again",
            named,
            toolchain_name(),
            toolchain_name()
        ));
    }
    let prefix = toolchain()?;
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

/// The `lake` that builds the project `dir`: the one on `PATH`, as before, except where the toolchain is
/// Flowtract's own or `PATH` has none (head comment). `Err`: as for `own_lake`.
pub(crate) fn lake_for_build(dir: &Path) -> Result<Command, String> {
    let own = flowtract_home().ok().map(|h| own_place(&h));
    let lake = format!("lake{}", std::env::consts::EXE_SUFFIX);
    match toolchain() {
        Ok(prefix) if own.is_some_and(|o| same_place(&o, prefix)) || !search_path().iter().any(|d| d.join(&lake).is_file()) => own_lake(dir),
        _ => Ok(Command::new("lake")),
    }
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

        let find = |home: Option<&str>, path: &[&str]| search(name, home.map(|h| work.join(h)), &path.iter().map(|p| work.join(p)).collect::<Vec<_>>(), None);
        assert_eq!(find(Some("elan"), &["own/bin"]), good.clone(), "the toolchains of elan come first");
        assert_eq!(find(Some("wrong"), &[]), Found::Nothing, "another version under the name");
        assert_eq!(find(Some("partial"), &[]), Found::WithoutLibrary, "no shared library");
        assert_eq!(find(Some("none"), &["elan/bin"]), good, "the launcher of elan on PATH");
        assert_eq!(find(None, &["other/bin", "own/bin"]), own.clone(), "a toolchain on PATH, another version before it");
        assert_eq!(find(Some("partial"), &["own/bin"]), own, "a complete toolchain after an incomplete one");
        assert_eq!(find(None, &["other/bin"]), Found::Nothing);
        assert_eq!(search(name, Some(work.join("partial")), &[], Some(work.join("own"))), own, "Flowtract's own place");
        assert_eq!(search(name, Some(PathBuf::from("elan")), &[PathBuf::from("."), PathBuf::new()], None), Found::Nothing, "relative places are not looked at");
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
