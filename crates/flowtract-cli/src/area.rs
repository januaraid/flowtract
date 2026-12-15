//! The build area of Flowtract inside a Lean project: `<project>/.flowtract`.
//!
//! `verify`, `check` and `instruct` have `lake` build the Lean project of the user. They do not build into
//! the build directory of the user (`<project>/.lake/build`, which they neither read, change nor remove)
//! but into a directory of Flowtract's own:
//!
//! * `.flowtract/lakefile.toml` — a copy of the `lakefile.toml` of the project in which the build directory
//!   of the package is the directory of the run and the other output directories of the package are lake's
//!   defaults inside it (`generated_lakefile`). `lake` is started with `-f .flowtract/lakefile.toml` in the
//!   project directory; the package directory, the sources, the manifest and the packages the project
//!   requires stay those of the project;
//! * `.flowtract/build` — removed with everything in it and made again at the start of every run
//!   (`Area::begin`), with two new, empty directories in it: the directory of the run, into which `lake`
//!   builds the project's own modules (`Area::run`), and the directory `lake` is given as its artifact cache
//!   (`Area::cache`). The packages the project requires are built, or taken as they are, in their own
//!   directories, as `lake` does for every build of the project;
//! * `.flowtract/lock` — an empty file on which a run holds an exclusive lock of the operating system from
//!   before it looks at the area until it ends (`Area::open`). `lake` itself has no lock: two builds into one
//!   directory at the same time both end with 0. A second run waits. The lock ends with the process that
//!   holds it, also when that process is killed.
//!
//! **Nothing an earlier run compiled of the project's own modules is used again.** `lake` decides from its
//! trace files whether a compiled file is up to date. It does not look into a compiled file its trace calls
//! up to date, so a compiled file that was put into its build directory, or changed there, is used; and its
//! traces follow the text of a source and what the source imports, not a file the source reads while it is
//! elaborated (`include_str`, a macro or an elaborator that reads a file), so a specification that reads
//! such a file is not compiled again when that file changes. Until the review R8 an area that was, byte for
//! byte, what a run had left was used again (a record of hashes, the "seal"): that closed the first and not
//! the second, and a changed file of that kind was judged by the stale compilation. So every run compiles
//! the project's own modules from the sources as they are. The compiled modules of the packages the project
//! requires are still used as `lake` finds them (a stated trust boundary of the reports).
//!
//! **Why the directory of a run has a name of its own.** A run that is killed can leave a compiler running
//! (on Linux and macOS, when this program itself is killed: `bounded`), and the lock ends with the killed
//! process. Such a compiler writes its output later, into the directory its `lake` was given. The next run
//! removes `.flowtract/build` and builds into a directory with another name (the process id and the time, a
//! name that must not exist when it is made), so whatever a left-over compiler writes, or makes again, is in
//! a directory no later run reads, and the run after that removes it.
//!
//! What this does not cover: a program that writes into the directory of the run while the run holds the
//! lock (the lock is one between runs of Flowtract, not against other programs).
//!
//! Only `.flowtract/build` is ever removed, and only when `.flowtract` and `.flowtract/build` are real
//! directories inside the project (not links, junctions or files): otherwise the run ends and nothing is
//! removed.

use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

/// The name of the area inside the project directory.
pub(crate) const AREA: &str = ".flowtract";
/// The build directory of the area (relative to the project), in which the directory of a run is made.
pub(crate) const BUILD_DIR: &str = ".flowtract/build";
/// The keys of the root table of a `lakefile.toml` that name where the package is built (Lake 4.36,
/// `Lake.PackageConfig`: the build directory, and inside it the directories of the compiled modules, of the
/// native libraries, of the executables and of the intermediate C files). The generated lakefile sets the
/// first and leaves the others at lake's defaults, whatever the lakefile of the project says.
pub(crate) const OUTPUT_KEYS: [&str; 5] = ["buildDir", "leanLibDir", "nativeLibDir", "binDir", "irDir"];

/// Why the area cannot be used.
pub(crate) enum Fault {
    /// The cause lies in what the project is (unusable input).
    Input(String),
    /// A failure of the processing.
    Failed(String),
}

fn real_directory(place: &Path) -> Option<bool> {
    match fs::symlink_metadata(place) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(_) => Some(false),
        Ok(m) => Some(m.is_dir() && !m.file_type().is_symlink() && place.canonicalize().ok().as_deref() == Some(place)),
    }
}

fn walk(at: &Path, rel: &str, files: &mut Vec<String>) -> Option<()> {
    for entry in fs::read_dir(at).ok()? {
        let entry = entry.ok()?;
        let name = entry.file_name().into_string().ok()?;
        let path = entry.path();
        let kind = fs::symlink_metadata(&path).ok()?;
        let rel = if rel.is_empty() { name } else { format!("{}/{}", rel, name) };
        if kind.file_type().is_symlink() {
            return None;
        } else if kind.is_dir() {
            // a junction is a directory that resolves to another place
            if path.canonicalize().ok().as_ref() != Some(&path) {
                return None;
            }
            walk(&path, &rel, files)?;
        } else if kind.is_file() {
            files.push(rel);
        } else {
            return None;
        }
    }
    Some(())
}

/// The files of the tree at `root` (resolved), as paths relative to it with `/`. `None`: the tree has
/// something that is neither a regular file nor a real directory, or cannot be read.
pub(crate) fn files_of(root: &Path) -> Option<Vec<String>> {
    let mut files = Vec::new();
    walk(root, "", &mut files)?;
    files.sort();
    Some(files)
}

/// Removes a directory tree, also files that are read-only (lake's artifact cache, switched on by a
/// lakefile, leaves such files), trying again a few times: a compiler an interrupted run left behind may
/// write into the tree while it is removed.
fn remove_tree(root: &Path) -> std::io::Result<()> {
    fn writable(at: &Path) {
        let Ok(entries) = fs::read_dir(at) else { return };
        for entry in entries.flatten() {
            let path = entry.path();
            let Ok(kind) = fs::symlink_metadata(&path) else { continue };
            // never through a link or a junction: only what is really inside the tree
            if kind.is_dir() && !kind.file_type().is_symlink() && path.canonicalize().ok().as_ref() == Some(&path) {
                writable(&path);
            } else if kind.is_file() && kind.permissions().readonly() {
                let mut permissions = kind.permissions();
                #[allow(clippy::permissions_set_readonly_false)]
                permissions.set_readonly(false);
                let _ = fs::set_permissions(&path, permissions);
            }
        }
    }
    let mut last = Ok(());
    for attempt in 0..5 {
        match fs::remove_dir_all(root) {
            Ok(()) => return Ok(()),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(e) => last = Err(e),
        }
        if attempt == 0 {
            writable(root);
        }
        std::thread::sleep(Duration::from_millis(200));
    }
    last
}

/// The area of one project, locked by this run.
pub(crate) struct Area {
    /// `<project>/.flowtract`, resolved.
    pub(crate) dir: PathBuf,
    /// `<project>/.flowtract/build`.
    build: PathBuf,
    /// The directory of this run inside `build`, into which `lake` builds (set by `begin`).
    pub(crate) run: PathBuf,
    /// The directory inside `build` that `lake` is given as its artifact cache (set by `begin`).
    pub(crate) cache: PathBuf,
    /// The lock; released when this value is dropped or the process ends.
    _lock: fs::File,
}

impl Area {
    /// Creates the area if it is not there, checks that it is a directory of its own inside the project
    /// `project` (resolved) and takes the lock, waiting while another run holds it. `shown`: the project as
    /// the caller typed it.
    pub(crate) fn open(project: &Path, shown: &str) -> Result<Area, Fault> {
        let dir = project.join(AREA);
        let build = dir.join("build");
        let not_own = |name: &str| {
            Fault::Input(format!(
                "{} in the Lean project {} is not a directory or file of its own inside the project (it is a link, a junction or of another kind, or it resolves to another place): Flowtract builds the project into its own build area {}, of which it removes the directory {} at the start of every run, and it removes and writes nothing that is not really inside the project; nothing was removed, built or verified",
                name, shown, AREA, BUILD_DIR
            ))
        };
        match real_directory(&dir) {
            // another run may make it at the same moment: that it is there afterwards is what counts
            None => match fs::create_dir(&dir) {
                Err(e) if e.kind() != std::io::ErrorKind::AlreadyExists => {
                    return Err(Fault::Failed(format!("the build area {} could not be created in the Lean project {} ({}): nothing was built and nothing was verified", AREA, shown, e)));
                }
                _ => {}
            },
            Some(true) => {}
            Some(false) => return Err(not_own(AREA)),
        }
        // created just now or found: it must be a directory of its own in either case
        if real_directory(&dir) != Some(true) {
            return Err(not_own(AREA));
        }
        if real_directory(&build) == Some(false) {
            return Err(not_own(BUILD_DIR));
        }
        // the two files of Flowtract's own: regular files of the area, or not there yet
        for name in ["lock", "lakefile.toml"] {
            if fs::symlink_metadata(dir.join(name)).is_ok_and(|m| !m.is_file()) {
                return Err(not_own(&format!("{}/{}", AREA, name)));
            }
        }
        let lock_file = dir.join("lock");
        let lock = fs::OpenOptions::new().create(true).truncate(false).write(true).open(&lock_file).map_err(|e| Fault::Failed(format!("the lock file of the build area {} of the Lean project {} could not be opened ({}): nothing was built and nothing was verified", AREA, shown, e)))?;
        let mut waiting = false;
        loop {
            match lock.try_lock() {
                Ok(()) => break,
                Err(fs::TryLockError::WouldBlock) => {
                    if !waiting {
                        waiting = true;
                        eprintln!("waiting: another run of Flowtract holds the lock of the build area {} of the Lean project {}; this run goes on when that run has ended (the time limit of this run goes on counting)", AREA, shown);
                    }
                    std::thread::sleep(Duration::from_millis(100));
                }
                Err(fs::TryLockError::Error(e)) => {
                    return Err(Fault::Failed(format!("the build area {} of the Lean project {} could not be locked ({}): nothing was built and nothing was verified", AREA, shown, e)));
                }
            }
        }
        Ok(Area { run: build.clone(), cache: build.clone(), dir, build, _lock: lock })
    }

    /// The generated lakefile of the area.
    pub(crate) fn lakefile(&self) -> PathBuf {
        self.dir.join("lakefile.toml")
    }

    /// The directory of the run as the generated lakefile names it: relative to the project, with `/`.
    pub(crate) fn run_name(&self) -> String {
        format!("{}/{}", BUILD_DIR, self.run.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default())
    }

    /// The start of a run, under the lock: `.flowtract/build` is removed with everything in it and made
    /// again with the directory of this run and the directory of lake's artifact cache in it, both new and
    /// empty, and the lakefile `lakefile(<directory of the run>)` is written.
    pub(crate) fn begin(&mut self, lakefile: impl FnOnce(&str) -> String, shown: &str) -> Result<(), Fault> {
        let failed = |what: &str, e: std::io::Error| Fault::Failed(format!("{} of the build area {} of the Lean project {} ({}): is another program using the files? Nothing was verified", what, AREA, shown, e));
        match real_directory(&self.build) {
            None => {}
            Some(true) => remove_tree(&self.build).map_err(|e| failed("the build directory could not be removed", e))?,
            Some(false) => return Err(Fault::Input(format!("{} in the Lean project {} is not a directory of its own inside the project: nothing was removed, built or verified", BUILD_DIR, shown))),
        }
        fs::create_dir(&self.build).map_err(|e| failed("the build directory could not be made", e))?;
        // names no directory of an earlier run had: the process id and the time. `create_dir` fails if
        // something is there, so both directories are new and empty.
        let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let name = format!("{:x}-{:x}", stamp, std::process::id());
        self.run = self.build.join(format!("r{}", name));
        self.cache = self.build.join(format!("c{}", name));
        for made in [&self.run, &self.cache] {
            fs::create_dir(made).map_err(|e| failed("a directory of the run could not be made in the build directory", e))?;
        }
        if fs::symlink_metadata(self.lakefile()).is_ok_and(|m| !m.is_file()) {
            return Err(Fault::Input(format!("{}/lakefile.toml in the Lean project {} is not a file of its own inside the project: nothing was built or verified", AREA, shown)));
        }
        fs::write(self.lakefile(), lakefile(&self.run_name())).map_err(|e| failed("the generated lakefile could not be written", e))?;
        Ok(())
    }
}

/// Skips one TOML value that begins at `at`; the answer is the index after it (at the end of the line or
/// of the text). Brackets and braces are matched, strings and comments are skipped.
fn skip_value(s: &[char], mut at: usize) -> Option<usize> {
    let mut depth = 0usize;
    while at < s.len() {
        match s[at] {
            '"' | '\'' => at = skip_string(s, at)?,
            '#' => {
                while at < s.len() && s[at] != '\n' {
                    at += 1;
                }
            }
            '[' | '{' => {
                depth += 1;
                at += 1;
            }
            ']' | '}' => {
                depth = depth.checked_sub(1)?;
                at += 1;
            }
            '\n' if depth == 0 => return Some(at),
            _ => at += 1,
        }
    }
    (depth == 0).then_some(at)
}

/// Skips the string that begins at `at` (basic or literal, one line or several).
fn skip_string(s: &[char], at: usize) -> Option<usize> {
    let quote = s[at];
    let long = s.len() >= at + 3 && s[at + 1] == quote && s[at + 2] == quote;
    let mut i = at + if long { 3 } else { 1 };
    while i < s.len() {
        if quote == '"' && s[i] == '\\' {
            i += 2;
        } else if long && s[i] == quote && s.len() >= i + 3 && s[i + 1] == quote && s[i + 2] == quote {
            // up to two more quotes may belong to the content
            let mut end = i + 3;
            while end < s.len() && s[end] == quote && end < i + 5 {
                end += 1;
            }
            return Some(end);
        } else if !long && s[i] == quote {
            return Some(i + 1);
        } else if !long && s[i] == '\n' {
            return None;
        } else {
            i += 1;
        }
    }
    None
}

/// The text of a key written as a basic string (`raw`: what is between the quotes), with its escapes
/// resolved, so that a key written with an escape is the key it spells. `None`: an escape TOML does not have.
fn unescaped(raw: &[char]) -> Option<String> {
    let mut out = String::new();
    let mut i = 0;
    while i < raw.len() {
        if raw[i] != '\\' {
            out.push(raw[i]);
            i += 1;
            continue;
        }
        let code = |digits: usize| -> Option<char> {
            let hex: String = raw.get(i + 2..i + 2 + digits)?.iter().collect();
            char::from_u32(u32::from_str_radix(&hex, 16).ok()?)
        };
        let (c, used) = match raw.get(i + 1)? {
            'b' => ('\u{8}', 2),
            't' => ('\t', 2),
            'n' => ('\n', 2),
            'f' => ('\u{c}', 2),
            'r' => ('\r', 2),
            'e' => ('\u{1b}', 2),
            '"' => ('"', 2),
            '\\' => ('\\', 2),
            'x' => (code(2)?, 4),
            'u' => (code(4)?, 6),
            'U' => (code(8)?, 10),
            _ => return None,
        };
        out.push(c);
        i += used;
    }
    Some(out)
}

/// **The lakefile of the area**: the text `user` of the `lakefile.toml` of the project with the key
/// `buildDir` of the package set to `build` and the other keys of `OUTPUT_KEYS` taken out (lake's defaults
/// inside the build directory apply), so that nothing the package builds is written outside `build`,
/// whatever the lakefile of the project names. The keys are keys of the root table, which ends at the first
/// table header: a line with one of them is taken out (a key may be given once, and a key written as a
/// string with escapes is the key it spells), and the new line is put first. Everything else is kept as it
/// is. `None`: the text cannot be read far enough to find the keys of the root table (a string or a bracket
/// that does not end, an escape TOML does not have).
pub(crate) fn generated_lakefile(user: &str, build: &str) -> Option<String> {
    let s: Vec<char> = user.chars().collect();
    let mut out = format!("buildDir = \"{}\"\n", build);
    let mut at = 0;
    let mut kept_from = 0;
    let push = |out: &mut String, a: usize, b: usize| out.extend(&s[a..b]);
    loop {
        while at < s.len() && s[at].is_whitespace() {
            at += 1;
        }
        if at >= s.len() || s[at] == '[' {
            break;
        }
        if s[at] == '#' {
            while at < s.len() && s[at] != '\n' {
                at += 1;
            }
            continue;
        }
        // a key (bare, quoted, dotted) up to `=`
        let start = at;
        let mut key: String;
        let mut parts = 0;
        loop {
            while at < s.len() && (s[at] == ' ' || s[at] == '\t') {
                at += 1;
            }
            if at >= s.len() {
                return None;
            }
            if s[at] == '"' || s[at] == '\'' {
                let end = skip_string(&s, at)?;
                let raw = s.get(at + 1..end - 1)?;
                key = if s[at] == '"' { unescaped(raw)? } else { raw.iter().collect() };
                at = end;
            } else {
                let from = at;
                while at < s.len() && (s[at].is_ascii_alphanumeric() || s[at] == '_' || s[at] == '-') {
                    at += 1;
                }
                if at == from {
                    return None;
                }
                key = s[from..at].iter().collect();
            }
            parts += 1;
            while at < s.len() && (s[at] == ' ' || s[at] == '\t') {
                at += 1;
            }
            match s.get(at) {
                Some('.') => at += 1,
                Some('=') => {
                    at += 1;
                    break;
                }
                _ => return None,
            }
        }
        at = skip_value(&s, at)?;
        if parts == 1 && OUTPUT_KEYS.contains(&key.as_str()) {
            push(&mut out, kept_from, start);
            // the line end stays, so that the line numbers of the rest differ by the one added line only
            kept_from = at;
        }
    }
    push(&mut out, kept_from, s.len());
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    // What no proof covers: the edit of the lakefile is program code of the shell.
    #[test]
    fn lakefile_gets_the_build_directory_once() {
        let build = ".flowtract/build/r1";
        let head = format!("buildDir = \"{}\"\n", build);
        // no key of its own
        assert_eq!(generated_lakefile("name = \"p\"\n[[lean_lib]]\nname = \"P\"\n", build).unwrap(), format!("{}name = \"p\"\n[[lean_lib]]\nname = \"P\"\n", head));
        // a key of its own, in several spellings, is taken out; the same word elsewhere is kept
        for own in ["buildDir = \"out\"", "\"buildDir\"=\"out\" # x", "'buildDir' = '''a\nb'''", "buildDir = \"\"\"a\n[x]\n\"\"\"", "\"build\\u0044ir\" = \"out\"", "irDir = \"../../.lake/build/ir\"", "\"lean\\x4cibDir\" = 'mylib'"] {
            let user = format!("name = \"p\"\n{}\ntargets = [\n  [\"buildDir = 1\"], # [\n]\n[[lean_lib]]\nbuildDir = \"kept\"\n", own);
            let made = generated_lakefile(&user, build).unwrap();
            assert_eq!(made, format!("{}name = \"p\"\n\ntargets = [\n  [\"buildDir = 1\"], # [\n]\n[[lean_lib]]\nbuildDir = \"kept\"\n", head), "{}", own);
        }
        // every output directory of the package at once
        let all = "binDir = \"b\"\nnativeLibDir = \"n\"\nname = \"p\"\nleanLibDir = \"l\"\nirDir = \"i\"\nbuildDir = \"o\"\n";
        assert_eq!(generated_lakefile(all, build).unwrap(), format!("{}\n\nname = \"p\"\n\n\n\n", head));
        // a text that does not end its string or bracket, or has an escape TOML does not have in a key
        assert!(generated_lakefile("name = \"p\nx = 1\n", build).is_none());
        assert!(generated_lakefile("x = [1,\n", build).is_none());
        assert!(generated_lakefile("\"a\\qb\" = 1\n", build).is_none());
    }
}
