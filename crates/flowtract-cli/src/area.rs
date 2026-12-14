//! The build area of Flowtract inside a Lean project: `<project>/.flowtract`.
//!
//! `verify`, `check` and `instruct` have `lake` build the Lean project of the user. They do not build into
//! the build directory of the user (`<project>/.lake/build`, which they neither read, change nor remove)
//! but into a directory of Flowtract's own:
//!
//! * `.flowtract/lakefile.toml` — a copy of the `lakefile.toml` of the project in which the build directory
//!   of the package is set to `.flowtract/build` (`generated_lakefile`). `lake` is started with
//!   `-f .flowtract/lakefile.toml` in the project directory; the package directory, the sources, the manifest
//!   and the packages the project requires stay those of the project;
//! * `.flowtract/build` — what `lake` builds of the project's own modules. The packages the project requires
//!   are built, or taken as they are, in their own directories, as `lake` does for every build of the project;
//! * `.flowtract/lock` — an empty file on which a run holds an exclusive lock of the operating system from
//!   before it looks at the area until it ends (`Area::open`). `lake` itself has no lock: two builds into one
//!   directory at the same time both end with 0. A second run waits. The lock ends with the process that
//!   holds it, also when that process is killed;
//! * `.flowtract/seal` — written at the end of a run: the SHA-256 of the generated lakefile and of every file
//!   of `.flowtract/build`, with its path (`Area::seal`).
//!
//! **Why the seal.** `lake` decides from its trace files whether a compiled file is up to date, and it does
//! not look into a compiled file its trace calls up to date. A changed source is seen by it (by content, also
//! when the modification time was put back); a compiled file that was put into the directory, or changed
//! there, is not. So the area is used again only if it is, byte for byte and file for file, what a run of
//! Flowtract left: at the start of a run (`Area::begin`) the seal must be there, must be the seal of this
//! version for the lakefile generated now, and must name exactly the files that are there with the bytes they
//! have. Otherwise `.flowtract/build` is removed and everything is built from the sources. The seal is removed
//! before anything is built and written again only when the run ends in order, so a run that was killed, or
//! stopped by a resource limit, leaves an area without a seal, which the next run removes.
//!
//! What this does and does not give. A file changed or added in the area between two runs is not used. What
//! `lake` built in an earlier run is used again when `lake` calls it up to date for the sources as they are
//! now: that is the build cache, and it rests on `lake`. It is no reuse of a proof result: every run asks the
//! kernel about every theorem again, whatever was compiled when. Not covered: a program that writes into the
//! area while a run holds the lock (the lock is one between runs of Flowtract, not against other programs),
//! and whoever writes a seal of their own.
//!
//! Only `.flowtract/build` is ever removed, and only when `.flowtract` and `.flowtract/build` are real
//! directories inside the project (not links, junctions or files): otherwise the run ends and nothing is
//! removed.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use flowtract_core::read::sha256_hex;

/// The name of the area inside the project directory.
pub(crate) const AREA: &str = ".flowtract";
/// The build directory of the package as the generated lakefile names it (relative to the project).
pub(crate) const BUILD_DIR: &str = ".flowtract/build";
const SEAL_HEAD: &str = concat!("flowtract-build-area/1 ", env!("CARGO_PKG_VERSION"));

/// Why the area cannot be used.
pub(crate) enum Fault {
    /// The cause lies in what the project is (unusable input).
    Input(String),
    /// A failure of the processing.
    Failed(String),
}

/// The files of a directory tree: path relative to the root (with `/`) and SHA-256. `None`: the tree has
/// something that is neither a regular file nor a real directory, or cannot be read.
pub(crate) type Snapshot = BTreeMap<String, String>;

fn real_directory(place: &Path) -> Option<bool> {
    match fs::symlink_metadata(place) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(_) => Some(false),
        Ok(m) => Some(m.is_dir() && !m.file_type().is_symlink() && place.canonicalize().ok().as_deref() == Some(place)),
    }
}

fn walk(at: &Path, rel: &str, files: &mut Vec<(String, PathBuf)>) -> Option<()> {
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
            files.push((rel, path));
        } else {
            return None;
        }
    }
    Some(())
}

/// The snapshot of the tree at `root` (resolved); the empty snapshot if there is no such directory.
pub(crate) fn snapshot(root: &Path) -> Option<Snapshot> {
    if fs::symlink_metadata(root).is_err() {
        return Some(Snapshot::new());
    }
    let mut files = Vec::new();
    walk(root, "", &mut files)?;
    let workers = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1).clamp(1, 8);
    let size = files.len().div_ceil(workers).max(1);
    let hashed: Vec<Option<(String, String)>> = std::thread::scope(|scope| {
        let started: Vec<_> = files.chunks(size).map(|part| scope.spawn(move || part.iter().map(|(rel, f)| fs::read(f).ok().map(|b| (rel.clone(), sha256_hex(&b)))).collect::<Vec<_>>())).collect();
        started.into_iter().flat_map(|t| t.join().unwrap_or_else(|_| vec![None])).collect()
    });
    hashed.into_iter().collect::<Option<Vec<_>>>().map(|v| v.into_iter().collect())
}

/// The area of one project, locked by this run.
pub(crate) struct Area {
    /// `<project>/.flowtract`, resolved.
    pub(crate) dir: PathBuf,
    /// `<project>/.flowtract/build`.
    pub(crate) build: PathBuf,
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
                "{} in the Lean project {} is not a directory of its own inside the project (it is a link, a junction or a file, or it resolves to another place): Flowtract builds the project into its own build area {}, of which it removes the directory {} when the area cannot be used again, and it removes nothing that is not really inside the project; nothing was removed, built or verified",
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
        let lock_file = dir.join("lock");
        if fs::symlink_metadata(&lock_file).is_ok_and(|m| !m.is_file()) {
            return Err(not_own(".flowtract/lock"));
        }
        let lock = fs::OpenOptions::new().create(true).truncate(false).write(true).open(&lock_file).map_err(|e| Fault::Failed(format!("the lock file of the build area {} of the Lean project {} could not be opened ({}): nothing was built and nothing was verified", AREA, shown, e)))?;
        loop {
            match lock.try_lock() {
                Ok(()) => break,
                Err(fs::TryLockError::WouldBlock) => std::thread::sleep(Duration::from_millis(100)),
                Err(fs::TryLockError::Error(e)) => {
                    return Err(Fault::Failed(format!("the build area {} of the Lean project {} could not be locked ({}): nothing was built and nothing was verified", AREA, shown, e)));
                }
            }
        }
        Ok(Area { dir, build, _lock: lock })
    }

    /// The generated lakefile of the area.
    pub(crate) fn lakefile(&self) -> PathBuf {
        self.dir.join("lakefile.toml")
    }

    fn seal_file(&self) -> PathBuf {
        self.dir.join("seal")
    }

    fn sealed(&self, lakefile: &str) -> Option<Snapshot> {
        let text = fs::read_to_string(self.seal_file()).ok()?;
        let mut lines = text.lines();
        if lines.next()? != SEAL_HEAD || lines.next()? != format!("lakefile {}", sha256_hex(lakefile.as_bytes())) {
            return None;
        }
        if fs::read(self.lakefile()).ok()? != lakefile.as_bytes() {
            return None;
        }
        let mut stated = Snapshot::new();
        for line in lines {
            let (hash, path) = line.split_once("  ")?;
            stated.insert(path.to_string(), hash.to_string());
        }
        (snapshot(&self.build)? == stated).then_some(stated)
    }

    /// The start of a run. If the area is what a run of Flowtract left for the lakefile `lakefile` (the
    /// text generated now), it is kept, and the answer is the snapshot of `.flowtract/build`; otherwise
    /// `.flowtract/build` is removed and the answer is the empty snapshot. In both cases the seal is removed
    /// and the generated lakefile is written.
    pub(crate) fn begin(&self, lakefile: &str, shown: &str) -> Result<Snapshot, Fault> {
        let failed = |what: &str, e: std::io::Error| Fault::Failed(format!("{} of the build area {} of the Lean project {} ({}): is another program using the files? Nothing was verified", what, AREA, shown, e));
        let kept = self.sealed(lakefile);
        match fs::remove_file(self.seal_file()) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(failed("the seal could not be removed", e)),
            _ => {}
        }
        if kept.is_none() {
            match real_directory(&self.build) {
                None => {}
                Some(true) => fs::remove_dir_all(&self.build).map_err(|e| failed("the build directory could not be removed", e))?,
                Some(false) => return Err(Fault::Input(format!("{} in the Lean project {} is not a directory of its own inside the project: nothing was removed, built or verified", BUILD_DIR, shown))),
            }
        }
        fs::write(self.lakefile(), lakefile).map_err(|e| failed("the generated lakefile could not be written", e))?;
        Ok(kept.unwrap_or_default())
    }

    /// The end of a run in order: the seal of the area as it is now, for the lakefile `lakefile`. If
    /// `before` is given (the snapshot after the first phase of the build), the seal is written only if
    /// every file of it is still there with the same bytes. Nothing is reported: an area without a seal is
    /// built again by the next run.
    pub(crate) fn seal(&self, lakefile: &str, before: Option<&Snapshot>) {
        let Some(now) = snapshot(&self.build) else { return };
        if before.is_some_and(|b| b.iter().any(|(path, hash)| now.get(path) != Some(hash))) {
            return;
        }
        let mut text = format!("{}\nlakefile {}\n", SEAL_HEAD, sha256_hex(lakefile.as_bytes()));
        for (path, hash) in &now {
            text.push_str(&format!("{}  {}\n", hash, path));
        }
        let beside = self.dir.join(format!("seal.{}.new", std::process::id()));
        if fs::write(&beside, text).and_then(|_| fs::rename(&beside, self.seal_file())).is_err() {
            let _ = fs::remove_file(&beside);
        }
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

/// **The lakefile of the area**: the text `user` of the `lakefile.toml` of the project with the key
/// `buildDir` of the package set to `BUILD_DIR`. The key is a key of the root table, which ends at the first
/// table header: a line `buildDir = …` of the root table is taken out (a key may be given once), and the new
/// line is put first. Everything else is kept as it is. `None`: the text cannot be read far enough to
/// find the keys of the root table (a string or a bracket that does not end).
pub(crate) fn generated_lakefile(user: &str) -> Option<String> {
    let s: Vec<char> = user.chars().collect();
    let mut out = format!("buildDir = \"{}\"\n", BUILD_DIR);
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
                key = s[at + 1..end - 1].iter().collect();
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
        if parts == 1 && key == "buildDir" {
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
        let head = format!("buildDir = \"{}\"\n", BUILD_DIR);
        // no key of its own
        assert_eq!(generated_lakefile("name = \"p\"\n[[lean_lib]]\nname = \"P\"\n").unwrap(), format!("{}name = \"p\"\n[[lean_lib]]\nname = \"P\"\n", head));
        // a key of its own, in several spellings, is taken out; the same word elsewhere is kept
        for own in ["buildDir = \"out\"", "\"buildDir\"=\"out\" # x", "'buildDir' = '''a\nb'''", "buildDir = \"\"\"a\n[x]\n\"\"\""] {
            let user = format!("name = \"p\"\n{}\ntargets = [\n  [\"buildDir = 1\"], # [\n]\n[[lean_lib]]\nbuildDir = \"kept\"\n", own);
            let made = generated_lakefile(&user).unwrap();
            assert_eq!(made, format!("{}name = \"p\"\n\ntargets = [\n  [\"buildDir = 1\"], # [\n]\n[[lean_lib]]\nbuildDir = \"kept\"\n", head), "{}", own);
        }
        // a text that does not end its string or bracket
        assert!(generated_lakefile("name = \"p\nx = 1\n").is_none());
        assert!(generated_lakefile("x = [1,\n").is_none());
    }
}
