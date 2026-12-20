//! The packages at a fixed revision (`"type": "git"` in `lake-manifest.json`) that lie in the packages directory of
//! a Lean project, looked at before `lake` is started.
//!
//! **Why they are looked at before `lake` is started.** For such a package lake runs `git` in the directory of the
//! package. `git` does not accept a `.git` directory without `HEAD`, `objects` or `refs` (an empty `refs` is
//! lost when a tool removes empty directories) and goes on to the directories above, where in the recommended
//! layout the repository of the user is: lake 4.36 then gave that repository another remote, fetched into it and
//! checked a commit of the package out over the files of the user (reproduced). And of a sound checkout at another
//! revision, or of a package that is not there, lake fetches or checks out what the manifest names.
//!
//! What is done about it:
//! * every package at a fixed revision must be a repository of its own at the revision of the manifest
//!   (`fault`); otherwise the run is refused with what to do. First files are read: `.git` is a directory with
//!   `HEAD`, `objects` and `refs`, and `HEAD` names the revision. That these exist does not say where git works, so
//!   git itself is asked then, by a command that only reads (`elsewhere`): the root of the working tree and the
//!   `.git` it names from there have to be the ones of the package, compared as resolved paths;
//! * the manifest in the copy of the project names these packages by their directory (`by_path`), so that lake
//!   runs no `git` for them at all (`Lake.PackageEntry.materialize`); their compiled files are found up to date as
//!   before, since no trace of lake holds the kind of the entry;
//! * every `lake` of a run gets `GIT_CEILING_DIRECTORIES` with the packages directory, none of the variables that
//!   point `git` at a repository, and `LAKE_NO_CACHE`, by which lake downloads no compiled package (`own_only`).
//!
//! Not covered: where no `git` can be started (none on the `PATH`, or a path too long for the system), the files
//! alone decide; `lake` can start none there either. Where the caller's configuration of git changes between the question
//! and the start of `lake`, the answer is of the time of the question. And what code of the project, of a package or of a lakefile does itself when it is run.

use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use flowtract_core::value::Value;

use crate::bounded::{self, Ended};

/// The variables that name a repository, or a part of one, to `git` whatever its directory is (a hook of `git` sets
/// some of them for the programs it starts).
const GIT_PLACES: [&str; 6] = ["GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES"];

/// The environment in which `lake` is started: `packages` is the packages directory of the project (resolved).
pub(crate) fn own_only(cmd: &mut Command, packages: Option<&Path>) {
    for name in GIT_PLACES {
        cmd.env_remove(name);
    }
    cmd.env("LAKE_NO_CACHE", "true");
    if let Some(dir) = packages {
        // (without the `\\?\` of a resolved path on Windows, which git does not read)
        let own = PathBuf::from(crate::shown(dir));
        let given = std::env::var_os("GIT_CEILING_DIRECTORIES").unwrap_or_default();
        let all = std::env::join_paths(std::iter::once(own.clone()).chain(std::env::split_paths(&given).filter(|p| !p.as_os_str().is_empty())));
        // a directory with the separator of such a list in its name cannot be named in it
        cmd.env("GIT_CEILING_DIRECTORIES", all.unwrap_or_else(|_| OsString::from(own)));
    }
}

/// The name of a package of the manifest, as the directory of the package has it.
pub(crate) fn name_of(package: &Value) -> String {
    package.get("name").and_then(Value::str).unwrap_or("").chars().filter(|c| !matches!(c, '\u{ab}' | '\u{bb}')).collect()
}

/// The entry of the manifest for a package at a fixed revision, as one for the package in the directory `dir`.
pub(crate) fn by_path(package: &Value, dir: &str) -> Value {
    let Value::Obj(fields) = package else { return package.clone() };
    let sub = package.get("subDir").and_then(Value::str).map(|s| format!("{}/{}", dir, s));
    let mut kept: Vec<(String, Value)> = fields.iter().filter(|(k, _)| !matches!(k.as_str(), "type" | "url" | "rev" | "inputRev" | "subDir")).cloned().collect();
    kept.push(("type".into(), Value::s("path")));
    kept.push(("dir".into(), Value::s(sub.as_deref().unwrap_or(dir))));
    Value::Obj(kept)
}

/// Why the directory `dir` is not the package at the revision `rev`, and what to do.
pub(crate) fn fault(dir: &Path, rev: &str) -> Option<(String, &'static str)> {
    if !dir.is_dir() {
        return Some(("the package is not there".into(), "run `lake build` in the project once: lake fetches the packages the manifest names and builds them (for Mathlib run `lake exe cache get` before it). Flowtract fetches no package"));
    }
    const DAMAGED: &str = "remove the whole directory of this package (keep a copy if you changed something in it), and only then run `lake build` in the project: lake fetches the package again. Do not run lake or git before the directory is removed: they would work on a repository in a directory above it, which can be yours";
    let git = dir.join(".git");
    if !git.is_dir() {
        return Some(("it has no directory .git, so it is not a repository of its own".into(), DAMAGED));
    }
    let missing: Vec<&str> = ["HEAD", "objects", "refs"].into_iter().filter(|part| if *part == "HEAD" { !git.join(part).is_file() } else { !git.join(part).is_dir() }).collect();
    if !missing.is_empty() {
        return Some((format!("its directory .git has no {}, and git does not accept it as a repository", missing.join(" and no ")), DAMAGED));
    }
    match head(&git) {
        None => Some(("the revision it is at cannot be read from its directory .git".into(), DAMAGED)),
        Some(at) if at != rev => Some((format!("it is at the revision {}, and the manifest names {}", at, rev), "run `lake build` in the project once: lake checks out the revision the manifest names (changes you made in the package directory can be lost), or `lake update` if the manifest is not the one you want")),
        Some(_) => elsewhere(dir),
    }
}

/// Where `git`, started in the package directory `dir`, works on something else than the package: the root and the
/// `.git` it answers are compared with those of the package, both resolved (links, letter case, separators). It
/// catches what the files do not show: `core.worktree` of the package, a format git does not know, an owner git
/// does not trust. `rev-parse` reads only; the ceiling keeps it from the directories above.
fn elsewhere(dir: &Path) -> Option<(String, &'static str)> {
    const REMEDY: &str = "look at the directory .git of this package and at your configuration of git (core.worktree, safe.directory); if you did not set it up so on purpose, remove the whole directory of the package and only then run `lake build` in the project: lake fetches the package again";
    let own = dir.canonicalize().ok()?;
    let mut cmd = Command::new("git");
    cmd.current_dir(crate::shown(&own)).args(["rev-parse", "--show-toplevel", "--absolute-git-dir"]);
    own_only(&mut cmd, own.parent());
    match bounded::run(cmd, Vec::new(), None) {
        Err(_) => None,
        Ok(Ended::Exited { status, stdout, .. }) if status.success() => {
            let text = String::from_utf8_lossy(&stdout).into_owned();
            let at: Vec<Option<PathBuf>> = text.lines().map(|l| Path::new(l).canonicalize().ok()).collect();
            let expected = [Some(own.clone()), own.join(".git").canonicalize().ok()];
            (at != expected).then(|| ("git, started in it, works on another place: the root of the working tree, or the .git, that git names there is not the one of the package".into(), REMEDY))
        }
        Ok(Ended::Exited { .. }) => Some(("git does not work on it as a repository of its own (`git rev-parse --show-toplevel` in the directory of the package says why)".into(), REMEDY)),
        Ok(Ended::Stopped(_)) => Some(("git did not answer which repository it works on there".into(), REMEDY)),
    }
}

/// The commit `HEAD` of a repository names: itself, or through a branch.
fn head(git: &Path) -> Option<String> {
    let commit = |s: &str| Some(s.trim().to_string()).filter(|s| matches!(s.len(), 40 | 64) && s.bytes().all(|b| b.is_ascii_hexdigit()));
    let text = fs::read_to_string(git.join("HEAD")).ok()?;
    let Some(branch) = text.strip_prefix("ref:").map(str::trim) else { return commit(&text) };
    if !branch.starts_with("refs/") || branch.split('/').any(|part| part.is_empty() || part == "..") {
        return None;
    }
    if let Ok(loose) = fs::read_to_string(git.join(branch)) {
        return commit(&loose);
    }
    fs::read_to_string(git.join("packed-refs")).ok()?.lines().find_map(|l| l.split_once(' ').filter(|(_, name)| name.trim() == branch).and_then(|(c, _)| commit(c)))
}

/// Whether the remote `origin` of the package in `dir` is written as `url`. Where it is not, `lake` writes the one of
/// the manifest into the package, also when it has nothing to fetch.
pub(crate) fn has_remote(dir: &Path, url: &str) -> bool {
    let config = fs::read_to_string(dir.join(".git").join("config")).unwrap_or_default();
    let mut inside = false;
    let urls: Vec<String> = config
        .lines()
        .map(str::trim)
        .filter_map(|l| {
            if l.starts_with('[') {
                inside = l == "[remote \"origin\"]";
                return None;
            }
            let (key, value) = l.split_once('=')?;
            (inside && key.trim() == "url").then(|| value.trim().trim_matches('"').replace("\\\\", "\\"))
        })
        .collect();
    urls.len() == 1 && urls[0] == url
}

#[cfg(test)]
mod tests {
    use super::*;

    // Reading the files of a repository is program code of the shell, and no proof covers it.
    #[test]
    fn a_package_is_a_repository_of_its_own_at_the_revision() {
        let root = std::env::temp_dir().join(format!("flowtract-packages-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let (dir, git) = (root.join("p"), root.join("p/.git"));
        let (one, two) = ("1".repeat(40), "2".repeat(40));
        assert!(fault(&dir, &one).unwrap().0.contains("not there"));
        fs::create_dir_all(&dir).unwrap();
        assert!(fault(&dir, &one).unwrap().0.contains("no directory .git"));
        fs::create_dir_all(git.join("objects")).unwrap();
        fs::write(git.join("HEAD"), format!("{}\n", one)).unwrap();
        assert!(fault(&dir, &one).unwrap().0.contains("has no refs"));
        fs::create_dir_all(git.join("refs/heads")).unwrap();
        assert!(fault(&dir, &one).is_none());
        assert!(fault(&dir, &two).unwrap().0.contains("is at the revision"));
        // on a branch: packed, then loose
        fs::write(git.join("HEAD"), "ref: refs/heads/b\n").unwrap();
        assert!(fault(&dir, &one).unwrap().0.contains("cannot be read"));
        fs::write(git.join("packed-refs"), format!("# pack-refs\n{} refs/heads/b\n", one)).unwrap();
        assert!(fault(&dir, &one).is_none());
        fs::write(git.join("refs/heads/b"), format!("{}\n", two)).unwrap();
        assert!(fault(&dir, &two).is_none());
        fs::write(git.join("config"), "[core]\n\turl = no\n[remote \"origin\"]\n\turl = https://example.invalid/p\n\tfetch = x\n").unwrap();
        assert!(has_remote(&dir, "https://example.invalid/p") && !has_remote(&dir, "https://example.invalid/q"));
        // sound files, and git works on another directory all the same
        if Command::new("git").arg("--version").output().is_ok() {
            fs::create_dir_all(root.join("other")).unwrap();
            fs::write(git.join("config"), "[core]\n\trepositoryformatversion = 0\n\tworktree = ../../other\n").unwrap();
            assert!(fault(&dir, &two).unwrap().0.contains("another place"));
        }
        fs::remove_dir_all(&root).unwrap();
    }
}
