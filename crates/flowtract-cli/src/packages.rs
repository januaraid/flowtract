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
//!   (`faults`); otherwise the run is refused, with every package that is not named in one message, because what the
//!   user does next is done with all of them. First files are read: `.git` is a directory with `HEAD`, `objects`
//!   and `refs`. That these exist does not say where git works, so git itself is asked then, by a command that only
//!   reads (`asked`): the root of the working tree and the `.git` it names from there have to be the ones of the
//!   package, compared as resolved paths, and the commit it is at has to be the one of the manifest;
//! * lake is told that these packages are in their directories (`entries`: its own list of package overrides,
//!   which replaces the entries of the manifest), so that it runs no `git` for them at all
//!   (`Lake.PackageEntry.materialize`; to find a compiled release a package asks for it still does), and no file `.lake/package-overrides.json` of the user decides. Their
//!   compiled files are found up to date as before, since no trace of lake holds the kind of the entry;
//! * every `lake` of a run gets `GIT_CEILING_DIRECTORIES` with the packages directory, none of the variables that
//!   point `git` at a repository, and `LAKE_NO_CACHE`, by which lake downloads no compiled package from its build
//!   caches (`own_only`).
//!
//! Not covered: a package that asks for its compiled release itself (`needs = ["@<package>:release"]`, `optRelease`):
//! lake downloads it where it is not there yet, and `LAKE_NO_CACHE` does not stop that. Where no `git` can be started
//! (none on the `PATH`, or a path too long for the system), the files alone decide (`head`); `lake` can start none
//! there either. Where the packages change between the question and the start of `lake`, the answer is of the time of
//! the question. And what code of the project, of a package or of a lakefile does itself when it is run.

use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use flowtract_core::value::Value;

use crate::bounded::{self, Bounds, Ended};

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

/// The list by which lake is told where the packages of `manifest` are (its `--packages` file and its
/// `.lake/package-overrides.json` have this form): every entry, the ones at a fixed revision by their directory below
/// `packages_dir`. `also`: the entries of an overrides file of the user; those of a package the manifest does not
/// name are taken over in the same way, so that no entry is left for which lake would start `git`.
pub(crate) fn entries(manifest: &Value, also: &[Value], packages_dir: &str) -> Value {
    let named = manifest.get("packages").map(Value::arr).unwrap_or(&[]);
    let more = also.iter().filter(|p| !named.iter().any(|n| name_of(n) == name_of(p)));
    let placed = |p: &Value| match p.get("type").and_then(Value::str) {
        Some("git") => by_path(p, &format!("{}/{}", packages_dir.trim_end_matches(['/', '\\']), name_of(p))),
        _ => p.clone(),
    };
    Value::Obj(vec![
        ("version".into(), manifest.get("version").cloned().unwrap_or(Value::s("1.1.0"))),
        ("packages".into(), Value::Arr(named.iter().chain(more).map(placed).collect())),
    ])
}

/// A package at a fixed revision: its name, its directory, the revision the manifest names.
pub(crate) struct Pinned {
    pub(crate) name: String,
    pub(crate) dir: PathBuf,
    pub(crate) rev: String,
}

/// What is wrong with a package.
enum Wrong {
    /// The repository may be another one than that of the package: lake and git must not be run while it is there.
    Damaged(String),
    /// Nothing is there, or the package's own repository is at another revision: lake can fetch or check out.
    Behind(String),
}

/// Every package of `pinned` that is not a repository of its own at its revision, and what to do: the names of
/// the first one for the place of the message, and the text (none: there is no such package). The advice is one for
/// all of them: while one is left whose repository may be another one, `lake` must not be started, so
/// then the whole packages directory goes, whichever of them is damaged.
pub(crate) fn faults(pinned: &[Pinned]) -> Option<(usize, String)> {
    let found: Vec<(usize, Wrong)> = pinned.iter().enumerate().filter_map(|(i, p)| fault(&p.dir, &p.rev).map(|w| (i, w))).collect();
    let first = found.first()?.0;
    let damaged = found.iter().any(|(_, w)| matches!(w, Wrong::Damaged(_)));
    let each: Vec<String> = found.iter().map(|(i, w)| match w { Wrong::Damaged(why) | Wrong::Behind(why) => format!("{}: {}", pinned[*i].name, why) }).collect();
    let remedy = if damaged {
        "remove the whole packages directory of the project (.lake/packages, or the one packagesDir in lake-manifest.json names), with all packages in it and not only the ones named here, and only then run `lake build` in the project once: lake fetches all packages again (for Mathlib run `lake exe cache get` before the build). Keep a copy if you changed something in a package; where the packages directory is a link, remove the link. Run neither lake nor git in the project or in a package before the directory is removed: in a damaged package they work on a repository in a directory above it, which can be yours"
    } else {
        "run `lake build` in the project once: lake fetches the packages that are not there and checks out the revisions the manifest names (changes you made in a package directory can be lost; for Mathlib run `lake exe cache get` before the build)"
    };
    Some((first, format!("{}. What to do: {}", each.join("; "), remedy)))
}

/// What is wrong with the directory `dir` as the package at the revision `rev`.
fn fault(dir: &Path, rev: &str) -> Option<Wrong> {
    if fs::symlink_metadata(dir).is_err() {
        return Some(Wrong::Behind("it is not there (Flowtract fetches no package)".into()));
    }
    let damaged = |why: &str| Some(Wrong::Damaged(why.into()));
    if !dir.is_dir() {
        return damaged("it is no directory, or a link that leads nowhere");
    }
    let git = dir.join(".git");
    if git.is_file() {
        return damaged("its .git is a file that names a repository elsewhere (as in a submodule or a worktree), and lake would work on that repository");
    }
    if !git.is_dir() {
        return damaged("it has no directory .git, so it is not a repository of its own");
    }
    let missing: Vec<&str> = ["HEAD", "objects", "refs"].into_iter().filter(|part| if *part == "HEAD" { !git.join(part).is_file() } else { !git.join(part).is_dir() }).collect();
    if !missing.is_empty() {
        return damaged(&format!("its directory .git has no {}, and git does not accept it as a repository", missing.join(" and no ")));
    }
    let at = match asked(dir) {
        Err(why) => return damaged(why),
        Ok(Some(at)) => Some(at),
        Ok(None) => head(&git),
    };
    match at {
        None => damaged("the revision it is at cannot be read from its directory .git"),
        Some(at) if at != rev => Some(Wrong::Behind(format!("it is at the revision {}, and the manifest names {}", at, rev))),
        Some(_) => None,
    }
}

/// How long git may take to say which repository it works on.
const ANSWER: Duration = Duration::from_secs(60);

/// The commit at which `git`, started in the package directory `dir`, is, if it works on the package: the root and
/// the `.git` it answers are compared with those of the package, both resolved (links, letter case, separators). It
/// catches what the files do not show: `core.worktree` of the package, a format git does not know, an owner git
/// does not trust. `rev-parse` reads only; the ceiling keeps it from the directories above. `Ok(None)`: no git could
/// be started. `Err`: why it does not work on the package.
fn asked(dir: &Path) -> Result<Option<String>, &'static str> {
    let own = dir.canonicalize().map_err(|_| "its directory cannot be resolved")?;
    let mut cmd = Command::new("git");
    cmd.current_dir(crate::shown(&own)).args(["rev-parse", "--show-toplevel", "--absolute-git-dir", "HEAD"]);
    own_only(&mut cmd, own.parent());
    let bounds = Bounds { deadline: Instant::now() + ANSWER, memory: 1 << 30 };
    match bounded::run(cmd, Vec::new(), Some(&bounds)) {
        Err(_) => Ok(None),
        Ok(Ended::Exited { status, stdout, .. }) if status.success() => {
            let text = String::from_utf8_lossy(&stdout).into_owned();
            let lines: Vec<&str> = text.lines().collect();
            let &[root, git, commit] = lines.as_slice() else { return Err("git did not answer which repository it works on there") };
            let at = |l: &str| Path::new(l).canonicalize().ok();
            if at(root) != Some(own.clone()) || at(git) != own.join(".git").canonicalize().ok() {
                return Err("git, started in it, works on another place: the root of the working tree, or the .git, that git names there is not the one of the package (core.worktree in its configuration, or in yours, can be the reason)");
            }
            Ok(Some(commit.trim().to_string()))
        }
        Ok(Ended::Exited { .. }) => Err("git does not work on it as a repository of its own with a commit (`git rev-parse` there fails; a package of another owner, see safe.directory in the documentation of git, can be the reason)"),
        Ok(Ended::Stopped(_)) => Err("git did not answer which repository it works on there"),
    }
}

/// The commit `HEAD` of a repository names: itself, or through a branch. For the case that no git can be started.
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
        let why = |rev: &str| match fault(&dir, rev) {
            None => "sound".to_string(),
            Some(Wrong::Damaged(w)) => format!("damaged: {}", w),
            Some(Wrong::Behind(w)) => format!("behind: {}", w),
        };
        assert!(why(&one).starts_with("behind: it is not there"));
        fs::create_dir_all(&dir).unwrap();
        assert!(why(&one).contains("no directory .git"));
        fs::write(&git, "gitdir: ../elsewhere\n").unwrap();
        assert!(why(&one).contains(".git is a file"));
        fs::remove_file(&git).unwrap();
        fs::create_dir_all(git.join("objects")).unwrap();
        fs::write(git.join("HEAD"), format!("{}\n", one)).unwrap();
        assert!(why(&one).contains("has no refs"));
        // the reading of HEAD for the case without git: itself, packed, loose
        assert_eq!(head(&git), Some(one.clone()));
        fs::write(git.join("HEAD"), "ref: refs/heads/b\n").unwrap();
        assert_eq!(head(&git), None);
        fs::write(git.join("packed-refs"), format!("# pack-refs with: peeled fully-peeled sorted \n{} refs/heads/b\n", one)).unwrap();
        assert_eq!(head(&git), Some(one.clone()));
        fs::create_dir_all(git.join("refs/heads")).unwrap();
        fs::write(git.join("refs/heads/b"), format!("{}\n", two)).unwrap();
        assert_eq!(head(&git), Some(two.clone()));
        // every faulty package is named, and lake is advised only where none is damaged
        let pinned = |name: &str, dir: &Path| Pinned { name: name.into(), dir: dir.into(), rev: one.clone() };
        fs::remove_dir_all(git.join("refs")).unwrap();
        let (first, said) = faults(&[pinned("absent", &root.join("absent")), pinned("p", &dir)]).unwrap();
        assert!(first == 0 && said.contains("absent: it is not there") && said.contains("p: its directory .git has no refs") && said.contains("remove the whole packages directory"));
        assert!(!faults(&[pinned("absent", &root.join("absent"))]).unwrap().1.contains("remove"));
        // sound files, and git works on another directory all the same
        fs::create_dir_all(git.join("refs/heads")).unwrap();
        fs::write(git.join("HEAD"), format!("{}\n", one)).unwrap();
        if Command::new("git").arg("--version").output().is_ok() {
            fs::create_dir_all(root.join("other")).unwrap();
            fs::write(git.join("config"), "[core]\n\trepositoryformatversion = 0\n\tworktree = ../../other\n").unwrap();
            assert!(why(&one).contains("another place") && why(&two).contains("another place"), "{}", why(&one));
        }
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn lake_is_told_the_directories() {
        let manifest = flowtract_core::value::parse(r#"{"version":"1.1.0","packages":[{"type":"git","name":"a","url":"u","rev":"r","subDir":"s"},{"type":"path","name":"b","dir":"../b"}]}"#).unwrap();
        let also = flowtract_core::value::parse(r#"[{"type":"git","name":"a","url":"other","rev":"q"},{"type":"git","name":"c","url":"u","rev":"r"}]"#).unwrap();
        let told = entries(&manifest, also.arr(), ".lake/packages").text();
        assert!(told.contains(".lake/packages/a/s") && told.contains("../b") && told.contains(".lake/packages/c") && !told.contains("git") && !told.contains("other"), "{}", told);
    }
}
