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
//! * every text of this program that sends the user to `lake build` or `lake update` takes these words from one
//!   function (`advice`), which looks at the packages of the project first: as long as one is there on which lake or
//!   git would work at another place, or nobody can say whether one is, the packages directory goes first. (A test
//!   below refuses every other text with one of a few phrases about running lake; a text that says it in quite
//!   other words is not found.);
//! * lake is told that these packages are in their directories (`entries`: its own list of package overrides,
//!   which replaces the entries of the manifest), so that it runs no `git` for them at all
//!   (`Lake.PackageEntry.materialize`; it may still ask one which release a package is), and no file
//!   `.lake/package-overrides.json` of the user decides. Their
//!   compiled files are found up to date as before, since no trace of lake holds the kind of the entry;
//! * every `lake` of a run gets `GIT_CEILING_DIRECTORIES` with the packages directory, none of the variables that
//!   point `git` at a repository, `LAKE_NO_CACHE`, by which lake takes no compiled package from its build caches, and
//!   as `CURL`, the program with which lake downloads, a name no program has (`own_only`). `LAKE_NO_CACHE` does not
//!   stop the compiled release a package asks for in its own lakefile (`needs = ["@<package>:release"]`,
//!   `optRelease`); without the program lake takes the one that is there, builds from source where the release is
//!   optional, and fails otherwise. lake 4.36 has no switch for this; its source calls the variable one for
//!   internal use, so scripts/check_verify.py looks whether it still has this effect;
//! * lake deletes the archive of such a release before it downloads another one, and it wants another one where its
//!   record of the archive (`.trace`) is missing or names another address. So for a package with an archive lake is
//!   asked first, with `--no-build`, whether it would (`archives`, `Workspace::open`), and the run is refused then.
//!
//! Not covered: where no `git` can be started (none on the `PATH`, or a path too long for the system), the files
//! alone decide (`head`); `lake` can start none there either. Where the packages change between the question and the
//! start of `lake`, the answer is of the time of the question. And what code of the project, of a package or of a
//! lakefile does itself when it is run.

use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use flowtract_core::value::{self, Value};

use crate::bounded::{self, Bounds, Ended};

/// The variables that name a repository, or a part of one, to `git` whatever its directory is (a hook of `git` sets
/// some of them for the programs it starts).
const GIT_PLACES: [&str; 6] = ["GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES"];

/// The program lake is given to download with: there is none of this name, and lake names it where it fails.
const NO_DOWNLOAD: &str = "flowtract-lets-lake-download-nothing";

/// The packages at a fixed revision with a file in their directory `.lake` that is an archive of a compiled release:
/// the name of the package, the name of the file. Which name the archive has, the lakefile of the package says
/// (`buildArchive`; by default it ends with `.tar.gz`): taken is every file with that ending or with a name the
/// lakefile has in quotation marks. A lakefile in Lean that computes another name is not seen through.
pub(crate) fn archives(manifest: &Value, packages: &Path) -> Vec<(String, String)> {
    let mut found = Vec::new();
    for p in manifest.get("packages").map(Value::arr).unwrap_or(&[]).iter().filter(|p| p.get("type").and_then(Value::str) == Some("git")) {
        let name = name_of(p);
        let dir = packages.join(&name).join(p.get("subDir").and_then(Value::str).unwrap_or(""));
        let says: String = ["lakefile.toml", "lakefile.lean"].iter().filter_map(|f| fs::read_to_string(dir.join(f)).ok()).collect();
        for entry in fs::read_dir(dir.join(".lake")).into_iter().flatten().flatten().filter(|e| e.path().is_file()) {
            let file = entry.file_name().to_string_lossy().into_owned();
            if file.ends_with(".tar.gz") || says.contains(&format!("\"{}\"", file)) {
                found.push((name.clone(), file));
            }
        }
    }
    found.sort();
    found
}

/// The environment in which `lake` is started: `packages` is the packages directory of the project (resolved).
pub(crate) fn own_only(cmd: &mut Command, packages: Option<&Path>) {
    for name in GIT_PLACES {
        cmd.env_remove(name);
    }
    cmd.env("LAKE_NO_CACHE", "true");
    cmd.env("CURL", NO_DOWNLOAD);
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
    /// lake and git would or could work on another repository than that of the package: they must not be run while
    /// it is there.
    Damaged(String),
    /// git did not say it, for a reason that is no damage: why, and what to do about it.
    Unsaid(String, String),
    /// Nothing is there, or the package's own repository is at another revision: lake can fetch or check out.
    Behind(String),
    /// Nothing but `.lake` is there: the compiled modules `flowtract init` or `upgrade` placed before the package was
    /// fetched. lake makes the repository in this directory and leaves `.lake` alone.
    Placed,
}

const PLACED: &str = "only compiled modules are there (flowtract init and upgrade place them); its source is not fetched yet";

/// Whether `dir` is the directory of the formal package, with nothing in it but a directory `.lake`. Of another package
/// nobody knows where such a remainder comes from.
fn only_compiled(dir: &Path) -> bool {
    let own = |p: &Path| fs::symlink_metadata(p).is_ok_and(|m| m.is_dir());
    let Ok(entries) = fs::read_dir(dir) else { return false };
    let names: Vec<_> = entries.map(|e| e.ok().map(|e| e.file_name())).collect();
    dir.file_name() == Some(crate::area::FORMAL_PACKAGE.as_ref()) && own(dir) && own(&dir.join(".lake")) && names == [Some(OsString::from(".lake"))]
}

/// Every package of `pinned` that is not a repository of its own at its revision, and what to do: the place of the
/// first one in the list, and the text (none: there is no such package). `project`: the directory of the project;
/// `written`: its packages directory as the manifest names it.
pub(crate) fn faults(project: &Path, written: &str, pinned: &[Pinned]) -> Option<(usize, String)> {
    let found = looked(project, written, pinned);
    let first = found.first()?.0;
    let each: Vec<String> = found.iter().map(|(i, w)| format!("{}: {}", pinned[*i].name, match w { Wrong::Damaged(why) | Wrong::Behind(why) | Wrong::Unsaid(why, _) => why, Wrong::Placed => PLACED })).collect();
    let why = each.join("; ");
    Some((first, format!("{}. What to do: {}", why, remedy(project, found, Lake::Build))))
}

fn looked(project: &Path, written: &str, pinned: &[Pinned]) -> Vec<(usize, Wrong)> {
    let judged = |p: &Pinned| match fault(&p.dir, &p.rev)? {
        Wrong::Behind(why) if p.dir.exists() && !links(project, &project.join(written).join(&p.name)).is_empty() => {
            Some(Wrong::Damaged(format!("it lies behind a link, and {}: lake would fetch and check out in the repository the link leads to", why)))
        }
        Wrong::Placed if !links(project, &project.join(written).join(&p.name)).is_empty() => Some(Wrong::Damaged(format!("it lies behind a link, and {}", PLACED))),
        other => Some(other),
    };
    pinned.iter().enumerate().filter_map(|(i, p)| judged(p).map(|w| (i, w))).collect()
}

/// The links (symbolic links, junctions) on the way from the project to the package directory `dir`; where that is
/// not inside the project, `dir` and the directory it is in are looked at.
fn links(project: &Path, dir: &Path) -> Vec<PathBuf> {
    let within = dir.starts_with(project);
    let way = dir.ancestors().enumerate().take_while(|(i, at)| if within { *at != project } else { *i < 2 });
    way.filter(|(_, at)| fs::symlink_metadata(at).is_ok_and(|m| m.file_type().is_symlink())).map(|(_, at)| at.to_path_buf()).collect()
}

/// What a text of this program can send the user to do with lake, in the project.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Lake {
    Build,
    /// The modules `flowtract.toml` names under `[verify]`.
    Modules,
    Update,
}

/// **What to do, where the user is sent to lake**: the only place with the words, and it says them for the state the
/// packages of the project in `project` are in now. Looked at are the packages the manifest names at a fixed
/// revision, and everything else in the packages directory (a package the manifest does not name is one lake takes
/// up as soon as the lakefile requires it). Without a manifest that can be read nobody can say what is there.
pub(crate) fn advice(project: &Path, what: Lake) -> String {
    let manifest = fs::read_to_string(project.join("lake-manifest.json")).ok().and_then(|t| value::parse(&t).ok()).filter(|m| matches!(m.get("packages"), None | Some(Value::Arr(_))) && matches!(m, Value::Obj(_)));
    let written = manifest.as_ref().and_then(|m| m.get("packagesDir")).and_then(Value::str).unwrap_or(".lake/packages").to_string();
    let at = project.join(&written);
    let mut found = Vec::new();
    if let Some(m) = &manifest {
        let mut names = Vec::new();
        let mut pinned = Vec::new();
        for p in m.get("packages").map(Value::arr).unwrap_or(&[]).iter().filter(|p| p.get("type").and_then(Value::str) == Some("git")) {
            let name = name_of(p);
            if !is_directory_name(&name) {
                found.push((0, Wrong::Damaged("a name in the manifest is no name of a directory".into())));
                continue;
            }
            pinned.push(Pinned { dir: at.join(&name), rev: p.get("rev").and_then(Value::str).unwrap_or("").to_string(), name: name.clone() });
            names.push(name);
        }
        found.extend(looked(project, &written, &pinned));
        for entry in fs::read_dir(&at).into_iter().flatten().flatten().filter(|e| !e.file_type().is_ok_and(|t| t.is_file())) {
            let name = entry.file_name().to_string_lossy().into_owned();
            if !names.iter().any(|n| n.eq_ignore_ascii_case(&name)) {
                found.extend(fault(&entry.path(), "").filter(|w| !matches!(w, Wrong::Behind(_))).map(|w| (0, w)));
            }
            // an update goes to other revisions, so lake would check out in what a link leads to
            if what == Lake::Update && !links(project, &entry.path()).is_empty() {
                found.push((0, Wrong::Damaged("behind a link".into())));
            }
        }
    } else {
        let elsewhere = ["lakefile.toml", "lakefile.lean"].iter().any(|f| fs::read(project.join(f)).is_ok_and(|b| String::from_utf8_lossy(&b).contains("packagesDir")));
        let there: Vec<PathBuf> = fs::read_dir(&at).into_iter().flatten().flatten().map(|e| e.path()).collect();
        if !elsewhere && !there.is_empty() && links(project, &at).is_empty() && there.iter().all(|d| only_compiled(d)) {
            found.push((0, Wrong::Placed));
        } else if elsewhere || fs::symlink_metadata(&at).is_ok() {
            found.push((0, Wrong::Damaged("no manifest says what it should be".into())));
        }
    }
    remedy(project, found, what)
}

/// Whether a package of this name has a directory of its own in the packages directory.
pub(crate) fn is_directory_name(name: &str) -> bool {
    !(name.is_empty() || name == "." || name == ".." || name.contains(['/', '\\']))
}

/// The advice for what was found. It is one for all packages: while one is left whose repository may be another
/// one, lake must not be started, so then the whole packages directory goes, whichever of them it is.
fn remedy(project: &Path, found: Vec<(usize, Wrong)>, what: Lake) -> String {
    let placed = found.iter().any(|(_, w)| matches!(w, Wrong::Placed));
    let run = match what {
        Lake::Modules if placed => "run `lake update flowtract-formal` in the project once, and then `lake build` for the modules flowtract.toml names under [verify]",
        _ if placed => "run `lake update flowtract-formal` in the project once",
        Lake::Build => "run `lake build` in the project once",
        Lake::Modules => "run `lake build` in the project for the modules flowtract.toml names under [verify]",
        Lake::Update => "run `lake update` in the project once",
    };
    let overrides = if fs::symlink_metadata(project.join(".lake/package-overrides.json")).is_ok() {
        ". The project has a file .lake/package-overrides.json: lake follows it there instead of the manifest, and Flowtract follows the manifest. As long as it names a package, what lake builds or checks out in the project need not be what Flowtract asks for: remove it before lake is run, or write into the lakefile what it says"
    } else {
        ""
    };
    let text = if found.iter().any(|(_, w)| matches!(w, Wrong::Damaged(_))) {
        format!("remove the whole packages directory of the project (.lake/packages, or the one packagesDir in lake-manifest.json or in the lakefile names), with all packages in it and not only the ones named here, and only then {}: lake fetches all packages again (for Mathlib run `lake exe cache get` before a build). Where the packages directory, .lake or a package in it is a link, remove the link itself and nothing of what it leads to, which can be a repository of yours (`rmdir <link>` in cmd on Windows, `rm <link>` elsewhere, and no removal with all contents before the links are gone). Keep a copy if you changed something in a package. Run neither lake nor git in the project or in a package before that: where a package is damaged, they work on a repository in a directory above it, which can be yours{}", run, if placed { ". Only the directory flowtract-formal in the packages directory can stay, as long as nothing but .lake is in it: it has the compiled modules flowtract init or upgrade placed" } else { "" })
    } else if found.iter().any(|(_, w)| matches!(w, Wrong::Unsaid(..))) {
        let mut each: Vec<String> = found.into_iter().filter_map(|(_, w)| match w { Wrong::Unsaid(_, how) => Some(how), _ => None }).collect();
        each.dedup();
        format!("{}. Then run this command again, before lake is run in the project", each.join("; "))
    } else if placed {
        format!("{}: lake fetches the source of the packages, and writes lake-manifest.json. Do not remove the directory flowtract-formal in the packages directory: it has the compiled modules flowtract init or upgrade placed, and lake uses them", run)
    } else if what == Lake::Update {
        format!("{} (lake writes lake-manifest.json again and fetches what it names; changes you made in a package directory can be lost)", run)
    } else {
        format!("{}: lake fetches the packages that are not there and checks out the revisions the manifest names (changes you made in a package directory can be lost; for Mathlib run `lake exe cache get` before the build)", run)
    };
    text + overrides
}

/// What lake printed, when it failed, after what has to be known before anything it proposes is done: lake does not
/// know the state of the packages, and what it proposes is for the user's project and not for the copy it ran in.
pub(crate) fn before_lake_is_followed(project: &Path, said: &str) -> String {
    if said.contains("leantar") {
        // lake prints the command that failed; what leantar says of it names no remedy
        " A packed compiled module (.ltar) of a package is damaged. What to do: remove the directory .lake/build of that package, and run this command again: lake compiles the package from its source. For the Flowtract Lean package that is .lake/packages/flowtract-formal/.lake/build in the project; `flowtract upgrade --apply yes`, run after the removal, places the modules of the release again.".to_string()
    } else if said.contains("failed to fetch") || said.contains(NO_DOWNLOAD) {
        format!(" A package asks in its own lakefile for a compiled release that is not there, and Flowtract lets lake download nothing. What to do: {}.", advice(project, Lake::Build))
    } else if said.contains("lake update") {
        format!(" Do not run what lake proposes below as it stands; instead: {}.", advice(project, Lake::Update))
    } else if said.contains("lake build") || said.contains("lake exe") {
        format!(" Do not run what lake proposes below as it stands; instead: {}.", advice(project, Lake::Build))
    } else {
        String::new()
    }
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
    if fs::symlink_metadata(&git).is_err() && only_compiled(dir) {
        return Some(Wrong::Placed);
    }
    if !git.is_dir() {
        return damaged("it has no directory .git, so it is not a repository of its own");
    }
    let missing: Vec<&str> = ["HEAD", "objects", "refs"].into_iter().filter(|part| if *part == "HEAD" { !git.join(part).is_file() } else { !git.join(part).is_dir() }).collect();
    if !missing.is_empty() {
        return damaged(&format!("its directory .git has no {}, and git does not accept it as a repository", missing.join(" and no ")));
    }
    let at = match asked(dir) {
        Answer::At(at) => Some(at),
        Answer::NoGit => head(&git),
        Answer::Elsewhere(why) => return damaged(&why),
        Answer::Nothing(why, how) => return Some(Wrong::Unsaid(why, how)),
    };
    match at {
        None => damaged("the revision it is at cannot be read from its directory .git"),
        Some(at) if at != rev => Some(Wrong::Behind(format!("it is at the revision {}, and the manifest names {}", at, rev))),
        Some(_) => None,
    }
}

/// How long git may take to say which repository it works on.
const ANSWER: Duration = Duration::from_secs(60);

/// What `git` says about a package directory.
enum Answer {
    /// It works on the package, which is at this commit.
    At(String),
    /// No git could be started.
    NoGit,
    /// It works on another place, or on none: why.
    Elsewhere(String),
    /// It did not say it, and that shows no damage: why, and what to do about it.
    Nothing(String, String),
}

/// The commit at which `git`, started in the package directory `dir`, is, if it works on the package: the root and
/// the `.git` it answers are compared with those of the package, both resolved (links, letter case, separators). It
/// catches what the files do not show: `core.worktree` of the package, a format git does not know. `rev-parse` reads
/// only; the ceiling keeps it from the directories above.
fn asked(dir: &Path) -> Answer {
    let Ok(own) = dir.canonicalize() else { return Answer::Elsewhere("its directory cannot be resolved".into()) };
    let mut cmd = Command::new("git");
    // in English, for the one reason that is read from the text below
    cmd.current_dir(crate::shown(&own)).env("LC_ALL", "C").env_remove("LANGUAGE").args(["rev-parse", "--show-toplevel", "--absolute-git-dir", "HEAD"]);
    own_only(&mut cmd, own.parent());
    let bounds = Bounds { deadline: Instant::now() + ANSWER, memory: 1 << 30 };
    match bounded::run(cmd, Vec::new(), Some(&bounds)) {
        Err(_) => Answer::NoGit,
        Ok(Ended::Exited { status, stdout, .. }) if status.success() => {
            let text = String::from_utf8_lossy(&stdout).into_owned();
            let lines: Vec<&str> = text.lines().collect();
            let &[root, git, commit] = lines.as_slice() else { return Answer::Elsewhere("git did not answer which repository it works on there".into()) };
            let at = |l: &str| Path::new(l).canonicalize().ok();
            if at(root) != Some(own.clone()) || at(git) != own.join(".git").canonicalize().ok() {
                return Answer::Elsewhere("git, started in it, works on another place: the root of the working tree, or the .git, that git names there is not the one of the package (core.worktree in its configuration, or in yours, can be the reason)".into());
            }
            Answer::At(commit.trim().to_string())
        }
        Ok(Ended::Exited { stderr, .. }) if String::from_utf8_lossy(&stderr).contains("dubious ownership") => Answer::Nothing(
            "git refuses to work in it, because the directory belongs to another user of the system (safe.directory in the documentation of git)".into(),
            "if you trust the packages directory, make yourself the owner of it, or name every package in it to git with `git config --global --add safe.directory <directory of the package>` (git prints the spelling it wants when `git status` is run there). Nothing says that a package is damaged, and none has to be removed".into(),
        ),
        Ok(Ended::Exited { stdout, stderr, .. }) => {
            // damaged only where git says so: it finds no repository there, or (having named the root) no commit in it.
            // Anything else can have its reason outside the package, as a configuration file git cannot read
            let said = printed(&String::from_utf8_lossy(&stderr), &own);
            if said.contains("not a git repository") {
                Answer::Elsewhere(format!("git does not accept it as a repository of its own (git says: {})", said))
            } else if !stdout.is_empty() {
                Answer::Elsewhere(format!("git finds no commit in it (git says: {})", said))
            } else {
                Answer::Nothing(
                    format!("git ended with an error when it was asked which repository it works on there (git says: {})", said),
                    "correct what git names. If that is a configuration of yours or of the system, no package is damaged and none has to be removed; if it is a file in the directory .git of the package, the package is damaged: then remove the whole packages directory before lake is run in the project (of a link only the link)".into(),
                )
            }
        }
        Ok(Ended::Stopped(_)) => Answer::Nothing(
            format!("git did not answer within {} seconds which repository it works on there", ANSWER.as_secs()),
            "find out why git is so slow in the package (a busy machine, a slow or disconnected drive, a program that checks every file). Nothing says that a package is damaged, and none has to be removed".into(),
        ),
    }
}

/// The first lines of what git printed, as one line, with the package and the home directory named as such.
fn printed(said: &str, package: &Path) -> String {
    let mut places = vec![(package.to_path_buf(), "<package>".to_string())];
    places.extend(["USERPROFILE", "HOME"].iter().filter_map(std::env::var_os).map(|home| (PathBuf::from(home), "<home>".to_string())));
    let lines: Vec<&str> = said.lines().map(str::trim).filter(|l| !l.is_empty()).take(3).collect();
    crate::workspace::without_places(&lines.join(" "), &places).chars().take(400).collect()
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
            Some(Wrong::Unsaid(w, _)) => format!("unsaid: {}", w),
            Some(Wrong::Placed) => "placed".to_string(),
        };
        assert!(why(&one).starts_with("behind: it is not there"));
        fs::create_dir_all(&dir).unwrap();
        assert!(why(&one).contains("no directory .git"));
        fs::create_dir_all(dir.join(".lake/build")).unwrap();
        assert!(why(&one).contains("no directory .git"));
        fs::create_dir_all(root.join("flowtract-formal/.lake/build")).unwrap();
        assert!(matches!(fault(&root.join("flowtract-formal"), &one), Some(Wrong::Placed)));
        fs::write(dir.join("lakefile.toml"), "").unwrap();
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
        let (first, said) = faults(&root, "", &[pinned("absent", &root.join("absent")), pinned("p", &dir)]).unwrap();
        assert!(first == 0 && said.contains("absent: it is not there") && said.contains("p: its directory .git has no refs") && said.contains("remove the whole packages directory"));
        assert!(!faults(&root, "", &[pinned("absent", &root.join("absent"))]).unwrap().1.contains("remove the whole"));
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

    /// The string literals of a source, as the program has them: literals next to each other, or joined with `+`
    /// (`++` in Lean), as one, with white space as one space, in small letters and without backticks. Comments are
    /// left out. Enough of the two languages for the sources of this repository.
    fn literals(text: &str, lean: bool) -> Vec<String> {
        let t: Vec<char> = text.chars().collect();
        let at = |i: usize| t.get(i).copied().unwrap_or('\0');
        let (mut out, mut open, mut i): (Vec<String>, bool, usize) = (Vec::new(), false, 0);
        while i < t.len() {
            let two = (at(i), at(i + 1));
            if two == if lean { ('-', '-') } else { ('/', '/') } {
                while i < t.len() && t[i] != '\n' {
                    i += 1;
                }
            } else if lean && two == ('/', '-') {
                let mut depth = 0;
                loop {
                    match (at(i), at(i + 1)) {
                        ('/', '-') => (depth, i) = (depth + 1, i + 2),
                        ('-', '/') => (depth, i) = (depth - 1, i + 2),
                        _ => i += 1,
                    }
                    if depth == 0 || i >= t.len() {
                        break;
                    }
                }
            } else if t[i] == '\'' && (at(i + 2) == '\'' || at(i + 1) == '\\') {
                // a character, which can be a quotation mark
                i += if at(i + 1) == '\\' { 3 } else { 2 };
                while i < t.len() && t[i] != '\'' {
                    i += 1;
                }
                (open, i) = (false, i + 1);
            } else if t[i] == '"' {
                let hashes = t[..i].iter().rev().take_while(|c| **c == '#').count();
                let before = t[..i - hashes].iter().rev().take(2).copied().collect::<Vec<_>>();
                let raw = before.first() == Some(&'r') && !before.get(1).is_some_and(|c| c.is_alphanumeric());
                let mut said = String::new();
                i += 1;
                while i < t.len() && !(t[i] == '"' && (!raw || t[i + 1..].iter().take_while(|c| **c == '#').count() >= hashes)) {
                    if t[i] == '\\' && !raw {
                        i += 1;
                        match at(i) {
                            '\n' => {
                                while at(i + 1).is_whitespace() {
                                    i += 1;
                                }
                            }
                            'n' | 't' => said.push(' '),
                            c => said.push(c),
                        }
                    } else {
                        said.push(t[i]);
                    }
                    i += 1;
                }
                i += 1 + if raw { hashes } else { 0 };
                match out.last_mut().filter(|_| open) {
                    Some(last) => last.push_str(&said),
                    None => out.push(said),
                }
                open = true;
            } else {
                open &= t[i].is_whitespace() || t[i] == '+';
                i += 1;
            }
        }
        out.iter().map(|s| s.replace('`', "").split_whitespace().collect::<Vec<_>>().join(" ").to_lowercase()).collect()
    }

    /// The phrases no text outside this file has, but where `ALLOWED` lists it.
    fn phrases(said: &str) -> Vec<&'static str> {
        let word_ends = |rest: &str| !rest.starts_with(|c: char| c.is_ascii_alphabetic());
        ["lake build", "lake update", "lake exe", "with lake", "run lake", "lake で", "lake を"].into_iter().filter(|p| said.match_indices(p).any(|(i, _)| word_ends(&said[i + p.len()..]))).collect()
    }

    /// Texts that say what lake or Flowtract does, and the one Lean definition with the advice: file, words.
    const ALLOWED: [(&str, &str); 16] = [
        ("flowtract-cli/src/lib.rs", "(lake build --no-build: nothing is built"),
        ("flowtract-cli/src/workspace.rs", "(lake build --no-build does not find them up to date)"),
        ("flowtract-cli/src/verify.rs", "--project names with lake, in the build area"),
        ("flowtract-cli/src/verify.rs", "and runs lake build in the copy"),
        ("flowtract-cli/src/verify.rs", "makes lake build more than was asked for"),
        ("Flowtract/Traceability.lean", "変更は lake に見えず、lake build でも直らない"),
        ("Flowtract/Verify/Render.lean", "init or upgrade placed; and then run lake update flowtract-formal and lake build in the project"),
        ("Flowtract/Verify/Render.lean", "then run lake update flowtract-formal in the project: it moves the flowtract lean package only"),
        ("Flowtract/Verify/Render.lean", ", run lake update flowtract-formal and then lake build: this fetches the lean package"),
        ("Flowtract/Verify/Render.lean", "has lake build that copy"),
        ("Flowtract/Verify/ReportJa.lean", "has lake build that copy"),
        ("Flowtract/Verify/ReportJa.lean", "flowtract は、lake を起動する前に"),
        ("Flowtract/Traceability.lean", "lake を起動する前に"),
        ("Flowtract/Traceability.lean", "検証の前に、利用者が lake で取得しておく"),
        ("Verifier/Instructions.lean", "both build the lean project with lake into the build area"),
        ("Verifier/Authoring.lean", "lake build in the project (check compiles elsewhere, and docs reads what lake build made)"),
    ];

    // The words that send a user to lake are in `remedy` alone, which knows the state of the packages, and in the
    // Lean `Flowtract.Verify.renewPackages`, right in every state (beside it: the step of a migration without the
    // build, and the one of a new project, which has no packages directory). A text of the program with one of the phrases is
    // refused here, whatever it says, unless it is listed. What has none of the phrases is not found.
    #[test]
    fn no_other_text_sends_the_user_to_lake() {
        // the two languages are read as they are meant to be
        for (lean, source) in [
            (false, "let a = \"build the project with lake first\";"),
            (false, "format!(\"then run lake\")"),
            (false, "f('\"', \"broken over \\\n     two lines: lake \\\n   build\")"),
            (false, "r#\"a \"quoted\" `lake build`\"#"),
            (false, "\"`lake update` を 1 回実行する\""),
            (true, "/- \" -/ def a := \"use `lake \" ++\n  \"update`\""),
            (true, "def b := \"先に `lake` を動かす\""),
            (true, "throw \"(build the project with lake): \""),
        ] {
            assert!(literals(source, lean).iter().any(|s| !phrases(s).is_empty()), "{}", source);
        }
        assert!(literals("// \"lake build\"\nlet a = 'x'; let b: &'a str = \"lake builds it\";", false).iter().all(|s| phrases(s).is_empty()));
        let mut wrong = Vec::new();
        let mut used = [false; ALLOWED.len()];
        let crates = Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut open: Vec<PathBuf> = ["src", "../flowtract-core/src", "../../formal/Flowtract", "../../formal/Generator", "../../formal/Verifier", "../../formal/Reader", "../../formal/Translator"].iter().map(|d| crates.join(d)).collect();
        let mut seen = 0;
        while let Some(at) = open.pop() {
            for entry in fs::read_dir(&at).unwrap().flatten() {
                let (path, name) = (entry.path(), entry.file_name().to_string_lossy().into_owned());
                if path.is_dir() {
                    open.push(path);
                } else if (name.ends_with(".rs") || name.ends_with(".lean")) && name != "packages.rs" {
                    seen += 1;
                    let place = path.canonicalize().unwrap().display().to_string().replace('\\', "/");
                    for mut said in literals(&fs::read_to_string(&path).unwrap(), name.ends_with(".lean")) {
                        for (i, (_, words)) in ALLOWED.iter().enumerate().filter(|(_, (file, _))| place.ends_with(file)) {
                            if said.contains(words) {
                                used[i] = true;
                                said = said.replace(words, "");
                            }
                        }
                        for phrase in phrases(&said) {
                            wrong.push(format!("{}: \"{}\" in: {}", place, phrase, said.chars().skip(said[..said.find(phrase).unwrap()].chars().count().saturating_sub(60)).take(140).collect::<String>()));
                        }
                    }
                }
            }
        }
        assert!(seen > 50 && wrong.is_empty(), "use packages::advice (in Lean renewPackages):\n{}", wrong.join("\n"));
        assert!(used.iter().all(|u| *u), "a text of ALLOWED is gone: take it off the list ({:?})", used);
    }

    #[test]
    fn lake_is_told_the_directories() {
        let manifest = flowtract_core::value::parse(r#"{"version":"1.1.0","packages":[{"type":"git","name":"a","url":"u","rev":"r","subDir":"s"},{"type":"path","name":"b","dir":"../b"}]}"#).unwrap();
        let also = flowtract_core::value::parse(r#"[{"type":"git","name":"a","url":"other","rev":"q"},{"type":"git","name":"c","url":"u","rev":"r"}]"#).unwrap();
        let told = entries(&manifest, also.arr(), ".lake/packages").text();
        assert!(told.contains(".lake/packages/a/s") && told.contains("../b") && told.contains(".lake/packages/c") && !told.contains("git") && !told.contains("other"), "{}", told);
    }
}
