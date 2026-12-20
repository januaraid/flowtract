//! The build area of Flowtract inside a Lean project: `<project>/.flowtract`.
//!
//! `verify`, `check`, `instruct` and `translate` have `lake` build the Lean project of the user. They do not
//! build into the build directory of the user (`<project>/.lake/build`, which they neither read, change nor
//! remove), and they do not build the sources where they lie. They build **a copy of the sources, taken
//! when the run has the lock of the area**, in a directory of Flowtract's own:
//!
//! * `.flowtract/build` — removed with everything in it and made again at the start of every run
//!   (`Area::begin`), with two new, empty directories in it: the directory of the run (`Area::run`) and the
//!   directory `lake` is given as its artifact cache (`Area::cache`);
//! * `.flowtract/build/<run>/project` — the copy of the project directory (`Area::fill`), in which `lake` is
//!   started: its `lakefile.toml` is the one of the project with the output directories of the package
//!   taken out (`OUTPUT_KEYS`; lake's defaults inside the copy apply, so the project's own modules are
//!   compiled into `project/.lake/build`) and with the packages directory set to the one of the project;
//!   its `lake-manifest.json` is the one of the project with the places of the packages rewritten;
//! * `.flowtract/build/<run>/packages/p<i>` — the copy of the directory of every package that the manifest
//!   names by a local path (`"type": "path"`), directly or through another package (lake writes all of
//!   them into the manifest of the project), with the same edit of its `lakefile.toml` — wherever the
//!   directory lies: outside the project, or inside it below a directory that is not copied with the
//!   project (the packages directory of lake among them); a package whose directory lies inside the
//!   project where the copy of the project has it is built there. `lake` builds them inside their copies.
//!   A copied package that is configured by a `lakefile.lean` is outside the supported range
//!   (`lakefileNotToml`), like such a project. So **every run compiles the project's own modules and the modules of the
//!   packages named by a local path from the content their sources had when the copy was taken**;
//! * `.flowtract/lock` — an empty file on which a run holds an exclusive lock of the operating system from
//!   before it looks at the area until it ends (`Area::open`). `lake` itself has no lock: two builds into one
//!   directory at the same time both end with 0. A second run waits. The lock ends with the process that
//!   holds it, also when that process is killed.
//!
//! **What is copied.** Every file below the directory of the project, and below the directory of each
//! package named by a local path, except what is below a directory named `.lake`, `.flowtract` or `.git`
//! (`NOT_COPIED`; a name that differs from one of these in letter case only ends the run, because whether
//! it is that directory depends on the file system). **No link is followed.** A link (a symbolic link, a
//! junction) that leads to a file or to a directory ends the run (`sourcesNotCopied`); a link that leads
//! nowhere is left out (the build could not read it either; an editor's lock file is one). Until the
//! confirmation review of this design links were followed, and the review obtained, in 5 of 40 runs, a
//! copy that mixed two states through a junction that a program kept pointing at two unchanged directories
//! in turn: what a link leads to can be exchanged without a trace in any directory or file the copy looks
//! at. So a file that a source reads while it is elaborated (`include_str`, a macro or an elaborator that
//! reads a file) is in the copy when it lies in the directory of its package, and the compilation reads
//! the copy. Files that Git ignores are copied like the others. The copy has no bound on its size, every
//! file is read into memory as a whole, and the copy stays on the disk until the next run of the project
//! removes it.
//!
//! **Links at or above the named paths are followed, and the way through them is pinned.** The paths the
//! caller names — the project directory, every artifact option — and the directory of every package the
//! manifest names by a local path may be links or lie below links (a `current` link to a release, a home
//! directory on a link, `/tmp` on macOS). Nothing is resolved for the judgement before the lock is held
//! (`workspace::look` resolves the project directory to find the build area and to refuse early; the
//! second confirmation review obtained a wrong establishment from that: the project directory was
//! resolved before the lock was waited for and the artifact path after it, and a link above both was
//! pointed elsewhere in between; and each artifact option was resolved on its own, so that with a link
//! pointed at two directories in turn three options were read from two directories). Under the lock, in
//! every attempt, `stamp::pin` resolves the project path and all artifact paths in one step and takes the
//! chain of the entries on the way to each; the project path must lead to the directory whose area is
//! locked (otherwise the run ends, `sourcesChanging`); everything is read below the pinned places; the
//! directory of a package is pinned when the manifest of the copy is read; and after the second readings
//! all are pinned again and must be equal. A way this code cannot take itself is no pin: the run ends
//! (`namedPathNotFollowed`). Not seen: a link on the way that is pointed elsewhere and back in quick
//! succession between the two pins, and a directory on the way that is no link and is exchanged by
//! renames for another one and back in step with the readings (the head of `stamp::pin`). The lock
//! itself: after it is obtained, the locked file must be the file at `.flowtract/lock` then (`Area::open`).
//!
//! **Not copied, and used where they are** (`Sources::as_found`):
//! * the packages the manifest names at a revision of a repository (`"type": "git"`), each in its own
//!   directory of the packages directory of the project (only these directories are places a module may be
//!   loaded from as found, not the packages directory as a whole). What decides is the kind of the entry
//!   of the manifest alone: a package named by a local path is copied also when its directory lies inside
//!   the packages directory (until the independent review of the first version of this design such a
//!   package was used as found, and a file it read while it was elaborated could change without the next
//!   run seeing it). A copied package is built with its `lakefile.toml`, of which the output directories
//!   are taken out: one for which the manifest names another configuration file (`configFile`), or that
//!   has a `lakefile.lean`, is outside the supported range (`lakefileNotToml`), and one whose
//!   `lakefile.toml` is missing or cannot be read is refused. That a package at a
//!   revision is a repository of its own at the revision of the manifest is read from its files before
//!   `lake` is started (`packages`; otherwise unusable input, `packageNotAsPinned`), and `lake` is told its directory
//!   (`packages::entries`), so that it runs no `git` to fetch it or check it out. Local changes of
//!   the checkout are not looked for; the compiled files are used as `lake` finds them. A stated trust
//!   boundary of the reports;
//! * the formal package of Flowtract, wherever the manifest places it: it is a part of the tool, not a part
//!   of the project under verification. Compiling it anew in every run was measured: about 35 seconds and
//!   158 MB on the development machine (16 logical processors), against about 11 seconds for the whole
//!   verification of the fixture. A name is no identification: a package named by a local path under the
//!   name `FORMAL_PACKAGE` is only *offered* as the formal package (`Sources::formal`), and the programs
//!   that load the compiled project (`flowtract-verify`, `flowtract-model --schemas`) end the run as
//!   unusable input (`formalPackageNotOfThisTool`) unless every loaded module that has the name of a module
//!   they were built with is, by size and hash of its compiled file, that module — wherever it was read
//!   from — and no other module is read from that directory (`Generator.Formal` of the formal package).
//!   `fill` itself refuses such a package unless it is configured by a `lakefile.toml` that names no output
//!   directory. So a package that only carries the name, and a formal package that was changed, are never
//!   used as found. `lake` still builds a module of the package again, in its own directory, when its
//!   trace says so; what it writes is compared like any other file there.
//!
//! **One consistent content, of the sources and of the compiled artifacts.** Nothing the run judges is
//! read before the run has the lock (until the confirmation review the compiled artifacts were read before
//! the lock was waited for: a run that had waited for another run was established with new proofs against
//! an old artifact). Under the lock the copy is made, the compiled artifacts the run names are read
//! (`read::reading`), and then every copied file and every file of the artifacts is read a second time
//! and compared (`Area::fill`). Equal bytes at two readings do not show that a file had those bytes in
//! between (a file changed and changed back reads the same twice: the independent review obtained, in 2 of
//! 30 runs against a program that kept replacing two files, a copy that mixed two states and was reported
//! as established). So with both readings the stamp of the file is taken — which file it is, its size, the
//! times of its last change (`stamp`) — before the first reading and after the second, and likewise the
//! stamp of every directory before its names are read the first time and after they are read the second
//! time; bytes, names and stamps must all agree. A file that is replaced is another file, a file that is
//! written again by the ordinary write calls has other times, and a file that is added to or removed from
//! a directory changes the times of the directory; a stamp whose times are too close to the time of the
//! copy to tell is not relied on (waited for before the first reading, a difference after the second).
//! All first readings come before all second readings. **What this shows:** every file had the same bytes
//! and the same stamp at two readings, of which all first ones precede all second ones; for writers that
//! leave a trace in the stamps, every file was unchanged from before its first reading until after its
//! second and so had the copied content at the moment between the two passes. **What it does not show:**
//! that no writer was active in between — a write through a memory mapping leaves no trace in the times
//! (the head of `stamp`; the confirmation review obtained a mixed copy in 6 of 30 runs against a program
//! that toggled two files through a mapping), and neither does a program that sets the times back. A
//! stated limit. Otherwise the copy is thrown away and made again, a few times (`ATTEMPTS`); then the run
//! ends as unusable input (`sourcesChanging`, with the name of the file that differed last; a file inside
//! the project that a program keeps writing, a log for example, has this effect on every run). A source
//! that is edited after that changes nothing of the run. What is verified is identified in the report by
//! the identification the verifier computes from the compiled copy.
//!
//! **Nothing an earlier run compiled of the copied sources is used again.** `lake` decides from its trace
//! files whether a compiled file is up to date; its traces follow the text of a source and what the source
//! imports, not a file the source reads while it is elaborated, and it does not look into a compiled file
//! its trace calls up to date. Until the review R8 an area that was, byte for byte, what a run had left was
//! used again, and a changed file of that kind was judged by the stale compilation; until the eleventh
//! directive the packages named by a local path were built in their own directories and judged by their
//! stale compilation in the same way (review R9, N-1).
//!
//! **Why the directory of a run has a name of its own.** A run that is killed can leave a compiler running
//! (on Linux and macOS, when this program itself is killed: `bounded`), and the lock ends with the killed
//! process. Such a compiler writes its output later, into the directory its `lake` was given. The next run
//! removes `.flowtract/build` and builds into a directory with another name (the process id and the time, a
//! name that must not exist when it is made), so whatever a left-over compiler writes, or makes again, is in
//! a directory no later run reads, and the run after that removes it.
//!
//! What this does not cover: a program that writes into the directory of the run while the run holds the
//! lock (the lock is one between runs of Flowtract, not against other programs); a source that reads, while
//! it is elaborated, a file outside the directory of its package (by an absolute path, or by a relative one
//! that leaves the directory: in the copy such a relative path leads elsewhere, and the build fails or
//! reads another file); a package at a fixed revision whose checkout was changed by hand (it is
//! used as it is); the file `.lake/package-overrides.json` of the project,
//! in whose place the copy has the one of `packages::entries`, so that the overrides of the user take no part.
//!
//! Only `.flowtract/build` is ever removed, and only when `.flowtract` and `.flowtract/build` are real
//! directories inside the project (not links, junctions or files): otherwise the run ends and nothing is
//! removed.

use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use flowtract_core::read::sha256_hex;
use flowtract_core::value::{self, Value};

use crate::packages::{self, Lake};
use crate::read;
use crate::stamp::{self, Named, Stamp, Unsettled};

/// The name of the area inside the project directory.
pub(crate) const AREA: &str = ".flowtract";
/// The build directory of the area (relative to the project), in which the directory of a run is made.
pub(crate) const BUILD_DIR: &str = ".flowtract/build";
/// The keys of the root table of a `lakefile.toml` that name where the package is built (Lake 4.36,
/// `Lake.PackageConfig`: the build directory, and inside it the directories of the compiled modules, of the
/// native libraries, of the executables and of the intermediate C files). The lakefiles of the copy have
/// none of them, so that lake's defaults inside the copy apply, whatever the lakefile of the project says.
pub(crate) const OUTPUT_KEYS: [&str; 5] = ["buildDir", "leanLibDir", "nativeLibDir", "binDir", "irDir"];
/// The key of the root table of the `lakefile.toml` of a project that names the directory of the packages
/// lake fetches (`Lake.WorkspaceConfig`).
const PACKAGES_KEY: &str = "packagesDir";
/// The name of the formal package of Flowtract in a lakefile and a manifest.
pub(crate) const FORMAL_PACKAGE: &str = "flowtract-formal";
/// The names of the directories whose content is not copied, at any depth: lake's own directory (build
/// outputs, fetched packages), the build area of Flowtract, the directory of Git.
pub(crate) const NOT_COPIED: [&str; 3] = [".lake", AREA, ".git"];
/// How often the copy of the sources is made before the run gives up because the sources keep changing.
const ATTEMPTS: usize = 3;
/// From the copy of the project (`<project>/.flowtract/build/<run>/project`) to the project.
const TO_PROJECT: &str = "../../../..";

/// What an end decided by this code says.
#[derive(Debug)]
pub(crate) struct Told {
    /// The message: which path, why it is refused, and what to do.
    pub(crate) message: String,
    /// The path the end is about, for a program that reads the end (the member `path` of a JSON end). It is
    /// written as the caller would write it, with `/` below a place the caller named: below the project as
    /// typed, below the directory of a package as the manifest writes it. A directory the manifest names by
    /// an absolute path is written `<package NAME>`. Empty: there is no such path.
    pub(crate) path: String,
}

impl From<String> for Told {
    fn from(message: String) -> Told {
        Told { message, path: String::new() }
    }
}

/// An end about the path `path`.
pub(crate) fn about(path: impl Into<String>, message: String) -> Told {
    Told { message, path: path.into() }
}

/// The path `rel` (with `/`; empty: the place itself) below the place called `place`.
pub(crate) fn below(place: &str, rel: &str) -> String {
    let rel = rel.trim_matches('/');
    if rel.is_empty() {
        place.to_string()
    } else {
        format!("{}/{}", place.trim_end_matches(['/', '\\']), rel)
    }
}

/// The directory `dir` of the package `name`, as the manifest of the project `shown` (as typed) writes it.
fn package_place(shown: &str, name: &str, dir: &str) -> String {
    if Path::new(dir).is_absolute() {
        format!("<package {}>", name)
    } else {
        below(shown, &dir.replace('\\', "/"))
    }
}

/// Why the area cannot be used.
pub(crate) enum Fault {
    /// The cause lies in what the project is (unusable input), with the word for the rule (`cause` of a
    /// JSON end; empty: none): `buildAreaNotOwn`, `sourcesNotCopied`, `namedPathNotFollowed`,
    /// `namedPathAccessDenied`, `namedPathNotUsable`,
    /// `sourcesChanging`, `formalPackageNotOfThisTool`, `packageNotAsPinned`.
    Input(&'static str, Told),
    /// Outside the supported range, with the word for the rule: `lakefileNotToml`.
    Unsupported(&'static str, Told),
    /// A failure of the processing.
    Failed(String),
}

/// A package the manifest names by a local path whose directory this run copied.
pub(crate) struct Package {
    /// Its directory as the manifest of the project names it (relative to the project, or absolute).
    pub(crate) written: String,
    /// Where the copy is.
    pub(crate) copy: PathBuf,
}

/// A directory whose compiled modules are used as `lake` finds them.
pub(crate) struct Found {
    /// Where it is (resolved).
    pub(crate) dir: PathBuf,
    /// Its name in a message (as `Told::path`).
    pub(crate) name: String,
}

/// The copy of the sources of one run (`Area::fill`).
pub(crate) struct Sources {
    /// The copy of the project directory, in which `lake` is started.
    pub(crate) project: PathBuf,
    /// The copied packages.
    pub(crate) packages: Vec<Package>,
    /// The directories whose compiled modules are used as `lake` finds them (resolved): the directory, in
    /// the packages directory of the project, of every package the manifest names at a fixed revision, and
    /// the directory of a package named by a local path under the name of the formal package.
    pub(crate) as_found: Vec<Found>,
    /// The packages directory of the project (resolved), if it is there.
    pub(crate) packages_dir: Option<PathBuf>,
    /// Those of `as_found` that are a package named by a local path under the name of the formal package
    /// (resolved): the loading programs compare every module read from there with the ones they were
    /// built with.
    pub(crate) formal: Vec<PathBuf>,
    /// The description of the compiled artifacts (`read::reading`), read in the same two passes as the
    /// sources, if the run named options for it.
    pub(crate) read: Option<Value>,
    /// The files that were copied, as a saved result records them (`SourceFile`), sorted.
    pub(crate) files: Vec<SourceFile>,
}

/// One copied source file, as a saved result records it (`Flowtract.Verify.Saved.SourceFile`): where it lies
/// (`project`, or `package NAME` for a package required by a local path whose directory is not inside the
/// project, or lies inside it below a directory that is not copied with it), its path below that directory
/// with `/`, and the SHA-256 of its bytes. No absolute path.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct SourceFile {
    pub(crate) place: String,
    pub(crate) path: String,
    pub(crate) sha256: String,
}

/// What a saved result calls the project itself.
pub(crate) const PROJECT_PLACE: &str = "project";

/// What a saved result calls a package that is copied on its own.
fn package_label(name: &str) -> String {
    format!("package {}", name)
}

/// The files among what a pass found: every entry that is a file (a directory ends with `/`; a link that leads
/// nowhere and an entry that is neither a file nor a directory have a word, not a SHA-256, and are not copied).
fn files_found(place: &str, entries: &[Entry]) -> Vec<SourceFile> {
    entries
        .iter()
        .filter(|(rel, what, _)| !rel.ends_with('/') && what.len() == 64 && what.bytes().all(|b| b.is_ascii_hexdigit()))
        .map(|(rel, what, _)| SourceFile { place: place.to_string(), path: rel.clone(), sha256: what.clone() })
        .collect()
}

/// A directory whose files are sources of a project: what it is called in a list of source files
/// (`PROJECT_PLACE`, `package <name>`), and where it is.
pub(crate) struct SourcePlace {
    pub(crate) label: String,
    pub(crate) dir: PathBuf,
}

/// **The directories that hold the sources of the project `project` (resolved)**, by the rule `Area::fill` copies
/// them by: the project directory, and the directory of every package its manifest names by a local path that does
/// not lie inside the project where the copy of the project has it, the formal package excepted. The second part:
/// why there can be more that are not known (then the sources cannot be listed).
pub(crate) fn source_places(project: &Path) -> (Vec<SourcePlace>, Option<String>) {
    let mut places = vec![SourcePlace { label: PROJECT_PLACE.to_string(), dir: project.to_path_buf() }];
    let mut unknown = None;
    let manifest = match fs::read_to_string(project.join("lake-manifest.json")).map_err(|e| e.to_string()).and_then(|t| value::parse(&t)) {
        Ok(m) => m,
        Err(e) => return (places, Some(format!("lake-manifest.json of the project cannot be read ({})", e))),
    };
    for package in manifest.get("packages").map(Value::arr).unwrap_or(&[]) {
        if package.get("type").and_then(Value::str) != Some("path") {
            continue;
        }
        let name = package.get("name").and_then(Value::str).unwrap_or("").trim_start_matches('\u{ab}').trim_end_matches('\u{bb}').to_string();
        if name == FORMAL_PACKAGE {
            continue;
        }
        let Some(dir) = package.get("dir").and_then(Value::str) else {
            unknown = Some(format!("lake-manifest.json names the package {} by a local path without a directory", name));
            continue;
        };
        let original = match project.join(dir).canonicalize() {
            Ok(d) => d,
            Err(e) => {
                unknown = Some(format!("the directory of the package {} cannot be found ({})", name, e));
                continue;
            }
        };
        let in_project = original.strip_prefix(project).ok().is_some_and(|inside| !inside.components().any(|c| NOT_COPIED.iter().any(|n| c.as_os_str().to_string_lossy().eq_ignore_ascii_case(n))));
        if !in_project {
            places.push(SourcePlace { label: package_label(&name), dir: original });
        }
    }
    (places, unknown)
}

/// **The source files in `places` (`source_places`) as they are now**, by the rule `Area::fill` copies them by:
/// directories named `.lake`, `.flowtract` and `.git` left out, no link followed, read once, nothing
/// written. For `docs --results`, which compares them with the list a saved result recorded. `Err`: why they
/// cannot be listed (then the comparison of the sources cannot be made). That this listing and the one of
/// `fill` follow the same rule is this code, not a theorem; a difference between the two can only make the
/// lists differ, never agree for different contents. With every Lean source comes its text, read once more
/// (none: it is not UTF-8 or could not be read); the verifier uses a text only if it has the SHA-256 listed.
pub(crate) fn present_files(places: &[SourcePlace]) -> Result<Vec<(SourceFile, Option<String>)>, String> {
    let mut files = Vec::new();
    for place in places {
        let called = if place.label == PROJECT_PLACE { "the project" } else { &place.label };
        let mut entries = Vec::new();
        pass(&place.dir, "", Reading::First(None), &mut entries).map_err(|u| match u {
            Unread::Changing(rel, why) | Unread::Not(rel, why, _) => format!("{} of {}: {}", if rel.is_empty() { "." } else { &rel }, called, why),
        })?;
        files.extend(files_found(&place.label, &entries).into_iter().map(|f| {
            let text = f.path.ends_with(".lean").then(|| fs::read_to_string(place.dir.join(&f.path)).ok()).flatten();
            (f, text)
        }));
    }
    files.sort();
    Ok(files)
}

/// Why a pass over a tree of sources ended.
enum Unread {
    /// The tree is changing: the path below the root of the pass, and what was seen.
    Changing(String, String),
    /// The tree cannot be copied as it is: the path below the root of the pass, why, and what to do.
    Not(String, String, String),
}

/// One thing a pass found: its path below the root of the pass (with `/`; a directory ends with `/`), what
/// it holds (the SHA-256 of the bytes of a file; a word for a directory and for a link that leads nowhere)
/// and its stamp (`stamp`; none for such a link).
type Entry = (String, String, Option<Stamp>);

/// What to do about a package required by a local path that is not configured by a `lakefile.toml`.
fn to_toml(project: &Path) -> String {
    format!("give the package a lakefile.toml instead (`lake translate-config toml` in its directory writes one from a lakefile.lean; what that file computes in Lean is lost, so compare the two) and remove the lakefile.lean; then, so that lake-manifest.json of the project names lakefile.toml, {}", packages::advice(project, Lake::Update))
}

/// What to do about a link among the sources (`pass` does not know the project: `fill` says the rest).
const NO_LINK: &str = "put the file or the directory itself in the place of the link. For a directory of definitions shared with other projects: make it a Lean package with a lakefile.toml of its own, remove the link, and require the package by a local path (a [[require]] with `name` and `path` in lakefile.toml of the project), after which lake has to write lake-manifest.json again. A link the build does not need can be moved out of the directory";

/// What to do when the copy cannot be written.
const WRITABLE: &str = "check that the build area .flowtract in the project can be written and that the disk has space for a copy of the sources";

/// Which of the two passes over a tree.
#[derive(Clone, Copy)]
enum Reading<'a> {
    /// The first: every file is read and, if a place is given, written below it. The stamp of a file or a
    /// directory is taken before it is read, and not before every time of the stamp lies far enough in the
    /// past for a later write to change it (`Stamp::fresh`).
    First(Option<&'a Path>),
    /// The second: every file is read again. The stamp is taken after the reading, and none of its times
    /// may lie after the start of the copy (the moment given; `Stamp::since`).
    Second(i128),
}

/// One pass over the tree at `at` (`rel`: its path below the root of the pass, with `/`): every file that
/// is not below a directory of `NOT_COPIED` is read and listed in `entries` with the SHA-256 of the bytes
/// read and its stamp; every directory is listed with its stamp. No link is followed: a link (a symbolic
/// link, a junction) that leads to a file or a directory ends the pass (`Unread::Not`), a link that leads
/// nowhere is listed with its own stamp and the place it names, and left out.
fn pass(at: &Path, rel: &str, reading: Reading, entries: &mut Vec<Entry>) -> Result<(), Unread> {
    let named = |rel: &str| if rel.is_empty() { ".".to_string() } else { rel.to_string() };
    let unread = |rel: &str, e: std::io::Error| match e.kind() {
        std::io::ErrorKind::NotFound => Unread::Changing(rel.to_string(), format!("{} was not there any more when it was read", named(rel))),
        _ => Unread::Not(rel.to_string(), format!("it cannot be read ({})", e), "give the user who runs the command the right to read it, or close the program that holds it open; a file the build does not need can be moved out of the directory".to_string()),
    };
    let unsettled = |rel: &str, u: Unsettled| match u {
        Unsettled::Io(e) => unread(rel, e),
        Unsettled::Busy => Unread::Changing(rel.to_string(), format!("{} is being written again and again", named(rel))),
    };
    // a time of a stamp that a write during the copy could have left as it is
    let too_close = |rel: &str| Unread::Changing(rel.to_string(), format!("{} was changed after the copy of the sources had begun (a time of its last change lies after that moment)", named(rel)));
    let to = match reading {
        Reading::First(to) => to,
        Reading::Second(_) => None,
    };
    if let Some(to) = to {
        fs::create_dir_all(to).map_err(|e| Unread::Not(rel.to_string(), format!("its copy cannot be made in the build area ({})", e), WRITABLE.to_string()))?;
    }
    // the stamp of the directory: before its names are read in the first pass, after in the second
    let before = match reading {
        Reading::First(_) => Some(stamp::settled(at, true).map_err(|u| unsettled(rel, u))?.1),
        Reading::Second(_) => None,
    };
    let mut names = Vec::new();
    for entry in fs::read_dir(at).map_err(|e| unread(rel, e))? {
        let name = entry.map_err(|e| unread(rel, e))?.file_name();
        match name.into_string() {
            Ok(name) => names.push(name),
            Err(name) => {
                let at = name.to_string_lossy();
                return Err(Unread::Not(if rel.is_empty() { at.into_owned() } else { format!("{}/{}", rel, at) }, "its name is not Unicode".to_string(), "rename it".to_string()));
            }
        }
    }
    names.sort();
    let stamp_of_directory = match (before, reading) {
        (Some(stamp), _) => stamp,
        (None, Reading::Second(start)) => {
            let stamp = stamp::open(at, true).and_then(|d| stamp::of(&d)).map_err(|e| unread(rel, e))?;
            if stamp.since(start, stamp::now()) {
                return Err(too_close(rel));
            }
            stamp
        }
        (None, Reading::First(_)) => unreachable!("the first pass takes the stamp before"),
    };
    entries.push((format!("{}/", rel), "directory".to_string(), Some(stamp_of_directory)));
    for name in names {
        if NOT_COPIED.contains(&name.as_str()) {
            continue;
        }
        let below = if rel.is_empty() { name.clone() } else { format!("{}/{}", rel, name) };
        // whether a name is one of them depends on the file system when only the letter case differs: no guess
        if let Some(like) = NOT_COPIED.iter().find(|n| name.eq_ignore_ascii_case(n)) {
            return Err(Unread::Not(below, format!("its name is {} in another letter case, and whether it is that directory, which is not copied, depends on the file system", like), format!("rename it (to {} if it is meant to be that directory)", like)));
        }
        let path = at.join(&name);
        // the entry itself, not what a link leads to
        let kind = fs::symlink_metadata(&path).map_err(|e| unread(&below, e))?;
        if kind.file_type().is_symlink() {
            match fs::metadata(&path) {
                // a link that leads nowhere (an editor's lock file is one): the build cannot read it either
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    let leads = fs::read_link(&path).map(|t| t.to_string_lossy().into_owned()).unwrap_or_default();
                    let stamp = stamp::of_link(&path).map_err(|e| unread(&below, e))?;
                    entries.push((below, format!("link that leads nowhere: {}", leads), Some(stamp)));
                    continue;
                }
                Err(e) => return Err(unread(&below, e)),
                Ok(_) => {
                    return Err(Unread::Not(
                        below,
                        "it is a link (a symbolic link or a junction) to a file or a directory. The copy of the sources follows no link: what a link leads to can be exchanged without a trace in the directory that is copied, so that a copy through it need not be the content of one moment".to_string(),
                        NO_LINK.to_string(),
                    ))
                }
            }
        }
        if kind.is_dir() {
            let copy = to.map(|t| t.join(&name));
            let reading = match reading {
                Reading::First(_) => Reading::First(copy.as_deref()),
                second => second,
            };
            pass(&path, &below, reading, entries)?;
        } else if kind.is_file() {
            use std::io::Read;
            let mut content = Vec::new();
            let stamp = match reading {
                Reading::First(_) => {
                    let (mut file, stamp) = stamp::settled(&path, false).map_err(|u| unsettled(&below, u))?;
                    file.read_to_end(&mut content).map_err(|e| unread(&below, e))?;
                    stamp
                }
                Reading::Second(start) => {
                    let mut file = stamp::open(&path, false).map_err(|e| unread(&below, e))?;
                    file.read_to_end(&mut content).map_err(|e| unread(&below, e))?;
                    let stamp = stamp::of(&file).map_err(|e| unread(&below, e))?;
                    if stamp.since(start, stamp::now()) {
                        return Err(too_close(&below));
                    }
                    stamp
                }
            };
            if let Some(to) = to {
                let copy = to.join(&name);
                fs::write(&copy, &content).map_err(|e| Unread::Not(below.clone(), format!("its copy cannot be written into the build area ({})", e), WRITABLE.to_string()))?;
                // what a build may start (a script a lakefile names) stays startable; the copy itself stays
                // writable for this program, whatever the source allows
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    let _ = fs::set_permissions(&copy, fs::Permissions::from_mode(kind.permissions().mode() | 0o600));
                }
            }
            entries.push((below, sha256_hex(&content), Some(stamp)));
        } else {
            // neither a file nor a directory (a pipe, a socket, a device): the build cannot use it as a source
            entries.push((below, "neither a file nor a directory".to_string(), None));
        }
    }
    Ok(())
}

/// A TOML basic string with the text `s`.
fn toml_string(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' | '\\' => {
                out.push('\\');
                out.push(c);
            }
            c if (c as u32) < 0x20 || c as u32 == 0x7f => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// `dir`, a path the manifest of the project wrote relative to the project, as seen from the copy of the
/// project (with `/`); an absolute path stays.
fn from_copy(dir: &str) -> String {
    if Path::new(dir).is_absolute() {
        dir.to_string()
    } else {
        format!("{}/{}", TO_PROJECT, dir.replace('\\', "/"))
    }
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
/// lakefile, leaves such files), trying again for a while: a compiler an interrupted run left behind may
/// write into the tree while it is removed, and on Windows a virus scanner or an indexer ordinarily holds files
/// that were just written, for seconds on a busy machine. Such a file must not end a verification.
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
    for attempt in 0..HELD_ATTEMPTS {
        match fs::remove_dir_all(root) {
            Ok(()) => return Ok(()),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(e) => last = Err(e),
        }
        if attempt == 0 {
            writable(root);
        }
        std::thread::sleep(HELD_PAUSE);
    }
    last
}

/// How often, and how far apart, something that another program holds is tried again: about ten seconds.
const HELD_ATTEMPTS: usize = 50;
const HELD_PAUSE: Duration = Duration::from_millis(200);

/// Makes the directory `at`, whose predecessor of the same name was just removed: on Windows the name stays taken,
/// and access to it is denied, until the last program that has the old directory open closes it.
fn make_again(at: &Path) -> std::io::Result<()> {
    for _ in 1..HELD_ATTEMPTS {
        match fs::create_dir(at) {
            Err(e) if cfg!(windows) && e.kind() == std::io::ErrorKind::PermissionDenied => std::thread::sleep(HELD_PAUSE),
            end => return end,
        }
    }
    fs::create_dir(at)
}

/// The area of one project, locked by this run.
pub(crate) struct Area {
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
            Fault::Input(
                "buildAreaNotOwn",
                about(
                    below(shown, name),
                    format!(
                        "{} is not a directory or file of its own inside the Lean project (it is a link, a junction or of another kind, or it resolves to another place): Flowtract builds the project into its own build area {}, of which it removes the directory {} at the start of every run, and it removes and writes nothing that is not really inside the project. What to do: look at what is at that place and move it away; the next run makes the area itself. Nothing was removed or built",
                        below(shown, name),
                        AREA,
                        BUILD_DIR
                    ),
                ),
            )
        };
        match real_directory(&dir) {
            // another run may make it at the same moment: that it is there afterwards is what counts
            None => match fs::create_dir(&dir) {
                Err(e) if e.kind() != std::io::ErrorKind::AlreadyExists => {
                    return Err(Fault::Failed(format!("the build area {} could not be created in the Lean project {} ({}): nothing was built", AREA, shown, e)));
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
        // the file of Flowtract's own: a regular file of the area, or not there yet
        if fs::symlink_metadata(dir.join("lock")).is_ok_and(|m| !m.is_file()) {
            return Err(not_own(&format!("{}/lock", AREA)));
        }
        let lock_file = dir.join("lock");
        let lock = fs::OpenOptions::new().create(true).truncate(false).write(true).open(&lock_file).map_err(|e| Fault::Failed(format!("the lock file of the build area {} of the Lean project {} could not be opened ({}): nothing was built", AREA, shown, e)))?;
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
                    return Err(Fault::Failed(format!("the build area {} of the Lean project {} could not be locked ({}): nothing was built", AREA, shown, e)));
                }
            }
        }
        // the file that is locked is the file at that place now (the area was not exchanged while this run
        // opened the file or waited for the lock): another file there would be another lock
        let compared = stamp::of(&lock).and_then(|held| Ok(real_directory(&dir) == Some(true) && fs::symlink_metadata(&lock_file)?.is_file() && stamp::of(&stamp::open(&lock_file, false)?)?.same_entry(&held)));
        if !matches!(compared, Ok(true)) {
            let said = compared.err().map(|e| format!(" (it could not be compared: {})", e)).unwrap_or_default();
            return Err(Fault::Input(
                "sourcesChanging",
                about(
                    below(shown, AREA),
                    format!("the lock file {}/lock is not the file this run has locked{}: the build area was removed, exchanged or made again while the run opened it or waited for the lock. What to do: run the command again, and do not remove {} while a run of Flowtract is going on; nothing was built", below(shown, AREA), said, AREA),
                ),
            ));
        }
        Ok(Area { run: build.clone(), cache: build.clone(), build, _lock: lock })
    }

    /// The start of a run, under the lock: `.flowtract/build` is removed with everything in it and made
    /// again with the directory of this run and the directory of lake's artifact cache in it, both new and
    /// empty.
    pub(crate) fn begin(&mut self, shown: &str) -> Result<(), Fault> {
        let failed = |what: &str, e: std::io::Error| Fault::Failed(format!("{} of the build area {} of the Lean project {} ({}): is another program using the files? Nothing was built", what, AREA, shown, e));
        match real_directory(&self.build) {
            None => {}
            Some(true) => remove_tree(&self.build).map_err(|e| failed("the build directory could not be removed", e))?,
            Some(false) => return Err(Fault::Input("buildAreaNotOwn", about(below(shown, BUILD_DIR), format!("{} is not a directory of its own inside the project. What to do: look at what is at that place and move it away; nothing was removed or built", below(shown, BUILD_DIR))))),
        }
        make_again(&self.build).map_err(|e| failed("the build directory could not be made", e))?;
        // names no directory of an earlier run had: the process id and the time. `create_dir` fails if
        // something is there, so both directories are new and empty.
        let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let name = format!("{:x}-{:x}", stamp, std::process::id());
        self.run = self.build.join(format!("r{}", name));
        self.cache = self.build.join(format!("c{}", name));
        for made in [&self.run, &self.cache] {
            fs::create_dir(made).map_err(|e| failed("a directory of the run could not be made in the build directory", e))?;
        }
        Ok(())
    }

    /// The directory of the run as it is named to the caller: relative to the project, with `/`.
    pub(crate) fn run_name(&self) -> String {
        format!("{}/{}", BUILD_DIR, self.run.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default())
    }

    /// **The copy of the sources**, after `begin`: the directory of the project `project` (resolved) and
    /// the directory of every package its manifest names by a local path (wherever it lies; the one
    /// offered as the formal package excepted) are copied into the directory of the run, as one consistent
    /// content (the head of this file says what is copied and why the content is
    /// that of one moment), and the lakefiles and the manifest of the copy are written. `shown`: the project
    /// as the caller typed it.
    pub(crate) fn fill(&self, project: &Path, typed: &Path, shown: &str, artifacts: Option<&[(String, String)]>) -> Result<Sources, Fault> {
        // which path, why it is refused, what to do
        let not_copied = |path: String, why: String, remedy: &str| {
            let message = format!("the sources of the Lean project {} cannot be copied into its build area {}, where Flowtract builds them. Refused: {}. Why: {}. What to do: {}. Nothing was built", shown, AREA, path, why, remedy);
            Fault::Input("sourcesNotCopied", about(path, message))
        };
        let not_followed = |named: &Named, by: &stamp::Blocked| Fault::Input(by.cause(), about(named.typed.clone(), format!("{}. Nothing was built", named.blocked(by))));
        // the remedy of a file that is not copied, with the rest where it needs lake
        let in_full = |remedy: String| if remedy == NO_LINK { format!("{}. How lake writes it: {}", remedy, packages::advice(project, Lake::Update)) } else { remedy };
        // a change of the lakefile, and then lake
        let and_update = |change: &str| format!("{}; then {}", change, packages::advice(project, Lake::Update));
        let the_manifest = below(shown, "lake-manifest.json");
        let (at_project, at_packages) = (self.run.join("project"), self.run.join("packages"));
        // the last difference: the path, and what was seen
        let mut difference = (String::new(), String::new());
        'attempts: for attempt in 0..ATTEMPTS {
            if attempt > 0 {
                for made in [&at_project, &at_packages] {
                    remove_tree(made).map_err(|e| Fault::Failed(format!("a copy of the sources of the Lean project {} could not be removed from the build area {} ({}); nothing was built", shown, AREA, e)))?;
                }
                std::thread::sleep(Duration::from_millis(300));
            }
            // --- the first pass: the project is read and copied. `first`: per root that is read, where it
            // is, what it is called and what the pass found
            let start = stamp::now();
            // --- the paths the caller names — the project, the artifacts — are pinned in one step before
            // anything is read: the place each leads to, and the chain of the entries on the way
            // (`stamp::pin`). `chains`: the named paths
            let mut chains: Vec<Named> = vec![Named { called: "the directory of the Lean project".to_string(), typed: shown.to_string(), path: stamp::absolute(typed) }];
            chains.extend(artifacts.map(read::named).unwrap_or_default());
            let chain_moves = |chains: &[Named], i: usize| (chains[i].typed.clone(), format!("{}: a link or a directory at or above it was exchanged or pointed elsewhere while the sources and the artifacts were read", chains[i].called));
            let mut pins = match stamp::pin(&Named::paths(&chains), true) {
                Ok(pins) => pins,
                Err(stamp::Unpinned(i, Some(by))) => return Err(not_followed(&chains[i], &by)),
                Err(stamp::Unpinned(i, None)) => {
                    difference = chain_moves(&chains, i);
                    continue;
                }
            };
            let named_artifacts = pins.len();
            // the project is the directory whose build area this run has locked: a path that leads
            // elsewhere now (a link at or above it was pointed elsewhere while the run waited for the
            // lock) is not followed there, and the run does not go on with the earlier place either
            if pins[0].place.as_deref().ok() != Some(project) {
                return Err(Fault::Input(
                    "sourcesChanging",
                    about(
                        shown,
                        format!(
                            "the path of the Lean project {} leads to another directory now than when the run began (a link at or above it was exchanged or pointed elsewhere, while the run waited for the lock of the build area {} or just before): the run has locked the build area of the earlier directory and reads nothing of either. What to do: run the command again; nothing was built",
                            shown, AREA
                        ),
                    ),
                ));
            }
            let mut entries = Vec::new();
            let copied_project = pass(project, "", Reading::First(Some(&at_project)), &mut entries);
            let mut first: Vec<(PathBuf, String, String, Vec<Entry>)> = vec![(project.to_path_buf(), shown.to_string(), PROJECT_PLACE.to_string(), entries)];
            match copied_project {
                Ok(()) => {}
                Err(Unread::Changing(rel, what)) => {
                    difference = (below(shown, &rel), what);
                    continue;
                }
                Err(Unread::Not(rel, why, remedy)) => return Err(not_copied(below(shown, &rel), why, &in_full(remedy))),
            }
            // --- the manifest, as copied: which packages are named by a local path
            let manifest_file = at_project.join("lake-manifest.json");
            let mut manifest = fs::read_to_string(&manifest_file).map_err(|e| e.to_string()).and_then(|t| value::parse(&t)).map_err(|e| not_copied(the_manifest.clone(), format!("it cannot be read as a manifest of lake ({})", e), &packages::advice(project, Lake::Update)))?;
            let written_packages = manifest.get("packagesDir").and_then(Value::str).unwrap_or(".lake/packages").to_string();
            let packages_dir = crate::translate::located(&project.join(&written_packages));
            // per package of the manifest: where the manifest of the copy places it (`None`: as written)
            let mut placed: Vec<Option<String>> = Vec::new();
            let mut copied: Vec<Package> = Vec::new();
            let mut as_found: Vec<Found> = Vec::new();
            let mut formal: Vec<PathBuf> = Vec::new();
            // the directories named by a local path so far, with the name of the package
            let mut named: Vec<(PathBuf, String)> = vec![(project.to_path_buf(), "the project itself".to_string())];
            let listed: Vec<Value> = match manifest.get("packages") {
                Some(Value::Arr(ps)) => ps.clone(),
                None => Vec::new(),
                Some(_) => return Err(not_copied(the_manifest.clone(), "its packages are not a list".into(), &packages::advice(project, Lake::Update))),
            };
            // the packages at a fixed revision are looked at before lake is started, all of them (`packages`): lake
            // would fetch or check out what is missing, and git would take a damaged one for a part of the
            // repository above it
            let name_in_manifest = |p: &Value| p.get("name").and_then(Value::str).unwrap_or("").trim_start_matches('\u{ab}').trim_end_matches('\u{bb}').to_string();
            let mut pinned: Vec<packages::Pinned> = Vec::new();
            for package in listed.iter().filter(|p| p.get("type").and_then(Value::str) == Some("git")) {
                let plain = packages::name_of(package);
                if !packages::is_directory_name(&plain) {
                    return Err(not_copied(the_manifest.clone(), format!("it names a package at a revision of a repository under a name that is no name of a directory ({})", name_in_manifest(package)), &and_update("correct the name of the package in its [[require]] in lakefile.toml")));
                }
                let dir = packages_dir.clone().unwrap_or_else(|| project.join(&written_packages)).join(&plain);
                pinned.push(packages::Pinned { name: plain, dir, rev: package.get("rev").and_then(Value::str).unwrap_or("").to_string() });
            }
            let pinned_place = |plain: &str| if Path::new(&written_packages).is_absolute() { format!("<package {}>", plain) } else { package_place(shown, plain, &below(&written_packages, plain)) };
            if let Some((first, why)) = packages::faults(project, &written_packages, &pinned) {
                return Err(Fault::Input(
                    "packageNotAsPinned",
                    about(pinned_place(&pinned[first].name), format!("packages of the Lean project {} that lake-manifest.json names at a fixed revision of a repository cannot be used. {}. lake was not started, and nothing was fetched or built", shown, why)),
                ));
            }
            let mut pinned = pinned.into_iter();
            for package in &listed {
                let name = name_in_manifest(package);
                match package.get("type").and_then(Value::str) {
                    // at a fixed revision: used as lake finds it, in its own directory of the packages directory
                    Some("git") => {
                        if let Some(p) = pinned.next() {
                            as_found.push(Found { dir: p.dir, name: pinned_place(&p.name) });
                        }
                        placed.push(None)
                    }
                    // by the kind of the entry alone: a package named by a local path is never used as
                    // found because of the place it lies in
                    Some("path") => {
                        let Some(dir) = package.get("dir").and_then(Value::str) else {
                            return Err(not_copied(the_manifest.clone(), format!("it names the package {} by a local path without a directory", name), &packages::advice(project, Lake::Update)));
                        };
                        // lake reads the configuration the manifest names: only the file whose output
                        // directories this code takes out is read as the configuration of a copied package
                        let config = package.get("configFile").and_then(Value::str).unwrap_or("lakefile.toml");
                        if config != "lakefile.toml" {
                            // the file that has to go, where it is the lakefile in Lean; otherwise the manifest
                            let at = if config == "lakefile.lean" { below(&package_place(shown, &name, dir), config) } else { the_manifest.clone() };
                            return Err(Fault::Unsupported(
                                "lakefileNotToml",
                                about(
                                    at.clone(),
                                    format!(
                                        "{}: {} names {} as the configuration file of the package {}, which is required by a local path. Why this is outside the supported range: such a package is copied and built in every run with its lakefile.toml, in which Flowtract takes out the output directories, and it has no such way for a lakefile.lean or a file with another name. What to do: {}; nothing was built",
                                        at, the_manifest, config, name, to_toml(project)
                                    ),
                                ),
                            ));
                        }
                        // the directory the manifest names, from the pinned project: pinned like a path the
                        // caller names (a link at or above it is followed, and is among what must not change)
                        // what the directory is called in a message: as the manifest writes it, but no absolute path
                        let place = package_place(shown, &name, dir);
                        chains.push(Named { called: format!("the directory of the package {}", name), typed: place.clone(), path: stamp::absolute(&project.join(dir)) });
                        let pin = match stamp::pin(&Named::paths(&chains[chains.len() - 1..]), true) {
                            Ok(mut pins) => pins.remove(0),
                            Err(stamp::Unpinned(_, Some(by))) => return Err(not_followed(&chains[chains.len() - 1], &by)),
                            Err(stamp::Unpinned(_, None)) => {
                                difference = chain_moves(&chains, chains.len() - 1);
                                continue 'attempts;
                            }
                        };
                        let original = pin.place.clone().map_err(|(_, e)| {
                            not_copied(place.clone(), format!("lake-manifest.json names it as the directory of the package {}, and it cannot be found ({})", name, e), &and_update("put the package there, or correct `path` in its [[require]] in lakefile.toml"))
                        })?;
                        pins.push(pin);
                        if let Some((_, other)) = named.iter().find(|(d, _)| *d == original) {
                            return Err(not_copied(place, format!("lake-manifest.json names this directory twice by a local path, as the package {} and as {}, and one directory is one package", name, other), &and_update("remove one of the two [[require]] from lakefile.toml (of the project, or of the package that has it)")));
                        }
                        named.push((original.clone(), format!("the package {}", name)));
                        // the manifest has `"configFile": "lakefile.toml"`; what the copy places is that file
                        if name == FORMAL_PACKAGE {
                            // offered as the formal package: used where it is, and compared by the programs that load it
                            let lakefile = fs::read_to_string(original.join("lakefile.toml")).ok();
                            let plain = lakefile.as_deref().is_some_and(|text| generated_lakefile(text, None).as_deref() == Some(text));
                            if !plain || fs::symlink_metadata(original.join("lakefile.lean")).is_ok() {
                                return Err(Fault::Input(
                                    "formalPackageNotOfThisTool",
                                    about(
                                        place.clone(),
                                        format!(
                                            "the package in {} is required by a local path under the name of the formal package of Flowtract ({}) and is not configured as the formal package is: it has no lakefile.toml that can be read, has a lakefile.lean, or its lakefile.toml names an output directory ({}). Why it is refused: the formal package is used without being built again in the run, and only where it is built into its own default directories. What to do: require the formal package that belongs to this version of Flowtract, unchanged; or, if this is a package of your own, give it another name in its lakefile.toml and in the [[require]], so that it is copied and built in every run. Then {}; nothing was built",
                                            place,
                                            name,
                                            OUTPUT_KEYS.join(", "),
                                            packages::advice(project, Lake::Update)
                                        ),
                                    ),
                                ));
                            }
                            formal.push(original.clone());
                            as_found.push(Found { dir: original, name: place });
                            placed.push(Some(from_copy(dir)));
                            continue;
                        }
                        let in_project = original.strip_prefix(project).ok().filter(|inside| !inside.components().any(|c| NOT_COPIED.iter().any(|n| c.as_os_str().to_string_lossy().eq_ignore_ascii_case(n))));
                        let copy = if let Some(inside) = in_project {
                            // inside the project, where the copy of the project has it: at the same place
                            placed.push(None);
                            at_project.join(inside)
                        } else {
                            // anywhere else — outside the project, or inside it below a directory that is
                            // not copied with it (the packages directory of lake among them): a copy of its own
                            let at = at_packages.join(format!("p{}", placed.len()));
                            let mut entries = Vec::new();
                            match pass(&original, "", Reading::First(Some(&at)), &mut entries) {
                                Ok(()) => {}
                                Err(Unread::Changing(rel, what)) => {
                                    difference = (below(&place, &rel), what);
                                    continue 'attempts;
                                }
                                Err(Unread::Not(rel, why, remedy)) => return Err(not_copied(below(&place, &rel), format!("{} (it belongs to the package {}, which is required by a local path and copied like the project)", why, name), &in_full(remedy))),
                            }
                            first.push((original, place.clone(), package_label(&name), entries));
                            placed.push(Some(format!("../packages/{}", at.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default())));
                            at
                        };
                        // the copy is built with a lakefile.toml whose output directories are taken out;
                        // there is no such way for a lakefile written in Lean (which lake prefers)
                        if fs::symlink_metadata(copy.join("lakefile.lean")).is_ok() {
                            return Err(Fault::Unsupported(
                                "lakefileNotToml",
                                about(
                                    below(&place, "lakefile.lean"),
                                    format!(
                                        "{} configures the package {}, which is required by a local path, in Lean. Why this is outside the supported range: such a package is copied and built in every run with a lakefile.toml, in which Flowtract takes out the output directories, and it has no such way for a lakefile written in Lean. What to do: {}. (A package required at a fixed revision of a repository may have a lakefile.lean.) Nothing was built",
                                        below(&place, "lakefile.lean"),
                                        name,
                                        to_toml(project)
                                    ),
                                ),
                            ));
                        }
                        if fs::read_to_string(copy.join("lakefile.toml")).ok().and_then(|user| generated_lakefile(&user, None)).is_none() {
                            return Err(not_copied(below(&place, "lakefile.toml"), format!("the package {}, which is required by a local path, has no such file, or one that cannot be read as TOML far enough to take out the output directories (a string or a bracket of its root table does not end, or a key has an escape TOML does not have)", name), "give the package a lakefile.toml with which lake builds it"));
                        }
                        copied.push(Package { written: dir.to_string(), copy });
                    }
                    other => return Err(not_copied(the_manifest.clone(), format!("it names the package {} in a way this version does not know (type {})", name, other.unwrap_or("not given")), &and_update("require the package by a local path or at a revision of a Git repository in lakefile.toml"))),
                }
            }
            // --- the compiled artifacts, in the same passes: their first reading after the first reading
            // of the sources and before any second reading
            let artifacts_first = artifacts.map(|options| read::reading(options, read::Reading::First, &pins[1..named_artifacts]));
            // --- the second pass: everything that was copied is read again and compared, bytes and stamps
            for (root, place, _, was) in &first {
                let mut now = Vec::new();
                match pass(root, "", Reading::Second(start), &mut now) {
                    Ok(()) if now == *was => {}
                    Ok(()) => {
                        let differs = now.iter().find(|f| !was.contains(f)).or_else(|| was.iter().find(|f| !now.contains(f))).map(|f| f.0.clone()).unwrap_or_default();
                        difference = (below(place, &differs), "it was changed, replaced, added or removed while the sources were copied (its bytes, or which file it is, its size or the times of its last change)".to_string());
                        continue 'attempts;
                    }
                    Err(Unread::Changing(rel, e)) | Err(Unread::Not(rel, e, _)) => {
                        difference = (below(place, &rel), e);
                        continue 'attempts;
                    }
                }
            }
            let read = match (artifacts, artifacts_first) {
                (Some(options), Some(first)) => {
                    let second = read::reading(options, read::Reading::Second(start), &pins[1..named_artifacts]);
                    if let Err((path, what)) = read::agree(options, &first, &second) {
                        difference = (path, format!("in the compiled artifacts: {}", what));
                        continue 'attempts;
                    }
                    Some(second.0)
                }
                _ => None,
            };
            // --- every named path, and the directory of every copied package, leads the same way as
            // before the first readings: pinned again in one step, and compared
            match stamp::pin(&Named::paths(&chains), false) {
                Ok(again) if again == pins && !again.iter().any(|p| p.since(start, stamp::now())) => {}
                Ok(again) => {
                    difference = chain_moves(&chains, (0..pins.len()).find(|&i| again.get(i) != pins.get(i) || pins[i].since(start, stamp::now())).unwrap_or(0));
                    continue 'attempts;
                }
                Err(stamp::Unpinned(i, _)) => {
                    difference = chain_moves(&chains, i);
                    continue 'attempts;
                }
            }
            // --- the copy is the content of one moment: its lakefiles and its manifest
            let cannot = |what: &str, e: std::io::Error| Fault::Failed(format!("{} of the copy of the sources of the Lean project {} could not be written into the build area {} ({}); nothing was built", what, shown, AREA, e));
            let packages_from_copy = from_copy(&written_packages);
            if let Value::Obj(members) = &mut manifest {
                members.retain(|(k, _)| k != "packagesDir");
                members.push(("packagesDir".to_string(), Value::s(&packages_from_copy)));
                for (k, v) in members.iter_mut() {
                    let (true, Value::Arr(packages)) = (k == "packages", v) else { continue };
                    for (package, place) in packages.iter_mut().zip(&placed) {
                        if let (Value::Obj(fields), Some(place)) = (package, place) {
                            for (k, v) in fields.iter_mut() {
                                if k == "dir" {
                                    *v = Value::s(place);
                                }
                            }
                        }
                    }
                }
            }
            fs::write(&manifest_file, manifest.text()).map_err(|e| cannot("the manifest", e))?;
            // where the packages are, in the file in which lake looks for it: it runs no git for them then, and the
            // manifest still names them as the lakefile does (the file of the user is not copied)
            let told = at_project.join(".lake").join("package-overrides.json");
            fs::create_dir_all(at_project.join(".lake")).and_then(|_| fs::write(&told, packages::entries(&manifest, &[], &packages_from_copy).text())).map_err(|e| cannot("the list of the packages", e))?;
            let lakefile = at_project.join("lakefile.toml");
            let user = fs::read_to_string(&lakefile).map_err(|e| Fault::Input("", about(below(shown, "lakefile.toml"), format!("lakefile.toml of the Lean project {}: {}; nothing was built", shown, e))))?;
            let Some(own) = generated_lakefile(&user, Some(&packages_from_copy)) else {
                return Err(Fault::Input("", about(below(shown, "lakefile.toml"), format!("lakefile.toml of the Lean project {} cannot be read as TOML far enough to take out the output directories (a string or a bracket of its root table does not end, or a key has an escape TOML does not have); nothing was built", shown))));
            };
            fs::write(&lakefile, own).map_err(|e| cannot("the lakefile", e))?;
            for package in &copied {
                let lakefile = package.copy.join("lakefile.toml");
                // looked at when the package was placed: there, and readable
                let Some(own) = fs::read_to_string(&lakefile).ok().and_then(|user| generated_lakefile(&user, None)) else {
                    return Err(Fault::Failed(format!("the lakefile of a copied package of the Lean project {} could not be read again in the build area {}; nothing was built", shown, AREA)));
                };
                fs::write(&lakefile, own).map_err(|e| cannot("the lakefile of a package", e))?;
            }
            let mut files: Vec<SourceFile> = first.iter().flat_map(|(_, _, label, entries)| files_found(label, entries)).collect();
            files.sort();
            return Ok(Sources { project: at_project, packages: copied, as_found, packages_dir, formal, read, files });
        }
        Err(Fault::Input(
            "sourcesChanging",
            about(
                difference.0.clone(),
                format!(
                    "the sources of the Lean project {} or the compiled artifacts kept changing while they were read and the sources copied into the build area {} ({} attempts). The last difference, at {}: {}. Flowtract verifies one consistent content of the sources and of the artifacts, the one they have at one moment after the run has taken the lock of the build area. What to do: wait until nothing is writing them (an editor that saves, a compile of Dataform or dbt, a generator, a file synchronisation) and run the command again. If it is a file that a program keeps writing, a log for example, every run ends like this: keep it outside the directories of the project and of the packages required by a local path, or below a directory named .lake or .git, which are not copied; nothing was built",
                    shown,
                    AREA,
                    ATTEMPTS,
                    if difference.0.is_empty() { "no single path" } else { &difference.0 },
                    difference.1
                ),
            ),
        ))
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

/// **A lakefile of the copy**: the text `user` of a `lakefile.toml` with the keys of `OUTPUT_KEYS` taken
/// out (lake's defaults inside the directory of the package apply), so that nothing the package builds is
/// written outside its copy, whatever the lakefile names. `packages`: for the lakefile of the project, the
/// directory of the packages lake fetches, as seen from the copy — the key `packagesDir` is taken out too
/// and set to it, in a new first line; `None` for the lakefile of a package, to which no line is added.
/// The keys are keys of the root table, which ends at the first table header: a line with one of them is
/// taken out (a key may be given once, and a key written as a string with escapes is the key it spells).
/// Everything else is kept as it is. `None`: the text cannot be read far enough to find the keys of the
/// root table (a string or a bracket that does not end, an escape TOML does not have).
pub(crate) fn generated_lakefile(user: &str, packages: Option<&str>) -> Option<String> {
    let s: Vec<char> = user.chars().collect();
    let mut out = packages.map(|p| format!("{} = {}\n", PACKAGES_KEY, toml_string(p))).unwrap_or_default();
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
        if parts == 1 && (OUTPUT_KEYS.contains(&key.as_str()) || (packages.is_some() && key == PACKAGES_KEY)) {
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

    /// The two passes over the tree at `root`, with `between` done after the first; whether they agree.
    fn agree(root: &Path, between: impl FnOnce()) -> bool {
        let start = stamp::now();
        let (mut first, mut second) = (Vec::new(), Vec::new());
        assert!(pass(root, "", Reading::First(None), &mut first).is_ok());
        between();
        pass(root, "", Reading::Second(start), &mut second).is_ok() && first == second
    }

    // What no proof covers: that a file changed and changed back between the two readings of the copy of
    // the sources is seen, although both readings give the same bytes (the file system and this code).
    #[test]
    fn a_change_between_the_readings_is_seen_also_when_the_bytes_are_the_same() {
        let root = std::env::temp_dir().join(format!("flowtract-area-test-{:x}-{:x}", std::process::id(), stamp::now()));
        fs::create_dir_all(root.join("inner")).unwrap();
        let file = root.join("inner").join("a.txt");
        fs::write(&file, b"content").unwrap();
        fs::write(root.join("b.txt"), b"other").unwrap();
        // nothing is done: the passes agree (reading a file changes nothing of its stamp)
        assert!(agree(&root, || {}));
        // replaced by a file with the same bytes (written beside, moved over it)
        assert!(!agree(&root, || {
            fs::write(root.join("inner").join("a.new"), b"content").unwrap();
            fs::rename(root.join("inner").join("a.new"), &file).unwrap();
        }));
        // written again in place with the same bytes
        assert!(!agree(&root, || fs::write(&file, b"content").unwrap()));
        // a file added and removed again: the names are the same before and after
        assert!(!agree(&root, || {
            fs::write(root.join("inner").join("c.txt"), b"x").unwrap();
            fs::remove_file(root.join("inner").join("c.txt")).unwrap();
        }));
        // and afterwards, with nothing done, they agree again
        assert!(agree(&root, || {}));
        // no link is followed: a link that leads nowhere is left out, a link to a file or a directory ends the pass
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink("nowhere", root.join("lock")).unwrap();
            assert!(agree(&root, || {}));
            for target in ["b.txt", "inner"] {
                std::os::unix::fs::symlink(target, root.join("link")).unwrap();
                assert!(matches!(pass(&root, "", Reading::First(None), &mut Vec::new()), Err(Unread::Not(_, _, _))));
                fs::remove_file(root.join("link")).unwrap();
            }
        }
        let _ = fs::remove_dir_all(&root);
    }

    // What no proof covers: the edit of the lakefile is program code of the shell.
    #[test]
    fn lakefile_loses_its_output_directories() {
        let packages = "../../../../.lake/packages";
        let made = |user: &str| generated_lakefile(user, Some(packages));
        let head = format!("packagesDir = \"{}\"\n", packages);
        // no key of its own
        assert_eq!(made("name = \"p\"\n[[lean_lib]]\nname = \"P\"\n").unwrap(), format!("{}name = \"p\"\n[[lean_lib]]\nname = \"P\"\n", head));
        // a key of its own, in several spellings, is taken out; the same word elsewhere is kept
        for own in ["buildDir = \"out\"", "\"buildDir\"=\"out\" # x", "'buildDir' = '''a\nb'''", "buildDir = \"\"\"a\n[x]\n\"\"\"", "\"build\\u0044ir\" = \"out\"", "irDir = \"../../.lake/build/ir\"", "\"lean\\x4cibDir\" = 'mylib'", "packagesDir = \"elsewhere\""] {
            let user = format!("name = \"p\"\n{}\ntargets = [\n  [\"buildDir = 1\"], # [\n]\n[[lean_lib]]\nbuildDir = \"kept\"\n", own);
            assert_eq!(made(&user).unwrap(), format!("{}name = \"p\"\n\ntargets = [\n  [\"buildDir = 1\"], # [\n]\n[[lean_lib]]\nbuildDir = \"kept\"\n", head), "{}", own);
        }
        // every output directory of the package at once
        let all = "binDir = \"b\"\nnativeLibDir = \"n\"\nname = \"p\"\nleanLibDir = \"l\"\nirDir = \"i\"\nbuildDir = \"o\"\n";
        assert_eq!(made(all).unwrap(), format!("{}\n\nname = \"p\"\n\n\n\n", head));
        // the lakefile of a package: no line is added, and its packages directory is not a key that counts
        assert_eq!(generated_lakefile("buildDir = \"o\"\npackagesDir = \"x\"\nname = \"p\"\n", None).unwrap(), "\npackagesDir = \"x\"\nname = \"p\"\n");
        // a text that does not end its string or bracket, or has an escape TOML does not have in a key
        assert!(made("name = \"p\nx = 1\n").is_none());
        assert!(made("x = [1,\n").is_none());
        assert!(made("\"a\\qb\" = 1\n").is_none());
        assert_eq!(toml_string("a\\b\"c"), "\"a\\\\b\\\"c\"");
    }

    // The copy of the sources is program code of the shell: what is copied, what is left out, and where the
    // manifest of the copy places the packages.
    #[test]
    fn sources_are_copied_without_build_outputs() {
        let root = std::env::temp_dir().join(format!("flowtract-area-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let (project, helper, formal) = (root.join("proj"), root.join("helper"), root.join("formal"));
        let inner = project.join(".lake/packages/inner");
        for d in [project.join("P"), project.join(".lake/build"), project.join(".git"), helper.join(".lake"), formal.clone(), inner.clone()] {
            fs::create_dir_all(d).unwrap();
        }
        fs::write(project.join("lakefile.toml"), "name = \"p\"\nbuildDir = \"out\"\n").unwrap();
        fs::write(
            project.join("lake-manifest.json"),
            "{\"version\": \"1.3.0\", \"packagesDir\": \".lake/packages\", \"packages\": [{\"type\": \"path\", \"name\": \"helper\", \"dir\": \"../helper\"}, {\"type\": \"git\", \"name\": \"fetched\", \"rev\": \"1111111111111111111111111111111111111111\", \"subDir\": \"lean\"}, {\"type\": \"path\", \"name\": \"\u{ab}flowtract-formal\u{bb}\", \"dir\": \"../formal\"}, {\"type\": \"path\", \"name\": \"inner\", \"dir\": \".lake/packages/inner\"}]}",
        )
        .unwrap();
        fs::write(project.join("P/A.lean"), "def a := 1\n").unwrap();
        fs::write(project.join(".lake/build/stale.olean"), "x").unwrap();
        fs::write(project.join(".git/config"), "x").unwrap();
        fs::write(helper.join("lakefile.toml"), "name = \"helper\"\nleanLibDir = \"elsewhere\"\n").unwrap();
        fs::write(helper.join("flag.txt"), "yes").unwrap();
        fs::write(formal.join("lakefile.toml"), "name = \"flowtract-formal\"\n").unwrap();
        // a package named by a local path inside the packages directory: copied like any other
        fs::write(inner.join("lakefile.toml"), "name = \"inner\"\n").unwrap();
        fs::write(inner.join("flag.txt"), "inner").unwrap();
        fs::write(helper.join(".lake/stale.olean"), "x").unwrap();
        for d in ["objects", "refs"] {
            fs::create_dir_all(project.join(".lake/packages/fetched/.git").join(d)).unwrap();
        }
        fs::write(project.join(".lake/packages/fetched/.git/HEAD"), "1".repeat(40)).unwrap();
        let project = project.canonicalize().unwrap();
        let mut area = Area::open(&project, "proj").ok().unwrap();
        area.begin("proj").ok().unwrap();
        let sources = area.fill(&project, &project, "proj", None).ok().unwrap();
        assert_eq!((sources.packages.len(), sources.as_found.len(), sources.formal.len()), (2, 2, 1));
        assert_eq!(fs::read_to_string(sources.packages[1].copy.join("flag.txt")).unwrap(), "inner");
        assert_eq!(fs::read_to_string(sources.project.join("P/A.lean")).unwrap(), "def a := 1\n");
        assert!(!sources.project.join(".lake/build").exists() && !sources.project.join(".git").exists() && !sources.packages[0].copy.join(".lake").exists());
        assert_eq!(fs::read_to_string(sources.packages[0].copy.join("flag.txt")).unwrap(), "yes");
        assert_eq!(fs::read_to_string(sources.packages[0].copy.join("lakefile.toml")).unwrap(), "name = \"helper\"\n\n");
        assert_eq!(fs::read_to_string(sources.project.join("lakefile.toml")).unwrap(), "packagesDir = \"../../../../.lake/packages\"\nname = \"p\"\n\n");
        let manifest = value::parse(&fs::read_to_string(sources.project.join("lake-manifest.json")).unwrap()).unwrap();
        let dirs: Vec<Option<&str>> = manifest.get("packages").unwrap().arr().iter().map(|p| p.get("dir").and_then(Value::str)).collect();
        assert_eq!(dirs, vec![Some("../packages/p0"), None, Some("../../../../../formal"), Some("../packages/p3")]);
        // lake is told where the package at a fixed revision is, beside the manifest that still names its revision
        let told = value::parse(&fs::read_to_string(sources.project.join(".lake/package-overrides.json")).unwrap()).unwrap();
        let told = told.get("packages").unwrap().arr();
        assert_eq!(told[1].get("dir").and_then(Value::str), Some("../../../../.lake/packages/fetched/lean"));
        assert!(told.len() == 4 && told.iter().all(|p| p.get("type").and_then(Value::str) == Some("path") && p.get("rev").is_none()));
        assert_eq!(manifest.get("packagesDir").and_then(Value::str), Some("../../../../.lake/packages"));
        // the originals are as they were
        assert_eq!(fs::read_to_string(project.join("lakefile.toml")).unwrap(), "name = \"p\"\nbuildDir = \"out\"\n");
        assert!(project.join(".lake/build/stale.olean").exists());
        drop(area);
        // refused: a package named like the formal package that names an output directory; one directory
        // named twice; a package named by a local path that is configured by a lakefile.lean
        let refused = |change: &dyn Fn()| {
            change();
            let mut area = Area::open(&project, "proj").ok().unwrap();
            area.begin("proj").ok().unwrap();
            match area.fill(&project, &project, "proj", None) {
                Err(Fault::Input(cause, _)) | Err(Fault::Unsupported(cause, _)) => cause,
                _ => "",
            }
        };
        assert_eq!(refused(&|| fs::remove_dir(project.join(".lake/packages/fetched/.git/refs")).unwrap()), "packageNotAsPinned");
        fs::create_dir(project.join(".lake/packages/fetched/.git/refs")).unwrap();
        assert_eq!(refused(&|| fs::write(formal.join("lakefile.toml"), "name = \"flowtract-formal\"\nbuildDir = \"x\"\n").unwrap()), "formalPackageNotOfThisTool");
        fs::write(formal.join("lakefile.toml"), "name = \"flowtract-formal\"\n").unwrap();
        assert_eq!(refused(&|| fs::write(helper.join("lakefile.lean"), "import Lake\n").unwrap()), "lakefileNotToml");
        fs::remove_file(helper.join("lakefile.lean")).unwrap();
        // the manifest names another configuration file for a package named by a local path; its lakefile.toml cannot be read
        let manifest = fs::read_to_string(project.join("lake-manifest.json")).unwrap();
        assert_eq!(refused(&|| fs::write(project.join("lake-manifest.json"), manifest.replace("\"name\": \"helper\"", "\"name\": \"helper\", \"configFile\": \"alt.toml\"")).unwrap()), "lakefileNotToml");
        fs::write(project.join("lake-manifest.json"), &manifest).unwrap();
        assert_eq!(refused(&|| fs::write(helper.join("lakefile.toml"), "name = \"helper
").unwrap()), "sourcesNotCopied");
        fs::write(helper.join("lakefile.toml"), "name = \"helper\"\n").unwrap();
        let manifest = fs::read_to_string(project.join("lake-manifest.json")).unwrap();
        assert_eq!(refused(&|| fs::write(project.join("lake-manifest.json"), manifest.replace(".lake/packages/inner", "../helper/")).unwrap()), "sourcesNotCopied");
        let _ = fs::remove_dir_all(&root);
    }
}
