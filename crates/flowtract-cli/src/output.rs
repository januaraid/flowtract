//! The output files of a run: where they may be put, and putting them there. Shared by `verify`, `instruct`
//! and `translate`.
//!
//! What the formal specification decides (`Flowtract.Effects.writeEffect`, run by the Lean programs in the
//! mode `--write-effects`): whether a file may be created or replaced, given what is at its place now, the
//! option `--overwrite yes`, and whether the file there is one the run reads as an input. What it leaves to
//! this code, and what is therefore not proved, is the real file system:
//! * a directory named for output must not be the project directory itself, nor be or lie inside a place the
//!   run reads that is no source of the project (`Inputs::read`: the compiled artifacts, `flowtract.toml`, the
//!   library directory, `.lake`, the build area, the packages used as found);
//! * a file that exists inside the project directory or inside the directory of a package named by a local path
//!   (`Inputs::sources`) is handed over as an input: the run copies it with the sources. The specification lets
//!   it be replaced only if it is a generated file as Flowtract wrote it, whatever the options are;
//! * the place has to be one where files can be made: what exists of it is a directory, and no directory of it
//!   inside the project has the name of one that is not copied (`.lake`, `.flowtract`, `.git`) in any letter case.
//!   This is looked at before anything is built (`place`).
//! Places are compared as what they are, not as they are written (`inside`): links are resolved, and two
//! spellings of one directory — another letter case, a short name of Windows, a junction, a mounted second name —
//! are the same place, because the identity of the entry (volume and file number) is compared for the
//! directory and everything above it. A hard link is another name of one file: replacing a name leaves the
//! other names and the content they lead to as they are, because a file is never written in place (a new file
//! is written beside it and moved over the name). Immediately before a file is replaced it is read again: if it is
//! not the one that was judged, nothing is replaced. Not seen: a change of the file between that reading and the
//! move, and a directory on the way that is exchanged after it was looked at.

use std::fs;
use std::io::Write;
use std::path::{Component, Path, PathBuf};

use flowtract_core::read::sha256_hex;
use flowtract_core::value::{self, Value};

use crate::area::{Sources, NOT_COPIED};
use crate::bounded::{self, Gate};
use crate::stamp;
use crate::translate::{failed, located, obj, plain_name, protocol_of};
use crate::Outcome;

/// A place that is read: where it is (links resolved), and what it is, for the message that refuses an output there.
#[derive(Debug, Clone)]
pub(crate) struct Read {
    pub(crate) at: PathBuf,
    pub(crate) what: String,
}

/// The places the options name that are read beside a project: compiled artifacts, saved results.
pub(crate) fn named_places(options: &[(String, String)]) -> Vec<Read> {
    options.iter().filter(|(k, _)| k == "results" || k.starts_with("compiled")).filter_map(|(k, v)| located(Path::new(v)).map(|at| Read { at, what: format!("{}, which --{} names", v, k) })).collect()
}

/// What the invocation reads, where it really is (symbolic links resolved).
pub(crate) struct Inputs {
    /// The project directory: the output directory must not be this directory itself.
    pub(crate) project: Option<PathBuf>,
    /// Files and directories that are read and are no sources of the project: neither the output directory
    /// nor the file may be one of them or lie inside one.
    pub(crate) read: Vec<Read>,
    /// The directories whose files are copied as the sources of the run: the project, and the packages it
    /// requires by a local path.
    pub(crate) sources: Vec<PathBuf>,
}

impl Inputs {
    /// What the run reads beside the project itself, known once its sources are copied: the packages it
    /// requires by a local path are sources, the packages used as lake finds them are only read.
    pub(crate) fn add_packages(&mut self, project: &Path, copied: &Sources) {
        self.sources.extend(copied.packages.iter().filter_map(|p| located(&project.join(&p.written))));
        self.read.extend(copied.as_found.iter().map(|f| Read { at: f.dir.clone(), what: format!("{}, a package used as lake finds it", f.name) }));
    }
}

/// Whether `path` is `root` or lies inside it, as the file system has it: by the resolved names, or because
/// `path` or a directory above it is the same entry as `root`.
pub(crate) fn inside(path: &Path, root: &Path) -> bool {
    path.starts_with(root) || stamp::identity_at(root).is_ok_and(|at| path.ancestors().any(|above| stamp::identity_at(above).is_ok_and(|i| i == at)))
}

/// The answer of a Lean program to a document (the mode `--write-effects` of the program of the operation).
pub(crate) type Ask<'a> = &'a dyn Fn(String) -> Result<String, Outcome>;

/// Which Lean program judges the writes, and what a refusal says was not done.
pub(crate) struct Judge<'a> {
    pub(crate) who: &'a str,
    pub(crate) ask: Ask<'a>,
    pub(crate) nothing: &'a str,
}

/// The places of a project (resolved: `dir`) that an output must not be written into: its `flowtract.toml`,
/// the library directory that file names, lake's directory and the build area of Flowtract.
pub(crate) fn project_places(dir: &Path, settings: &flowtract_core::manifest::Manifest) -> Vec<Read> {
    [("flowtract.toml", "flowtract.toml"), (settings.lib.as_str(), "the library directory"), (".lake", "the .lake directory"), (crate::area::AREA, "the build area .flowtract")]
        .iter()
        .filter_map(|(x, what)| located(&dir.join(x)).map(|at| Read { at, what: format!("{} of the project", what) }))
        .collect()
}

/// A file that is there: its text for the judgement of the write — all of it (whether a generated file was
/// changed since it was written is decided from its first line and all the rest) — and its SHA-256, by which it
/// is known again before it is replaced. A file that is not UTF-8 is handed over as a
/// text that is no generated file.
fn existing(file: &Path) -> std::io::Result<(String, String)> {
    let bytes = fs::read(file)?;
    let sha = sha256_hex(&bytes);
    Ok((String::from_utf8(bytes).unwrap_or_default(), sha))
}

/// Where the output directory `out` is, if files can be put there; otherwise why not.
pub(crate) fn place(out: &Path, inputs: &Inputs) -> Result<PathBuf, String> {
    let Some(dir) = located(out) else {
        return Err(format!("output directory {} cannot be located", out.display()));
    };
    if cfg!(windows) && dir.components().any(|c| matches!(c, Component::Normal(n) if n.to_string_lossy().contains(':'))) {
        return Err(format!("output directory {} is no name of a directory (it has a colon)", out.display()));
    }
    if let Some(r) = inputs.read.iter().find(|r| inside(&dir, &r.at)) {
        return Err(format!("output directory {} is, or is inside, a place this invocation reads: {}; inputs are never written", out.display(), r.what));
    }
    if let Some(there) = dir.ancestors().find(|a| fs::symlink_metadata(a).is_ok()) {
        if !there.is_dir() {
            return Err(format!("output directory {} cannot be made: a file is in its way", out.display()));
        }
    }
    for root in &inputs.sources {
        if !inside(&dir, root) {
            continue;
        }
        let below = dir.ancestors().take_while(|a| !(*a == root || inside(root, a)));
        for name in below.filter_map(Path::file_name) {
            if NOT_COPIED.iter().any(|n| name.to_string_lossy().eq_ignore_ascii_case(n)) {
                return Err(format!("output directory {} has a directory named {} inside the Lean project or a package of it: lake, Flowtract and Git keep their own files under these names", out.display(), name.to_string_lossy()));
            }
        }
    }
    Ok(dir)
}

/// Where the files go and, for each name, the SHA-256 of the file that is there and is replaced (`None`: the name
/// is free).
/// Nothing is written here.
pub(crate) fn permitted(out: &Path, names: &[String], overwrite: bool, inputs: &Inputs, judge: &Judge) -> Result<(PathBuf, Vec<Option<String>>), Outcome> {
    let refused = |what: String| Outcome::Input(format!("{}: {}", what, judge.nothing));
    let protocol = |what: &str| protocol_of(judge.who, what);
    let dir = place(out, inputs).map_err(refused)?;
    if inputs.project.as_ref().is_some_and(|p| inside(&dir, p) && inside(p, &dir)) {
        return Err(refused(format!("output directory {} is the project directory, which this invocation reads; inputs are never written (a directory inside it can be named)", out.display())));
    }
    // what is at each place now, and whether it is a file the run reads as a source
    let mut there = Vec::new();
    for name in names {
        if !plain_name(name) {
            return Err(protocol("a file to write whose name is not plain"));
        }
        let file = dir.join(name);
        let target = located(&file).unwrap_or_else(|| file.clone());
        if inputs.read.iter().any(|r| inside(&target, &r.at)) {
            return Err(refused(format!("the file {} in the output directory {} is, or leads to, a file this invocation reads; inputs are never written", name, out.display())));
        }
        there.push(match fs::symlink_metadata(&file) {
            Err(_) => (None, false),
            Ok(m) if m.is_file() => (Some(existing(&file).map_err(|e| refused(format!("the file {} in the output directory {} cannot be read: {}", name, out.display(), e)))?), inputs.sources.iter().any(|s| inside(&target, s))),
            Ok(_) => return Err(refused(format!("{} in the output directory {} exists and is not a regular file", name, out.display()))),
        });
    }
    if names.is_empty() {
        return Ok((dir, Vec::new()));
    }
    let document = obj(vec![
        ("overwrite", Value::Bool(overwrite)),
        ("files", Value::Arr(names.iter().zip(&there).map(|(n, (e, input))| obj(vec![("name", Value::s(n)), ("existing", e.as_ref().map_or(Value::Null, |(text, _)| Value::s(text))), ("input", Value::Bool(*input))])).collect())),
    ]);
    let answer = value::parse(&(judge.ask)(document.text())?).map_err(|e| protocol(&e))?;
    let effects = match answer.get("effects") {
        Some(Value::Arr(es)) if es.len() == names.len() => es,
        _ => return Err(protocol("no effect per file")),
    };
    let mut replaced = Vec::new();
    for ((name, e), (was, input)) in names.iter().zip(effects).zip(there) {
        let text = |key: &str| e.get(key).and_then(Value::str).ok_or_else(|| protocol("an effect without its name or its kind"));
        if text("name")? != name {
            return Err(protocol("an effect for another file"));
        }
        match text("effect")? {
            "create" => replaced.push(None),
            "replace" | "replaceGenerated" => replaced.push(was.map(|(_, sha)| sha)),
            "none" if input && overwrite => {
                return Err(refused(format!(
                    "the file {} in the output directory {} is one of the sources this run reads (it lies in the Lean project or in a package required by a local path) and is not a generated file as Flowtract wrote it: a person wrote it or changed it, or its line ends were converted (by a checkout of Git, for example), which counts as a change. Such a file is never replaced, also not with --overwrite yes. What to do: remove or rename the file if it is not needed any more, or name another output directory",
                    name,
                    out.display()
                )))
            }
            "none" => {
                return Err(refused(format!(
                    "the file {} exists in the output directory {} and is not a file Flowtract generated, or it was changed since Flowtract wrote it (its first line does not carry the SHA-256 of the rest; converted line ends count as a change); nothing of it is replaced without --overwrite yes",
                    name,
                    out.display()
                )))
            }
            other => return Err(protocol(&format!("effect {}", other))),
        }
    }
    Ok((dir, replaced))
}

/// The files for one directory: the directory as typed, and name and content of each.
pub(crate) type Place<'a> = (&'a Path, &'a [(String, String)]);

/// Writes the files of every place: all are judged first, then each is written completely under another
/// name, then all are moved to their names.
pub(crate) fn write_files(places: &[Place], overwrite: bool, inputs: &Inputs, judge: &Judge, gate: &Gate) -> Result<(), Outcome> {
    // (directory as typed, directory, name, content, the SHA-256 of the file that is replaced)
    let mut files: Vec<(&Path, PathBuf, &String, &String, Option<String>)> = Vec::new();
    for (out, of) in places {
        let names: Vec<String> = of.iter().map(|(n, _)| n.clone()).collect();
        let (dir, was) = permitted(out, &names, overwrite, inputs, judge)?;
        files.extend(of.iter().zip(was).map(|((n, c), f)| (*out, dir.clone(), n, c, f)));
    }
    bounded::write_once(gate, || {
        for (out, dir, ..) in &files {
            match fs::symlink_metadata(dir) {
                Ok(m) if m.is_dir() => {}
                Ok(_) => return Err(Outcome::Input(format!("output {} exists and is not a directory: {}", out.display(), judge.nothing))),
                Err(_) => fs::create_dir_all(dir).map_err(|e| failed(format!("output directory {}: {}", out.display(), e)))?,
            }
        }
        let beside = |dir: &Path, name: &str| dir.join(format!(".{}.{}.new", name, std::process::id()));
        // the temporary files this run made, and no other file of such a name
        let made = std::cell::Cell::new(0);
        let clean = || {
            for (_, dir, name, ..) in &files[..made.get()] {
                let _ = fs::remove_file(beside(dir, name));
            }
        };
        for (out, dir, name, content, _) in &files {
            let written = fs::OpenOptions::new().write(true).create_new(true).open(beside(dir, name)).and_then(|mut f| {
                made.set(made.get() + 1);
                f.write_all(content.as_bytes()).and_then(|_| f.sync_all())
            });
            if let Err(e) = written {
                clean();
                return Err(failed(format!("output file {} in {}: {}; no file of this run was put in place", name, out.display(), e)));
            }
        }
        // a name that was free must still be free, and a file that is replaced must still be the one that was judged
        let changed = |dir: &Path, name: &str, was: &Option<String>| match was {
            None => fs::symlink_metadata(dir.join(name)).is_ok(),
            Some(was) => fs::read(dir.join(name)).map(|b| sha256_hex(&b)).ok().as_ref() != Some(was),
        };
        let other = |out: &Path, name: &str, placed: usize| {
            Outcome::Input(format!(
                "the file {} in the output directory {} appeared or was changed during the run: it was not replaced, and {}",
                name,
                out.display(),
                if placed == 0 { judge.nothing.to_string() } else { format!("{} of {} files of this run were put in place before", placed, files.len()) }
            ))
        };
        if let Some((out, _, name, ..)) = files.iter().find(|(_, dir, name, _, was)| changed(dir, name, was)) {
            clean();
            return Err(other(out, name, 0));
        }
        for (at, (out, dir, name, _, was)) in files.iter().enumerate() {
            if changed(dir, name, was) {
                clean();
                return Err(other(out, name, at));
            }
            if let Err(e) = fs::rename(beside(dir, name), dir.join(name)) {
                clean();
                return Err(failed(format!("output file {} in {}: {}; {} of {} files of this run were put in place before", name, out.display(), e, at, files.len())));
            }
        }
        Ok(())
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bounded::Written;
    use std::sync::{Arc, Mutex};

    /// A file that is changed after it was judged replaceable is not replaced.
    #[test]
    fn a_change_after_the_judgement_is_kept() {
        let at = std::env::temp_dir().join(format!("flowtract-output-change-{}", std::process::id()));
        fs::create_dir_all(&at).unwrap();
        let file = at.join("report.txt");
        let inputs = Inputs { project: None, read: Vec::new(), sources: Vec::new() };
        let files = [("report.txt".to_string(), "new".to_string())];
        for edited in [false, true] {
            fs::write(&file, "old").unwrap();
            let ask = |_: String| {
                if edited {
                    fs::write(&file, "edited by a person").unwrap();
                }
                Ok("{\"effects\":[{\"name\":\"report.txt\",\"effect\":\"replace\"}]}".to_string())
            };
            let judge = Judge { who: "stand-in", ask: &ask, nothing: "nothing was written" };
            let gate: Gate = Arc::new(Mutex::new(Written::NotYet));
            let end = write_files(&[(&at, &files)], true, &inputs, &judge, &gate);
            assert_eq!(matches!(end, Err(Outcome::Input(_))), edited);
            assert_eq!(end.is_ok(), !edited);
            assert_eq!(fs::read_to_string(&file).unwrap(), if edited { "edited by a person" } else { "new" });
            assert_eq!(fs::read_dir(&at).unwrap().count(), 1, "no temporary file is left");
        }
        fs::remove_dir_all(&at).unwrap();
    }

    /// Another spelling of a directory is the same place; a directory beside it is not.
    #[test]
    fn places_are_compared_as_entries() {
        let at = std::env::temp_dir().join(format!("flowtract-output-{}", std::process::id()));
        let project = at.join("Project Directory");
        fs::create_dir_all(project.join("Shop")).unwrap();
        fs::create_dir_all(at.join("Project Directory 2")).unwrap();
        assert!(inside(&project.join("Shop"), &project));
        assert!(inside(&project, &project));
        assert!(!inside(&at.join("Project Directory 2"), &project));
        assert!(!inside(&at, &project));
        // on a file system that does not tell letter case apart, the other case is the same directory
        let other = at.join("PROJECT directory");
        assert_eq!(inside(&other.join("Shop"), &project), other.is_dir());
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(&project, at.join("link")).unwrap();
            assert!(inside(&at.join("link").join("Shop"), &project));
        }
        fs::remove_dir_all(&at).unwrap();
    }
}
