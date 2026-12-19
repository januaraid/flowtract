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
//!   it be replaced only if it begins as a file Flowtract generated, whatever the options are.
//! Places are compared as what they are, not as they are written (`inside`): links are resolved, and two
//! spellings of one directory — another letter case, a short name of Windows, a junction, a mounted second name —
//! are the same place, because the identity of the entry (volume and file number) is compared for the
//! directory and everything above it. A hard link is another name of one file: replacing a name leaves the
//! other names and the content they lead to as they are, because a file is never written in place (a new file
//! is written beside it and moved over the name). Not seen: a directory on the way that is exchanged between
//! this look and the writing.

use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

use flowtract_core::value::{self, Value};

use crate::area::Sources;
use crate::bounded::{self, Gate};
use crate::stamp;
use crate::translate::{failed, located, obj, plain_name, protocol_of};
use crate::Outcome;

/// What the invocation reads, where it really is (symbolic links resolved).
pub(crate) struct Inputs {
    /// The project directory: the output directory must not be this directory itself.
    pub(crate) project: Option<PathBuf>,
    /// Files and directories that are read and are no sources of the project: neither the output directory
    /// nor the file may be one of them or lie inside one.
    pub(crate) read: Vec<PathBuf>,
    /// The directories whose files are copied as the sources of the run: the project, and the packages it
    /// requires by a local path.
    pub(crate) sources: Vec<PathBuf>,
}

impl Inputs {
    /// What the run reads beside the project itself, known once its sources are copied: the packages it
    /// requires by a local path are sources, the packages used as lake finds them are only read.
    pub(crate) fn add_packages(&mut self, project: &Path, copied: &Sources) {
        self.sources.extend(copied.packages.iter().filter_map(|p| located(&project.join(&p.written))));
        self.read.extend(copied.as_found.iter().map(|f| f.dir.clone()));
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
pub(crate) fn project_places(dir: &Path, settings: &flowtract_core::manifest::Manifest) -> Vec<PathBuf> {
    [dir.join("flowtract.toml"), dir.join(&settings.lib), dir.join(".lake"), dir.join(crate::area::AREA)].iter().filter_map(|x| located(x)).collect()
}

/// The most of a file that is there that is read for the judgement of the write.
const EXISTING_LIMIT: u64 = 64 << 20;

/// The content of a file that is there, for the judgement of the write: all of it (whether a generated
/// file was changed since it was written is decided from its first line and all the rest). A file larger
/// than `EXISTING_LIMIT` or one that is not UTF-8 is handed over as a text that is no generated file.
fn existing_content(file: &Path) -> std::io::Result<String> {
    if fs::metadata(file)?.len() > EXISTING_LIMIT {
        return Ok(String::new());
    }
    let mut bytes = Vec::new();
    fs::File::open(file)?.read_to_end(&mut bytes)?;
    Ok(String::from_utf8(bytes).unwrap_or_default())
}

/// Where the files go and whether each name is free (`true`) or holds a file that is replaced (`false`).
/// Nothing is written here.
pub(crate) fn permitted(out: &Path, names: &[String], overwrite: bool, inputs: &Inputs, judge: &Judge) -> Result<(PathBuf, Vec<bool>), Outcome> {
    let refused = |what: String| Outcome::Input(format!("{}: {}", what, judge.nothing));
    let protocol = |what: &str| protocol_of(judge.who, what);
    let Some(dir) = located(out) else {
        return Err(refused(format!("output directory {} cannot be located", out.display())));
    };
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
        if inputs.read.iter().any(|r| inside(&dir, r) || inside(&target, r)) {
            return Err(refused(format!(
                "output directory {} is, or is inside, a place this invocation reads (a path --compiled... names, flowtract.toml, the library directory, the .lake directory or the build area .flowtract of the project, a package used as lake finds it), or the file {} in it is; inputs are never written",
                out.display(),
                name
            )));
        }
        there.push(match fs::symlink_metadata(&file) {
            Err(_) => (Value::Null, false),
            Ok(m) if m.is_file() => (Value::s(&existing_content(&file).map_err(|e| refused(format!("the file {} in the output directory {} cannot be read: {}", name, out.display(), e)))?), inputs.sources.iter().any(|s| inside(&target, s))),
            Ok(_) => return Err(refused(format!("{} in the output directory {} exists and is not a regular file", name, out.display()))),
        });
    }
    let document = obj(vec![
        ("overwrite", Value::Bool(overwrite)),
        ("files", Value::Arr(names.iter().zip(&there).map(|(n, (e, input))| obj(vec![("name", Value::s(n)), ("existing", e.clone()), ("input", Value::Bool(*input))])).collect())),
    ]);
    let answer = value::parse(&(judge.ask)(document.text())?).map_err(|e| protocol(&e))?;
    let effects = match answer.get("effects") {
        Some(Value::Arr(es)) if es.len() == names.len() => es,
        _ => return Err(protocol("no effect per file")),
    };
    let mut free = Vec::new();
    for ((name, e), (_, input)) in names.iter().zip(effects).zip(&there) {
        let text = |key: &str| e.get(key).and_then(Value::str).ok_or_else(|| protocol("an effect without its name or its kind"));
        if text("name")? != name {
            return Err(protocol("an effect for another file"));
        }
        match text("effect")? {
            "create" => free.push(true),
            "replace" | "replaceGenerated" => free.push(false),
            "none" if *input && overwrite => {
                return Err(refused(format!(
                    "the file {} in the output directory {} is one of the sources this run reads (it lies in the Lean project or in a package required by a local path) and does not begin as a file Flowtract generated. Such a file is never replaced, also not with --overwrite yes. What to do: name another output directory, or move the file away if it is not needed",
                    name,
                    out.display()
                )))
            }
            "none" => {
                return Err(refused(format!(
                    "the file {} exists in the output directory {} and is not a file Flowtract generated, or it was changed since Flowtract wrote it (its first line does not carry the SHA-256 of the rest); nothing of it is replaced without --overwrite yes",
                    name,
                    out.display()
                )))
            }
            other => return Err(protocol(&format!("effect {}", other))),
        }
    }
    Ok((dir, free))
}

/// The files for one directory: the directory as typed, and name and content of each.
pub(crate) type Place<'a> = (&'a Path, &'a [(String, String)]);

/// Writes the files of every place: all are judged first, then each is written completely under another
/// name, then all are moved to their names.
pub(crate) fn write_files(places: &[Place], overwrite: bool, inputs: &Inputs, judge: &Judge, gate: &Gate) -> Result<(), Outcome> {
    // (directory as typed, directory, name, content, whether the name was free)
    let mut files: Vec<(&Path, PathBuf, &String, &String, bool)> = Vec::new();
    for (out, of) in places {
        let names: Vec<String> = of.iter().map(|(n, _)| n.clone()).collect();
        let (dir, free) = permitted(out, &names, overwrite, inputs, judge)?;
        files.extend(of.iter().zip(free).map(|((n, c), f)| (*out, dir.clone(), n, c, f)));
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
        let clean = || {
            for (_, dir, name, ..) in &files {
                let _ = fs::remove_file(beside(dir, name));
            }
        };
        for (out, dir, name, content, _) in &files {
            let written = fs::OpenOptions::new().write(true).create_new(true).open(beside(dir, name)).and_then(|mut f| f.write_all(content.as_bytes()).and_then(|_| f.sync_all()));
            if let Err(e) = written {
                clean();
                return Err(failed(format!("output file {} in {}: {}; no file of this run was put in place", name, out.display(), e)));
            }
        }
        // a name that was free must still be free
        for (out, dir, name, _, free) in &files {
            if *free && fs::symlink_metadata(dir.join(name)).is_ok() {
                clean();
                return Err(Outcome::Input(format!("the file {} appeared in the output directory {} during the run: {}", name, out.display(), judge.nothing)));
            }
        }
        for (at, (out, dir, name, ..)) in files.iter().enumerate() {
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
