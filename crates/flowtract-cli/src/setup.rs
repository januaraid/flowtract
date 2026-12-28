//! `flowtract init` and `flowtract upgrade`: the transport of `Flowtract.Setup`.
//!
//! What the two operations write and decide is a definition of the specification (`Flowtract.Setup`), run as it
//! is by the modes `--init` and `--upgrade` of `flowtract-translate`. This shell finds out what is on the disk,
//! hands it over, and puts the files of the answer in place; it decides nothing about their content.
//!
//! What the shell does, and what is therefore a trust boundary (`Flowtract.Effects`, external trust boundary):
//! * `init`: it asks the translator which paths matter (the files it would write and `Setup.initBlockers`),
//!   looks which of them are there, and hands that over. It writes the files of the answer only where none is
//!   (`create_new`, so that a file that appeared in the meantime is never replaced); when one appeared, it removes
//!   the files it created in this run, and only those, and ends with 3.
//! * `upgrade`: it reads `lakefile.toml` and `lean-toolchain` of the project and whether a `lakefile.lean` is
//!   there, and hands that over. Before it writes a file of the answer, it reads the file again: when it is no
//!   longer what was handed over, nothing is written and the run ends with 3. A file is replaced by writing a
//!   new file `<name>.flowtract-upgrade` beside it and renaming it over the old one; when such a file is there
//!   before the run writes anything, nothing is written and the run ends with 3 (the file is not the run's own,
//!   and it is left alone).
//! Writes that are not in the answer, and so outside `Flowtract.Effects` (a trust boundary of this shell): the
//! removal of the files `init` created in the same run when it stops, and the temporary file of `upgrade`
//! beside the file it replaces, which the rename consumes or which is removed after a failed write; both
//! concern only files this run created itself.
//! Neither starts any program but the translator, and neither connects to anything; `lake update` is a step the
//! answer tells the user to run.

use std::fs;
use std::io::Write;
use std::path::{Component, Path, PathBuf};
use std::time::Instant;

use flowtract_core::value::{self, Value};

use crate::bounded::{self, Ended, Limits};
use crate::Outcome;

/// Runs the translator in a mode, with the document on its standard input; the parsed answer, or the end.
fn ask(translator: &Path, mode: &str, op: &str, limits: &Limits, input: Value) -> Result<Value, Outcome> {
    let failed = |m: String| Outcome::Failed(format!("flowtract-translate {} {}", mode, m));
    let cmd = bounded::command(translator, &[mode]);
    match bounded::run_lean(cmd, input.text().into_bytes(), Some(&limits.bounds(Instant::now()))) {
        Err(e) => Err(failed(e.to_string())),
        Ok(Ended::Stopped(by)) => Err(limits.interrupted(by, "nothing was written")),
        Ok(Ended::Exited { status, stdout, stderr, .. }) => {
            let said = String::from_utf8_lossy(&stderr).trim().to_string();
            match status.code() {
                Some(0) => match String::from_utf8(stdout).ok().and_then(|t| value::parse(t.trim_end()).ok()) {
                    Some(v) => Ok(v),
                    None => Err(failed("gave an answer that cannot be read".into())),
                },
                Some(2) => Err(Outcome::Usage(said.strip_prefix(&format!("flowtract {}: ", op)).unwrap_or(&said).to_string())),
                Some(c) => Err(failed(format!("failed (exit {}): {}", c, said))),
                None => Err(failed(format!("{}: {}", bounded::without_code(&status), said))),
            }
        }
    }
}

/// The files of an answer (name, content), its exit code and texts.
struct Answer {
    exit: i32,
    stdout: String,
    stderr: String,
    files: Vec<(String, String)>,
}

fn answer_of(v: &Value) -> Option<Answer> {
    let exit = match v.get("exit")? {
        Value::Num(n) => n.parse().ok()?,
        _ => return None,
    };
    let mut files = Vec::new();
    for f in v.get("files")?.arr() {
        files.push((f.get("name")?.str()?.to_string(), f.get("content")?.str()?.to_string()));
    }
    Some(Answer { exit, stdout: v.get("stdout")?.str()?.to_string(), stderr: v.get("stderr")?.str()?.to_string(), files })
}

/// A relative path of plain names separated by `/` (the shell checks again what `Effects.safePath` permits).
fn plain(rel: &str) -> bool {
    !rel.is_empty()
        && !rel.contains('\\')
        && Path::new(rel).components().all(|c| matches!(c, Component::Normal(_)))
        && rel.split('/').all(|p| !p.is_empty() && p != "." && p != "..")
}

fn options_value(options: &[(String, String)]) -> Value {
    Value::Arr(options.iter().map(|(k, v)| Value::Arr(vec![Value::s(k), Value::s(v)])).collect())
}

fn tag_value(tag: Option<&str>) -> Value {
    match tag {
        Some(t) if !t.is_empty() => Value::s(t),
        _ => Value::Null,
    }
}

fn option<'a>(options: &'a [(String, String)], name: &str) -> Option<&'a str> {
    options.iter().find(|(k, _)| k == name).map(|(_, v)| v.as_str())
}

/// `flowtract init --out <dir> [--name <Module>] [--format human|json]`.
pub fn init(args: &[String], translator: &Path, tag: Option<&str>) -> Outcome {
    let options = match crate::read::options_of("init", args) {
        Ok(o) => o,
        Err(o) => return o,
    };
    let limits = crate::read::limits_of(&options);
    let opts = options_value(&options);
    let first = Value::Obj(vec![("options".into(), opts.clone()), ("tag".into(), tag_value(tag)), ("existing".into(), Value::Null)]);
    let need = match ask(translator, "--init", "init", &limits, first) {
        Ok(v) => v,
        Err(o) => return o,
    };
    let Some(out) = option(&options, "out") else {
        return Outcome::Failed("flowtract-translate --init accepted a command line without --out".into());
    };
    let out = PathBuf::from(out);
    if let Ok(m) = fs::symlink_metadata(&out) {
        if !m.is_dir() {
            return Outcome::Input(format!("the output {} exists and is not a directory; nothing was written", out.display()));
        }
    }
    let Some(paths) = need.get("need").map(|n| n.arr().iter().map(|p| p.str().map(str::to_string)).collect::<Option<Vec<String>>>()).flatten() else {
        return Outcome::Failed("flowtract-translate --init gave an answer that cannot be read".into());
    };
    if let Some(p) = paths.iter().find(|p| !plain(p)) {
        return Outcome::Failed(format!("flowtract-translate --init named a file that is not a plain relative path: {}", p));
    }
    let existing: Vec<Value> = paths.iter().filter(|p| fs::symlink_metadata(out.join(p)).is_ok()).map(|p| Value::s(p)).collect();
    let second = Value::Obj(vec![("options".into(), opts), ("tag".into(), tag_value(tag)), ("existing".into(), Value::Arr(existing))]);
    let answer = match ask(translator, "--init", "init", &limits, second).map(|v| answer_of(&v)) {
        Ok(Some(a)) => a,
        Ok(None) => return Outcome::Failed("flowtract-translate --init gave an answer that cannot be read".into()),
        Err(o) => return o,
    };
    if let Some((p, _)) = answer.files.iter().find(|(p, _)| !paths.contains(p)) {
        return Outcome::Failed(format!("flowtract-translate --init answered a file it did not name before: {}", p));
    }
    // the files this run created, and only those, are removed when it stops
    let mut written: Vec<PathBuf> = Vec::new();
    let undo = |written: &[PathBuf]| {
        for w in written.iter().rev() {
            let _ = fs::remove_file(w);
        }
    };
    for (rel, content) in &answer.files {
        let path = out.join(rel);
        if let Some(parent) = path.parent() {
            if let Err(e) = fs::create_dir_all(parent) {
                undo(&written);
                return Outcome::Input(format!("the directory {} could not be created: {}; nothing was written", parent.display(), e));
            }
        }
        match fs::OpenOptions::new().write(true).create_new(true).open(&path) {
            Ok(mut f) => {
                written.push(path.clone());
                if let Err(e) = f.write_all(content.as_bytes()) {
                    drop(f);
                    undo(&written);
                    return Outcome::Failed(format!("writing {} failed: {}; nothing was written", path.display(), e));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                undo(&written);
                return Outcome::Input(format!("{} appeared while init ran; init never replaces a file, and nothing was written", path.display()));
            }
            Err(e) => {
                undo(&written);
                return Outcome::Failed(format!("writing {} failed: {}; nothing was written", path.display(), e));
            }
        }
    }
    Outcome::Final { code: answer.exit, stdout: Some(answer.stdout), stderr: answer.stderr }
}

/// The text of a file, none if it is not there; an error if it is there and cannot be read as text.
fn text_of(path: &Path) -> Result<Option<String>, Outcome> {
    match fs::symlink_metadata(path) {
        Err(_) => Ok(None),
        Ok(m) if !m.is_file() => Err(Outcome::Input(format!("{} is not a regular file (a link or a directory); nothing was changed", path.display()))),
        Ok(_) => match fs::read(path) {
            Err(e) => Err(Outcome::Input(format!("{} could not be read: {}; nothing was changed", path.display(), e))),
            Ok(b) => String::from_utf8(b).map(Some).map_err(|_| Outcome::Input(format!("{} is not UTF-8 text; nothing was changed", path.display()))),
        },
    }
}

fn opt_value(s: &Option<String>) -> Value {
    s.as_deref().map(Value::s).unwrap_or(Value::Null)
}

/// `flowtract upgrade --project <dir> [--apply yes] [--format human|json]`.
pub fn upgrade(args: &[String], translator: &Path, tag: Option<&str>) -> Outcome {
    let options = match crate::read::options_of("upgrade", args) {
        Ok(o) => o,
        Err(o) => return o,
    };
    let limits = crate::read::limits_of(&options);
    let project = PathBuf::from(option(&options, "project").unwrap_or(""));
    let has_project = option(&options, "project").is_some();
    let (lakefile, toolchain) = (project.join("lakefile.toml"), project.join("lean-toolchain"));
    let (toml, chain, lean) = if has_project {
        let toml = match text_of(&lakefile) {
            Ok(t) => t,
            Err(o) => return o,
        };
        let chain = match text_of(&toolchain) {
            Ok(t) => t,
            Err(o) => return o,
        };
        (toml, chain, fs::symlink_metadata(project.join("lakefile.lean")).is_ok())
    } else {
        // no project: the translator refuses the command line (2)
        (None, None, false)
    };
    let input = Value::Obj(vec![
        ("options".into(), options_value(&options)),
        ("tag".into(), tag_value(tag)),
        ("lakefileToml".into(), opt_value(&toml)),
        ("lakefileLean".into(), Value::Bool(lean)),
        ("toolchain".into(), opt_value(&chain)),
    ]);
    let answer = match ask(translator, "--upgrade", "upgrade", &limits, input).map(|v| answer_of(&v)) {
        Ok(Some(a)) => a,
        Ok(None) => return Outcome::Failed("flowtract-translate --upgrade gave an answer that cannot be read".into()),
        Err(o) => return o,
    };
    // every file of the answer is one of the two, still as it was read
    for (name, _) in &answer.files {
        let (path, read) = match name.as_str() {
            "lakefile.toml" => (&lakefile, &toml),
            "lean-toolchain" => (&toolchain, &chain),
            other => return Outcome::Failed(format!("flowtract-translate --upgrade answered a file it may not write: {}", other)),
        };
        match text_of(path) {
            Ok(now) if &now == read => {}
            Ok(_) => return Outcome::Input(format!("{} changed while upgrade ran; nothing was changed", path.display())),
            Err(o) => return o,
        }
    }
    // the temporary files: none may be there, before anything is written
    let temporary = |name: &str| project.join(format!("{}.flowtract-upgrade", name));
    if let Some(tmp) = answer.files.iter().map(|(n, _)| temporary(n)).find(|t| fs::symlink_metadata(t).is_ok()) {
        return Outcome::Input(format!(
            "{} is there: upgrade writes a new file under this name beside the file it replaces, and does not touch one it did not make. It may be left from an interrupted upgrade; look at it, remove or rename it, and run upgrade again. Nothing was changed",
            tmp.display()
        ));
    }
    for (name, content) in &answer.files {
        let path = project.join(name);
        let tmp = temporary(name);
        let mut f = match fs::OpenOptions::new().write(true).create_new(true).open(&tmp) {
            Ok(f) => f,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                return Outcome::Input(format!("{} appeared while upgrade ran; it was left alone (the files named before it in the answer may have been written)", tmp.display()));
            }
            Err(e) => return Outcome::Failed(format!("writing {} failed: {} (the files named before it in the answer may have been written)", tmp.display(), e)),
        };
        let made = f.write_all(content.as_bytes()).and_then(|_| f.sync_all());
        drop(f);
        if let Err(e) = made.and_then(|_| fs::rename(&tmp, &path)) {
            // the temporary file is this run's own
            let _ = fs::remove_file(&tmp);
            return Outcome::Failed(format!("writing {} failed: {} (the files named before it in the answer may have been written)", path.display(), e));
        }
    }
    Outcome::Final { code: answer.exit, stdout: Some(answer.stdout), stderr: answer.stderr }
}
