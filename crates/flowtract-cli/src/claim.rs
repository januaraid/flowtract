//! Writing a catalog into its output directory (`docs`, `docs-site`), so that a run that is killed at any moment
//! neither blocks the next one nor leaves files nobody knows of.
//!
//! * `CLAIM` — a file in the output directory on which the writing run holds an exclusive lock of the operating
//!   system. The lock ends with the process, so a claim without a lock is one a killed run left. It names the
//!   directory of that run, the files of its catalog with the SHA-256 of each, and how far it was (`Left`).
//! * the directory of the run (`STAGE` and the process id) — every new file is written there first, under its
//!   name in the catalog. The claim names it before it is made.
//!
//! What the next run removes of a killed one: the files the claim lists, in that directory; and, if the killed run
//! was moving them to their places, those of them that are at their places with the content the claim states. Nothing
//! else: a file a person has beside them, or in that directory, stays, and one a person put at such a place or
//! changed there ends the next run.

use std::fs;
use std::io::{ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::time::Duration;

use flowtract_core::read::sha256_hex;

use crate::{catalog_record, failed, record_of, stamp, stays, Outcome, MARKER};

pub(crate) const CLAIM: &str = ".flowtract-catalog.writing";
const STAGE: &str = ".flowtract-catalog.new-";
/// The beginning of the first line of a claim; the SHA-256 of the list follows.
const MARK: &str = "FLOWTRACT IS WRITING A CATALOG HERE. Removed by the run that made it, or by the next one. Content: ";
/// The lines after the list: the earlier catalog is being removed and the files moved to their places; those of
/// them that were at their places have been removed again.
const PLACING: &str = "placing\n";
const CLEARED: &str = "cleared\n";

/// What a run that was ended while it wrote left in the output directory.
#[derive(Debug, Default, Clone, PartialEq)]
pub(crate) struct Left {
    /// The name of its directory.
    stage: Option<String>,
    /// The files of its catalog, the record included: name, SHA-256.
    files: Vec<(String, String)>,
    /// It had begun to remove the earlier catalog and to place its own.
    placing: bool,
    /// The files it had moved to their places, if no record of a catalog is there.
    pub(crate) placed: Vec<String>,
    /// What is at the place of one of its files and is not that file.
    changed: Vec<String>,
}

impl Left {
    /// Whether the directory holds a catalog that was being placed and has no record.
    pub(crate) fn incomplete(&self, dir: &Path) -> bool {
        self.placing && fs::symlink_metadata(dir.join(MARKER)).is_err()
    }

    /// Refuses what a person put at the place of a file of the interrupted catalog, or changed there.
    pub(crate) fn refuse_changed(&self, typed: &Path) -> Result<(), Outcome> {
        match self.changed.first() {
            None => Ok(()),
            Some(rel) => Err(Outcome::Input(format!(
                "a run that wrote a catalog into the output directory {} was interrupted, and what is at {} there now is not the file that run wrote: it was put there or changed since, so nothing was removed or written. What to do: move it away and run the command again, or name another output directory",
                typed.display(),
                rel
            ))),
        }
    }

    /// Whether `name`, in the output directory, is the claim or the directory of the run that left it.
    pub(crate) fn owns(&self, name: &std::ffi::OsStr) -> bool {
        name == CLAIM || self.stage.as_deref().is_some_and(|s| name == s)
    }
}

/// The output directory of a run.
#[derive(Debug)]
pub(crate) struct Out {
    /// As the caller typed it: what messages and the answer name.
    pub(crate) typed: PathBuf,
    /// Where it is.
    pub(crate) dir: PathBuf,
    /// The files of the catalog an earlier run wrote there, which this run replaces: removed when the new
    /// catalog is written, not before.
    pub(crate) earlier: Vec<PathBuf>,
    /// The record of those files, as it was read.
    pub(crate) record: Option<String>,
    pub(crate) left: Left,
}

fn real_directory(path: &Path) -> bool {
    fs::symlink_metadata(path).is_ok_and(|m| m.is_dir())
}

/// The content of a claim; `None`: Flowtract did not write it. Each run that wrote there and was killed has left a
/// section; the last complete one counts (what is named in those before it was removed before the last was begun).
fn read_claim(text: &str, dir: &Path) -> Option<Left> {
    // ended before the claim was written: nothing else had been made
    if MARK.starts_with(text) {
        return Some(Left::default());
    }
    let sections: Vec<&str> = text.strip_prefix(MARK)?.split(MARK).collect();
    let Some((head, after)) = sections.iter().rev().find_map(|s| s.split_once("\n\n")) else { return Some(Left::default()) };
    let (sum, list) = head.split_once('\n')?;
    // the list has the form of the record of a catalog: the name of the directory, then <SHA-256>/<name> per file
    let names = catalog_record(&record_of(&format!("{}\n", list)))?;
    let (stage, files) = names.split_first()?;
    if sum != sha256_hex(list.as_bytes()) || !stage.starts_with(STAGE) || stage.contains('/') {
        return None;
    }
    let files: Vec<(String, String)> = files.iter().map(|f| f.split_once('/').map(|(sum, name)| (name.to_string(), sum.to_string()))).collect::<Option<_>>()?;
    let placing = after.lines().any(|l| l == PLACING.trim_end());
    let cleared = after.lines().last() == Some(CLEARED.trim_end());
    let mut left = Left { stage: Some(stage.clone()), files, placing, ..Left::default() };
    if left.incomplete(dir) && !cleared {
        for (name, sum) in &left.files {
            let at = dir.join(name);
            if fs::symlink_metadata(&at).is_err() {
                continue;
            }
            let own = stays(dir, name) && fs::symlink_metadata(&at).is_ok_and(|m| m.is_file()) && fs::read(&at).is_ok_and(|content| sha256_hex(&content) == *sum);
            if own { &mut left.placed } else { &mut left.changed }.push(name.clone());
        }
    }
    Some(left)
}

/// Takes the claim of the output directory, and reads what a killed run left. `make`: the run is going to write
/// (the claim is made if it is not there); otherwise it is only looked at.
fn take(dir: &Path, typed: &Path, make: bool) -> Result<Option<(fs::File, Left)>, Outcome> {
    let at = dir.join(CLAIM);
    let other = || Outcome::Input(format!("another run is writing a catalog into the output directory {}: this run removed and wrote nothing. What to do: run the command again when that run has ended", typed.display()));
    let foreign = |what: &str| {
        Outcome::Input(format!(
            "the output directory {} has {} named {}, the name Flowtract uses there while it writes a catalog, and Flowtract did not make it: nothing was removed or written. What to do: move it away, or name another output directory",
            typed.display(),
            what,
            CLAIM
        ))
    };
    match fs::symlink_metadata(&at) {
        Ok(m) if !m.is_file() => return Err(foreign(if m.is_dir() { "a directory" } else { "a link" })),
        Err(e) if e.kind() == ErrorKind::NotFound && !make => return Ok(None),
        _ => {}
    }
    let opened = fs::OpenOptions::new().read(true).write(make).create(make).truncate(false).open(&at);
    let mut file = match opened {
        // (the run that wrote there has just ended)
        Err(e) if e.kind() == ErrorKind::NotFound && !make => return Ok(None),
        opened => failed(opened, "output file", &typed.join(CLAIM))?,
    };
    // the lock can be held for a moment without a run that writes: by a run that only looks, and on Unix by a process
    // that was just made and still has the open files of its parent. So it is asked for a second.
    let mut tries = 10;
    loop {
        match file.try_lock() {
            Ok(()) => break,
            Err(fs::TryLockError::WouldBlock) => {
                tries -= 1;
                if tries == 0 {
                    return Err(other());
                }
                std::thread::sleep(Duration::from_millis(100));
            }
            Err(fs::TryLockError::Error(e)) => return Err(Outcome::Failed(format!("output file {}: it could not be locked: {}", typed.join(CLAIM).display(), e))),
        }
    }
    // the file that is locked is the one at that place now: a run that ended in between has removed its own
    let same = stamp::of(&file).and_then(|held| Ok(stamp::of(&stamp::open(&at, false)?)?.same_entry(&held)));
    if !matches!(same, Ok(true)) {
        return if make { Err(other()) } else { Ok(None) };
    }
    let mut bytes = Vec::new();
    failed(file.read_to_end(&mut bytes), "output file", &typed.join(CLAIM))?;
    let left = String::from_utf8(bytes).ok().and_then(|text| read_claim(&text, dir)).ok_or_else(|| foreign("a file"))?;
    Ok(Some((file, left)))
}

/// What a killed run left in `dir`; an error if a run is writing there now. Nothing is changed.
pub(crate) fn look(dir: &Path, typed: &Path) -> Result<Left, Outcome> {
    Ok(take(dir, typed, false)?.map(|(_, left)| left).unwrap_or_default())
}

/// Removes the files `names` below `dir` and then the directories they were in, if those are empty. A file that is
/// not there is no error.
fn remove_files(dir: &Path, names: &[&str]) -> std::io::Result<()> {
    for name in names.iter().filter(|n| stays(dir, n)) {
        step();
        match fs::remove_file(dir.join(name)) {
            Err(e) if e.kind() != ErrorKind::NotFound && e.kind() != ErrorKind::NotADirectory => return Err(e),
            _ => {}
        }
    }
    let mut dirs: Vec<PathBuf> = names.iter().flat_map(|n| Path::new(n).ancestors().skip(1).filter(|a| !a.as_os_str().is_empty()).map(Path::to_path_buf).collect::<Vec<_>>()).collect();
    dirs.sort();
    dirs.dedup();
    for d in dirs.iter().rev().filter(|d| stays(dir, &d.to_string_lossy()) && real_directory(&dir.join(d))) {
        let _ = fs::remove_dir(dir.join(d));
    }
    Ok(())
}

/// Removes the directory of a run, with the files that run listed.
fn remove_stage(out: &Out, left: &Left) -> std::io::Result<()> {
    let Some(name) = &left.stage else { return Ok(()) };
    let own = out.dir.join(name);
    if !real_directory(&own) {
        return Ok(());
    }
    remove_files(&own, &left.files.iter().map(|(name, _)| name.as_str()).collect::<Vec<_>>())?;
    if fs::remove_dir(&own).is_err() {
        eprintln!("NOTE: the directory {} is left in the output directory {}: it holds something Flowtract did not write", name, out.typed.display());
    }
    Ok(())
}

/// Whether the new files can take their places and the earlier ones can be removed, as
/// `Flowtract.Effects.replaceCatalog` says it: decided as a whole, before anything is removed.
fn decide(out: &Out, files: &[(String, String)]) -> Result<(), Outcome> {
    if fs::read_to_string(out.dir.join(MARKER)).ok() != out.record {
        return Err(Outcome::Input(format!("the catalog in the output directory {} was changed by another run in the meantime: this run removed and wrote nothing", out.typed.display())));
    }
    let way = |rel: &str, what: &str, todo: &str| Outcome::Input(format!("the output directory {} has {} at {}: nothing was removed or written. What to do: {}, or name another output directory", out.typed.display(), what, rel, todo));
    for rel in &out.earlier {
        if fs::symlink_metadata(out.dir.join(rel)).is_ok_and(|m| !m.is_file()) {
            return Err(way(&rel.to_string_lossy(), "a directory or a link, where the earlier catalog had a file,", "move it away"));
        }
    }
    for rel in files.iter().map(|(rel, _)| rel.as_str()).chain([MARKER]) {
        if !stays(&out.dir, rel) {
            return Err(way(rel, "a link on the way to the file", "remove the link"));
        }
        let path = out.dir.join(rel);
        let above = path.ancestors().skip(1).find(|a| fs::symlink_metadata(a).is_ok());
        if !above.is_some_and(real_directory) {
            return Err(way(rel, "a file where a directory of the catalog belongs, on the way to the file", "move or rename the file"));
        }
        if fs::symlink_metadata(&path).is_ok() && !out.earlier.iter().any(|e| e == Path::new(rel)) {
            return Err(way(rel, "something that is not in the record of an earlier catalog, so that Flowtract did not write it,", "move or rename it"));
        }
    }
    Ok(())
}

/// Writes the files into the prepared output directory, records their names and removes the catalog an earlier run
/// wrote there.
///
/// Order: 1. the claim is taken; a run that is writing there ends this one; 2. **everything is decided before
/// anything is removed** (`decide`); 3. what a killed run left is removed; 4. the claim is written and every new
/// file, and the record of their names, completely into the directory of this run; an error up to here removes what
/// this run made and leaves the earlier catalog as it was; 5. it is decided again; 6. the files of the earlier
/// catalog are removed, by name; 7. the new files are moved to their places, the record last. After an error in 6
/// or 7 the claim and the directory of the run stay, as after a kill: the next run goes on from there. The files are
/// not forced to the disk before the run ends (a power failure is not what the claim is about).
pub(crate) fn write(out: &Out, files: &[(String, String)]) -> Result<usize, Outcome> {
    let at = out.dir.join(CLAIM);
    let was_there = fs::symlink_metadata(&at).is_ok();
    let Some((mut claim, left)) = take(&out.dir, &out.typed, true)? else {
        return Err(Outcome::Failed(format!("output file {}: it was not made", out.typed.join(CLAIM).display())));
    };
    step();
    let decided = if left == out.left { decide(out, files) } else { Err(Outcome::Input(format!("the output directory {} was changed in the meantime: this run removed and wrote nothing. What to do: run the command again", out.typed.display()))) };
    if let Err(e) = decided {
        // what a killed run left stays known to the next one
        if !was_there {
            let _ = fs::remove_file(&at);
        }
        return Err(e);
    }
    if was_there && left.stage.is_none() {
        // an empty claim is made anew, not written into: the file may have another name elsewhere
        fs::remove_file(&at).map_err(|e| Outcome::Failed(format!("output file {}: {}", out.typed.join(CLAIM).display(), e)))?;
        drop(claim);
        claim = take(&out.dir, &out.typed, true)?.map(|(file, _)| file).ok_or_else(|| Outcome::Failed(format!("output file {}: it was not made", out.typed.join(CLAIM).display())))?;
    }
    let unfinished = left.incomplete(&out.dir);
    let io = |what: &str, e: std::io::Error| Outcome::Failed(format!("output directory {}: {}: {}", out.typed.display(), what, e));
    // what a killed run left
    let clear = |claim: &mut fs::File| -> std::io::Result<()> {
        if !left.placed.is_empty() {
            remove_files(&out.dir, &left.placed.iter().map(String::as_str).collect::<Vec<_>>())?;
        }
        if left.placing {
            claim.write_all(CLEARED.as_bytes())?;
        }
        step();
        remove_stage(out, &left)
    };
    clear(&mut claim).map_err(|e| io("what an interrupted run left there could not be removed", e))?;
    step();
    // (the files a killed run had placed are gone now: a file at one of those places is not one of them)
    let after = Out { typed: out.typed.clone(), dir: out.dir.clone(), earlier: if out.record.is_some() { out.earlier.clone() } else { Vec::new() }, record: out.record.clone(), left: Left::default() };
    let out = &after;

    let record = record_of(&files.iter().flat_map(|(rel, _)| [rel.as_str(), "\n"]).collect::<String>());
    let all: Vec<(&str, &str)> = files.iter().map(|(rel, content)| (rel.as_str(), content.as_str())).chain([(MARKER, record.as_str())]).collect();
    let stage = format!("{}{}", STAGE, std::process::id());
    let own = out.dir.join(&stage);
    let mine = Left { stage: Some(stage.clone()), files: all.iter().map(|(rel, content)| (rel.to_string(), sha256_hex(content.as_bytes()))).collect(), ..Left::default() };
    let staged = (|| {
        if fs::symlink_metadata(&own).is_ok() {
            return Err(Outcome::Input(format!("the output directory {} has something named {}, which this run did not make: no catalog was written. What to do: move it away, or name another output directory", out.typed.display(), stage)));
        }
        let list = std::iter::once(stage.clone()).chain(mine.files.iter().map(|(rel, sum)| format!("{}/{}", sum, rel))).collect::<Vec<_>>().join("\n");
        // (a directory that had a catalog a killed run did not finish stays known as one)
        let known = if unfinished { format!("{}{}", PLACING, CLEARED) } else { String::new() };
        claim.write_all(format!("{}{}\n{}\n\n{}", MARK, sha256_hex(list.as_bytes()), list, known).as_bytes()).map_err(|e| io(CLAIM, e))?;
        step();
        fs::create_dir(&own).map_err(|e| io(&stage, e))?;
        let written = (|| {
            for (rel, content) in &all {
                step();
                let path = own.join(rel);
                if let Some(parent) = path.parent() {
                    fs::create_dir_all(parent).map_err(|e| io(rel, e))?;
                }
                // create, never replace
                let mut file = fs::OpenOptions::new().write(true).create_new(true).open(&path).map_err(|e| io(rel, e))?;
                step();
                file.write_all(content.as_bytes()).map_err(|e| io(rel, e))?;
            }
            decide(out, files)
        })();
        if written.is_err() {
            let _ = remove_stage(out, &mine);
        }
        written
    })();
    if let Err(e) = staged {
        if !unfinished {
            let _ = fs::remove_file(&at);
        }
        return Err(e);
    }

    let incomplete = |what: String| {
        Outcome::Failed(format!(
            "{}; {}the output directory {} holds an incomplete catalog. What to do: run the command again; it removes what this run left there",
            what,
            if out.record.is_none() { "" } else { "files of the earlier catalog were removed, and " },
            out.typed.display()
        ))
    };
    claim.write_all(PLACING.as_bytes()).map_err(|e| incomplete(format!("{}: {}", CLAIM, e)))?;
    for rel in &out.earlier {
        step();
        match fs::remove_file(out.dir.join(rel)) {
            Err(e) if e.kind() != ErrorKind::NotFound => return Err(incomplete(format!("the file {} of the earlier catalog: {}", rel.display(), e))),
            _ => {}
        }
    }
    for (rel, _) in &all {
        step();
        let path = out.dir.join(rel);
        if fs::symlink_metadata(&path).is_ok() {
            return Err(incomplete(format!("output file {}: it appeared while the catalog was written", rel)));
        }
        path.parent().map_or(Ok(()), fs::create_dir_all).and_then(|_| fs::rename(own.join(rel), &path)).map_err(|e| incomplete(format!("output file {}: {}", rel, e)))?;
    }
    step();
    // the catalog is complete: what is left is removed now, or by the next run
    let _ = remove_stage(out, &mine);
    step();
    let _ = fs::remove_file(&at);
    Ok(files.iter().map(|(_, content)| content.len()).sum())
}

#[cfg(not(test))]
fn step() {}
#[cfg(test)]
use tests::step;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{output::Inputs, prepare_out};
    use std::cell::Cell;
    use std::collections::BTreeMap;

    thread_local!(static STOP: Cell<usize> = const { Cell::new(usize::MAX) });

    /// A point at which a test ends the run: by a panic, which runs none of the removals of `write` and releases
    /// the lock, as a kill does.
    pub(super) fn step() {
        let n = STOP.get();
        if n == 0 {
            std::panic::resume_unwind(Box::new("killed"));
        }
        STOP.set(n.saturating_sub(1));
    }

    fn files(names: &[&str], content: &str) -> Vec<(String, String)> {
        names.iter().map(|n| (n.to_string(), format!("{} {}", n, content))).collect()
    }

    fn run(dir: &Path, files: &[(String, String)], overwrite: bool) -> Result<usize, Outcome> {
        let inputs = Inputs { project: None, read: Vec::new(), sources: Vec::new() };
        write(&prepare_out(dir, overwrite, &inputs)?, files)
    }

    /// The files below `dir`, and the directories at its top that begin with a dot.
    fn state(dir: &Path) -> BTreeMap<String, String> {
        let mut all = BTreeMap::new();
        let mut open = vec![dir.to_path_buf()];
        while let Some(d) = open.pop() {
            for e in fs::read_dir(&d).unwrap().map(|e| e.unwrap()) {
                let name = e.path().strip_prefix(dir).unwrap().to_string_lossy().replace('\\', "/");
                if e.file_type().unwrap().is_dir() {
                    if name.starts_with('.') {
                        all.insert(name, "directory".into());
                    }
                    open.push(e.path());
                } else {
                    all.insert(name, fs::read_to_string(e.path()).unwrap());
                }
            }
        }
        all
    }

    fn fresh(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("flowtract-claim-{}-{}", std::process::id(), name));
        let _ = fs::remove_dir_all(&dir);
        dir
    }

    /// A run ended at any step, in a new directory and over an earlier catalog: the next run delivers the whole
    /// catalog, leaves nothing else, and a file of a person stays. Also when that next run is ended in its turn.
    #[test]
    fn a_killed_run_is_cleared_by_the_next() {
        let (one, two, three) = (files(&["a", "d/b", "d/old"], "one"), files(&["a", "d/b", "e/f/c"], "two"), files(&["a", "g"], "three"));
        let dir = fresh("kill");
        let mut ended = 0;
        for earlier in [false, true] {
            for (first, second) in (0..60).flat_map(|i| [(i, usize::MAX), (i, i / 2), (i, 3), (i, 9)]) {
                let _ = fs::remove_dir_all(&dir);
                if earlier {
                    run(&dir, &one, false).unwrap();
                    fs::write(dir.join("d/notes"), "a person's").unwrap();
                }
                for (stop, new) in [(first, &two), (second, &three)] {
                    STOP.set(stop);
                    let end = std::panic::catch_unwind(|| run(&dir, new, true));
                    STOP.set(usize::MAX);
                    match end {
                        Ok(end) => drop(end.unwrap()),
                        Err(_) => ended += 1,
                    }
                }
                run(&dir, &three, true).unwrap();
                let mut want: BTreeMap<_, _> = three.iter().cloned().collect();
                want.insert(MARKER.into(), record_of("a\ng\n"));
                if earlier {
                    want.insert("d/notes".into(), "a person's".into());
                }
                assert_eq!(state(&dir), want, "earlier {} stops {} {}", earlier, first, second);
            }
        }
        assert!(ended > 100, "{}", ended);
        fs::remove_dir_all(&dir).unwrap();
    }

    /// A run ended while it exchanged the files; a person replaced, or put, a file at the place of one of them: the
    /// next run refuses and keeps it, also when the directory of the killed run was removed by hand; after the file
    /// is moved away the run delivers. An empty claim with another name elsewhere is not written into.
    #[test]
    fn a_file_changed_after_a_kill_is_kept() {
        let dir = fresh("changed");
        let two = files(&["a", "d/b", "e/f/c"], "two");
        let mut met = 0;
        for stop in 0..60 {
            for by_hand in [false, true] {
                let _ = fs::remove_dir_all(&dir);
                run(&dir, &files(&["a", "d/b"], "one"), false).unwrap();
                STOP.set(stop);
                let end = std::panic::catch_unwind(|| run(&dir, &two, true));
                STOP.set(usize::MAX);
                if end.is_ok() || dir.join(MARKER).exists() {
                    continue;
                }
                met += 1;
                if by_hand {
                    for e in fs::read_dir(&dir).unwrap().map(|e| e.unwrap()).filter(|e| e.file_name().to_string_lossy().starts_with(STAGE)) {
                        fs::remove_dir_all(e.path()).unwrap();
                    }
                }
                fs::write(dir.join("a"), "a person's").unwrap();
                let was = state(&dir);
                for overwrite in [false, true] {
                    match run(&dir, &two, overwrite) {
                        Err(Outcome::Input(said)) => assert!(said.contains("is not the file that run wrote") && said.contains(" a "), "{}", said),
                        other => panic!("stop {}: {:?}", stop, other),
                    }
                    assert_eq!(state(&dir), was);
                }
                fs::remove_file(dir.join("a")).unwrap();
                run(&dir, &two, false).unwrap();
                assert!(two.iter().all(|(name, content)| fs::read_to_string(dir.join(name)).unwrap() == *content) && state(&dir).len() == 4);
            }
        }
        assert!(met > 4, "{}", met);
        let elsewhere = dir.join("elsewhere");
        fs::write(&elsewhere, "").unwrap();
        fs::hard_link(&elsewhere, dir.join(CLAIM)).unwrap();
        STOP.set(5);
        assert!(std::panic::catch_unwind(|| run(&dir, &two, true)).is_err());
        STOP.set(usize::MAX);
        assert_eq!(fs::read_to_string(&elsewhere).unwrap(), "");
        fs::remove_dir_all(&dir).unwrap();
    }

    /// What is in the way is refused as unusable input, and nothing changes: a claim that is no claim, a directory
    /// where the earlier catalog had a file, a run that is writing.
    #[test]
    fn nothing_changes_when_the_place_is_refused() {
        let dir = fresh("refused");
        let (one, two) = (files(&["a", "d/b"], "one"), files(&["a", "d/b"], "two"));
        run(&dir, &one, false).unwrap();
        let refused = |why: &str| {
            let was = state(&dir);
            match run(&dir, &two, true) {
                Err(Outcome::Input(said)) => assert!(said.contains(why), "{}", said),
                other => panic!("{:?}", other),
            }
            assert_eq!(state(&dir), was);
        };
        fs::write(dir.join(CLAIM), "notes of a person").unwrap();
        refused("did not make it");
        fs::remove_file(dir.join(CLAIM)).unwrap();
        fs::create_dir(dir.join(CLAIM)).unwrap();
        refused("a directory named");
        fs::remove_dir(dir.join(CLAIM)).unwrap();
        fs::remove_file(dir.join("d/b")).unwrap();
        fs::create_dir(dir.join("d/b")).unwrap();
        refused("d/b");
        fs::remove_dir(dir.join("d/b")).unwrap();
        let other = fs::File::create(dir.join(CLAIM)).unwrap();
        other.lock().unwrap();
        // (the content of a locked file cannot be read on Windows)
        assert!(matches!(run(&dir, &two, true), Err(Outcome::Input(said)) if said.contains("another run is writing")));
        drop(other);
        run(&dir, &two, true).unwrap();
        fs::remove_dir_all(&dir).unwrap();
    }
}
