//! `flowtract setup`: makes the Lean toolchain of this release available.
//!
//! **What is decided where.** The decision (which steps, in which order), every text, the exit codes, the names
//! and SHA-256 of the archives are `Flowtract.Provision`. No Lean program can run before the toolchain is there, so
//! the specification writes its decision for all facts into a table (`TABLE`, compared with the definitions when
//! the specification is built). This module finds the facts, takes the row with their number
//! (`Flowtract.Provision.Facts.index`), says what the steps are, carries them out, and looks again for the
//! toolchain. The contract with the specification is the form of the table and the meaning of each step name
//! (`Provision.Step`).
//!
//! **Network.** This program opens no connection. The step `download` starts `curl`, the step `elanInstall`
//! starts `elan`; no other operation of Flowtract starts either.
//!
//! **Files.** Written are only: the directory `Flowtract.Provision` calls Flowtract's own (`flowtract_home`): the
//! toolchain, the working directory (`WORK`) beside it, and the empty lock file (`LOCK`), which stays. The SHA-256
//! is computed over the open file the archive is then unpacked from. The toolchain gets its final name by a
//! rename, after everything is unpacked.
//!
//! **What is removed.** The working directory and an own toolchain that does not start, and only if they are
//! empty or have the file `MARK`, which this module writes into both (`made`). Anything else there, a link, and a
//! directory the archive of the user lies in, is the fact `foreign`: the table then has no steps. The mark is the
//! last file to go, so that a removal that is interrupted is taken up again. install.sh and install.ps1 know a
//! toolchain and a working directory by the same names.

use std::fs::{self, File};
use std::io::{self, BufReader, Read, Seek};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use flowtract_core::sha256::Sha256;
use flowtract_core::value::{self, Value};

use crate::bounded::{self, Bounds, Ended, Stopped};
use crate::toolchain;
use crate::{shown, Outcome};

const TABLE: &str = include_str!("../../../formal/Flowtract/Provision/Table.json");
const SCHEMA: &str = "flowtract-setup/1";

/// The working directory, in Flowtract's own directory.
const WORK: &str = "flowtract-setup-work";
/// The lock file, in Flowtract's own directory.
const LOCK: &str = "flowtract-setup.lock";
/// The file in every directory `flowtract setup` makes.
const MARK: &str = ".made-by-flowtract-setup";

/// The number of the system in `Flowtract.Provision.platforms`.
fn platform() -> usize {
    match (std::env::consts::OS, std::env::consts::ARCH) {
        ("windows", "x86_64") => 0,
        ("linux", "x86_64") => 1,
        ("macos", "aarch64") => 2,
        _ => 3,
    }
}

/// A failure of a step: its name in the table, and what was seen.
type Failure = (&'static str, String);

struct Setup {
    table: Value,
    archive: Option<PathBuf>,
    home: Result<PathBuf, String>,
    bounds: Bounds,
    json: bool,
}

/// What was found before anything is done.
struct Look {
    row: usize,
    found: Option<PathBuf>,
    /// The places that hold something `flowtract setup` did not make.
    foreign: Vec<PathBuf>,
    elan: Option<PathBuf>,
    curl: Option<PathBuf>,
}

/// `flowtract setup`.
pub fn setup(args: &[String]) -> Outcome {
    let started = Instant::now();
    let table = match value::parse(TABLE) {
        Ok(t) => t,
        Err(e) => return Outcome::Failed(format!("the table of flowtract setup cannot be read ({})", e)),
    };
    let options = match crate::read::options_of("setup", args) {
        Ok(o) => o,
        Err(o) => return o,
    };
    let mut seen: Vec<&str> = Vec::new();
    for (name, v) in &options {
        let known = table.get("options").map(Value::arr).unwrap_or(&[]).iter().find(|o| o.get("name").and_then(Value::str) == Some(name));
        let Some(known) = known else {
            return Outcome::Usage(format!("setup has no option --{}; it has: --plan yes, --archive <file>, --time-limit <seconds>, --memory-limit <megabytes>, --format <human|json>", name));
        };
        if seen.contains(&name.as_str()) {
            return Outcome::Usage(format!("option --{} is given twice", name));
        }
        seen.push(name);
        let values = known.get("values").map(Value::arr).unwrap_or(&[]);
        let fits = if name == "time-limit" || name == "memory-limit" { bounded::limit_value(v).is_some() } else { !v.is_empty() && (values.is_empty() || values.iter().any(|w| w.str() == Some(v))) };
        if !fits {
            return Outcome::Usage(format!("option --{} does not take the value {}", name, v));
        }
    }
    let given = |name: &str| options.iter().find(|(k, _)| k == name).map(|(_, v)| v.as_str());
    let s = Setup {
        table,
        archive: given("archive").map(PathBuf::from),
        home: toolchain::flowtract_home(),
        bounds: crate::read::limits_of(&options).bounds(started),
        json: given("format") == Some("json"),
    };
    s.run(given("plan").is_some())
}

impl Setup {
    fn text(&self, name: &str) -> &str {
        self.table.get("texts").and_then(|t| t.get(name)).and_then(Value::str).unwrap_or("")
    }

    /// A text of the table with its places filled in.
    fn fill(&self, text: &str, detail: &str) -> String {
        let archive = self.table.get("platforms").and_then(|p| p.arr().get(platform()));
        let of = |key: &str| archive.and_then(|a| a.get(key)).and_then(Value::str).unwrap_or("https://github.com/leanprover/lean4/releases").to_string();
        let size = archive.and_then(|a| a.get("bytes")).map(|b| b.text().parse::<u64>().unwrap_or(0) / 1_000_000).unwrap_or(0);
        let home = self.home.as_ref().map(|h| shown(h)).unwrap_or_else(|_| "the directory of Flowtract".into());
        let own = self.home.as_ref().map(|h| toolchain::own_place(h));
        let bin = own.as_ref().map(|p| shown(&p.join("bin"))).unwrap_or_default();
        let place = own.map(|p| shown(&p)).unwrap_or_default();
        let staging = self.home.as_ref().map(|h| shown(&staging(h))).unwrap_or_default();
        let given = self.archive.as_ref().map(|a| shown(a)).unwrap_or_default();
        // in one pass, so that braces in a value are not places
        let places = [
            ("{toolchain}", toolchain::toolchain_name().to_string()), ("{url}", of("url")), ("{file}", of("file")), ("{sha256}", of("sha256")), ("{size}", size.to_string()),
            ("{home}", home), ("{place}", place), ("{bin}", bin), ("{staging}", staging), ("{archive}", given), ("{detail}", detail.to_string()), ("{found}", detail.to_string()),
        ];
        let (mut out, mut rest) = (String::new(), text);
        while let Some(at) = rest.find('{') {
            out.push_str(&rest[..at]);
            rest = &rest[at..];
            match places.iter().find(|(name, _)| rest.starts_with(name)) {
                Some((name, v)) => {
                    out.push_str(v);
                    rest = &rest[name.len()..];
                }
                None => {
                    out.push('{');
                    rest = &rest[1..];
                }
            }
        }
        out + rest
    }

    /// The toolchain the commands find, and whether it starts.
    fn find(&self) -> Result<(Option<PathBuf>, bool), Failure> {
        let found = toolchain::found_now();
        let starts = match &found {
            Some(f) => toolchain::starts(f, &self.bounds).map_err(|by| match by {
                Stopped::Time => ("stopped", String::new()),
                Stopped::Memory => ("memoryLimit", "a program of the Lean toolchain, so it is not known whether the toolchain starts".to_string()),
            })?,
            None => false,
        };
        Ok((found, starts))
    }

    fn is_own(&self, found: &Path) -> bool {
        self.home.as_ref().is_ok_and(|h| toolchain::same_place(&toolchain::own_place(h), found))
    }

    /// The facts (`Flowtract.Provision.Facts`) and the number of their row.
    fn look(&self) -> Result<Look, Failure> {
        let (found, ready) = self.find()?;
        let broken = !ready && found.as_ref().is_some_and(|f| !self.is_own(f));
        let (elan, held) = toolchain::elan();
        let places = self.home.as_ref().map(|h| vec![toolchain::own_place(h), staging(h)]).unwrap_or_default();
        let own = places.first().is_some_and(|p| p.symlink_metadata().is_ok());
        let archive = self.archive.as_ref().and_then(|a| a.canonicalize().ok());
        let holds_archive = |p: &Path| archive.as_ref().is_some_and(|a| p.canonicalize().is_ok_and(|p| a.starts_with(p)));
        let foreign: Vec<PathBuf> = places.into_iter().filter(|p| p.symlink_metadata().is_ok() && (!made(p) || holds_archive(p))).collect();
        let curl = curl();
        let facts = [ready, broken, elan.is_some(), held.is_some(), own, !foreign.is_empty(), curl.is_some(), self.archive.is_some()];
        let row = facts.iter().fold(platform(), |n, b| 2 * n + usize::from(*b));
        Ok(Look { row, found, foreign, elan, curl })
    }

    /// The names of the steps of a row, and the failure it is, if it is one.
    fn route(&self, row: usize) -> Option<(Vec<&str>, Option<&str>)> {
        let n = usize::from(self.table.get("rows")?.str()?.as_bytes().get(row)?.checked_sub(b'a')?);
        let route = self.table.get("routes")?.arr().get(n)?;
        Some((route.get("steps")?.arr().iter().filter_map(Value::str).collect(), route.get("failure").and_then(Value::str)))
    }

    fn step_text(&self, step: &str) -> String {
        self.fill(self.table.get("steps").and_then(|s| s.get(step)).and_then(Value::str).unwrap_or(step), "")
    }

    fn run(&self, only_plan: bool) -> Outcome {
        loop {
            let look = match self.look() {
                Ok(l) => l,
                Err((name, detail)) => return self.failed(name, &detail, &[]),
            };
            let Some((steps, failure)) = self.route(look.row) else {
                return Outcome::Failed("the table of flowtract setup has no row for what was found".into());
            };
            if let Some(name) = failure {
                let places: Vec<String> = if name == "foreign" { look.foreign.iter().map(|p| shown(p)).collect() } else { look.found.iter().map(|p| shown(p)).collect() };
                return self.failed(name, &places.join(" and "), &[]);
            }
            // the plan has to end as the run would: these steps need the directory
            if let (false, Err(e)) = (steps.is_empty() || steps == ["elanInstall"], &self.home) {
                return self.failed("noPlace", e, &[]);
            }
            let texts: Vec<String> = steps.iter().map(|s| self.step_text(s)).collect();
            if steps.is_empty() {
                return self.ended("ready", look.found.as_deref(), &texts);
            }
            if only_plan {
                return self.ended("plan", None, &texts);
            }
            eprintln!("flowtract setup: there is no Lean toolchain {} that starts. What is done now:", toolchain::toolchain_name());
            for (n, t) in texts.iter().enumerate() {
                eprintln!("  {}. {}", n + 1, t);
            }
            let done = if steps == ["elanInstall"] {
                self.elan(look.elan.as_deref())
            } else {
                match self.lock() {
                    Err(f) => Err(f),
                    // another setup may have ended between the look and the lock
                    Ok(_) if !self.look().is_ok_and(|now| now.row == look.row) => continue,
                    Ok(_lock) => self.own(&steps, look.curl.as_deref()),
                }
            };
            return match done.and_then(|said| Ok((said, self.find()?))) {
                Err((name, detail)) => self.failed(name, &detail, &texts),
                Ok((_, (Some(found), true))) => self.ended("done", Some(&found), &texts),
                Ok((said, _)) => self.failed("stillMissing", &said, &texts),
            };
        }
    }

    /// Success, or the plan alone: exit code 0.
    fn ended(&self, how: &str, found: Option<&Path>, steps: &[String]) -> Outcome {
        let mut lines = vec![self.fill(self.text(how), &found.map(shown).unwrap_or_default())];
        if how == "plan" {
            lines.extend(steps.iter().enumerate().map(|(n, t)| format!("  {}. {}", n + 1, t)));
        }
        if found.is_some_and(|f| self.is_own(f)) {
            lines.push(self.fill(self.text("nextOwn"), ""));
            if std::env::var_os("FLOWTRACT_HOME").is_some_and(|h| !h.is_empty()) {
                lines.push(self.fill(self.text("homeNamed"), ""));
            }
        }
        if on_path("git").is_none() {
            lines.push(self.text("noGit").to_string());
        }
        let text = if self.json { self.document(how, 0, found, steps, None) } else { lines.join("\n") + "\n" };
        Outcome::Final { code: 0, stdout: Some(text), stderr: String::new() }
    }

    fn failed(&self, name: &str, detail: &str, steps: &[String]) -> Outcome {
        let entry = self.table.get("failures").and_then(|f| f.get(name));
        let of = |key: &str| self.fill(entry.and_then(|e| e.get(key)).and_then(Value::str).unwrap_or(name), detail);
        let code = entry.and_then(|e| e.get("exit")).and_then(|x| x.text().parse().ok()).unwrap_or(5);
        let (cause, remedy) = (of("cause"), of("remedy"));
        let stderr = format!("flowtract setup did not finish: {}.\nWhat to do: {}\n", cause, remedy);
        let stdout = self.json.then(|| self.document("failed", code, None, steps, Some((name, &cause, &remedy))));
        Outcome::Final { code, stdout, stderr }
    }

    /// The answer for `--format json`.
    fn document(&self, how: &str, code: i32, found: Option<&Path>, steps: &[String], failure: Option<(&str, &str, &str)>) -> String {
        let or_null = |v: Option<String>| v.map_or(Value::Null, |v| Value::s(&v));
        let mut doc = vec![
            ("schema".to_string(), Value::s(SCHEMA)),
            ("outcome".to_string(), Value::s(how)),
            ("exit".to_string(), Value::n(code as usize)),
            ("toolchain".to_string(), Value::s(toolchain::toolchain_name())),
            ("directory".to_string(), or_null(found.map(shown))),
            ("bin".to_string(), or_null(found.map(|f| shown(&f.join("bin"))))),
            ("git".to_string(), Value::Bool(on_path("git").is_some())),
            ("steps".to_string(), Value::Arr(steps.iter().map(|s| Value::s(s)).collect())),
        ];
        if let Some((name, cause, remedy)) = failure {
            doc.extend([("failure".to_string(), Value::s(name)), ("cause".to_string(), Value::s(cause)), ("remedy".to_string(), Value::s(remedy))]);
        }
        Value::Obj(doc).text() + "\n"
    }

    fn lock(&self) -> Result<File, Failure> {
        let home = self.home.as_ref().map_err(|e| ("noPlace", e.clone()))?;
        fs::create_dir_all(home).map_err(|e| ("writeFailed", format!("{}: {}", shown(home), e)))?;
        let lock = File::options().create(true).truncate(false).write(true).open(home.join(LOCK)).map_err(|e| ("writeFailed", format!("{}: {}", LOCK, e)))?;
        match lock.try_lock() {
            Ok(()) => Ok(lock),
            Err(fs::TryLockError::WouldBlock) => Err(("busy", String::new())),
            Err(fs::TryLockError::Error(e)) => Err(("writeFailed", format!("{}: {}", LOCK, e))),
        }
    }

    /// The step `elanInstall`. `Ok`: what elan said.
    fn elan(&self, elan: Option<&Path>) -> Result<String, Failure> {
        let program = elan.ok_or(("elanFailed", "elan was not found".to_string()))?;
        let mut cmd = Command::new(program);
        cmd.args(["toolchain", "install", toolchain::toolchain_name()]);
        self.start(cmd, "elan", "elanFailed", || {})
    }

    /// Runs elan or curl to its end; `Err` unless it ended with 0.
    fn start(&self, cmd: Command, what: &str, failure: &'static str, meanwhile: impl Fn() + Sync) -> Result<String, Failure> {
        let over = std::sync::atomic::AtomicBool::new(false);
        let ended = std::thread::scope(|scope| {
            scope.spawn(|| {
                let mut n = 0u32;
                while !over.load(std::sync::atomic::Ordering::Relaxed) {
                    std::thread::sleep(Duration::from_millis(100));
                    n += 1;
                    if n % 100 == 0 {
                        meanwhile();
                    }
                }
            });
            let ended = bounded::run(cmd, Vec::new(), Some(&self.bounds)).map(|ended| ended.limit_named(&[]));
            over.store(true, std::sync::atomic::Ordering::Relaxed);
            ended
        });
        match ended {
            Err(e) => Err((failure, format!("{} could not be started: {}", what, e))),
            Ok(Ended::Stopped(Stopped::Time)) => Err(("stopped", String::new())),
            Ok(Ended::Stopped(Stopped::Memory)) => Err(("memoryLimit", what.to_string())),
            Ok(Ended::Exited { status, stderr, .. }) => {
                let said = toolchain::last_lines(&stderr);
                let end = status.code().map_or_else(|| bounded::without_code(&status), |c| format!("ended with {}", c));
                if status.success() { Ok(said) } else { Err((failure, format!("{} {}; it said: {}", what, end, said))) }
            }
        }
    }

    /// The steps that put the toolchain into Flowtract's own place, under the lock.
    fn own(&self, steps: &[&str], curl: Option<&Path>) -> Result<String, Failure> {
        let home = self.home.as_ref().map_err(|e| ("noPlace", e.clone()))?;
        let (staging, place) = (staging(home), toolchain::own_place(home));
        let entry = self.table.get("platforms").and_then(|p| p.arr().get(platform()));
        let of = |key: &str| entry.and_then(|a| a.get(key)).and_then(Value::str).unwrap_or("").to_string();
        let source = self.archive.clone().unwrap_or_else(|| staging.join(of("file")));
        let unreadable = if self.archive.is_some() { "archiveUnreadable" } else { "downloadFailed" };
        let write = |what: &str, e: io::Error| ("writeFailed", format!("{}: {}", what, e));
        // the file whose SHA-256 was found right; nothing else is unpacked
        let mut checked: Option<File> = None;
        for step in steps {
            match *step {
                "makeStaging" => {
                    remove_made(&staging).map_err(|e| write("the working directory of an earlier run cannot be removed", e))?;
                    fs::create_dir(&staging).and_then(|_| File::create(staging.join(MARK))).map_err(|e| write(&shown(&staging), e))?;
                }
                "download" => {
                    let curl = curl.ok_or(("noDownloader", String::new()))?;
                    let mut cmd = Command::new(curl);
                    // no configuration file of the user (-q first); https only, also after a redirection
                    cmd.args(["-q", "--fail", "--location", "--proto", "=https", "--proto-redir", "=https", "--silent", "--show-error", "--connect-timeout", "30", "--speed-limit", "1000", "--speed-time", "60", "--output"]);
                    cmd.arg(&source).arg(of("url"));
                    let said = || eprintln!("  fetched so far: {} MB", source.metadata().map_or(0, |m| m.len() / 1_000_000));
                    self.start(cmd, "curl", "downloadFailed", said)?;
                }
                "checkArchive" => {
                    let mut file = File::open(&source).map_err(|e| (unreadable, e.to_string()))?;
                    let hash = self.hash(&mut file).map_err(|e| self.stopped_or(unreadable, e))?;
                    if hash != of("sha256") {
                        return Err((if self.archive.is_some() { "archiveWrong" } else { "downloadWrong" }, hash));
                    }
                    checked = Some(file);
                }
                "unpack" => {
                    let file = checked.as_mut().ok_or(("stillMissing", "the archive was not compared".to_string()))?;
                    eprintln!("  the SHA-256 is the expected one; unpacking");
                    self.unpack(file, &staging.join("unpacked")).map_err(|e| self.stopped_or("writeFailed", e))?;
                }
                "removeDamaged" => remove_made(&place).map_err(|e| write("the incomplete toolchain cannot be removed", e))?,
                "place" => {
                    let tree = only_directory(&staging.join("unpacked")).map_err(|e| write("the unpacked archive", e))?;
                    File::create(tree.join(MARK)).map_err(|e| write("the mark in the toolchain", e))?;
                    fs::create_dir_all(place.parent().unwrap_or(home)).map_err(|e| write("toolchains", e))?;
                    rename(&tree, &place).map_err(|e| write("the toolchain cannot be moved to its place", e))?;
                }
                // the toolchain is in place: what cannot be removed now is removed by the next setup that works
                "cleanStaging" => {
                    if let Err(e) = remove_made(&staging) {
                        eprintln!("  the working directory {} could not be removed ({}); it is not used and can be deleted", shown(&staging), e);
                    }
                }
                other => return Err(("stillMissing", format!("this program does not know the step {}", other))),
            }
        }
        Ok("every step ended without an error".into())
    }

    fn stopped_or(&self, name: &'static str, e: io::Error) -> Failure {
        // the packages that unpack wrap the error of `Until`: past the deadline the deadline is the cause
        if Instant::now() >= self.bounds.deadline {
            return ("stopped", String::new());
        }
        let (mut said, mut cause) = (e.to_string(), e.get_ref().and_then(|c| c.source()));
        while let Some(c) = cause {
            said = format!("{}: {}", said, c);
            cause = c.source();
        }
        (name, said)
    }

    /// The SHA-256 of the file, whose position is then the beginning again.
    fn hash(&self, file: &mut File) -> io::Result<String> {
        let (mut hash, mut buffer) = (Sha256::default(), vec![0u8; 1 << 20]);
        let mut source = Until(&mut *file, self.bounds.deadline);
        loop {
            let n = source.read(&mut buffer)?;
            if n == 0 {
                break;
            }
            hash.update(&buffer[..n]);
        }
        file.rewind()?;
        Ok(hash.finish().iter().map(|b| format!("{:02x}", b)).collect())
    }

    fn unpack(&self, file: &mut File, into: &Path) -> io::Result<()> {
        fs::create_dir(into)?;
        // (on Windows the form of a path that has no limit of 260 characters)
        let into = into.canonicalize()?;
        let compressed = BufReader::with_capacity(1 << 20, Until(file, self.bounds.deadline));
        let plain = ruzstd::decoding::StreamingDecoder::new(compressed).map_err(io::Error::other)?;
        let mut archive = tar::Archive::new(BufReader::with_capacity(1 << 20, plain));
        archive.set_preserve_mtime(true);
        archive.unpack(&into)
    }
}

/// A source that ends with an error at the deadline.
struct Until<R>(R, Instant);

impl<R: Read> Read for Until<R> {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        if Instant::now() >= self.1 {
            return Err(io::Error::new(io::ErrorKind::TimedOut, "the time limit was reached"));
        }
        self.0.read(buffer)
    }
}

/// The working directory: beside the toolchains, on the same volume, so that a rename puts the toolchain in place.
fn staging(home: &Path) -> PathBuf {
    home.join(WORK)
}

/// Did `flowtract setup` make this directory? It has the mark, or it is empty (a run that stopped before the mark was
/// written, or after it was removed; nothing is lost with it). A link is never `flowtract setup`'s.
fn made(dir: &Path) -> bool {
    dir.symlink_metadata().is_ok_and(|m| m.is_dir())
        && (dir.join(MARK).symlink_metadata().is_ok_and(|m| m.is_file()) || fs::read_dir(dir).is_ok_and(|mut d| d.next().is_none()))
}

/// Removes a directory `made` is true of, if it is there: the mark after everything else. A link in it is removed,
/// not followed.
fn remove_made(dir: &Path) -> io::Result<()> {
    if matches!(dir.symlink_metadata(), Err(e) if e.kind() == io::ErrorKind::NotFound) {
        return Ok(());
    }
    if !made(dir) {
        return Err(io::Error::other(format!("{} was not made by flowtract setup", shown(dir))));
    }
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        if entry.file_name() == MARK {
            continue;
        }
        if entry.file_type()?.is_dir() {
            fs::remove_dir_all(entry.path())?;
        } else {
            fs::remove_file(entry.path()).or_else(|_| fs::remove_dir(entry.path()))?;
        }
    }
    match fs::remove_file(dir.join(MARK)) {
        Err(e) if e.kind() != io::ErrorKind::NotFound => Err(e),
        _ => fs::remove_dir(dir),
    }
}

/// On Windows a directory cannot be renamed while a virus scanner has a new file of it open: tried for a while.
fn rename(from: &Path, to: &Path) -> io::Result<()> {
    let mut left = if cfg!(windows) { 60 } else { 0 };
    loop {
        match fs::rename(from, to) {
            Err(e) if left > 0 && e.kind() == io::ErrorKind::PermissionDenied => {
                left -= 1;
                std::thread::sleep(Duration::from_millis(500));
            }
            other => return other,
        }
    }
}

/// The archive has one directory at its top, the toolchain.
fn only_directory(dir: &Path) -> io::Result<PathBuf> {
    let entries = fs::read_dir(dir)?.map(|e| e.map(|e| e.path())).collect::<io::Result<Vec<_>>>()?;
    match entries.as_slice() {
        [one] if one.is_dir() => Ok(one.clone()),
        _ => Err(io::Error::other("it does not consist of one directory")),
    }
}

/// A program on `PATH`, by its full path (relative entries are not looked at).
fn on_path(name: &str) -> Option<PathBuf> {
    let file = format!("{}{}", name, std::env::consts::EXE_SUFFIX);
    std::env::split_paths(&std::env::var_os("PATH")?).filter(|d| d.is_absolute()).map(|d| d.join(&file)).find(|p| p.is_file())
}

/// curl: the one the system brings (Windows, macOS), otherwise the one on `PATH`.
fn curl() -> Option<PathBuf> {
    let system = if cfg!(windows) { std::env::var_os("SystemRoot").map(|r| PathBuf::from(r).join("System32").join("curl.exe")) } else { Some(PathBuf::from("/usr/bin/curl")) };
    system.filter(|p| p.is_absolute() && p.is_file()).or_else(|| on_path("curl"))
}
