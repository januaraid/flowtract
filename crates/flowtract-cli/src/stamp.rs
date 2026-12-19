//! What the file system says about a file or a directory apart from its content: which file it is, how
//! large it is and when it was last written.
//!
//! The copy of the sources of a run (`area::Area::fill`) reads every file twice and compares the bytes. Equal
//! bytes at two readings do not show that the file had those bytes in between: a file that was changed and
//! changed back between the readings reads the same twice. So with every reading the stamp of the file is
//! taken — before the first reading, after the second — and the two stamps must be equal as well. Writers
//! of these kinds change the stamp:
//!
//! * a file that is replaced (written beside and renamed over, the way editors and tools save) is another
//!   file: its identity differs (`identity`: device and inode number on Unix, volume serial number and file
//!   index on Windows), and so do its times;
//! * a file that is written again through the ordinary write calls gets a new modification time and a new
//!   change time (`times`: on Unix `mtime` and `ctime`, on Windows `LastWriteTime` and `ChangeTime`; the
//!   change time is set by the system at a change of the file, of its name or of its attributes, and the
//!   ordinary interfaces that set a modification time do not set it);
//! * a file created in, removed from or renamed inside a directory changes the times of the directory.
//!
//! A time is only as fine as the clock of the file system: two writes within one step of that clock leave
//! the same time. So a stamp is not relied on while one of its times is too close to the present
//! (`Stamp::fresh`, `Stamp::since`): within 50 milliseconds, or within 2.5 seconds when the time is a whole
//! second (a file system that keeps whole seconds, or two-second steps).
//!
//! **What is shown, and what is not.** Shown, when both readings and both stamps of everything agree: every
//! file had the same bytes at two readings, was the same file with the same size and the same times at
//! both, and all first readings came before all second readings. Not shown: that no writer was active in
//! between. Not seen by a stamp:
//!
//! * **a write through a memory mapping**. On Windows (NTFS) a write to a mapped view changes neither time
//!   of the file while the mapping is open; on Linux the times are set when the changed pages are written
//!   back, which can be after both readings. A program that changes a file through a mapping and changes it
//!   back between the two readings is not seen (the independent review obtained, in 6 of 30 runs against a
//!   program that kept toggling two files through a mapping, a copy that mixed two states). Stated limit,
//!   not closed: nothing portable sees such a write, and holding every file open against writers would
//!   make the saves of editors fail;
//! * a program that writes a file and then sets its times back (on Unix the change time cannot be set back
//!   without setting the clock of the machine or writing to the device; on Windows a program can set it
//!   with the interface for it) — deliberate tampering, a stated trust boundary;
//! * a file system that does not keep these facts (the same times or the same identity for different
//!   files), keeps times more coarsely than the bounds above, or whose clock differs from the clock of this
//!   machine by more than them (a file server).

use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

/// The stamp of a file or a directory (links followed).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Stamp {
    /// Which file it is on its volume.
    identity: (u64, u128),
    /// The size in bytes (0 for a directory).
    size: u64,
    /// When it was last written and when it was last changed, in nanoseconds since 1970.
    times: [i128; 2],
}

/// The present, in nanoseconds since 1970.
pub(crate) fn now() -> i128 {
    match SystemTime::now().duration_since(UNIX_EPOCH) {
        Ok(d) => d.as_nanos() as i128,
        Err(e) => -(e.duration().as_nanos() as i128),
    }
}

/// How close to a moment a time of a stamp may be before two writes cannot be told apart by it.
fn margin(time: i128) -> i128 {
    if time % 1_000_000_000 == 0 {
        2_500_000_000
    } else {
        50_000_000
    }
}

impl Stamp {
    /// Whether both are stamps of the same entry of the file system (whatever its size and times).
    pub(crate) fn same_entry(&self, other: &Stamp) -> bool {
        self.identity == other.identity
    }

    /// How long to wait until no time of the stamp is too close to the present `now` — `None`: none is
    /// (a time that lies further in the future than the margin is not waited for; `since` finds it).
    pub(crate) fn fresh(&self, now: i128) -> Option<Duration> {
        self.times.iter().filter(|&&t| t >= now - margin(t) && t <= now + margin(t)).map(|&t| Duration::from_nanos((t + margin(t) - now).max(1) as u64 + 1_000_000)).max()
    }

    /// Whether a time of the stamp lies after the moment `start` and not further in the future of the
    /// present `now` than the margin. For a stamp taken after the second reading of a file whose first
    /// stamp was taken after `start` and was not `fresh` then: every time of it that a write between the two
    /// stamps could have set again lies in that range (it was not within the margin of the moment of the
    /// first stamp, so it is either older than that moment, and a later write sets a later time, or later
    /// than it and at most the margin ahead of the present).
    pub(crate) fn since(&self, start: i128, now: i128) -> bool {
        self.times.iter().any(|&t| t > start && t <= now + margin(t))
    }
}

/// Why no stamp could be taken that is far enough in the past.
pub(crate) enum Unsettled {
    /// The file or directory cannot be opened or looked at.
    Io(std::io::Error),
    /// Its times stayed too close to the present: it is written again and again.
    Busy,
}

/// The file or directory at `path`, opened, with its stamp, for a first reading: waited for until no time
/// of the stamp is too close to the present (`Stamp::fresh`).
pub(crate) fn settled(path: &Path, directory: bool) -> Result<(fs::File, Stamp), Unsettled> {
    for _ in 0..4 {
        let file = open(path, directory).map_err(Unsettled::Io)?;
        let stamp = of(&file).map_err(Unsettled::Io)?;
        match stamp.fresh(now()) {
            None => return Ok((file, stamp)),
            Some(wait) => std::thread::sleep(wait.min(Duration::from_secs(3))),
        }
    }
    Err(Unsettled::Busy)
}

/// The stamp of the link at `path` itself (a symbolic link, a junction), not of what it leads to.
pub(crate) fn of_link(path: &Path) -> std::io::Result<Stamp> {
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        // FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT: the link itself, also when it is a directory
        // no right beyond reading the attributes is asked for (FILE_READ_ATTRIBUTES): a directory above a
        // named path need not be one the caller may list
        of(&fs::OpenOptions::new().access_mode(0x80).custom_flags(0x0200_0000 | 0x0020_0000).open(path)?)
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let m = fs::symlink_metadata(path)?;
        let ns = |s: i64, n: i64| s as i128 * 1_000_000_000 + n as i128;
        Ok(Stamp { identity: (m.dev(), m.ino() as u128), size: m.size(), times: [ns(m.mtime(), m.mtime_nsec()), ns(m.ctime(), m.ctime_nsec())] })
    }
    #[cfg(not(any(unix, windows)))]
    {
        let m = fs::symlink_metadata(path)?;
        let t = m.modified()?.duration_since(UNIX_EPOCH).map(|d| d.as_nanos() as i128).unwrap_or(0);
        Ok(Stamp { identity: (0, 0), size: m.len(), times: [t, t] })
    }
}

/// One entry on the way to a named path: a directory (or the last entry of the path), a link, or nothing.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Step {
    /// What is there is no link: which entry it is (the times of a directory above a named path change
    /// with everything that is created in it, so they are not part of this).
    Entry(String, (u64, u128)),
    /// A link (a symbolic link, a junction): the stamp of the link itself and the text of its target.
    Link(String, Stamp, String),
    /// Nothing is there (the way ends here).
    Missing(String),
}

/// A path the caller names, pinned: the place it leads to, and the chain of the entries on the way.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Pin {
    /// The place the path leads to with every link followed — `Err`: it leads nowhere that can be looked
    /// at (whether nothing is there, and what the system said).
    pub(crate) place: Result<PathBuf, (bool, String)>,
    /// Every entry on the way, from the root: of the path as typed (made absolute, not resolved), and of
    /// the target of every link met, in turn. (A way that cannot be taken is no pin: `Unpinned`.)
    chain: Vec<Step>,
}

/// The entry at which the way of a path cannot be taken by this code, and why.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Blocked {
    at: PathBuf,
    /// The first link on the path itself behind which `at` lies (`None`: `at` is on the path itself).
    through: Option<PathBuf>,
    kind: Block,
    why: String,
}

/// What kind of obstacle an entry on the way is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Block {
    /// A link this code cannot follow the way the system does, or too many of them.
    Link,
    /// The system does not let the caller look at the entry.
    Denied,
    /// The system takes the name for no name of a file or a directory (a wildcard, for example).
    Name,
    /// The name of a device.
    Device,
    /// Something below a file that is no directory.
    NotDirectory,
    /// Any other answer of the system.
    Other,
}

/// How many links may follow one another on the way of a path.
const LINKS: u32 = 40;

impl Blocked {
    /// What the system said when the entry was looked at.
    fn said(at: &Path, e: &std::io::Error) -> Blocked {
        let device = cfg!(windows) && at.to_string_lossy().starts_with(r"\\.\");
        let (kind, why) = match (e.kind(), e.raw_os_error()) {
            _ if device => (Block::Device, "it is the name of a device, not of a file or a directory"),
            (std::io::ErrorKind::PermissionDenied, _) => (Block::Denied, "the system does not let this user look at it (access denied)"),
            // ERROR_INVALID_NAME, ERROR_BAD_PATHNAME
            (_, Some(123 | 161)) if cfg!(windows) => (Block::Name, "the system does not take this for the name of a file or a directory (it has a character that is not allowed in one: a wildcard such as * or ? is not expanded)"),
            (std::io::ErrorKind::NotADirectory, _) => (Block::NotDirectory, "what lies above it is a file and not a directory"),
            _ => (Block::Other, "the system cannot look at it"),
        };
        Blocked { at: at.to_path_buf(), through: None, kind, why: format!("{} ({})", why, e) }
    }

    /// The word of the JSON end for this obstacle.
    pub(crate) fn cause(&self) -> &'static str {
        match self.kind {
            Block::Link => "namedPathNotFollowed",
            Block::Denied => "namedPathAccessDenied",
            Block::Name | Block::Device | Block::NotDirectory | Block::Other => "namedPathNotUsable",
        }
    }

    fn remedy(&self) -> &'static str {
        match self.kind {
            Block::Link => "Links at or above a path that is named are followed only where this program can take the way through them itself, so that it can tell whether they were pointed elsewhere while the files were read. What to do: name the directory the link leads to directly (for a package, in `path` of its [[require]] in lakefile.toml, followed by `lake update`), or make the link again with the ordinary path of that directory as its target",
            Block::Denied => "Every entry on the way to a path that is named is looked at (its attributes only, not its content), also where the system lets a program pass through a directory it may not look at: otherwise an exchange of that entry while the files are read would go unnoticed. What to do: have the right to read the attributes of that directory given to this user, or move or copy the files to a place whose every directory above this user may look at",
            Block::Name => "What to do: name one existing file or directory, without wildcards",
            Block::Device => "What to do: name a file or a directory on a disk",
            Block::NotDirectory => "What to do: correct the path",
            Block::Other => "What to do: see what the system says about that entry, or name a copy of the files in another place",
        }
    }
}

/// Why paths could not be pinned: the index of the path, and — `Some` — where and why its way cannot be
/// taken by this code at all (a link whose target it cannot follow itself, an entry that cannot be looked
/// at); `None`: the way kept changing.
pub(crate) struct Unpinned(pub(crate) usize, pub(crate) Option<Blocked>);

/// A path the caller names (an option, the directory of a package in the manifest).
#[derive(Clone)]
pub(crate) struct Named {
    /// What it is called in a message.
    pub(crate) called: String,
    /// The path as the caller wrote it, for a message.
    pub(crate) typed: String,
    /// The path made absolute, not resolved (`absolute`).
    pub(crate) path: PathBuf,
}

impl Named {
    /// The paths to be pinned.
    pub(crate) fn paths(named: &[Named]) -> Vec<PathBuf> {
        named.iter().map(|n| n.path.clone()).collect()
    }

    /// Where the way of this path is blocked, why, and what to do. The entry is named by its whole path
    /// where the caller wrote that path or a path below it, by its path from the working directory where it lies below that,
    /// and by its name alone otherwise (an absolute path the caller did not write is not printed).
    pub(crate) fn blocked(&self, by: &Blocked) -> String {
        let name = |at: &Path| {
            let last = at.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_else(|| "the root directory".to_string());
            let below = std::env::current_dir().ok().and_then(|d| at.strip_prefix(d).ok().map(Path::to_path_buf)).filter(|p| !p.as_os_str().is_empty());
            match below {
                _ if at == self.path => self.typed.clone(),
                // a leading part of what the caller wrote (compared as paths, with no `..` resolved)
                _ if Path::new(&self.typed).is_absolute() && Path::new(&self.typed).starts_with(at) => crate::shown(at),
                Some(below) => crate::shown(&below),
                None => format!("{} (an entry on the way to it, named here without its directory)", last),
            }
        };
        let link = by.through.as_ref().filter(|link| **link != by.at).map(|link| format!("the link {}, and behind it through ", name(link))).unwrap_or_default();
        let entry = name(&by.at);
        format!(
            "{}, {}, cannot be used: the way to it passes through {}{}, and {}. {}",
            self.called,
            self.typed,
            link,
            entry,
            by.why,
            by.remedy()
        )
    }
}

impl Pin {
    /// Whether a link on the way has a time after the moment `start` and not ahead of the present `now`
    /// (`Stamp::since`): for the second of two equal pins, the rule the stamps of files are held to.
    pub(crate) fn since(&self, start: i128, now: i128) -> bool {
        self.chain.iter().any(|step| matches!(step, Step::Link(_, stamp, _) if stamp.since(start, now)))
    }

    /// `path` resolved as it is found, without a chain (for a single reading that is compared with nothing).
    pub(crate) fn unpinned(path: &Path) -> Pin {
        Pin { place: fs::canonicalize(path).map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())), chain: Vec::new() }
    }
}

/// Which entry the file or directory at `path` is, links followed by the system.
pub(crate) fn identity_at(path: &Path) -> std::io::Result<(u64, u128)> {
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        // FILE_READ_ATTRIBUTES, FILE_FLAG_BACKUP_SEMANTICS: a file or a directory, with no right to its content
        Ok(of(&fs::OpenOptions::new().access_mode(0x80).custom_flags(0x0200_0000).open(path)?)?.identity)
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let m = fs::metadata(path)?;
        Ok((m.dev(), m.ino() as u128))
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = path;
        Err(std::io::Error::other("no identity of files on this system"))
    }
}

/// The chain of `path` (absolute), appended to `out`. `Ok(false)`: the way ends at an entry that is not
/// there. `Err`: the way cannot be taken with certainty.
fn walk(path: &Path, out: &mut Vec<Step>, depth: u32) -> Result<bool, Blocked> {
    use std::path::Component;
    if depth > LINKS {
        return Err(Blocked { at: path.to_path_buf(), through: None, kind: Block::Link, why: format!("more than {} links follow one another there (a link that leads back to itself is one way to this)", LINKS) });
    }
    let mut at = PathBuf::new();
    for component in path.components() {
        at.push(component);
        if matches!(component, Component::Prefix(_)) {
            continue;
        }
        let name = at.to_string_lossy().into_owned();
        let blocked = |e: std::io::Error| Blocked::said(&at, &e);
        let kind = match fs::symlink_metadata(&at) {
            Ok(m) => m.file_type(),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                out.push(Step::Missing(name));
                return Ok(false);
            }
            Err(e) => return Err(blocked(e)),
        };
        let stamp = of_link(&at).map_err(blocked)?;
        if !kind.is_symlink() {
            out.push(Step::Entry(name, stamp.identity));
            continue;
        }
        let target = fs::read_link(&at).map_err(blocked)?;
        let text = target.to_string_lossy().into_owned();
        out.push(Step::Link(name, stamp, text.clone()));
        // The way to what the link leads to, taken by this code: the target as the link has it. A target
        // in the form of the object namespace of Windows (`\??\C:\dir`, `\??\Volume{...}\dir`: junctions,
        // mounted folders) is the same path in the form the file interface takes (`\\?\...`). A target
        // that is not absolute is taken from the real directory of the link — the place its parent
        // leads to, whose own way is in the chain already —, as the system takes it, and not along the
        // path as typed.
        let plain = PathBuf::from(match text.strip_prefix(r"\??\") {
            Some(rest) => format!(r"\\?\{}", rest),
            None => text.clone(),
        });
        let next = if plain.is_absolute() {
            plain
        } else {
            let parent = at.parent().ok_or_else(|| blocked(std::io::Error::other("a link without a directory")))?;
            fs::canonicalize(parent).map_err(blocked)?.join(plain)
        };
        let there = walk(&next, out, depth + 1).map_err(|b| Blocked { through: Some(at.clone()), ..b })?;
        // ... and it must be the way the system takes: both lead to the same entry, or both nowhere
        let same = match (identity_at(&next), identity_at(&at)) {
            (Ok(a), Ok(b)) => there && a == b,
            (Err(a), Err(b)) => !there && a.kind() == std::io::ErrorKind::NotFound && b.kind() == std::io::ErrorKind::NotFound,
            _ => false,
        };
        if !same {
            return Err(Blocked { at, through: None, kind: Block::Link, why: "it is a link whose target this program cannot follow to the place where the system follows it (the target is written in a form this program does not know, or the link was changed just now)".to_string() });
        }
        if !there {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The paths the caller names, pinned **in one step**: the chain of every path is taken, then every path
/// is resolved, then the chain of every path is taken again, and the two chains of every path must be
/// equal. With `settle` (before the first readings) no link of a chain may have a time that lies too
/// close to the start of the step, or between it and the present (it was exchanged or pointed elsewhere
/// just now): the step is repeated a few times. A time further in the future than the margin is not
/// waited for (a clock that was corrected, an unpacked archive); as for files, the caller asks the second
/// pin whether such a time has been reached since (`Pin::since`). `Err`: a path whose chain kept changing,
/// or cannot be taken — said so only when every try met the same obstacle: a way that is exchanged all the
/// time also looks, at some tries, like one that cannot be taken.
///
/// What this is for: a link at or above a named path can be pointed elsewhere without a trace in anything
/// below it. Two pins of one path that are equal — one taken before the first readings, one after the
/// second — say that every link on the way was the same link with the same target and the same times at
/// both, and that every other entry on the way was the same entry. A link that is replaced by another
/// link is another entry with other times. A junction that is pointed elsewhere in place on Windows gets
/// a new change time — **but not at once**: as measured on NTFS by the third confirmation review, the
/// change time of a link that is pointed elsewhere and back in quick succession can stay what it was (it
/// follows with a lag of up to some hundred milliseconds). A chain that cannot be taken is never a pin
/// (until that review such a chain — a junction whose target is written with a volume name was one —
/// compared equal to itself, and nothing was watched: 19 of 2,000 runs of `read` took a mixture).
///
/// Not seen, beyond what the head says of every stamp: a link that is pointed elsewhere and pointed back
/// in quick succession between the two pins, where its change time does not move; a directory on the way
/// that is no link and is exchanged by renames for another one and back between the two pins (it is the
/// same entry at both; its times and those of its parent are not compared, because directories above a
/// project change all the time).
pub(crate) fn pin(paths: &[PathBuf], settle: bool) -> Result<Vec<Pin>, Unpinned> {
    let chain = |path: &PathBuf| {
        let mut steps = Vec::new();
        walk(path, &mut steps, 0).map(|_| steps)
    };
    let mut fault = Unpinned(0, None);
    // the obstacle every try met (`None`: the try met none)
    let mut obstacles: Vec<Option<(usize, Blocked)>> = Vec::new();
    for _ in 0..4 {
        let begin = now();
        let before: Vec<_> = paths.iter().map(chain).collect();
        let places: Vec<_> = paths.iter().map(|p| fs::canonicalize(p).map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string()))).collect();
        let after: Vec<_> = paths.iter().map(chain).collect();
        let mut wait = None;
        // (two chains that could not be taken never count as equal: the first branch takes them)
        let equal = |i: usize| matches!((&before[i], &after[i]), (Ok(a), Ok(b)) if a == b);
        if let Some((i, e)) = before.iter().chain(&after).enumerate().find_map(|(i, c)| c.as_ref().err().map(|e| (i % paths.len(), e.clone()))) {
            // (a way that changes while it is taken can look like one that cannot be taken: tried again)
            obstacles.push(Some((i, e)));
            (fault, wait) = (Unpinned(i, None), Some(Duration::from_millis(60)));
        } else if let Some(i) = (0..paths.len()).find(|&i| !equal(i)) {
            obstacles.push(None);
            (fault, wait) = (Unpinned(i, None), Some(Duration::from_millis(60)));
        } else if settle {
            obstacles.push(None);
            for (i, steps) in after.iter().enumerate() {
                for step in steps.iter().flatten() {
                    if let Step::Link(_, stamp, _) = step {
                        if let Some(&t) = stamp.times.iter().filter(|&&t| t >= begin - margin(t) && t <= now() + margin(t)).max() {
                            let until = Duration::from_nanos((t + margin(t) - now()).max(1) as u64 + 1_000_000).min(Duration::from_secs(3));
                            (fault, wait) = (Unpinned(i, None), Some(wait.map_or(until, |w: Duration| w.max(until))));
                        }
                    }
                }
            }
        }
        match wait {
            None => return Ok(places.into_iter().zip(after).map(|(place, chain)| Pin { place, chain: chain.unwrap_or_default() }).collect()),
            Some(wait) => std::thread::sleep(wait),
        }
    }
    if obstacles.iter().all(|o| *o == obstacles[0]) {
        if let Some((i, by)) = obstacles.swap_remove(0) {
            return Err(Unpinned(i, Some(by)));
        }
    }
    Err(fault)
}

/// `path` made absolute as it is typed: relative to the working directory, not resolved through links.
pub(crate) fn absolute(path: &Path) -> PathBuf {
    std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf())
}

/// A file opened for reading, or a directory opened for its stamp.
pub(crate) fn open(path: &Path, directory: bool) -> std::io::Result<fs::File> {
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        const FILE_FLAG_BACKUP_SEMANTICS: u32 = 0x0200_0000;
        let mut options = fs::OpenOptions::new();
        options.read(true);
        if directory {
            // a directory is opened with this flag only; no right beyond reading its attributes is used
            options.custom_flags(FILE_FLAG_BACKUP_SEMANTICS);
        }
        options.open(path)
    }
    #[cfg(not(windows))]
    {
        let _ = directory;
        fs::File::open(path)
    }
}

/// The stamp of the open file or directory.
#[cfg(unix)]
pub(crate) fn of(file: &fs::File) -> std::io::Result<Stamp> {
    use std::os::unix::fs::MetadataExt;
    let m = file.metadata()?;
    let ns = |s: i64, n: i64| s as i128 * 1_000_000_000 + n as i128;
    Ok(Stamp { identity: (m.dev(), m.ino() as u128), size: if m.is_dir() { 0 } else { m.size() }, times: [ns(m.mtime(), m.mtime_nsec()), ns(m.ctime(), m.ctime_nsec())] })
}

/// The stamp of the open file or directory.
#[cfg(windows)]
pub(crate) fn of(file: &fs::File) -> std::io::Result<Stamp> {
    use std::os::windows::io::AsRawHandle;
    use windows_sys::Win32::Storage::FileSystem::{FileBasicInfo, GetFileInformationByHandle, GetFileInformationByHandleEx, BY_HANDLE_FILE_INFORMATION, FILE_BASIC_INFO};
    const DIRECTORY: u32 = 0x10;
    let handle = file.as_raw_handle();
    // SAFETY: both structures are plain data that the calls fill; the handle is open for the whole call.
    let (by_handle, basic) = unsafe {
        let mut by_handle: BY_HANDLE_FILE_INFORMATION = std::mem::zeroed();
        if GetFileInformationByHandle(handle as _, &mut by_handle) == 0 {
            return Err(std::io::Error::last_os_error());
        }
        let mut basic: FILE_BASIC_INFO = std::mem::zeroed();
        if GetFileInformationByHandleEx(handle as _, FileBasicInfo, &mut basic as *mut FILE_BASIC_INFO as *mut _, std::mem::size_of::<FILE_BASIC_INFO>() as u32) == 0 {
            return Err(std::io::Error::last_os_error());
        }
        (by_handle, basic)
    };
    // 100-nanosecond steps since 1601
    let ns = |t: i64| (t as i128 - 116_444_736_000_000_000) * 100;
    let size = if by_handle.dwFileAttributes & DIRECTORY != 0 { 0 } else { (by_handle.nFileSizeHigh as u64) << 32 | by_handle.nFileSizeLow as u64 };
    Ok(Stamp {
        identity: (by_handle.dwVolumeSerialNumber as u64, (by_handle.nFileIndexHigh as u128) << 32 | by_handle.nFileIndexLow as u128),
        size,
        times: [ns(basic.LastWriteTime), ns(basic.ChangeTime)],
    })
}

/// The stamp of the open file or directory: on a system that is neither Unix nor Windows, size and
/// modification time alone.
#[cfg(not(any(unix, windows)))]
pub(crate) fn of(file: &fs::File) -> std::io::Result<Stamp> {
    let m = file.metadata()?;
    let t = m.modified()?.duration_since(UNIX_EPOCH).map(|d| d.as_nanos() as i128).unwrap_or(0);
    Ok(Stamp { identity: (0, 0), size: if m.is_dir() { 0 } else { m.len() }, times: [t, t] })
}
