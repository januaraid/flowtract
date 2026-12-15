//! The resource limits of a run: started programs, and the work this program does itself.
//!
//! One mechanism for every operation that has the options `--time-limit` and `--memory-limit` (`read`,
//! `translate`, `docs`; `Flowtract.Cli.Operation.optional`). The values of the limits and what is printed
//! when one of them stops a run are stated by the formal specification for `translate`
//! (`Flowtract.Translate.proceed?`); for `read` and `docs` no definition hands them to this program, and
//! `Limits` below reads them from the command line by the rule of `Flowtract.Cli.parseLimit` with the defaults
//! of `Flowtract.Cli.defaultLimits`. That a run is in fact stopped is not proved anywhere: it is this code and
//! the operating system (trust boundary, `Flowtract.Effects`).
//!
//! Time, on every system:
//! * a started program is watched until it ends; at the deadline it is killed (`run`), with the programs it
//!   started itself as far as the system gives a way (see "What a started program starts" below);
//! * everything else an operation does runs on a worker thread (`within`); at the deadline the run ends with
//!   the stated end and the process exits, which ends the worker, whatever it is doing;
//! * an output is written under a lock (`write_once`), and that it was written is recorded under the same
//!   lock: a run stopped by the deadline writes nothing afterwards, and a run whose output was already written
//!   completely when the deadline came ends with its own end, not with "nothing was written". A write that
//!   has begun is therefore completed, also past the deadline.
//! Not covered: the printing of the end itself.
//!
//! Memory of a started program, by operating system. What is enforced is exactly this:
//! * Windows — the committed memory of the program (`PagefileUsage`) is sampled every few milliseconds, and
//!   at the limit the program is killed. In addition the program is in a job object whose limit on the
//!   committed memory of the process is the limit plus one eighth: beyond that the system refuses an
//!   allocation, whatever happens between two samples. The job object is closed with "kill on close", so
//!   the program does not outlive this one.
//! * Linux — the resident memory of the program (`VmRSS` of `/proc/<pid>/status`) is sampled every few
//!   milliseconds, and at the limit the program is killed. Nothing else: no limit is set in the system (an
//!   address-space limit, `RLIMIT_AS`, bounds another quantity and can keep a program from starting), so
//!   memory taken between two samples is not prevented. If this program itself is killed, the started
//!   program may be left running.
//! * any other system (macOS among them) — **no memory limit is applied**: nothing here enforces it, and
//!   a started program may be left running if this program itself is killed.
//! A program killed by the sampling is reported as stopped by the memory limit. A program that ends on its
//! own because the system refused an allocation (Windows, beyond the limit plus one eighth) is seen as a
//! program that failed (the caller reports a failure of the tool, also exit code 5). The memory of this
//! program itself is not bounded. On Windows the job object also says afterwards how much memory the
//! largest program in it had committed at its peak; a caller that started a program which starts others
//! (`lake`, which starts the compilers) reads from it whether one of them reached the limit
//! (`Ended::Exited::over_memory`), so that a build that failed because a compiler was refused memory is
//! reported as stopped by the limit and not as a build that failed. On other systems nothing says so.
//!
//! What a started program starts (`lake` starts compilers; a Lean file can start any program while it is
//! elaborated):
//! * Windows — everything is in the job object and ends when the started program has ended or was killed
//!   and this code closes the job object, or when this program ends, however it ends.
//! * Linux, macOS and other Unix systems — the started program is the leader of a new process group
//!   (`group`). The whole group is killed when the program has ended, when a limit stops it, and when this
//!   program receives a signal of the terminal or of its session (SIGINT, SIGTERM, SIGHUP: with a group of
//!   its own the started program would not receive the terminal's signal itself; a handler kills the group
//!   and ends this program). Not reached: a program that left the group (a new session or group of its own),
//!   and everything when this program is killed outright (SIGKILL) — then the started programs may be left
//!   running. **This Unix code was written without being compiled or run** (the development machine is
//!   Windows; review R8): it is plain calls of `kill`, `signal` and `_exit` of the C library.

use std::io::{Read, Write};
use std::path::Path;
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::{mpsc, Arc, Mutex};
use std::time::{Duration, Instant};

use crate::Outcome;

/// What is enforced of the resource limits, per operating system, as stated in the usage text of every
/// operation that has the options.
pub const LIMITS_BOUNDARY: &str = "Resource limits of read, translate and docs (docs-site has none): --time-limit (seconds, the whole run; default 3600) and --memory-limit (megabytes, each started program; default 8192) are enforced by this program. The time limit is enforced on every system: a started program is killed at the deadline, and what this program does itself is given up at the deadline; a run stopped by a limit ends with exit code 5, prints no answer and writes no output, and an output that has begun to be written when the deadline comes is completed (an output file is written completely or not at all). Not covered by the time limit: printing the end of the run, and for translate the first judgement of the command line. The memory limit is applied on Windows and Linux only, by sampling the memory of a started program every few milliseconds and killing it at the limit (on Windows the system in addition refuses memory beyond the limit plus one eighth); there is no memory limit on any other system (macOS among them). The memory of this program itself is not bounded. If this program itself is killed, a program it started ends with it on Windows; on Linux and macOS it may be left running.";

/// The limits applied to started programs.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Bounds {
    /// When the run has to be over.
    pub deadline: Instant,
    /// The most memory one started program may use, in bytes.
    pub memory: u64,
}

/// Which limit stopped a program.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Stopped {
    Time,
    Memory,
}

/// How a started program ended.
pub(crate) enum Ended {
    /// On its own: status, standard output, standard error, whether it took its whole input, and whether a
    /// program in its job object had reached the memory limit (Windows only; `false` elsewhere).
    Exited { status: ExitStatus, stdout: Vec<u8>, stderr: Vec<u8>, took_input: bool, over_memory: bool },
    /// Killed by this code because of a limit.
    Stopped(Stopped),
}

/// The limits of a run of `read` or `docs`, read from the command line by this program.
///
/// The rule is the one of the formal specification (`Flowtract.Cli.parseLimit`: a positive decimal number;
/// `Flowtract.Cli.defaultLimits`), written here a second time because no definition hands the limits of
/// these operations to the shell (for `translate` the translator does). Whether the command line is valid is
/// not decided with it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Limits {
    pub seconds: u64,
    pub megabytes: u64,
}

/// `Flowtract.Cli.defaultLimits`.
pub(crate) const DEFAULT_LIMITS: Limits = Limits { seconds: 3600, megabytes: 8192 };

/// The value of a limit option: ASCII digits only, not zero. A number beyond 64 bits is the largest one
/// (a limit that is never reached).
pub(crate) fn limit_value(text: &str) -> Option<u64> {
    if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let n = text.bytes().fold(0u64, |n, b| n.saturating_mul(10).saturating_add(u64::from(b - b'0')));
    (n != 0).then_some(n)
}

impl Limits {
    /// The limits applied to started programs in a run that began at `started`.
    pub(crate) fn bounds(&self, started: Instant) -> Bounds {
        // beyond about thirty years the deadline is not a limit any more, and a clock cannot hold every number
        let deadline = started + Duration::from_secs(self.seconds.min(1_000_000_000));
        Bounds { deadline, memory: self.megabytes.saturating_mul(1 << 20) }
    }

    /// The end of a run that a limit stopped (exit code 5). `nothing` says what was not delivered.
    pub(crate) fn interrupted(&self, by: Stopped, nothing: &str) -> Outcome {
        let limit = match by {
            Stopped::Time => format!("the time limit of {} seconds (--time-limit)", self.seconds),
            Stopped::Memory => format!("the memory limit of {} megabytes (--memory-limit)", self.megabytes),
        };
        Outcome::Interrupted(format!("interrupted: {} was exceeded; the run was stopped, {}. This is a technical interruption, not a result about the input.", limit, nothing))
    }
}

/// The state of the output of a run. The worker writes the output under this lock and records that it did; a
/// run stopped by the deadline looks at the state under the same lock, and closes it only if nothing was
/// written.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Written {
    /// Not written; it may still be written.
    NotYet,
    /// Not written, and never to be written: the deadline stopped the run.
    Never,
    /// Written completely.
    Done,
}

pub(crate) type Gate = Arc<Mutex<Written>>;

/// Runs `work` (named `what` in the messages) on a worker thread with a large stack and waits for its end
/// until the deadline; `on_time` is the end of a run the deadline stops. A started program is killed by the
/// worker at the deadline (`run`); a little later everything else is given up: the worker is left where it
/// is, and the process ends when the caller has printed the end.
pub(crate) fn within(deadline: Instant, what: &str, on_time: Outcome, work: impl FnOnce(&Gate) -> Outcome + Send + 'static) -> Outcome {
    let gave_up = || Outcome::Failed(format!("{} failed: the worker thread did not end normally", what));
    let gate: Gate = Arc::new(Mutex::new(Written::NotYet));
    let worker_gate = gate.clone();
    let (done, result) = mpsc::channel();
    let worker = std::thread::Builder::new().stack_size(1 << 28).spawn(move || {
        let _ = done.send(work(&worker_gate));
    });
    if worker.is_err() {
        return Outcome::Failed(format!("{} failed: the worker thread could not be started", what));
    }
    let patience = deadline.saturating_duration_since(Instant::now()) + Duration::from_millis(500);
    match result.recv_timeout(patience) {
        Ok(o) => o,
        Err(mpsc::RecvTimeoutError::Disconnected) => gave_up(),
        Err(mpsc::RecvTimeoutError::Timeout) => {
            // under the lock: either the output was written completely, or it is never written
            let Ok(mut state) = gate.lock() else {
                return gave_up();
            };
            // the worker ended while this thread was waking up: its end is the end of the run
            if let Ok(o) = result.try_recv() {
                return o;
            }
            if *state == Written::Done {
                // the output is there: "nothing was written" would be false. The worker has only its end left
                // to hand over, and that end is what is reported.
                drop(state);
                return result.recv_timeout(Duration::from_secs(10)).unwrap_or_else(|_| {
                    Outcome::Failed(format!("{}: the time limit was reached after the output had been written completely, and the run did not hand over its end: the output is there, the end of the run is not known", what))
                });
            }
            *state = Written::Never;
            on_time
        }
    }
}

/// Writes the output of a run, with `write`, unless the deadline has closed the run. The lock is held while
/// `write` runs, so the deadline does not interrupt it; that the output was written is recorded only if
/// `write` succeeds.
pub(crate) fn write_once<T>(gate: &Gate, write: impl FnOnce() -> Result<T, Outcome>) -> Result<T, Outcome> {
    let mut state = gate.lock().map_err(|_| Outcome::Failed("the output was not written: the run was given up".into()))?;
    if *state != Written::NotYet {
        return Err(Outcome::Failed("the output was not written: the time limit stopped the run".into()));
    }
    let written = write();
    if written.is_ok() {
        *state = Written::Done;
    }
    written
}

const SAMPLE: Duration = Duration::from_millis(5);

/// Starts `cmd` with `input` on its standard input and waits for its end, or for a limit.
pub(crate) fn run(mut cmd: Command, input: Vec<u8>, bounds: Option<&Bounds>) -> std::io::Result<Ended> {
    cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    group::before_start(&mut cmd);
    let mut child = cmd.spawn()?;
    let started = group::after_start(&child);
    let guard = match bounds {
        Some(b) => os::after_start(&child, b.memory),
        None => os::Guard::none(),
    };
    // written and read on threads of their own, so that neither side waits for the other
    let mut stdin = child.stdin.take().expect("standard input of the child is piped");
    let writer = std::thread::spawn(move || stdin.write_all(&input).is_ok());
    let reader = |mut pipe: Box<dyn Read + Send>| {
        std::thread::spawn(move || {
            let mut all = Vec::new();
            let _ = pipe.read_to_end(&mut all);
            all
        })
    };
    let out = reader(Box::new(child.stdout.take().expect("standard output of the child is piped")));
    let err = reader(Box::new(child.stderr.take().expect("standard error of the child is piped")));
    let stopped = loop {
        if let Some(status) = child.try_wait()? {
            let took_input = writer.join().unwrap_or(false);
            let over_memory = bounds.is_some_and(|b| guard.peak().is_some_and(|peak| peak >= b.memory));
            // what the program started and left behind ends with it (Windows: the job object is closed below)
            started.kill();
            drop(guard);
            return Ok(Ended::Exited { status, stdout: out.join().unwrap_or_default(), stderr: err.join().unwrap_or_default(), took_input, over_memory });
        }
        if let Some(b) = bounds {
            if Instant::now() >= b.deadline {
                break Stopped::Time;
            }
            if os::memory_in_use(&child).is_some_and(|used| used >= b.memory) {
                break Stopped::Memory;
            }
        }
        std::thread::sleep(SAMPLE);
    };
    started.kill();
    let _ = child.kill();
    let _ = child.wait();
    drop(guard);
    // the pipes are closed now; the threads end
    let _ = (writer.join(), out.join(), err.join());
    Ok(Ended::Stopped(stopped))
}

/// `exe` by itself, for a command built by the caller.
pub(crate) fn command(exe: &Path, args: &[&str]) -> Command {
    let mut cmd = Command::new(exe);
    cmd.args(args);
    cmd
}

#[cfg(windows)]
mod os {
    use super::Child;
    use std::os::windows::io::AsRawHandle;
    use windows_sys::Win32::Foundation::{CloseHandle, HANDLE};
    use windows_sys::Win32::System::JobObjects::{
        AssignProcessToJobObject, CreateJobObjectW, JobObjectExtendedLimitInformation, QueryInformationJobObject, SetInformationJobObject, JOBOBJECT_EXTENDED_LIMIT_INFORMATION,
        JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE, JOB_OBJECT_LIMIT_PROCESS_MEMORY,
    };
    use windows_sys::Win32::System::ProcessStatus::{K32GetProcessMemoryInfo, PROCESS_MEMORY_COUNTERS};

    /// The job object of one started program; closing it kills what is still in it.
    pub(super) struct Guard(HANDLE);

    impl Guard {
        pub(super) fn none() -> Guard {
            Guard(std::ptr::null_mut())
        }

        /// The most memory one program of the job object had committed, in bytes.
        pub(super) fn peak(&self) -> Option<u64> {
            if self.0.is_null() {
                return None;
            }
            // SAFETY: a zeroed structure of the documented size and a job handle this process owns.
            unsafe {
                let mut info: JOBOBJECT_EXTENDED_LIMIT_INFORMATION = std::mem::zeroed();
                let size = std::mem::size_of::<JOBOBJECT_EXTENDED_LIMIT_INFORMATION>() as u32;
                (QueryInformationJobObject(self.0, JobObjectExtendedLimitInformation, std::ptr::addr_of_mut!(info).cast(), size, std::ptr::null_mut()) != 0).then_some(info.PeakProcessMemoryUsed as u64)
            }
        }
    }

    impl Drop for Guard {
        fn drop(&mut self) {
            if !self.0.is_null() {
                // SAFETY: the handle was returned by CreateJobObjectW and is closed once.
                unsafe { CloseHandle(self.0) };
            }
        }
    }

    /// Puts the program into a job object that refuses memory beyond the limit plus one eighth. If the system
    /// refuses the job object, the sampling of `memory_in_use` is what is left.
    pub(super) fn after_start(child: &Child, memory: u64) -> Guard {
        // SAFETY: plain calls of the Win32 API with a zeroed structure of the documented size and the handle
        // of a child this process owns; every result is checked.
        unsafe {
            let job = CreateJobObjectW(std::ptr::null(), std::ptr::null());
            if job.is_null() {
                return Guard::none();
            }
            let mut info: JOBOBJECT_EXTENDED_LIMIT_INFORMATION = std::mem::zeroed();
            info.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_PROCESS_MEMORY | JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
            info.ProcessMemoryLimit = usize::try_from(memory.saturating_add(memory / 8)).unwrap_or(usize::MAX);
            let size = std::mem::size_of::<JOBOBJECT_EXTENDED_LIMIT_INFORMATION>() as u32;
            if SetInformationJobObject(job, JobObjectExtendedLimitInformation, std::ptr::addr_of!(info).cast(), size) == 0
                || AssignProcessToJobObject(job, child.as_raw_handle() as HANDLE) == 0
            {
                CloseHandle(job);
                return Guard::none();
            }
            Guard(job)
        }
    }

    /// The committed memory of the program, in bytes.
    pub(super) fn memory_in_use(child: &Child) -> Option<u64> {
        // SAFETY: a zeroed structure of the documented size and the handle of a child this process owns.
        unsafe {
            let mut counters: PROCESS_MEMORY_COUNTERS = std::mem::zeroed();
            let size = std::mem::size_of::<PROCESS_MEMORY_COUNTERS>() as u32;
            counters.cb = size;
            (K32GetProcessMemoryInfo(child.as_raw_handle() as HANDLE, &mut counters, size) != 0).then_some(counters.PagefileUsage as u64)
        }
    }
}

#[cfg(target_os = "linux")]
mod os {
    use super::Child;

    pub(super) struct Guard;

    impl Guard {
        pub(super) fn none() -> Guard {
            Guard
        }

        /// Nothing on this system says how much memory a program of the started program had.
        pub(super) fn peak(&self) -> Option<u64> {
            None
        }
    }

    pub(super) fn after_start(_child: &Child, _memory: u64) -> Guard {
        Guard
    }

    /// The resident memory of the program, in bytes (`VmRSS`, stated in kB).
    pub(super) fn memory_in_use(child: &Child) -> Option<u64> {
        let status = std::fs::read_to_string(format!("/proc/{}/status", child.id())).ok()?;
        let line = status.lines().find(|l| l.starts_with("VmRSS:"))?;
        line.split_whitespace().nth(1)?.parse::<u64>().ok()?.checked_mul(1024)
    }
}

/// No memory limit is applied on this system.
#[cfg(not(any(windows, target_os = "linux")))]
mod os {
    use super::Child;

    pub(super) struct Guard;

    impl Guard {
        pub(super) fn none() -> Guard {
            Guard
        }

        pub(super) fn peak(&self) -> Option<u64> {
            None
        }
    }

    pub(super) fn after_start(_child: &Child, _memory: u64) -> Guard {
        Guard
    }

    pub(super) fn memory_in_use(_child: &Child) -> Option<u64> {
        None
    }
}

/// How a started program ended that has no exit code, for a message: on Unix systems the number of the
/// signal that ended it (a program that reads a memory-mapped file which is overwritten in place ends by
/// SIGBUS, 7 on Linux and 10 on macOS, for example); elsewhere nothing more is known.
pub(crate) fn without_code(status: &ExitStatus) -> String {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(signal) = status.signal() {
            return format!("ended without an exit code (ended by the signal {})", signal);
        }
    }
    let _ = status;
    "ended without an exit code".to_string()
}

/// The process group of a started program on Unix systems (see the head comment, "What a started program
/// starts"). Not compiled or run when it was written.
#[cfg(unix)]
mod group {
    use super::{Child, Command};
    use std::os::unix::process::CommandExt;
    use std::sync::atomic::{AtomicI32, Ordering};
    use std::sync::Once;

    // The C library, which every Rust program on these systems is linked with. `pid_t` and `int` are 32 bits
    // on Linux and macOS; a signal handler is passed as an address (`sighandler_t`).
    extern "C" {
        fn kill(pid: i32, sig: i32) -> i32;
        fn signal(signum: i32, handler: usize) -> usize;
        fn _exit(status: i32) -> !;
    }

    // The same numbers on Linux and macOS.
    const SIGHUP: i32 = 1;
    const SIGINT: i32 = 2;
    const SIGKILL: i32 = 9;
    const SIGTERM: i32 = 15;
    const SIG_IGN: usize = 1;

    /// The group of the program that is running now (0: none). One program is started at a time.
    static CURRENT: AtomicI32 = AtomicI32::new(0);
    static HANDLERS: Once = Once::new();

    /// The handler of SIGINT, SIGTERM and SIGHUP: kills the group of the started program and ends this
    /// program with the status a shell gives a program ended by that signal. Only calls that are allowed in a
    /// signal handler (`kill`, `_exit`, reading an atomic).
    extern "C" fn on_signal(signum: i32) {
        let group = CURRENT.load(Ordering::SeqCst);
        // SAFETY: `kill` and `_exit` are async-signal-safe; the group id is that of a child of this process.
        unsafe {
            if group > 1 {
                kill(-group, SIGKILL);
            }
            _exit(128 + signum)
        }
    }

    /// Before the program is started: it becomes the leader of a new process group, and the handlers are
    /// installed (once; a signal the caller had this program ignore stays ignored).
    pub(super) fn before_start(cmd: &mut Command) {
        cmd.process_group(0);
        HANDLERS.call_once(|| {
            let handler = on_signal as extern "C" fn(i32) as usize;
            for signum in [SIGHUP, SIGINT, SIGTERM] {
                // SAFETY: installs a handler that only makes async-signal-safe calls.
                unsafe {
                    if signal(signum, handler) == SIG_IGN {
                        signal(signum, SIG_IGN);
                    }
                }
            }
        });
    }

    /// The group of a started program.
    pub(super) struct Group(i32);

    pub(super) fn after_start(child: &Child) -> Group {
        let id = i32::try_from(child.id()).unwrap_or(0);
        CURRENT.store(id, Ordering::SeqCst);
        Group(id)
    }

    impl Group {
        /// Kills every program that is still in the group. After the leader has ended and was waited for,
        /// its id stays the id of the group while a member is left; with no member left the call does nothing.
        pub(super) fn kill(&self) {
            if self.0 > 1 {
                // SAFETY: a plain call; a negative id names the process group.
                unsafe {
                    kill(-self.0, SIGKILL);
                }
            }
            let _ = CURRENT.compare_exchange(self.0, 0, Ordering::SeqCst, Ordering::SeqCst);
        }
    }
}

/// No process group on this system: the job object of `os` holds what a started program starts (Windows).
#[cfg(not(unix))]
mod group {
    use super::{Child, Command};

    pub(super) fn before_start(_cmd: &mut Command) {}

    pub(super) struct Group;

    pub(super) fn after_start(_child: &Child) -> Group {
        Group
    }

    impl Group {
        pub(super) fn kill(&self) {}
    }
}
