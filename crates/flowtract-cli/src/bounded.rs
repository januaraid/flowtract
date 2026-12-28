//! The resource limits of a run: started programs, and the work this program does itself.
//!
//! One mechanism for every operation that has the options `--time-limit` and `--memory-limit` (every operation that
//! starts a program: `Flowtract.Cli.Operation.optional`, `Flowtract.Effects.limits_cover_starts`). The values of the
//! limits and what is printed when one of them stops a run are stated by the formal specification for `translate`
//! (`Flowtract.Translate.proceed?`); for `read`, `docs`, `describe`, `init`, `upgrade` and `setup` no definition hands
//! them to this program, and `Limits` below reads them from the command line by the rule of `Flowtract.Cli.parseLimit` with the defaults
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
//!   memory taken between two samples is not prevented. The programs the started program started itself (the
//!   compilers of `lake`, as far as they stay in its process group) are looked at several times a second, each
//!   on its own: the memory that belongs to the program alone (`RssAnon` and `RssShmem`; the pages of compiled
//!   modules it has mapped from files are not counted); when one of them reaches the limit, the whole group is
//!   killed and the run ends as stopped by the memory limit. If this program itself is killed, the started
//!   program may be left running.
//! * any other system (macOS among them) — **no memory limit is applied**: nothing here enforces it, and
//!   a started program may be left running if this program itself is killed.
//! A program killed by the sampling is reported as stopped by the memory limit. A program that ends on its
//! own because the system refused an allocation (Windows, beyond the limit plus one eighth) is reported in the
//! same way: the job object says afterwards how much memory the largest program in it had committed at its
//! peak, and whether an allocation was refused at the limit (also one large allocation far below it), and a
//! program that failed after one of the two counts as stopped by the limit (`Ended::limit_named`), except where it
//! ended with a status that states a judgement of its own (2 or 3 of a Lean program of Flowtract, 3 of `lake --no-build`):
//! that end stays, with its message. The memory of this program itself is not bounded. For `lake`, which starts the
//! compilers, the caller reads the same fact (`Ended::Exited::over_memory`), so that a build that failed because a compiler was refused memory is
//! reported as a limit that was reached and not as a build that failed. The class of the end is the rule
//! `Flowtract.Cli.buildOutcome`, which has no operating system in it; which limits can be seen differs: on
//! Linux a compiler that took the memory and ended between two looks is not seen, and on macOS only the time
//! limit is.
//!
//! What a started program starts (`lake` starts compilers; a Lean file can start any program while it is
//! elaborated):
//! * Windows — everything is in the job object and ends when the started program has ended or was killed
//!   and this code closes the job object, or when this program ends, however it ends.
//! * Linux, macOS and other Unix systems — the started program is the leader of a new process group
//!   (`group`). The whole group is killed when the program has ended, when a limit stops it, and when this
//!   program receives a signal of the terminal or of its session (SIGINT, SIGQUIT, SIGTERM, SIGHUP: with a
//!   group of its own the started program would not receive the terminal's signal itself; a handler kills
//!   the group and ends this program). Not reached: a program that left the group (a new session or group of
//!   its own), and everything when this program is killed outright (SIGKILL) or stopped — then the started
//!   programs may be left running.
//!
//!   Which group is killed. The id of the group is the process id of the started program, and that id
//!   cannot be given to another process while the program has not been waited for. So the group is always
//!   killed **before** the program is waited for: when a limit stops the program (`run`: `kill` of the group,
//!   then of the program, then `wait`), and when the program ended on its own — on Linux and macOS its end is
//!   first looked at without waiting for it (`Group::leader_ended`: `waitid` with `WNOWAIT`, which leaves the
//!   ended program as it is), the group is killed, and only then `try_wait` takes its status. Residue,
//!   stated exactly: on a Unix system other than Linux and macOS, and if `waitid` reports an error, the end
//!   is seen by `try_wait` alone, which waits for the program, and the group is killed immediately
//!   afterwards; if by then no program of the group is left, the id is free, and a process that became the
//!   leader of a new group with exactly that id in between (the process ids of the system would have to
//!   come round to it in those microseconds) would be killed. While a program of the group is left the id is
//!   not given out again.
//!
//!   A signal while a program is being started. Between the start and the moment the id of the group is
//!   known to the handler, the handler does not end this program: it records the signal (`PENDING`), and the
//!   code that started the program kills the group and ends this program as soon as the id is stored
//!   (`after_start`), or ends this program if the start failed (`not_started`). The handler and that code
//!   each look at what the other wrote after writing their own, so one of them acts.
//!
//!   State of this code: written on a Windows machine, then compiled and run under Linux (WSL2) and on
//!   macOS arm64 (`cargo build`, `cargo test` and the check scripts; a finite number of runs). The section
//!   `signals` of scripts/check_verify.py sends SIGINT, SIGTERM, SIGQUIT and SIGHUP to a run of `verify`
//!   while it builds, lets another run reach its time limit, and looks at the programs the run started
//!   (`lake`, the compilers, a program a proof file starts that stays in the group) afterwards; where it was
//!   run is said in docs/verify-guide.md. Exercised by no case: the fallback order (a system other than
//!   Linux and macOS, or a failing `waitid`) and, except by chance, a signal that arrives exactly while a
//!   program is being started. It is plain calls of `kill`, `signal`, `waitid` and `_exit` of the C library.

use std::io::{Read, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, ExitStatus, Stdio};
use std::sync::{mpsc, Arc, Mutex};
use std::time::{Duration, Instant};

use crate::toolchain::{self, NotStarted};
use crate::Outcome;

/// What is enforced of the resource limits, per operating system, as stated in the usage text of every
/// operation that has the options.
pub const LIMITS_BOUNDARY: &str = "Resource limits of the commands that take these options (read, translate, instruct, check, verify, assess, docs, describe, init, upgrade, setup): --time-limit (seconds, the whole run; default 3600) and --memory-limit (megabytes, each started program; default 8192) are enforced by this program. The time limit is enforced on every system: a started program is killed at the deadline, and what this program does itself is given up at the deadline; a run stopped by a limit ends with exit code 5, prints no answer and writes no output, and an output that has begun to be written when the deadline comes is completed (an output file is written completely or not at all). Not covered by the time limit: printing the end of the run. The first judgement of the command line, which states the limits of the run, and the wording of an end by the verifier are calls of their own with a fixed limit of 60 seconds and 8192 megabytes, which no option changes; a judgement stopped by it ends the run with exit code 5. The memory limit is applied on Windows and Linux only, by sampling the memory of a started program every few milliseconds and killing it at the limit (on Windows the system in addition refuses memory beyond the limit plus one eighth, to the started program and to every program it starts; on Linux the programs a started program starts itself, such as the compilers of lake, are sampled several times a second, each on its own); there is no memory limit on any other system (macOS among them). The memory of this program itself is not bounded. If this program itself is killed, a program it started ends with it on Windows; on Linux and macOS it may be left running.";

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

/// The statuses with which a Lean program of Flowtract states a judgement: wrong use and unusable input.
const VERDICTS: [i32; 2] = [2, 3];

/// Whether a program ended without success and without one of the `verdicts`.
fn broken_off(status: &ExitStatus, verdicts: &[i32]) -> bool {
    !status.success() && !status.code().is_some_and(|c| verdicts.contains(&c))
}

impl Ended {
    /// A program that failed after it had reached the memory limit was stopped by the limit, and the limit is named.
    /// An end with one of the `verdicts` stays what it is, with what the program said: with these statuses the program
    /// states a judgement of its own, so it went on after the refusal.
    pub(crate) fn limit_named(self, verdicts: &[i32]) -> Ended {
        match self {
            Ended::Exited { status, over_memory: true, .. } if broken_off(&status, verdicts) => Ended::Stopped(Stopped::Memory),
            ended => ended,
        }
    }
}

/// The limits of a run whose limits no definition hands over (`read`, `docs`, `describe`, `init`, `upgrade`, `setup`), read from the command line by this program.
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

/// The fixed limits of a call that comes before the limits of the run are known, or that only words an end:
/// a pure definition is asked, which answers within a second or so. No option changes them
/// (`LIMITS_BOUNDARY` states them).
pub(crate) const JUDGEMENT_LIMITS: Limits = Limits { seconds: 60, megabytes: 8192 };

/// The end of a run whose first call was stopped by `JUDGEMENT_LIMITS` (exit code 5).
pub(crate) fn judgement_stopped(who: &str, by: Stopped) -> Outcome {
    let limit = match by {
        Stopped::Time => format!("did not answer within {} seconds", JUDGEMENT_LIMITS.seconds),
        Stopped::Memory => format!("used more than {} megabytes", JUDGEMENT_LIMITS.megabytes),
    };
    Outcome::Failed(format!("the {} {} when it was asked about the command line (a fixed limit of this program, which no option changes); it was stopped before any input was read. This is a failure of the tool, not a result about the input", who, limit))
}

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
/// How often the programs a started program started itself are looked at (Linux).
const SAMPLE_OTHERS: Duration = Duration::from_millis(100);

/// Starts `cmd` with `input` on its standard input and waits for its end, or for a limit.
pub(crate) fn run(cmd: Command, input: Vec<u8>, bounds: Option<&Bounds>) -> std::io::Result<Ended> {
    run_started(cmd, input, bounds, toolchain::spawn_other)
}

/// `run` for a Lean program of Flowtract, which is started with the shared libraries of the Lean toolchain
/// (`toolchain`).
pub(crate) fn run_lean(cmd: Command, input: Vec<u8>, bounds: Option<&Bounds>) -> Result<Ended, NotStarted> {
    let ended = run_started(cmd, input, bounds, toolchain::spawn)?.limit_named(&VERDICTS);
    if let Ended::Exited { status, stderr, .. } = &ended {
        if let Some(not_loaded) = toolchain::not_loaded(status, stderr) {
            return Err(not_loaded);
        }
    }
    Ok(ended)
}

fn run_started<E: From<std::io::Error>>(cmd: Command, input: Vec<u8>, bounds: Option<&Bounds>, spawn: impl FnOnce(&mut Command) -> Result<Child, E>) -> Result<Ended, E> {
    // written and read on threads of their own, so that neither side waits for the other
    let exchange = move |mut stdin: ChildStdin, mut stdout: ChildStdout| {
        let writer = std::thread::spawn(move || stdin.write_all(&input).is_ok());
        let mut all = Vec::new();
        let _ = stdout.read_to_end(&mut all);
        (all, writer.join().unwrap_or(false))
    };
    Ok(match watched(cmd, bounds, spawn, exchange)? {
        Watched::Exited { status, said, stderr, over_memory } => {
            let (stdout, took_input) = said.unwrap_or_default();
            Ended::Exited { status, stdout, stderr, took_input, over_memory }
        }
        Watched::Stopped(by) => Ended::Stopped(by),
    })
}

/// How a program ended with which this code had a conversation.
pub(crate) enum Watched<T> {
    /// On its own; `said` is what the conversation gave (`None`: its thread did not end normally).
    Exited { status: ExitStatus, said: Option<T>, stderr: Vec<u8>, over_memory: bool },
    /// Killed by this code because of a limit.
    Stopped(Stopped),
}

/// Starts a Lean program of Flowtract and has the conversation `talk` with it, over its standard input and
/// output, on a thread of its own with a large stack (the analyzer module is called there), under the same
/// limits as `run_lean`. A run a limit stops does not wait for the end of the conversation.
pub(crate) fn converse_lean<T: Send + 'static>(cmd: Command, bounds: Option<&Bounds>, talk: impl FnOnce(ChildStdin, ChildStdout) -> T + Send + 'static) -> Result<Watched<T>, NotStarted> {
    let ended = watched(cmd, bounds, toolchain::spawn, talk)?;
    if matches!(&ended, Watched::Exited { status, over_memory: true, .. } if broken_off(status, &VERDICTS)) {
        return Ok(Watched::Stopped(Stopped::Memory));
    }
    if let Watched::Exited { status, stderr, .. } = &ended {
        if let Some(not_loaded) = toolchain::not_loaded(status, stderr) {
            return Err(not_loaded);
        }
    }
    Ok(ended)
}

fn watched<T: Send + 'static, E: From<std::io::Error>>(mut cmd: Command, bounds: Option<&Bounds>, spawn: impl FnOnce(&mut Command) -> Result<Child, E>, talk: impl FnOnce(ChildStdin, ChildStdout) -> T + Send + 'static) -> Result<Watched<T>, E> {
    cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    group::before_start(&mut cmd);
    let mut child = match spawn(&mut cmd) {
        Ok(child) => child,
        Err(e) => {
            group::not_started();
            return Err(e);
        }
    };
    let started = group::after_start(&child);
    let guard = match bounds {
        Some(b) => os::after_start(&child, b.memory),
        None => os::Guard::none(),
    };
    let stdin = child.stdin.take().expect("standard input of the child is piped");
    let stdout = child.stdout.take().expect("standard output of the child is piped");
    let mut stderr = child.stderr.take().expect("standard error of the child is piped");
    let talking = std::thread::Builder::new().stack_size(1 << 28).spawn(move || talk(stdin, stdout));
    let talking = match talking {
        Ok(t) => t,
        Err(e) => {
            started.kill();
            let _ = (child.kill(), child.wait());
            return Err(e.into());
        }
    };
    let err = std::thread::spawn(move || {
        let mut all = Vec::new();
        let _ = stderr.read_to_end(&mut all);
        all
    });
    let mut others = Instant::now();
    let stopped = loop {
        // Unix: if the program has ended, what it started and left behind is killed before the program is
        // waited for, while the id of its group cannot belong to anything else (head comment)
        if started.leader_ended() {
            started.kill();
        }
        if let Some(status) = child.try_wait()? {
            let over_memory = bounds.is_some_and(|b| guard.peak().is_some_and(|peak| peak >= b.memory) || guard.refused());
            // what the program started and left behind ends with it (Windows: the job object is closed below;
            // Unix: already done above, unless the end could not be seen without waiting)
            started.kill();
            drop(guard);
            return Ok(Watched::Exited { status, said: talking.join().ok(), stderr: err.join().unwrap_or_default(), over_memory });
        }
        if let Some(b) = bounds {
            if Instant::now() >= b.deadline {
                break Stopped::Time;
            }
            if os::memory_in_use(&child).is_some_and(|used| used >= b.memory) {
                break Stopped::Memory;
            }
            if others.elapsed() >= SAMPLE_OTHERS {
                others = Instant::now();
                if os::most_of_others(&child).is_some_and(|used| used >= b.memory) {
                    break Stopped::Memory;
                }
            }
        }
        std::thread::sleep(SAMPLE);
    };
    // the group first, the program not yet waited for: its id is still its own
    started.kill();
    let _ = child.kill();
    let _ = child.wait();
    drop(guard);
    // the pipes are closed now; the threads end by themselves (one that is calling the analyzer, after the call)
    Ok(Watched::Stopped(stopped))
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
    use windows_sys::Win32::Foundation::{CloseHandle, HANDLE, INVALID_HANDLE_VALUE};
    use windows_sys::Win32::System::IO::{CreateIoCompletionPort, GetQueuedCompletionStatus};
    use windows_sys::Win32::System::JobObjects::{
        AssignProcessToJobObject, CreateJobObjectW, JobObjectAssociateCompletionPortInformation, JobObjectExtendedLimitInformation, QueryInformationJobObject, SetInformationJobObject,
        JOBOBJECT_ASSOCIATE_COMPLETION_PORT, JOBOBJECT_EXTENDED_LIMIT_INFORMATION, JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE, JOB_OBJECT_LIMIT_PROCESS_MEMORY,
    };
    use windows_sys::Win32::System::ProcessStatus::{K32GetProcessMemoryInfo, PROCESS_MEMORY_COUNTERS};

    /// `JOB_OBJECT_MSG_PROCESS_MEMORY_LIMIT` (winnt.h): a program in the job object asked for memory beyond its limit.
    const REFUSED: u32 = 9;

    /// The job object of one started program, and the port it reports to (null if there is none); closing the
    /// first kills what is still in it.
    pub(super) struct Guard(HANDLE, HANDLE);

    impl Guard {
        pub(super) fn none() -> Guard {
            Guard(std::ptr::null_mut(), std::ptr::null_mut())
        }

        /// Did the system refuse memory to a program of the job object, because of the limit?
        pub(super) fn refused(&self) -> bool {
            if self.1.is_null() {
                return false;
            }
            let (mut message, mut key, mut about) = (0u32, 0usize, std::ptr::null_mut());
            // SAFETY: a port this process owns and three places for the answer; it does not wait (0 milliseconds).
            while unsafe { GetQueuedCompletionStatus(self.1, &mut message, &mut key, &mut about, 0) } != 0 {
                if message == REFUSED {
                    return true;
                }
            }
            false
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
            if !self.1.is_null() {
                // SAFETY: the handle was returned by CreateIoCompletionPort and is closed once.
                unsafe { CloseHandle(self.1) };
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
            // before the program is in it, so that nothing is missed; without the port the peak is what is left
            let mut port = CreateIoCompletionPort(INVALID_HANDLE_VALUE, std::ptr::null_mut(), 0, 1);
            if !port.is_null() {
                let to = JOBOBJECT_ASSOCIATE_COMPLETION_PORT { CompletionKey: std::ptr::null_mut(), CompletionPort: port };
                let size = std::mem::size_of::<JOBOBJECT_ASSOCIATE_COMPLETION_PORT>() as u32;
                if SetInformationJobObject(job, JobObjectAssociateCompletionPortInformation, std::ptr::addr_of!(to).cast(), size) == 0 {
                    CloseHandle(port);
                    port = std::ptr::null_mut();
                }
            }
            let guard = Guard(job, port);
            if SetInformationJobObject(job, JobObjectExtendedLimitInformation, std::ptr::addr_of!(info).cast(), size) == 0
                || AssignProcessToJobObject(job, child.as_raw_handle() as HANDLE) == 0
            {
                return Guard::none();
            }
            guard
        }
    }

    /// Nothing is sampled here: the job object bounds every program in it and says the peak (`Guard::peak`).
    pub(super) fn most_of_others(_child: &Child) -> Option<u64> {
        None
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

        pub(super) fn refused(&self) -> bool {
            false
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

    /// The most memory of its own that one of the other programs in the process group of the started program
    /// has, in bytes: `RssAnon` and `RssShmem`, without the pages mapped from files.
    pub(super) fn most_of_others(child: &Child) -> Option<u64> {
        let leader = child.id().to_string();
        let mut most = None;
        for entry in std::fs::read_dir("/proc").ok()?.flatten() {
            let name = entry.file_name();
            let Some(pid) = name.to_str().filter(|n| n.bytes().all(|b| b.is_ascii_digit()) && *n != leader) else { continue };
            // `pid (name) state ppid pgrp ...`: the name can have spaces and parentheses
            let group = std::fs::read_to_string(format!("/proc/{}/stat", pid)).ok().and_then(|s| s.rsplit_once(')').and_then(|(_, rest)| rest.split_whitespace().nth(2).map(str::to_string)));
            if group.as_deref() != Some(leader.as_str()) {
                continue;
            }
            let Ok(status) = std::fs::read_to_string(format!("/proc/{}/status", pid)) else { continue };
            let kilobytes: u64 = status.lines().filter(|l| l.starts_with("RssAnon:") || l.starts_with("RssShmem:")).filter_map(|l| l.split_whitespace().nth(1)?.parse::<u64>().ok()).sum();
            most = most.max(Some(kilobytes.saturating_mul(1024)));
        }
        most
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

        pub(super) fn refused(&self) -> bool {
            false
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

    pub(super) fn most_of_others(_child: &Child) -> Option<u64> {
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
/// starts", also for what of this was compiled and run).
#[cfg(unix)]
mod group {
    use super::{Child, Command};
    use std::cell::Cell;
    use std::os::unix::process::CommandExt;
    use std::sync::atomic::{AtomicI32, Ordering};
    use std::sync::Once;

    // The C library, which every Rust program on these systems is linked with. `pid_t`, `id_t`, `idtype_t`
    // and `int` are 32 bits on Linux and macOS; a signal handler is passed as an address (`sighandler_t`).
    extern "C" {
        fn kill(pid: i32, sig: i32) -> i32;
        fn signal(signum: i32, handler: usize) -> usize;
        fn _exit(status: i32) -> !;
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        fn waitid(idtype: u32, id: u32, info: *mut u64, options: i32) -> i32;
    }

    // The same numbers on Linux and macOS.
    const SIGHUP: i32 = 1;
    const SIGINT: i32 = 2;
    const SIGQUIT: i32 = 3;
    const SIGKILL: i32 = 9;
    const SIGTERM: i32 = 15;
    const SIG_IGN: usize = 1;

    // `waitid`: the same on Linux and macOS, except `WNOWAIT`.
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    const P_PID: u32 = 1;
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    const WNOHANG: i32 = 1;
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    const WEXITED: i32 = 4;
    #[cfg(target_os = "linux")]
    const WNOWAIT: i32 = 0x0100_0000;
    #[cfg(target_os = "macos")]
    const WNOWAIT: i32 = 0x20;

    /// `CURRENT` while a program is being started and the id of its group is not known yet.
    const STARTING: i32 = -1;

    /// The group of the program that is running now (0: none; `STARTING`). One program is started at a time.
    static CURRENT: AtomicI32 = AtomicI32::new(0);
    /// The signal that arrived while a program was being started (0: none).
    static PENDING: AtomicI32 = AtomicI32::new(0);
    static HANDLERS: Once = Once::new();

    /// The handler of SIGINT, SIGQUIT, SIGTERM and SIGHUP: kills the group of the started program and ends
    /// this program with the status a shell gives a program ended by that signal. While a program is being
    /// started it records the signal instead and looks again: either the id of the group has been stored in
    /// the meantime, and the handler goes on as usual, or the code that starts the program will see the
    /// record after it has stored the id (`after_start`, `not_started`) and do the same. Only calls that are
    /// allowed in a signal handler (`kill`, `_exit`, reading and writing an atomic).
    extern "C" fn on_signal(signum: i32) {
        let mut group = CURRENT.load(Ordering::SeqCst);
        if group == STARTING {
            PENDING.store(signum, Ordering::SeqCst);
            group = CURRENT.load(Ordering::SeqCst);
            if group == STARTING {
                return;
            }
        }
        end(group, signum)
    }

    /// Kills the group and ends this program as a signal ends it.
    fn end(group: i32, signum: i32) -> ! {
        // SAFETY: `kill` and `_exit` are async-signal-safe; the group id is that of a child of this process
        // that has not been waited for, or whose group was not killed yet.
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
            for signum in [SIGHUP, SIGINT, SIGQUIT, SIGTERM] {
                // SAFETY: installs a handler that only makes async-signal-safe calls.
                unsafe {
                    if signal(signum, handler) == SIG_IGN {
                        signal(signum, SIG_IGN);
                    }
                }
            }
        });
        CURRENT.store(STARTING, Ordering::SeqCst);
    }

    /// The program could not be started: there is no group. A signal recorded in the meantime ends this
    /// program now.
    pub(super) fn not_started() {
        CURRENT.store(0, Ordering::SeqCst);
        let signum = PENDING.load(Ordering::SeqCst);
        if signum != 0 {
            end(0, signum)
        }
    }

    /// The group of a started program, and whether this code has killed it.
    pub(super) struct Group {
        id: i32,
        killed: Cell<bool>,
    }

    /// After the program is started: its group is made known to the handler. A signal recorded while it was
    /// being started kills the group and ends this program now.
    pub(super) fn after_start(child: &Child) -> Group {
        let id = i32::try_from(child.id()).unwrap_or(0);
        CURRENT.store(id, Ordering::SeqCst);
        let signum = PENDING.load(Ordering::SeqCst);
        if signum != 0 {
            end(id, signum)
        }
        Group { id, killed: Cell::new(false) }
    }

    impl Group {
        /// Whether the leader has ended, asked without waiting for it (`WNOWAIT`): it stays as it is, and
        /// its id stays its own until `try_wait` takes its status. `false` also when that cannot be asked
        /// (another Unix system, an error of the call): then `try_wait` alone sees the end.
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        pub(super) fn leader_ended(&self) -> bool {
            if self.id <= 1 || self.killed.get() {
                return false;
            }
            // More room than `siginfo_t` takes on either system (128 bytes on Linux, 104 on macOS), aligned
            // for it, and zero before the call: with `WNOHANG` and no ended child the call leaves the first
            // member (`si_signo`, an `int` on both systems) zero or does not write at all, and for an ended
            // child it is SIGCHLD.
            let mut info = [0u64; 32];
            // SAFETY: a plain call with a buffer larger than the structure the call writes; the id is that of
            // a child of this process that has not been waited for.
            let answered = unsafe { waitid(P_PID, self.id as u32, info.as_mut_ptr(), WEXITED | WNOHANG | WNOWAIT) };
            // SAFETY: the buffer holds at least four initialised bytes.
            answered == 0 && unsafe { info.as_ptr().cast::<i32>().read() } != 0
        }

        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        pub(super) fn leader_ended(&self) -> bool {
            false
        }

        /// Kills every program that is still in the group, once. Called before the leader is waited for
        /// wherever its end can be seen without waiting (head comment); after the leader was waited for its
        /// id stays the id of the group while a member is left.
        pub(super) fn kill(&self) {
            if self.killed.replace(true) {
                return;
            }
            if self.id > 1 {
                // SAFETY: a plain call; a negative id names the process group.
                unsafe {
                    kill(-self.id, SIGKILL);
                }
            }
            let _ = CURRENT.compare_exchange(self.id, 0, Ordering::SeqCst, Ordering::SeqCst);
        }
    }
}

/// No process group on this system: the job object of `os` holds what a started program starts (Windows).
#[cfg(not(unix))]
mod group {
    use super::{Child, Command};

    pub(super) fn before_start(_cmd: &mut Command) {}

    pub(super) fn not_started() {}

    pub(super) struct Group;

    pub(super) fn after_start(_child: &Child) -> Group {
        Group
    }

    impl Group {
        pub(super) fn leader_ended(&self) -> bool {
            false
        }

        pub(super) fn kill(&self) {}
    }
}
