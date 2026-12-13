//! Running an executable of Flowtract under the resource limits of a run.
//!
//! The limits themselves (how many seconds, how many megabytes, and what is printed when one of them stops
//! the run) are stated by the formal specification (`Flowtract.Translate.proceed?`); this code only applies
//! them to a started program. That a run is in fact stopped is not proved anywhere: it is this code and the
//! operating system (trust boundary, `Flowtract.Effects`).
//!
//! Time: the started program is watched until it ends; at the deadline it is killed.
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
//! program that failed (the caller reports a failure of the tool, also exit code 5).

use std::io::{Read, Write};
use std::path::Path;
use std::process::{Child, Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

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
    /// On its own: status, standard output, standard error, and whether it took its whole input.
    Exited { status: ExitStatus, stdout: Vec<u8>, stderr: Vec<u8>, took_input: bool },
    /// Killed by this code because of a limit.
    Stopped(Stopped),
}

const SAMPLE: Duration = Duration::from_millis(5);

/// Starts `cmd` with `input` on its standard input and waits for its end, or for a limit.
pub(crate) fn run(mut cmd: Command, input: Vec<u8>, bounds: Option<&Bounds>) -> std::io::Result<Ended> {
    cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn()?;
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
            return Ok(Ended::Exited { status, stdout: out.join().unwrap_or_default(), stderr: err.join().unwrap_or_default(), took_input });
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
        AssignProcessToJobObject, CreateJobObjectW, JobObjectExtendedLimitInformation, SetInformationJobObject, JOBOBJECT_EXTENDED_LIMIT_INFORMATION,
        JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE, JOB_OBJECT_LIMIT_PROCESS_MEMORY,
    };
    use windows_sys::Win32::System::ProcessStatus::{K32GetProcessMemoryInfo, PROCESS_MEMORY_COUNTERS};

    /// The job object of one started program; closing it kills what is still in it.
    pub(super) struct Guard(HANDLE);

    impl Guard {
        pub(super) fn none() -> Guard {
            Guard(std::ptr::null_mut())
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
    }

    pub(super) fn after_start(_child: &Child, _memory: u64) -> Guard {
        Guard
    }

    pub(super) fn memory_in_use(_child: &Child) -> Option<u64> {
        None
    }
}
