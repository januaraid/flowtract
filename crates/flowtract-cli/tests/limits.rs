//! The resource limits of `read` and `docs` on this side: a started program is stopped at the limit, the run
//! ends with exit code 5, no answer is printed and no output file is left half-written. (`translate` uses the
//! same mechanism; its limits are checked in `translate_loop`.) None of this is covered by a proof: it is
//! code of the shell and the operating system.
//!
//! The Lean executables are replaced by a stand-in, and this program is its own stand-in (it is not shipped):
//! started with the environment variable `FT_MOCK` it plays `flowtract-read` or `flowtract-model` in the way
//! the variable names. Started without it, it runs the checks (`harness = false`). The checks start the
//! development executable `flowtract-dev`, which takes the path of the reader and of the generator, so what
//! is looked at is what a caller sees: the exit code, the standard output and the files.

use std::io::Write;
use std::path::Path;
use std::process::{Command, Output};
use std::time::{Duration, Instant};

/// A program that does not end on its own.
fn hang() -> ! {
    loop {
        std::thread::sleep(Duration::from_secs(1));
    }
}

fn stand_in(mode: &str) -> i32 {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match mode {
        // `lake` as a launcher of elan that fetches
        "lake" => hang(),
        // a reader that never answers
        "slow" if args.is_empty() => hang(),
        // a generator that has begun to write the model when it stops answering
        "slow" => {
            print!("{{\"half\":");
            std::io::stdout().flush().unwrap();
            hang()
        }
        // up to twice the memory limit of the run (256 MB), in small steps and written to, so that it is
        // really used and a sample sees it grow; then it ends on its own, with a status no limit gives
        "hungry" => {
            let mut held: Vec<Vec<u8>> = Vec::new();
            for _ in 0..512 {
                held.push(vec![1u8; 1 << 20]);
                std::thread::sleep(Duration::from_millis(4));
            }
            9
        }
        m => panic!("stand-in: mode {}", m),
    }
}

fn dev(mode: &str, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flowtract-dev")).args(args).env("FT_MOCK", mode).output().unwrap()
}

/// Exit code 5, nothing on the standard output, and the reason on the standard error.
fn stopped(run: &Output, outcome: &str, reason: &str) {
    let (out, err) = (String::from_utf8_lossy(&run.stdout), String::from_utf8_lossy(&run.stderr));
    assert_eq!(run.status.code(), Some(5), "exit code 5: {}", err);
    assert_eq!(out, "", "no answer is printed");
    assert!(err.contains(&format!("\"outcome\":\"{}\"", outcome)) && err.contains(reason), "the reason is stated ({} / {}): {}", outcome, reason, err);
}

/// The names in a directory, sorted.
fn names(dir: &Path) -> Vec<String> {
    let mut all: Vec<String> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().file_name().to_string_lossy().into_owned()).collect();
    all.sort();
    all
}

fn checks() {
    let me = std::env::current_exe().unwrap();
    let me = me.to_str().unwrap();
    let work = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("limits-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&work);
    let compiled = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testdata/shop/artifacts/real/dataform/compile.json");
    let read = |mode: &str, more: &[&str]| {
        dev(mode, &[&["read", "--reader", me, "--framework", "dataform", "--dialect", "googlesql", "--engine", "bigquery", "--compiled", compiled.to_str().unwrap()], more].concat())
    };

    // --- read, time: the reader is killed at the deadline
    let clock = Instant::now();
    stopped(&read("slow", &["--time-limit", "1"]), "interrupted", "the time limit of 1 seconds");
    assert!(clock.elapsed() < Duration::from_secs(20), "stopped at the deadline: {:?}", clock.elapsed());
    println!("ok: read is stopped at the time limit ({:?}), ends with 5 and prints no answer", clock.elapsed());

    // --- read, memory: by operating system
    let hungry = read("hungry", &["--memory-limit", "256"]);
    if cfg!(any(windows, target_os = "linux")) {
        stopped(&hungry, "interrupted", "the memory limit of 256 megabytes");
        println!("ok: the reader is stopped at the memory limit");
    } else {
        // no memory limit on this system: the program takes twice the limit and ends on its own
        stopped(&hungry, "failed", "exit 9");
        println!("ok: on this system no memory limit is applied to the reader (it took twice the limit and ended on its own)");
    }
    assert!(flowtract_cli::LIMITS_BOUNDARY.contains("there is no memory limit on any other system (macOS among them)"));
    assert!(flowtract_cli::LIMITS_BOUNDARY.contains("The time limit is enforced on every system"));

    // --- docs, time: the generator is killed at the deadline; of the model it had begun to write nothing is left
    let project = work.join("project");
    std::fs::create_dir_all(project.join("lib")).unwrap();
    std::fs::write(project.join("flowtract.toml"), "[catalog]\nroots = [\"Shop\"]\nlib = \"lib\"\nsrc = \".\"\n").unwrap();
    let docs = |out: &Path, more: &[&str]| {
        dev("slow", &[&["catalog", "--requirements", project.to_str().unwrap(), "--out", out.to_str().unwrap(), "--generator", me, "--time-limit", "1"], more].concat())
    };
    let fresh = work.join("fresh");
    let clock = Instant::now();
    stopped(&docs(&fresh, &[]), "interrupted", "the time limit of 1 seconds");
    assert!(clock.elapsed() < Duration::from_secs(20), "stopped at the deadline: {:?}", clock.elapsed());
    assert_eq!(names(&fresh), Vec::<String>::new(), "no file, also no partial one, in the output directory");
    // an earlier catalog that the run was allowed to replace is as it was
    let earlier = work.join("earlier");
    std::fs::create_dir_all(&earlier).unwrap();
    std::fs::write(earlier.join("catalog.json"), "the earlier catalog").unwrap();
    let record = format!("GENERATED BY FLOWTRACT. Replaced by the next run while nobody has changed it (a changed file is replaced only with --overwrite yes). Content: {}\ncatalog.json\n", flowtract_core::read::sha256_hex(b"catalog.json\n"));
    std::fs::write(earlier.join(".flowtract-catalog"), &record).unwrap();
    stopped(&docs(&earlier, &["--overwrite", "yes"]), "interrupted", "the time limit of 1 seconds");
    assert_eq!(names(&earlier), [".flowtract-catalog", "catalog.json"]);
    assert_eq!(std::fs::read_to_string(earlier.join("catalog.json")).unwrap(), "the earlier catalog");
    assert_eq!(std::fs::read_to_string(earlier.join(".flowtract-catalog")).unwrap(), record);
    println!("ok: docs is stopped at the time limit, ends with 5, leaves no partial file and keeps an earlier catalog");

    // --- the Lean toolchain is not installed: no operation starts `lake` (here a stand-in that never ends) to have it
    // fetched; each names `flowtract setup`
    let tools = work.join("tools");
    let empty = work.join("no-toolchain");
    std::fs::create_dir_all(&tools).unwrap();
    std::fs::create_dir_all(&empty).unwrap();
    std::fs::copy(me, tools.join(format!("lake{}", std::env::consts::EXE_SUFFIX))).unwrap();
    let project = project.to_str().unwrap();
    let artifact = ["--framework", "dataform", "--dialect", "googlesql", "--engine", "bigquery", "--time-limit", "20", "--compiled", compiled.to_str().unwrap()];
    let closure = [&["--generator", me][..], &artifact, &["--target", "a.b.c", "--project", project]].concat();
    for (first, rest) in [(["read", "--reader", me], &artifact[..]), (["translate", "--translator", me], &closure), (["verify", "--verifier", me], &closure)] {
        let run = Command::new(env!("CARGO_BIN_EXE_flowtract-dev")).args([&first[..], rest].concat()).env("FT_MOCK", "lake").env("ELAN_HOME", &empty).env("FLOWTRACT_HOME", &empty).env("PATH", &tools).env_remove("LEAN_SYSROOT").output().unwrap();
        stopped(&run, "failed", "Run `flowtract setup` once");
    }
    println!("ok: without the Lean toolchain read, translate and verify start nothing and name flowtract setup");

    // --- a value that is not a limit is wrong use, and nothing is started
    let wrong = dev("slow", &["catalog", "--requirements", project, "--out", fresh.to_str().unwrap(), "--generator", me, "--time-limit", "0"]);
    assert_eq!(wrong.status.code(), Some(2));
    let _ = std::fs::remove_dir_all(&work);
}

fn main() {
    if let Ok(mode) = std::env::var("FT_MOCK") {
        std::process::exit(stand_in(&mode));
    }
    checks();
    println!("limits: all checks passed");
}
