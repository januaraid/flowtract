//! Self-test runner of the analyzer module (not the product: the product CLI embeds the module itself).
//!
//! It loads the module under wasmtime exactly as the README of this directory proposes for the product
//! (no imports, a limit on the WebAssembly stack, a limit on linear memory, epoch interruption as the time
//! limit), gives it saved AnalyzeRequest bytes and writes or hashes the answers.
//!
//!   ft-analyzer-selftest <module> identity
//!   ft-analyzer-selftest <module> run <dir with *.request.pb> <out dir>
//!   ft-analyzer-selftest <module> hash <dir with *.request.pb>          one line per request: case, kind, sha256
//!   ft-analyzer-selftest <module> precompile <out file>                   ahead-of-time compiled form (measurement)
//! options (after the command arguments):
//!   --stack-kib=N      limit of the WebAssembly stack (default 8192)
//!   --memory-mb=N      limit of the linear memory (default 2048, the maximum the module declares)
//!   --timeout-ms=N     per request; the call is interrupted through the epoch (default 60000)
//!   --entry=NAME       ft_analyze (default), ft_extract_table_names or ft_parse_script
//!   --fuel=N           meter every call with wasmtime fuel, N units per call (a call that needs more traps)
//!   --case-log         one line per request: answer kind, fuel used, milliseconds, memory size
//!   --precompiled      <module> is a file written by `precompile` with the same wasmtime and CPU
//!   --no-nan-canonicalization   measurement only: leave NaN bit patterns to the CPU
//!
//! A trap (stack exhausted, memory limit, time limit, abort inside the module) is never an answer: it is reported
//! as kind `trap`, the instance is dropped and the next request gets a new one.
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};
use wasmtime::{Config, Engine, Instance, Memory, Module, Store, StoreLimits, StoreLimitsBuilder, TypedFunc};

type Res<T> = Result<T, Box<dyn std::error::Error>>;

struct Options {
    stack_kib: usize,
    memory_mb: usize,
    timeout_ms: u64,
    precompiled: bool,
    no_nan_canonicalization: bool,
    entry: String,
    fuel_log: bool,
    fuel: Option<u64>,
}

struct Analyzer {
    store: Store<StoreLimits>,
    memory: Memory,
    alloc: TypedFunc<i32, i32>,
    free: TypedFunc<i32, ()>,
    analyze: TypedFunc<(i32, i32), i32>,
    identity: TypedFunc<(), i32>,
    diagnostics: TypedFunc<(), i32>,
}

const KINDS: [&str; 4] = ["response.pb", "rejected.txt", "invalid.txt", "failure.txt"];

fn instantiate(engine: &Engine, module: &Module, o: &Options) -> Res<Analyzer> {
    let limits = StoreLimitsBuilder::new().memory_size(o.memory_mb << 20).instances(1).memories(1).build();
    let mut store = Store::new(engine, limits);
    store.limiter(|l| l);
    store.set_epoch_deadline(u64::MAX / 2);
    if let Some(f) = o.fuel {
        store.set_fuel(f)?;
    }
    // No imports are provided: instantiation fails if the module asks its host for anything.
    let instance = Instance::new(&mut store, module, &[])?;
    let memory = instance.get_memory(&mut store, "memory").ok_or("the module exports no memory")?;
    let abi = instance.get_typed_func::<(), i32>(&mut store, "ft_abi_version")?.call(&mut store, ())?;
    if abi != 2 {
        return Err(format!("unknown interface version {abi}").into());
    }
    Ok(Analyzer {
        alloc: instance.get_typed_func(&mut store, "malloc")?,
        free: instance.get_typed_func(&mut store, "free")?,
        analyze: instance.get_typed_func(&mut store, &o.entry)?,
        identity: instance.get_typed_func(&mut store, "ft_identity")?,
        diagnostics: instance.get_typed_func(&mut store, "ft_diagnostics")?,
        store,
        memory,
    })
}

fn take(a: &mut Analyzer, at: i32) -> Res<(u32, Vec<u8>)> {
    let at = at as u32 as usize;
    let (status, payload) = {
        let data = a.memory.data(&a.store);
        let head = data.get(at..at + 5).ok_or("answer outside the memory")?;
        let size = u32::from_le_bytes(head[0..4].try_into().unwrap()) as usize;
        if size == 0 {
            return Err("empty answer block".into());
        }
        (head[4] as u32, data.get(at + 5..at + 4 + size).ok_or("answer outside the memory")?.to_vec())
    };
    a.free.call(&mut a.store, at as i32)?;
    Ok((status, payload))
}

/// `Ok(Err(text))`: the call trapped.
fn analyze(a: &mut Analyzer, request: &[u8], timeout_ticks: u64, fuel: Option<u64>) -> Res<Result<(u32, Vec<u8>), String>> {
    if let Some(f) = fuel {
        a.store.set_fuel(f)?;
    }
    let input = a.alloc.call(&mut a.store, request.len() as i32)?;
    a.memory.write(&mut a.store, input as u32 as usize, request)?;
    a.store.set_epoch_deadline(timeout_ticks);
    let out = match a.analyze.call(&mut a.store, (input, request.len() as i32)) {
        Ok(p) => p,
        Err(e) => {
            let text = format!("{e:?}");
            let reason = text.lines().rev().find(|l| !l.trim().is_empty()).unwrap_or("").trim().to_owned();
            // what the module wrote before it stopped, read straight from its memory
            let said = a
                .diagnostics
                .call(&mut a.store, ())
                .ok()
                .and_then(|p| {
                    let d = a.memory.data(&a.store);
                    let p = p as u32 as usize;
                    let n = u32::from_le_bytes(d.get(p..p + 4)?.try_into().ok()?) as usize;
                    Some(String::from_utf8_lossy(d.get(p + 4..p + 4 + n)?).trim().to_owned())
                })
                .unwrap_or_default();
            return Ok(Err(if said.is_empty() { reason } else { format!("{reason} | module output: {said}") }));
        }
    };
    a.store.set_epoch_deadline(u64::MAX / 2);
    a.free.call(&mut a.store, input)?;
    Ok(Ok(take(a, out)?))
}

fn requests(dir: &Path) -> Res<Vec<String>> {
    let mut names: Vec<String> = std::fs::read_dir(dir)?
        .filter_map(|e| e.ok().and_then(|e| e.file_name().into_string().ok()))
        .filter_map(|f| f.strip_suffix(".request.pb").map(str::to_owned))
        .collect();
    names.sort();
    Ok(names)
}

fn work(args: Vec<String>, o: Options) -> Res<()> {
    let usage = "usage: ft-analyzer-selftest <module> identity | run <requests> <out> | hash <requests> | precompile <out> [options]";
    let (module_path, command) = (args.first().ok_or(usage)?, args.get(1).ok_or(usage)?.as_str());
    let t0 = Instant::now();
    let mut config = Config::new();
    // wasmtime refuses a max_wasm_stack above async_stack_size (2 MiB by default), also when no async call is made
    config.async_stack_size(o.stack_kib * 1024 + (1 << 20));
    config.max_wasm_stack(o.stack_kib * 1024);
    config.epoch_interruption(true);
    config.consume_fuel(o.fuel.is_some());
    // the bit pattern of a NaN a float operation produces is otherwise left to the CPU
    config.cranelift_nan_canonicalization(!o.no_nan_canonicalization);
    let engine = Engine::new(&config)?;
    let bytes = std::fs::read(module_path)?;
    if command == "precompile" {
        let out = engine.precompile_module(&bytes)?;
        std::fs::write(args.get(2).ok_or(usage)?, &out)?;
        eprintln!("precompile_ms={} bytes={}", t0.elapsed().as_millis(), out.len());
        return Ok(());
    }
    // SAFETY (measurement only): the file was written by `precompile` of this same program on this machine.
    let module = if o.precompiled { unsafe { Module::deserialize(&engine, &bytes)? } } else { Module::from_binary(&engine, &bytes)? };
    let load_ms = t0.elapsed().as_millis();
    if module.imports().len() != 0 {
        return Err("the module has imports".into());
    }
    // the epoch advances once per millisecond
    let ticker = engine.clone();
    std::thread::spawn(move || loop {
        std::thread::sleep(Duration::from_millis(1));
        ticker.increment_epoch();
    });
    let t1 = Instant::now();
    let mut a = instantiate(&engine, &module, &o)?;
    let p = a.identity.call(&mut a.store, ())?;
    let identity = take(&mut a, p)?.1;
    let init_ms = t1.elapsed().as_millis();
    if command == "identity" {
        print!("{}", String::from_utf8_lossy(&identity));
        eprintln!("load_ms={load_ms} first_call_ms={init_ms}");
        return Ok(());
    }
    let dir = PathBuf::from(args.get(2).ok_or(usage)?);
    let out = if command == "run" { Some(PathBuf::from(args.get(3).ok_or(usage)?)) } else if command == "hash" { None } else { return Err(usage.into()) };
    if let Some(d) = &out {
        std::fs::create_dir_all(d)?;
    }
    let names = requests(&dir)?;
    let (mut count, mut traps, mut peak_pages, mut max_fuel) = ([0usize; 4], 0usize, 0u64, 0u64);
    let t2 = Instant::now();
    for name in &names {
        let request = std::fs::read(dir.join(format!("{name}.request.pb")))?;
        let t = Instant::now();
        let answer = analyze(&mut a, &request, o.timeout_ms, o.fuel)?;
        let used = match o.fuel {
            Some(f) => f - a.store.get_fuel()?,
            None => 0,
        };
        max_fuel = max_fuel.max(used);
        if o.fuel_log {
            let state = match &answer {
                Ok((status, _)) => KINDS[(*status as usize).min(3)],
                Err(_) => "trap.txt",
            };
            eprintln!("case\t{name}\t{state}\tfuel={used}\tms={}\tmemory_mb={}", t.elapsed().as_millis(), a.memory.size(&a.store) * 65536 / (1 << 20));
        }
        let (kind, payload) = match answer {
            Ok((status, payload)) => {
                let k = (status as usize).min(3);
                count[k] += 1;
                (KINDS[k], payload)
            }
            Err(trap) => {
                traps += 1;
                peak_pages = peak_pages.max(a.memory.size(&a.store));
                a = instantiate(&engine, &module, &o)?;
                ("trap.txt", (trap + "\n").into_bytes())
            }
        };
        match &out {
            Some(d) => std::fs::write(d.join(format!("{name}.{kind}")), &payload)?,
            None => println!("{name}\t{kind}\t{:x}", Sha256::digest(&payload)),
        }
    }
    peak_pages = peak_pages.max(a.memory.size(&a.store));
    eprintln!(
        "requests={} accepted={} rejected={} invalid_request={} analyzer_failure={} traps={} load_ms={} first_call_ms={} run_ms={} memory_mb={} stack_kib={} precompiled={} max_fuel_per_call={}",
        names.len(), count[0], count[1], count[2], count[3], traps, load_ms, init_ms, t2.elapsed().as_millis(), peak_pages * 65536 / (1 << 20), o.stack_kib, o.precompiled, max_fuel
    );
    Ok(())
}

fn main() {
    let mut o = Options { stack_kib: 8192, memory_mb: 2048, timeout_ms: 60_000, precompiled: false, no_nan_canonicalization: false, entry: "ft_analyze".into(), fuel_log: false, fuel: None };
    let mut args = Vec::new();
    for a in std::env::args().skip(1) {
        if let Some(v) = a.strip_prefix("--stack-kib=") {
            o.stack_kib = v.parse().expect("--stack-kib");
        } else if let Some(v) = a.strip_prefix("--memory-mb=") {
            o.memory_mb = v.parse().expect("--memory-mb");
        } else if let Some(v) = a.strip_prefix("--timeout-ms=") {
            o.timeout_ms = v.parse().expect("--timeout-ms");
        } else if let Some(v) = a.strip_prefix("--entry=") {
            o.entry = v.to_owned();
        } else if let Some(v) = a.strip_prefix("--fuel=") {
            o.fuel = Some(v.parse().expect("--fuel"));
        } else if a == "--case-log" {
            o.fuel_log = true;
        } else if a == "--precompiled" {
            o.precompiled = true;
        } else if a == "--no-nan-canonicalization" {
            o.no_nan_canonicalization = true;
        } else {
            args.push(a);
        }
    }
    // the WebAssembly stack lies on the native stack of the calling thread: give that thread room for it
    let native = o.stack_kib * 1024 + (16 << 20);
    let r = std::thread::Builder::new().stack_size(native).spawn(move || work(args, o).map_err(|e| e.to_string())).unwrap().join().unwrap();
    if let Err(e) = r {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}
