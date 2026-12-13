//! Research probe (not product code): run saved AnalyzeRequest bytes through the WebAssembly module of the
//! official analyzer under wasmtime, and write the answers in the layout `compare_bridge.py` reads
//! (`<case>.response.pb` or `<case>.error.txt`), so that they can be compared byte by byte with the answers
//! of the native build and of the same module under Node.
//!
//! usage: bridge-wasmtime <googlesql.wasm> <dir with *.request.pb> <out dir> [<max wasm stack in KiB>]
//!
//! Without the fourth argument wasmtime's default limit of the WebAssembly stack is used. A trap (for example
//! "call stack exhausted") is written to `<case>.trap.txt`; the instance that trapped is dropped and the next
//! request gets a new one.
//!
//! The nine imports are the ones of ../../prototype/rust-helper (no file system, no network, a fixed clock,
//! an empty environment). One instance serves all requests, as in the Node probe.
use std::path::PathBuf;
use std::time::Instant;
use wasmtime::{Caller, Config, Engine, Extern, Instance, Linker, Memory, Module, Store};

type Res<T> = Result<T, Box<dyn std::error::Error>>;

const WASI_ESUCCESS: i32 = 0;
const WASI_EBADF: i32 = 8;
const WASI_ENOSYS: i32 = 52;

#[derive(Default)]
struct Host {
    written: Vec<u8>,
}

fn memory_of(caller: &mut Caller<'_, Host>) -> wasmtime::Result<Memory> {
    match caller.get_export("memory") {
        Some(Extern::Memory(m)) => Ok(m),
        _ => Err(wasmtime::Error::msg("the module exports no memory")),
    }
}

fn read_u32(data: &[u8], at: usize) -> wasmtime::Result<u32> {
    let bytes = data.get(at..at + 4).ok_or_else(|| wasmtime::Error::msg("address outside the memory"))?;
    Ok(u32::from_le_bytes(bytes.try_into().unwrap()))
}

fn write_bytes(caller: &mut Caller<'_, Host>, at: i32, bytes: &[u8]) -> wasmtime::Result<()> {
    let memory = memory_of(caller)?;
    memory.write(caller, at as u32 as usize, bytes).map_err(|_| wasmtime::Error::msg("address outside the memory"))
}

fn link_imports(linker: &mut Linker<Host>) -> wasmtime::Result<()> {
    let wasi = "wasi_snapshot_preview1";
    linker.func_wrap(wasi, "fd_write", |mut caller: Caller<'_, Host>, fd: i32, iovs: i32, n: i32, written_ptr: i32| -> wasmtime::Result<i32> {
        if fd != 1 && fd != 2 {
            return Ok(WASI_EBADF);
        }
        let memory = memory_of(&mut caller)?;
        let mut chunk = Vec::new();
        {
            let data = memory.data(&caller);
            for i in 0..n as u32 as usize {
                let ptr = read_u32(data, iovs as u32 as usize + i * 8)? as usize;
                let len = read_u32(data, iovs as u32 as usize + i * 8 + 4)? as usize;
                chunk.extend_from_slice(data.get(ptr..ptr + len).ok_or_else(|| wasmtime::Error::msg("address outside the memory"))?);
            }
        }
        write_bytes(&mut caller, written_ptr, &(chunk.len() as u32).to_le_bytes())?;
        caller.data_mut().written.extend_from_slice(&chunk);
        Ok(WASI_ESUCCESS)
    })?;
    linker.func_wrap(wasi, "fd_read", |_: i32, _: i32, _: i32, _: i32| WASI_EBADF)?;
    linker.func_wrap(wasi, "fd_close", |_: i32| WASI_ESUCCESS)?;
    linker.func_wrap(wasi, "fd_seek", |_: i32, _: i64, _: i32, _: i32| WASI_ENOSYS)?;
    linker.func_wrap(wasi, "clock_time_get", |mut caller: Caller<'_, Host>, _: i32, _: i64, time_ptr: i32| -> wasmtime::Result<i32> {
        write_bytes(&mut caller, time_ptr, &0u64.to_le_bytes())?;
        Ok(WASI_ESUCCESS)
    })?;
    linker.func_wrap(wasi, "environ_sizes_get", |mut caller: Caller<'_, Host>, count_ptr: i32, size_ptr: i32| -> wasmtime::Result<i32> {
        write_bytes(&mut caller, count_ptr, &0u32.to_le_bytes())?;
        write_bytes(&mut caller, size_ptr, &0u32.to_le_bytes())?;
        Ok(WASI_ESUCCESS)
    })?;
    linker.func_wrap(wasi, "environ_get", |_: i32, _: i32| WASI_ESUCCESS)?;
    linker.func_wrap(wasi, "proc_exit", |code: i32| -> wasmtime::Result<()> { Err(wasmtime::Error::msg(format!("the module exited with code {code}"))) })?;
    linker.func_wrap("env", "emscripten_notify_memory_growth", |_: i32| {})?;
    Ok(())
}

struct Analyzer {
    store: Store<Host>,
    instance: Instance,
    memory: Memory,
}

fn instantiate(engine: &Engine, module: &Module) -> Res<Analyzer> {
    let mut linker = Linker::new(engine);
    link_imports(&mut linker)?;
    let mut store = Store::new(engine, Host::default());
    let instance = linker.instantiate(&mut store, module)?;
    let memory = instance.get_memory(&mut store, "memory").ok_or("the module exports no memory")?;
    instance.get_typed_func::<(), ()>(&mut store, "googlesql_init")?.call(&mut store, ())?;
    Ok(Analyzer { store, instance, memory })
}

/// One request. `Err` = the module trapped.
fn call(a: &mut Analyzer, request: &[u8]) -> Res<Result<(u8, Vec<u8>), String>> {
    let s = &mut a.store;
    let malloc = a.instance.get_typed_func::<i32, i32>(&mut *s, "malloc")?;
    let free = a.instance.get_typed_func::<i32, ()>(&mut *s, "free")?;
    let release = a.instance.get_typed_func::<i32, ()>(&mut *s, "googlesql_free")?;
    let run = a.instance.get_typed_func::<(i32, i32), i32>(&mut *s, "googlesql_analyze_script")?;
    let input = malloc.call(&mut *s, request.len() as i32)?;
    a.memory.write(&mut *s, input as u32 as usize, request)?;
    let out = match run.call(&mut *s, (input, request.len() as i32)) {
        Ok(p) => p as u32 as usize,
        Err(e) => return Ok(Err(format!("{e:?}"))),
    };
    free.call(&mut *s, input)?;
    let (status, payload) = {
        let data = a.memory.data(&*s);
        let size = read_u32(data, out)? as usize;
        (data[out + 4], data[out + 5..out + 4 + size].to_vec())
    };
    release.call(&mut *s, out as i32)?;
    Ok(Ok((status, payload)))
}

fn work(args: Vec<String>, stack_kib: Option<usize>) -> Result<(), String> {
    let inner = || -> Res<()> {
        let (req_dir, out_dir) = (PathBuf::from(&args[1]), PathBuf::from(&args[2]));
        std::fs::create_dir_all(&out_dir)?;
        let t0 = Instant::now();
        let mut config = Config::new();
        if let Some(k) = stack_kib {
            config.max_wasm_stack(k * 1024);
        }
        let engine = Engine::new(&config)?;
        let module = Module::from_binary(&engine, &std::fs::read(&args[0])?)?;
        let compile_ms = t0.elapsed().as_millis();
        for i in module.imports() {
            eprintln!("import {}.{}", i.module(), i.name());
        }
        let t1 = Instant::now();
        let mut analyzer = instantiate(&engine, &module)?;
        let init_ms = t1.elapsed().as_millis();
        let mut names: Vec<String> = std::fs::read_dir(&req_dir)?
            .filter_map(|e| e.ok().and_then(|e| e.file_name().into_string().ok()))
            .filter_map(|f| f.strip_suffix(".request.pb").map(str::to_owned))
            .collect();
        names.sort();
        let (mut ok, mut err, mut traps, mut written, mut peak_pages) = (0, 0, 0, 0usize, 0u64);
        let t2 = Instant::now();
        for name in &names {
            let request = std::fs::read(req_dir.join(format!("{name}.request.pb")))?;
            match call(&mut analyzer, &request)? {
                Ok((status, payload)) => {
                    let ext = if status == 0 { ok += 1; "response.pb" } else { err += 1; "error.txt" };
                    std::fs::write(out_dir.join(format!("{name}.{ext}")), &payload)?;
                }
                Err(trap) => {
                    traps += 1;
                    let reason = trap.lines().rev().find(|l| !l.trim().is_empty()).unwrap_or("").trim().to_owned();
                    std::fs::write(out_dir.join(format!("{name}.trap.txt")), reason + "\n")?;
                    written += analyzer.store.data().written.len();
                    peak_pages = peak_pages.max(analyzer.memory.size(&analyzer.store));
                    analyzer = instantiate(&engine, &module)?;
                }
            }
        }
        written += analyzer.store.data().written.len();
        peak_pages = peak_pages.max(analyzer.memory.size(&analyzer.store));
        println!(
            "requests={} ok={} error={} traps={} compile_ms={} init_ms={} run_ms={} memory_mb={} module_output_bytes={} max_wasm_stack_kib={}",
            names.len(), ok, err, traps, compile_ms, init_ms, t2.elapsed().as_millis(), peak_pages * 65536 / (1 << 20), written,
            stack_kib.map(|k| k.to_string()).unwrap_or_else(|| "default".into())
        );
        Ok(())
    };
    inner().map_err(|e| e.to_string())
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() != 3 && args.len() != 4 {
        eprintln!("usage: bridge-wasmtime <googlesql.wasm> <dir with *.request.pb> <out dir> [<max wasm stack in KiB>]");
        std::process::exit(2);
    }
    let stack_kib = args.get(3).map(|s| s.parse::<usize>().expect("max wasm stack in KiB"));
    // the WebAssembly stack lives on the native stack of the calling thread: give that thread room for it
    let native = stack_kib.unwrap_or(512) * 1024 + (16 << 20);
    let r = std::thread::Builder::new().stack_size(native).spawn(move || work(args, stack_kib)).unwrap().join().unwrap();
    if let Err(e) = r {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}
