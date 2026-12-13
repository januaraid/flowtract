//! Runs the analyzer bundle of Flowtract: one WebAssembly module without imports
//! (`analyzer/README.md` is the authority on its interface) and the descriptor set that goes with it.
//!
//! This crate is transport. It hashes the two files, starts the module under the pinned WebAssembly runtime,
//! hands request bytes to one of its entries and gives back the status byte and the payload of the answer
//! block. It never looks inside a request or a payload and judges nothing: what a status means, whether the
//! bundle is the pinned one, whether the limits are the pinned ones and what a trap means for the run are
//! decided by the definitions of the formal specification, which get all of it reported.
//!
//! What it guarantees by construction:
//! * a module that declares an import is refused (`Bundle::load`), and the module is instantiated with an empty
//!   import list, so it has no clock, no environment, no file and no network; this crate links no WASI;
//! * every call runs in a fresh instance, which is dropped afterwards: no state of an earlier call, and no
//!   state of a trapped instance, reaches a later answer;
//! * the limits handed over by the caller are applied to every call: the WebAssembly stack
//!   (`Config::max_wasm_stack`), the linear memory (a `ResourceLimiter` on the store) and the amount of
//!   computation (fuel; machine-independent, unlike a time limit);
//! * the bit pattern of a NaN is canonical (`Config::cranelift_nan_canonicalization`), relaxed SIMD and
//!   threads are off: the answer does not depend on the CPU or on scheduling;
//! * no compilation cache: the runtime is built without the feature, nothing is written to disk and no
//!   compiled code is ever loaded from disk;
//! * a trap, exhausted fuel, a refused memory growth and a malformed answer block are values (`Reply::Trap`),
//!   setup failures are `Err`; nothing here panics on what a module does.
//!
//! Trust boundary: the WebAssembly runtime and its compiler (the module is compiled to machine code of this
//! CPU at every start: about three seconds and about 0.9 GiB of memory on the development machine), and the module itself. That the module is the reviewed one is not
//! established here: the SHA-256 of its bytes is computed and reported.

use std::borrow::Cow;
use std::sync::Mutex;

use flowtract_core::read::sha256_hex;
use wasmtime::{Config, Engine, Instance, Memory, Module, ResourceLimiter, Store, Trap};

/// The runtime, as the shell reports it.
pub const RUNTIME_NAME: &str = "wasmtime";
/// The exact version of the runtime crate (read from the dependency line of `Cargo.toml` by `build.rs`).
pub const RUNTIME_VERSION: &str = env!("FLOWTRACT_WASMTIME_VERSION");
/// Facts of this crate that the shell reports next to the limits.
pub const FRESH_INSTANCE_PER_CALL: bool = true;
pub const CACHE: bool = false;
pub const NAN_CANONICALIZATION: bool = true;

/// The entries of the module that take request bytes (`analyzer/README.md`, ABI version 1).
pub const ENTRIES: [&str; 2] = ["ft_analyze", "ft_extract_table_names"];

#[cfg(flowtract_bundle)]
static EMBEDDED_MODULE: &[u8] = include_bytes!(env!("FLOWTRACT_ANALYZER_MODULE_FILE"));
#[cfg(flowtract_bundle)]
static EMBEDDED_DESCRIPTOR: &[u8] = include_bytes!(env!("FLOWTRACT_ANALYZER_DESCRIPTOR_FILE"));

/// Limits of one call, handed over by the caller. Nothing here has a default.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Limits {
    /// Bytes of stack WebAssembly code may use.
    pub max_wasm_stack: usize,
    /// Bytes the linear memory may grow to.
    pub memory_limit: usize,
    /// Units of fuel for one call, the start of the instance included.
    pub fuel: u64,
}

/// What the module says it is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Identity {
    /// The value of `ft_abi_version`.
    pub abi_version: i32,
    /// The payload of `ft_identity`, verbatim.
    pub text: String,
}

/// The outcome of one call of an entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Reply {
    /// The answer block: its status byte and the bytes after it.
    Answer { status: u8, payload: Vec<u8> },
    /// The call did not produce an answer block: a trap (stack exhausted, `unreachable`, memory access out of
    /// bounds), exhausted fuel, a refused memory growth that the module answered by aborting, or a block that
    /// is not one. The text is short and does not depend on the machine.
    Trap(String),
}

/// A failure that is not the outcome of a call: the bundle cannot be used, the runtime could not be set up.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error(pub String);

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Error {}

fn fail<T>(what: impl Into<String>) -> Result<T, Stop> {
    Err(Stop::Fail(what.into()))
}

/// Why work inside an instance stopped.
enum Stop {
    Trap(String),
    Fail(String),
}

struct Compiled {
    max_wasm_stack: usize,
    engine: Engine,
    module: Module,
}

/// The module and its descriptor set, with their SHA-256.
pub struct Bundle {
    module: Cow<'static, [u8]>,
    descriptor: Cow<'static, [u8]>,
    module_sha256: String,
    descriptor_sha256: String,
    /// The module compiled for one stack limit; compiled at the first use, in memory only.
    compiled: Mutex<Option<Compiled>>,
}

/// Unsigned LEB128 of at most 32 bits.
fn leb32(bytes: &[u8], at: &mut usize) -> Option<u32> {
    let mut value = 0u32;
    for shift in (0..35).step_by(7) {
        let b = *bytes.get(*at)?;
        *at += 1;
        if shift == 28 && b > 0x0f {
            return None;
        }
        value |= u32::from(b & 0x7f) << shift;
        if b & 0x80 == 0 {
            return Some(value);
        }
    }
    None
}

/// The number of imports the binary declares, read from its section headers (no compilation).
fn declared_imports(bytes: &[u8]) -> Option<u32> {
    if bytes.get(..8)? != b"\0asm\x01\0\0\0" {
        return None;
    }
    let (mut at, mut imports) = (8usize, 0u32);
    while at < bytes.len() {
        let id = bytes[at];
        at += 1;
        let size = leb32(bytes, &mut at)? as usize;
        let end = at.checked_add(size).filter(|e| *e <= bytes.len())?;
        if id == 2 {
            let mut inner = at;
            imports = imports.checked_add(leb32(&bytes[..end], &mut inner)?)?;
        }
        at = end;
    }
    Some(imports)
}

struct Limiter {
    memory_limit: usize,
    refused: bool,
}

impl ResourceLimiter for Limiter {
    fn memory_growing(&mut self, _current: usize, desired: usize, _maximum: Option<usize>) -> wasmtime::Result<bool> {
        if desired > self.memory_limit {
            self.refused = true;
            return Ok(false);
        }
        Ok(true)
    }

    fn table_growing(&mut self, _current: usize, _desired: usize, _maximum: Option<usize>) -> wasmtime::Result<bool> {
        // a table grows only as far as the module itself declares
        Ok(true)
    }

    fn instances(&self) -> usize {
        1
    }

    fn memories(&self) -> usize {
        1
    }
}

/// One fresh instance.
struct Session {
    store: Store<Limiter>,
    instance: Instance,
    memory: Memory,
}

const TEXT_LIMIT: usize = 400;

fn short(text: &str) -> String {
    let line = text.lines().map(str::trim).find(|l| !l.is_empty()).unwrap_or("");
    line.chars().take(TEXT_LIMIT).collect()
}

impl Session {
    /// The text of a failed call: the trap code if it is one, the fact that a memory growth was refused, and
    /// what the module wrote before it stopped.
    fn stop(&mut self, during: &str, e: &wasmtime::Error) -> Stop {
        let mut text = match e.downcast_ref::<Trap>() {
            Some(t) => format!("{}: {}", during, t),
            None => format!("{}: {}", during, short(&e.to_string())),
        };
        if self.store.data().refused {
            text.push_str(" (a growth of the memory beyond the limit was refused)");
        }
        let said = self.diagnostics();
        if !said.is_empty() {
            text.push_str(" | module output: ");
            text.push_str(&said);
        }
        Stop::Trap(text)
    }

    /// What the module wrote to its standard output and error, read from its memory (`ft_diagnostics`); empty
    /// if it cannot be read. For the report of a failure only.
    fn diagnostics(&mut self) -> String {
        // the fuel of the call may be used up; reading the text gets a small amount of its own
        if self.store.set_fuel(10_000_000).is_err() {
            return String::new();
        }
        let Ok(f) = self.instance.get_typed_func::<(), i32>(&mut self.store, "ft_diagnostics") else {
            return String::new();
        };
        let Ok(p) = f.call(&mut self.store, ()) else {
            return String::new();
        };
        let data = self.memory.data(&self.store);
        let p = p as u32 as usize;
        let text = (|| {
            let n = u32::from_le_bytes(data.get(p..p.checked_add(4)?)?.try_into().ok()?) as usize;
            data.get(p + 4..(p + 4).checked_add(n)?)
        })();
        match text {
            Some(t) => String::from_utf8_lossy(t).split_whitespace().collect::<Vec<_>>().join(" ").chars().take(TEXT_LIMIT).collect(),
            None => String::new(),
        }
    }

    /// The answer block at `at`: status byte and payload.
    fn block(&self, at: i32) -> Result<(u8, Vec<u8>), Stop> {
        let data = self.memory.data(&self.store);
        let at = at as u32 as usize;
        let malformed = |what: &str| Stop::Trap(format!("malformed answer block: {}", what));
        let head = at.checked_add(5).and_then(|end| data.get(at..end)).ok_or_else(|| malformed("outside the memory"))?;
        let size = u32::from_le_bytes([head[0], head[1], head[2], head[3]]) as usize;
        if size == 0 {
            return Err(malformed("size 0"));
        }
        let payload = (at + 5).checked_add(size - 1).and_then(|end| data.get(at + 5..end)).ok_or_else(|| malformed("outside the memory"))?;
        Ok((head[4], payload.to_vec()))
    }

    fn entry(&mut self, entry: &str, request: &[u8]) -> Result<(u8, Vec<u8>), Stop> {
        let Ok(len) = i32::try_from(request.len()) else {
            return fail("the request is larger than the interface of the module allows");
        };
        let malloc = match self.instance.get_typed_func::<i32, i32>(&mut self.store, "malloc") {
            Ok(f) => f,
            Err(e) => return fail(format!("the module has no usable export malloc: {}", short(&e.to_string()))),
        };
        let call = match self.instance.get_typed_func::<(i32, i32), i32>(&mut self.store, entry) {
            Ok(f) => f,
            Err(e) => return fail(format!("the module has no usable export {}: {}", entry, short(&e.to_string()))),
        };
        let at = match malloc.call(&mut self.store, len) {
            Ok(p) => p,
            Err(e) => return Err(self.stop("malloc", &e)),
        };
        if self.memory.write(&mut self.store, at as u32 as usize, request).is_err() || (at == 0 && len != 0) {
            return Err(Stop::Trap("malloc gave no memory for the request".into()));
        }
        match call.call(&mut self.store, (at, len)) {
            Ok(p) => self.block(p),
            Err(e) => Err(self.stop(entry, &e)),
        }
        // neither the request nor the answer block is released: the instance is dropped
    }

    fn identity(&mut self) -> Result<Identity, Stop> {
        let abi = match self.instance.get_typed_func::<(), i32>(&mut self.store, "ft_abi_version") {
            Ok(f) => f,
            Err(e) => return fail(format!("the module has no usable export ft_abi_version: {}", short(&e.to_string()))),
        };
        let identity = match self.instance.get_typed_func::<(), i32>(&mut self.store, "ft_identity") {
            Ok(f) => f,
            Err(e) => return fail(format!("the module has no usable export ft_identity: {}", short(&e.to_string()))),
        };
        let abi_version = match abi.call(&mut self.store, ()) {
            Ok(v) => v,
            Err(e) => return Err(self.stop("ft_abi_version", &e)),
        };
        let at = match identity.call(&mut self.store, ()) {
            Ok(p) => p,
            Err(e) => return Err(self.stop("ft_identity", &e)),
        };
        let (status, payload) = self.block(at)?;
        if status != 0 {
            return fail(format!("ft_identity answered with status {}", status));
        }
        match String::from_utf8(payload) {
            Ok(text) => Ok(Identity { abi_version, text }),
            Err(_) => fail("the identity of the module is not UTF-8"),
        }
    }
}

impl Bundle {
    /// The bundle from its two files. Computes the SHA-256 of both and refuses a module that is not a
    /// WebAssembly binary or declares an import. Does not compile and does not run anything.
    pub fn load(module: impl Into<Cow<'static, [u8]>>, descriptor: impl Into<Cow<'static, [u8]>>) -> Result<Bundle, Error> {
        let (module, descriptor) = (module.into(), descriptor.into());
        match declared_imports(&module) {
            None => return Err(Error("the analyzer module is not a WebAssembly binary this version can read".into())),
            Some(0) => {}
            Some(n) => return Err(Error(format!("the analyzer module declares {} import(s); a module that asks its host for anything is refused", n))),
        }
        Ok(Bundle {
            module_sha256: sha256_hex(&module),
            descriptor_sha256: sha256_hex(&descriptor),
            module,
            descriptor,
            compiled: Mutex::new(None),
        })
    }

    /// The bundle built into this crate, if the build was given one (`build.rs`).
    pub fn embedded() -> Option<Result<Bundle, Error>> {
        #[cfg(flowtract_bundle)]
        {
            Some(Bundle::load(EMBEDDED_MODULE, EMBEDDED_DESCRIPTOR))
        }
        #[cfg(not(flowtract_bundle))]
        {
            None
        }
    }

    /// Lower-case hex SHA-256 of the module bytes.
    pub fn module_sha256(&self) -> &str {
        &self.module_sha256
    }

    /// Lower-case hex SHA-256 of the descriptor-set bytes.
    pub fn descriptor_sha256(&self) -> &str {
        &self.descriptor_sha256
    }

    /// The descriptor-set bytes, as they are.
    pub fn descriptor(&self) -> &[u8] {
        &self.descriptor
    }

    /// The engine settings; everything that can make an answer depend on the machine is off.
    fn config(limits: &Limits) -> Result<Config, Error> {
        let mut config = Config::new();
        // the runtime refuses a WebAssembly stack above this size, also when no asynchronous call is made
        let Some(fiber) = limits.max_wasm_stack.checked_add(1 << 20) else {
            return Err(Error("the stack limit is too large".into()));
        };
        config.async_stack_size(fiber);
        config.max_wasm_stack(limits.max_wasm_stack);
        config.consume_fuel(true);
        config.cranelift_nan_canonicalization(NAN_CANONICALIZATION);
        config.relaxed_simd_deterministic(true);
        config.wasm_relaxed_simd(false);
        // threads: the runtime is built without the feature, the proposal cannot be enabled
        config.wasm_tail_call(false);
        config.wasm_multi_memory(false);
        config.wasm_memory64(false);
        config.wasm_wide_arithmetic(false);
        config.wasm_custom_page_sizes(false);
        // a trap is reported by its code; no backtrace is collected, no debug information is made
        config.wasm_backtrace_max_frames(None);
        config.debug_info(false);
        Ok(config)
    }

    fn compiled(&self, limits: &Limits) -> Result<(Engine, Module), Error> {
        let mut slot = self.compiled.lock().map_err(|_| Error("the analyzer runtime is not usable after an earlier failure".into()))?;
        if let Some(c) = slot.as_ref().filter(|c| c.max_wasm_stack == limits.max_wasm_stack) {
            return Ok((c.engine.clone(), c.module.clone()));
        }
        let engine = Engine::new(&Self::config(limits)?).map_err(|e| Error(format!("the WebAssembly runtime refused its settings: {}", short(&e.to_string()))))?;
        let module = Module::from_binary(&engine, &self.module).map_err(|e| Error(format!("the analyzer module could not be compiled: {}", short(&e.to_string()))))?;
        if module.imports().len() != 0 {
            return Err(Error("the analyzer module has imports".into()));
        }
        *slot = Some(Compiled { max_wasm_stack: limits.max_wasm_stack, engine: engine.clone(), module: module.clone() });
        Ok((engine, module))
    }

    /// Runs `work` in a fresh instance, on a thread whose native stack has room for the WebAssembly stack.
    fn session<T: Send>(&self, limits: &Limits, work: impl FnOnce(&mut Session) -> Result<T, Stop> + Send) -> Result<Result<T, String>, Error> {
        let Some(native) = limits.max_wasm_stack.checked_add(16 << 20) else {
            return Err(Error("the stack limit is too large".into()));
        };
        let run = || -> Result<Result<T, String>, Error> {
            let (engine, module) = self.compiled(limits)?;
            let mut store = Store::new(&engine, Limiter { memory_limit: limits.memory_limit, refused: false });
            store.limiter(|l| l);
            store.set_fuel(limits.fuel).map_err(|e| Error(format!("fuel could not be set: {}", short(&e.to_string()))))?;
            // no import is provided
            let instance = match Instance::new(&mut store, &module, &[]) {
                Ok(i) => i,
                Err(e) => {
                    // the start of the instance is part of the call: a trap there (fuel) is a trap of the call
                    if let Some(t) = e.downcast_ref::<Trap>() {
                        return Ok(Err(format!("start of the instance: {}", t)));
                    }
                    let refused = if store.data().refused { " (the memory limit is below what the module needs to start)" } else { "" };
                    return Err(Error(format!("the analyzer module could not be started: {}{}", short(&e.to_string()), refused)));
                }
            };
            let Some(memory) = instance.get_memory(&mut store, "memory") else {
                return Err(Error("the analyzer module exports no memory".into()));
            };
            let mut session = Session { store, instance, memory };
            match work(&mut session) {
                Ok(v) => Ok(Ok(v)),
                Err(Stop::Trap(t)) => Ok(Err(t)),
                Err(Stop::Fail(t)) => Err(Error(t)),
            }
        };
        std::thread::scope(|scope| {
            let worker = std::thread::Builder::new().stack_size(native).spawn_scoped(scope, run);
            match worker.map(|h| h.join()) {
                Ok(Ok(r)) => r,
                Ok(Err(_)) => Err(Error("the analyzer thread did not end normally".into())),
                Err(e) => Err(Error(format!("the analyzer thread could not be started: {}", e))),
            }
        })
    }

    /// What the module says it is: `ft_abi_version` and `ft_identity`, called in one fresh instance.
    pub fn identity(&self, limits: &Limits) -> Result<Identity, Error> {
        match self.session(limits, |s| s.identity())? {
            Ok(i) => Ok(i),
            Err(trap) => Err(Error(format!("the analyzer module did not state its identity: {}", trap))),
        }
    }

    /// One call of `entry` (one of `ENTRIES`) with `request`, in a fresh instance under `limits`.
    pub fn call(&self, entry: &str, request: &[u8], limits: &Limits) -> Result<Reply, Error> {
        if !ENTRIES.contains(&entry) {
            return Err(Error(format!("{} is not an entry of the analyzer interface", entry)));
        }
        Ok(match self.session(limits, |s| s.entry(entry, request))? {
            Ok((status, payload)) => Reply::Answer { status, payload },
            Err(trap) => Reply::Trap(trap),
        })
    }
}
