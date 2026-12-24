//! Runs the analyzer bundle of Flowtract: the analyzer module, a WebAssembly module without imports
//! (`analyzer/README.md` is the authority on its interface), and the descriptor set that goes with it.
//!
//! **The module is compiled to machine code when the executable is built, not when it starts.** The build
//! script of this crate (`build.rs`) compiles the module with the pinned runtime for the target of the build
//! and the crate embeds the compiled code; at run time that embedded code is loaded
//! (`wasmtime::Module::deserialize`) and run. The WebAssembly bytes themselves are not in the executable.
//!
//! This crate is transport. It starts the compiled module under the pinned WebAssembly runtime, hands request
//! bytes to one of its entries and gives back the status byte and the payload of the answer block. It never
//! looks inside a request or a payload and judges nothing: what a status means, whether the bundle is the
//! pinned one, whether the limits are the pinned ones and what a trap means for the run are decided by the
//! definitions of the formal specification, which get all of it reported.
//!
//! What it guarantees by construction:
//! * **the only compiled code that is ever loaded is the code this crate's own build embedded**
//!   (`EMBEDDED_CODE`, a constant of the executable). No function of this crate takes compiled code from a
//!   caller, a file, the environment or the network; nothing is written to disk and there is no cache. Loading
//!   compiled code is `unsafe` in the runtime because the runtime trusts it: the one `unsafe` call of this
//!   crate is given that constant and nothing else;
//! * the product is built without the feature `compile` of this crate: its executables contain no WebAssembly
//!   compiler, so they cannot compile a module at run time at all. `Bundle::load`, which compiles a module
//!   given as bytes, exists only with that feature. No package of the workspace switches the feature on (the
//!   tests that need it are a package outside the workspace, `crates/flowtract-analyzer-compile-tests`), so
//!   that no build of the workspace, `cargo test` included, puts the compiler into the executables; that the
//!   executables which are checked contain no compiler is looked at by `scripts/check_no_compiler.py` (a
//!   search for names of the compiler in the file, not a proof);
//! * the module the code was compiled from is identified by its SHA-256, computed by the build script from
//!   the very bytes it compiled and carried as a constant (`Bundle::module_sha256`); it is not recomputed at
//!   run time, because the module is not there. The descriptor set is embedded as it is, and its SHA-256 is
//!   computed at run time;
//! * the compiled code uses no CPU feature beyond the base instruction set of the architecture: it was
//!   compiled for an explicit target, without looking at the processor of the build machine. This is not only
//!   declared: the compiler records its settings in the code it makes, the build script fails unless every
//!   setting of the architecture is recorded as off, and this crate reads the record of the embedded code
//!   again before it hands the code to the runtime (`inspect::fault`) and reports what it read
//!   (`Bundle::compiled_as`). In addition the engine that loads the code is told that the processor has no
//!   optional feature, so the runtime itself refuses code recorded as using one. (Left to itself the runtime
//!   would accept, without asking the processor, the AArch64 settings `sign_return_address`,
//!   `sign_return_address_all`, `sign_return_address_with_bkey` and `use_bti`; the build script does not
//!   switch them on, and the check of this crate refuses them like any other setting that is on.) The record
//!   is what the compiler wrote about the code, not a property read from the instructions;
//! * the runtime refuses to load the code (`Error`) if it was compiled by a runtime of another **major**
//!   version (the code records `51` for 51.0.1, and that is all the runtime compares), for another
//!   architecture or operating system, or under other settings of fuel, of the WebAssembly proposals or of
//!   the memory layout than the engine that loads it (the settings both sides share are one file,
//!   `engine.rs`). That compiler and loader are the same exact release 51.0.1 is not checked at run time: it
//!   rests on the two exact requirements of `Cargo.toml`, on `Cargo.lock` and on the build script, which
//!   refuses requirements that differ;
//! * a module that declares an import is refused, and the module is instantiated with an empty import list,
//!   so it has no clock, no environment, no file and no network; this crate links no WASI;
//! * every call runs in a fresh instance, which is dropped afterwards: no state of an earlier call, and no
//!   state of a trapped instance, reaches a later answer;
//! * the limits handed over by the caller are applied to every call: the WebAssembly stack
//!   (`Config::max_wasm_stack`), the linear memory (a `ResourceLimiter` on the store) and the amount of
//!   computation (fuel; machine-independent, unlike a time limit);
//! * the bit pattern of a NaN is canonical (a setting of the compiler, applied by `build.rs`; the runtime does
//!   not compare it when code is loaded, so the build script and this crate read it from the record of the
//!   compiler in the code and refuse code recorded otherwise), relaxed SIMD and threads are off: the answer
//!   does not depend on the CPU or on scheduling;
//! * a trap, exhausted fuel, a refused memory growth and a malformed answer block are values (`Reply::Trap`),
//!   setup failures are `Err`; nothing here panics on what a module does.
//!
//! Trust boundary: the WebAssembly runtime; its compiler, which ran **at build time** and whose output is
//! native code the executable trusts as it trusts its own; the build that ran it (that the embedded code is
//! the compilation of the module whose SHA-256 is carried rests on the build script, not on a check at run
//! time: the runtime does not verify that compiled code belongs to a module, and the bytes of the code are
//! not hashed at run time — `precompiled` gives the SHA-256 the build computed, which `flowtract build-record`
//! prints, and no expected value per target is pinned in the repository); and the module itself. That the module is the reviewed one is not established
//! here: the SHA-256 the build computed is reported.

// A build without a bundle contains no machine code: what only loads and runs it is then unused.
#![cfg_attr(not(flowtract_bundle), allow(unused, unreachable_code))]

use std::borrow::Cow;
use std::sync::Mutex;

use flowtract_core::read::sha256_hex;
use wasmtime::{Config, Engine, Instance, Memory, Module, ResourceLimiter, Store, Trap};

mod engine;
mod inspect;

pub use inspect::{Record, Setting};

/// The runtime, as the shell reports it.
pub const RUNTIME_NAME: &str = "wasmtime";
/// The exact version of the runtime crate (read from the dependency line of `Cargo.toml` by `build.rs`).
pub const RUNTIME_VERSION: &str = env!("FLOWTRACT_WASMTIME_VERSION");
/// Facts of this crate that the shell reports next to the limits.
pub const FRESH_INSTANCE_PER_CALL: bool = true;
pub use engine::NAN_CANONICALIZATION;
/// How the machine code that runs was made, as the shell reports it: compiled when the executable was built
/// and embedded in it. This crate has no other way to run the bundle of the product.
pub const MACHINE_CODE: &str = "precompiled-embedded";
/// The architecture this crate is compiled for, which is the one the embedded code was compiled for (the
/// build script compiles for the target of the crate, and the runtime refuses code of another architecture).
pub const ARCHITECTURE: &str = std::env::consts::ARCH;

/// The target this crate is built for (the Rust target triple of the build).
pub const TARGET: &str = env!("FLOWTRACT_ANALYZER_TARGET");

/// The entries of the module that take request bytes (`analyzer/README.md`, ABI version 2).
pub const ENTRIES: [&str; 3] = ["ft_analyze", "ft_extract_table_names", "ft_parse_script"];

/// The machine code `build.rs` compiled from the analyzer module. The only compiled code this crate loads.
#[cfg(flowtract_bundle)]
static EMBEDDED_CODE: &[u8] = include_bytes!(env!("FLOWTRACT_ANALYZER_CODE_FILE"));
#[cfg(flowtract_bundle)]
static EMBEDDED_DESCRIPTOR: &[u8] = include_bytes!(env!("FLOWTRACT_ANALYZER_DESCRIPTOR_FILE"));

/// What the build recorded about the embedded machine code.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Precompiled {
    /// Lower-case hex SHA-256 of the WebAssembly module the code was compiled from.
    pub module_sha256: &'static str,
    /// The size of that module in bytes.
    pub module_bytes: &'static str,
    /// Lower-case hex SHA-256 of the compiled code, as the build script wrote it (not recomputed at run time).
    pub code_sha256: &'static str,
    /// The size of the compiled code in bytes.
    pub code_bytes: usize,
    /// The target the code was compiled for (the Rust target triple of the build).
    pub target: &'static str,
    /// The architecture of that target.
    pub architecture: &'static str,
}

/// The record of the build about the embedded machine code, if the build was given a bundle.
pub fn precompiled() -> Option<Precompiled> {
    #[cfg(flowtract_bundle)]
    {
        Some(Precompiled {
            module_sha256: env!("FLOWTRACT_ANALYZER_MODULE_SHA256"),
            module_bytes: env!("FLOWTRACT_ANALYZER_MODULE_BYTES"),
            code_sha256: env!("FLOWTRACT_ANALYZER_CODE_SHA256"),
            code_bytes: EMBEDDED_CODE.len(),
            target: env!("FLOWTRACT_ANALYZER_CODE_TARGET"),
            architecture: env!("FLOWTRACT_ANALYZER_CODE_ARCHITECTURE"),
        })
    }
    #[cfg(not(flowtract_bundle))]
    {
        None
    }
}

/// Lower-case hex SHA-256 of the embedded machine code, **computed now** from the bytes in this executable
/// (`Precompiled::code_sha256` is the value the build script computed when it wrote them); `None` in a build
/// without a bundle. Not computed by any operation that runs the analyzer: for the record of the build only.
pub fn embedded_code_sha256() -> Option<String> {
    #[cfg(flowtract_bundle)]
    {
        Some(sha256_hex(EMBEDDED_CODE))
    }
    #[cfg(not(flowtract_bundle))]
    {
        None
    }
}

/// What the compiler recorded in the embedded machine code (`inspect`), read from the code now; `None` in a
/// build without a bundle, `Some(None)` if the record cannot be read.
pub fn embedded_record() -> Option<Option<Record>> {
    #[cfg(flowtract_bundle)]
    {
        Some(inspect::record(EMBEDDED_CODE))
    }
    #[cfg(not(flowtract_bundle))]
    {
        None
    }
}

/// What the compiler recorded in compiled code, or `None` if the bytes are not compiled code in the layout of
/// the pinned runtime. Reads the bytes; loads and runs nothing.
pub fn record_of(code: &[u8]) -> Option<Record> {
    inspect::record(code)
}

/// Why this crate would not load compiled code with this record, if it would not (`inspect::fault` with the
/// pinned version of the runtime and `NAN_CANONICALIZATION`): the check it makes on the embedded code, in
/// addition to those of the runtime.
pub fn record_fault(record: &Record) -> Option<String> {
    inspect::fault(record, RUNTIME_VERSION, NAN_CANONICALIZATION)
}

/// How the machine code of a bundle was compiled, as far as the shell reports it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledAs {
    /// Whether the bit pattern of every NaN is made canonical.
    pub nan_canonicalization: bool,
    /// The settings of the architecture that are on: the CPU features beyond the base instruction set that
    /// the code may use.
    pub cpu_features: Vec<String>,
}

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

/// Where the machine code of a bundle comes from.
enum Code {
    /// The code `build.rs` compiled and this crate embeds.
    #[cfg(flowtract_bundle)]
    Embedded,
    /// A module given as bytes, compiled at the first use (tests only).
    #[cfg(feature = "compile")]
    Module(Cow<'static, [u8]>),
}

/// The analyzer module (as machine code) and its descriptor set, with their SHA-256.
pub struct Bundle {
    code: Code,
    descriptor: Cow<'static, [u8]>,
    module_sha256: String,
    descriptor_sha256: String,
    /// The module ready to run under one stack limit; made at the first use, in memory only.
    compiled: Mutex<Option<Compiled>>,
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
    /// A bundle from a module given as bytes, compiled to machine code at the first use, for this processor.
    /// **Not part of the product** (the feature `compile` is for the tests outside the workspace): the product runs
    /// only the embedded code (`Bundle::embedded`). Computes the SHA-256 of both and refuses a module that is
    /// not a WebAssembly binary or declares an import. Does not compile and does not run anything.
    #[cfg(feature = "compile")]
    pub fn load(module: impl Into<Cow<'static, [u8]>>, descriptor: impl Into<Cow<'static, [u8]>>) -> Result<Bundle, Error> {
        let (module, descriptor) = (module.into(), descriptor.into());
        match inspect::declared_imports(&module) {
            None => return Err(Error("the analyzer module is not a WebAssembly binary this version can read".into())),
            Some(0) => {}
            Some(n) => return Err(Error(format!("the analyzer module declares {} import(s); a module that asks its host for anything is refused", n))),
        }
        Ok(Bundle {
            module_sha256: sha256_hex(&module),
            descriptor_sha256: sha256_hex(&descriptor),
            code: Code::Module(module),
            descriptor,
            compiled: Mutex::new(None),
        })
    }

    /// The bundle built into this crate, if the build was given one (`build.rs`): the machine code the build
    /// compiled from the analyzer module, and the descriptor set. Loads and runs nothing yet.
    pub fn embedded() -> Option<Bundle> {
        #[cfg(flowtract_bundle)]
        {
            Some(Bundle {
                module_sha256: env!("FLOWTRACT_ANALYZER_MODULE_SHA256").to_string(),
                descriptor_sha256: sha256_hex(EMBEDDED_DESCRIPTOR),
                code: Code::Embedded,
                descriptor: Cow::Borrowed(EMBEDDED_DESCRIPTOR),
                compiled: Mutex::new(None),
            })
        }
        #[cfg(not(flowtract_bundle))]
        {
            None
        }
    }

    /// Lower-case hex SHA-256 of the bytes of the analyzer module. For the embedded bundle: the value the
    /// build script computed from the bytes it compiled (the module itself is not in the executable).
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

    /// How the machine code of this bundle was compiled. For the embedded bundle the answer is **read from the
    /// record the compiler wrote into the embedded code**, not taken from a constant of this crate; a record
    /// that cannot be read, or that names no setting for NaN canonicalization, is an error. (For a module
    /// given as bytes, which only the tests outside the product have: what `compiled_now` sets.)
    pub fn compiled_as(&self) -> Result<CompiledAs, Error> {
        match self.code {
            #[cfg(flowtract_bundle)]
            Code::Embedded => {
                let unreadable = || Error("the record of the compiler in the machine code built into this program cannot be read".into());
                let record = inspect::record(EMBEDDED_CODE).ok_or_else(unreadable)?;
                Ok(CompiledAs { nan_canonicalization: record.nan_canonicalization().ok_or_else(unreadable)?, cpu_features: record.cpu_features() })
            }
            #[cfg(feature = "compile")]
            Code::Module(_) => Ok(CompiledAs { nan_canonicalization: NAN_CANONICALIZATION, cpu_features: Vec::new() }),
        }
    }

    /// The settings of an engine that runs code under `limits`.
    fn config(limits: &Limits) -> Result<Config, Error> {
        let mut config = Config::new();
        engine::shared(&mut config);
        // the runtime refuses a WebAssembly stack above this size, also when no asynchronous call is made
        let Some(fiber) = limits.max_wasm_stack.checked_add(1 << 20) else {
            return Err(Error("the stack limit is too large".into()));
        };
        config.async_stack_size(fiber);
        config.max_wasm_stack(limits.max_wasm_stack);
        Ok(config)
    }

    /// The engine and the module of the embedded machine code.
    #[cfg(flowtract_bundle)]
    fn embedded_code(limits: &Limits) -> Result<(Engine, Module), Error> {
        // Before the runtime is given the code: what the compiler recorded in it must be what the product runs
        // (the major version of the pinned runtime, NaN canonicalization on, every setting of the architecture
        // off). The build script made the same check on the same bytes; the runtime compares neither the NaN
        // setting nor, on AArch64, every setting of the architecture.
        let cannot = |why: &str| Error(format!("the machine code of the analyzer module built into this program cannot be loaded: {}", why));
        let record = inspect::record(EMBEDDED_CODE).ok_or_else(|| cannot("the record of the compiler in it cannot be read"))?;
        if let Some(fault) = inspect::fault(&record, RUNTIME_VERSION, NAN_CANONICALIZATION) {
            return Err(cannot(&fault));
        }
        let mut config = Self::config(limits)?;
        // also in a build with the feature `compile`, the engine of the embedded code has no compiler
        #[cfg(feature = "compile")]
        config.enable_compiler(false);
        // SAFETY: the function answers that the processor has no optional feature. That is never a claim that
        // an instruction is available; it makes the runtime refuse code that was compiled to use one.
        unsafe { config.detect_host_feature(engine::no_optional_cpu_feature) };
        let engine = Engine::new(&config).map_err(|e| Error(format!("the WebAssembly runtime refused its settings: {}", short(&e.to_string()))))?;
        // SAFETY: `Module::deserialize` trusts its input to be the unmodified output of the compiler of this
        // version of the runtime. `EMBEDDED_CODE` is exactly that: the bytes `Engine::precompile_module`
        // returned in the build script of this crate (build.rs), embedded by `include_bytes!`. It is a
        // constant of the executable; no caller, file, environment variable or network supplies it.
        let module = unsafe { Module::deserialize(&engine, EMBEDDED_CODE) }
            .map_err(|e| Error(format!("the machine code of the analyzer module built into this program cannot be loaded: {}", short(&format!("{:#}", e)))))?;
        Ok((engine, module))
    }

    /// A module given as bytes, compiled now, for this processor (tests only).
    #[cfg(feature = "compile")]
    fn compiled_now(module: &[u8], limits: &Limits) -> Result<(Engine, Module), Error> {
        let mut config = Self::config(limits)?;
        config.cranelift_nan_canonicalization(NAN_CANONICALIZATION);
        config.debug_info(false);
        let engine = Engine::new(&config).map_err(|e| Error(format!("the WebAssembly runtime refused its settings: {}", short(&e.to_string()))))?;
        let module = Module::from_binary(&engine, module).map_err(|e| Error(format!("the analyzer module could not be compiled: {}", short(&e.to_string()))))?;
        Ok((engine, module))
    }

    fn compiled(&self, limits: &Limits) -> Result<(Engine, Module), Error> {
        let mut slot = self.compiled.lock().map_err(|_| Error("the analyzer runtime is not usable after an earlier failure".into()))?;
        if let Some(c) = slot.as_ref().filter(|c| c.max_wasm_stack == limits.max_wasm_stack) {
            return Ok((c.engine.clone(), c.module.clone()));
        }
        // (in a build with neither a bundle nor the feature `compile` there is no bundle and no arm)
        let (engine, module): (Engine, Module) = match self.code {
            #[cfg(flowtract_bundle)]
            Code::Embedded => Self::embedded_code(limits)?,
            #[cfg(feature = "compile")]
            Code::Module(ref bytes) => Self::compiled_now(bytes, limits)?,
        };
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
