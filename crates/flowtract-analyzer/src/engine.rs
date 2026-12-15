//! The settings of the WebAssembly engine that the code which compiles the analyzer module and the code which
//! runs the compiled module must share. This one file is part of both: the build script of the crate
//! (`build.rs`, which compiles the module to machine code when the executable is built) and the crate itself
//! (which runs that machine code).
//!
//! What the runtime compares when compiled code is loaded (`wasmtime::Module::deserialize`,
//! `wasmtime::engine::serialization::check_compatible` of the pinned version): the **major** version of the
//! runtime (the code records `51` for 51.0.1), the architecture and the operating system the code was compiled
//! for, the settings below that change the code (fuel and its costs, the WebAssembly proposals, the memory
//! layout), and that the processor has every CPU feature the code was compiled to use — except the AArch64
//! settings `sign_return_address`, `sign_return_address_all`, `sign_return_address_with_bkey` and `use_bti`,
//! which it accepts without asking. What it does not compare: `NAN_CANONICALIZATION` (the runtime lists it
//! among the settings that need not agree) and the bytes of the machine code themselves. What the runtime
//! leaves open about the record of the compiler is checked by `inspect::fault`, at build time and again
//! before the code is loaded.

use wasmtime::Config;

/// Whether the compiled code makes the bit pattern of every NaN canonical. A setting of the compiler: it is
/// applied by `build.rs`, which then reads it back from the record of the compiler in the code and fails
/// the build if it is not there; the crate reads the same record again when it loads the code.
pub const NAN_CANONICALIZATION: bool = true;

// The CPU features, beyond the base instruction set of the architecture, that the compiled code may use: none.
// `build.rs` names the target explicitly, which switches off the detection of the features of the build
// machine, and enables no feature; `inspect::fault` refuses code whose record names a setting of the
// architecture that is on; and the engine that loads the code is told that the processor has no optional
// feature (`no_optional_cpu_feature`), so that the runtime refuses such code too.
//
// What the executable then requires of the processor is what the Rust target itself requires: on x86-64 the
// base instruction set with SSE2, on AArch64 the base ARMv8-A instruction set.

/// The answer of the loading engine to "does the processor have this feature": no, for every feature.
pub fn no_optional_cpu_feature(_feature: &str) -> Option<bool> {
    Some(false)
}

/// The settings both sides apply. Everything that can make an answer depend on the machine is off.
pub fn shared(config: &mut Config) {
    config.consume_fuel(true);
    config.relaxed_simd_deterministic(true);
    config.wasm_relaxed_simd(false);
    // threads: the runtime is built without the feature, the proposal cannot be enabled
    config.wasm_tail_call(false);
    config.wasm_multi_memory(false);
    config.wasm_memory64(false);
    config.wasm_wide_arithmetic(false);
    config.wasm_custom_page_sizes(false);
    // a trap is reported by its code; no backtrace is collected, so the table that maps machine code back to
    // positions in the module is not made (it would be a tenth of the compiled code)
    config.wasm_backtrace_max_frames(None);
    config.generate_address_map(false);
}
