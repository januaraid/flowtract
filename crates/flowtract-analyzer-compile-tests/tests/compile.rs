//! The tests of `flowtract-analyzer` that need a WebAssembly compiler at run time. See `Cargo.toml` of this
//! package for why they are a package of their own outside the workspace.
//!
//! * the transport of the crate on a module written by hand (`Bundle::load`, feature `compile`): any status
//!   byte arrives, limits become traps, nothing panics, a module with an import is refused;
//! * the embedded machine code (compiled at build time for the base instruction set) against a compilation of
//!   the same module at run time for the processor of this machine: same identity, same answers, byte for
//!   byte (needs a build with `FLOWTRACT_ANALYZER_BUNDLE`; prints that it was skipped otherwise);
//! * what the runtime itself refuses to load, and what the check of the crate adds to it (the record of the
//!   compiler in compiled code: `flowtract_analyzer::Record`).

use std::path::Path;

use flowtract_analyzer::{Bundle, Limits, Reply};
use flowtract_core::read::sha256_hex;

const LIMITS: Limits = Limits { max_wasm_stack: 8 << 20, memory_limit: 1 << 30, fuel: 10_000_000_000 };

fn skipped(test: &str) {
    // written past the capture of the test framework, so that a run without a bundle shows it
    let _ = std::io::Write::write_all(
        &mut std::io::stderr(),
        format!("SKIPPED {}: this build contains no analyzer bundle (FLOWTRACT_ANALYZER_BUNDLE was not set at build time)\n", test).as_bytes(),
    );
}

fn answer(b: &Bundle, entry: &str, request: &[u8]) -> (u8, Vec<u8>) {
    match b.call(entry, request, &LIMITS).unwrap() {
        Reply::Answer { status, payload } => (status, payload),
        Reply::Trap(t) => panic!("trap: {}", t),
    }
}

#[test]
fn a_module_with_an_import_is_refused() {
    // header, then an import section with one import: "a" "b", function of type 0
    let with_import = b"\0asm\x01\0\0\0\x01\x04\x01\x60\0\0\x02\x07\x01\x01a\x01b\0\0";
    let e = Bundle::load(with_import.to_vec(), Vec::new()).err().unwrap();
    assert!(e.0.contains("import"), "{}", e);
    assert!(Bundle::load(b"not a module".to_vec(), Vec::new()).is_err());
    assert!(Bundle::load(b"\0asm\x01\0\0\0\x02\x7f".to_vec(), Vec::new()).is_err(), "a section longer than the file");
    // an empty module loads (nothing is run by load) and cannot state an identity
    let empty = Bundle::load(b"\0asm\x01\0\0\0".to_vec(), b"x".to_vec()).unwrap();
    assert_eq!(empty.descriptor_sha256(), sha256_hex(b"x"));
    assert!(empty.identity(&LIMITS).is_err());
    assert!(empty.call("ft_analyze", b"", &LIMITS).is_err());
}


/// The embedded machine code (compiled when this test program was built, for the base instruction set of the
/// architecture) and a compilation of the same module at run time (for the processor of this machine, as the
/// product did before the code was compiled at build time) give the same identity and the same answers.
///
/// The module is read from the directory `FLOWTRACT_ANALYZER_BUNDLE` named when this test program was built
/// (the directory the embedded code was compiled from); that it is the same module is asserted by its SHA-256.
#[test]
fn the_embedded_code_answers_as_a_compilation_at_run_time() {
    let Some(embedded) = Bundle::embedded() else {
        skipped("the_embedded_code_answers_as_a_compilation_at_run_time");
        return;
    };
    let dir = Path::new(option_env!("FLOWTRACT_ANALYZER_BUNDLE").expect("a build with a bundle was given FLOWTRACT_ANALYZER_BUNDLE"));
    let module = std::fs::read(dir.join("flowtract_analyzer.wasm")).unwrap();
    let descriptor = std::fs::read(dir.join("flowtract_analyzer.desc")).unwrap();
    let at_run_time = Bundle::load(module, descriptor).unwrap();
    // the SHA-256 the build recorded is the one of the module file
    assert_eq!(embedded.module_sha256(), at_run_time.module_sha256());
    assert_eq!(embedded.descriptor_sha256(), at_run_time.descriptor_sha256());
    assert_eq!(embedded.identity(&LIMITS).unwrap(), at_run_time.identity(&LIMITS).unwrap());
    let requests: [(&str, &[u8]); 5] = [
        ("ft_analyze", include_bytes!("../../flowtract-analyzer/tests/data/a01_select_columns.request.pb")),
        ("ft_analyze", include_bytes!("../../flowtract-analyzer/tests/data/r01_unknown_column.request.pb")),
        ("ft_analyze", include_bytes!("../../flowtract-analyzer/tests/data/i04_garbage.request.pb")),
        ("ft_analyze", include_bytes!("../../flowtract-analyzer/tests/data/n01_sum_300_terms.request.pb")),
        ("ft_extract_table_names", include_bytes!("../../flowtract-analyzer/tests/data/t01_join.request.pb")),
    ];
    for (entry, request) in requests {
        assert_eq!(answer(&embedded, entry, request), answer(&at_run_time, entry, request), "{}", entry);
    }
    // a limit becomes the same trap text on both
    let small = Limits { max_wasm_stack: 256 << 10, ..LIMITS };
    let request = include_bytes!("../../flowtract-analyzer/tests/data/n01_sum_300_terms.request.pb");
    assert_eq!(embedded.call("ft_analyze", request, &small).unwrap(), at_run_time.call("ft_analyze", request, &small).unwrap());
}

/// What the runtime does when compiled code is loaded by an engine set up as the crate sets up the engine of
/// the embedded code (the shared settings, and "the processor has no optional feature"). Asked of the runtime
/// itself, with code this test compiles from the small module; the crate has no function that takes code.
///
/// * code compiled for an explicit target, as `build.rs` compiles, is loaded;
/// * on x86-64, code compiled for the processor of this machine (the default of the runtime, which looks at
///   the processor) is refused: it was compiled to use optional features. (On AArch64 the runtime detects
///   nothing that changes the code on the supported systems, so there is nothing to refuse.)
/// * code compiled without fuel accounting is refused.
#[test]
fn the_loading_engine_refuses_code_that_is_not_compiled_as_the_build_compiles() {
    #[allow(dead_code)]
    #[path = "../../flowtract-analyzer/src/engine.rs"]
    mod engine;
    use wasmtime::{Config, Engine, Module};
    let loading = {
        let mut config = Config::new();
        engine::shared(&mut config);
        config.enable_compiler(false);
        // SAFETY: answers "no" for every feature, which only makes the runtime refuse more
        unsafe { config.detect_host_feature(engine::no_optional_cpu_feature) };
        Engine::new(&config).unwrap()
    };
    let compile = |change: &dyn Fn(&mut Config)| {
        let mut config = Config::new();
        engine::shared(&mut config);
        config.cranelift_nan_canonicalization(engine::NAN_CANONICALIZATION);
        change(&mut config);
        Engine::new(&config).unwrap().precompile_module(&small_module()).unwrap()
    };
    // SAFETY (all three): the bytes are the output of `precompile_module` of this same runtime, a moment ago
    let load = |code: &[u8]| unsafe { Module::deserialize(&loading, code) }.map(|_| ()).map_err(|e| format!("{:#}", e));
    // the target the build script compiled for (known to a build with a bundle only)
    let Some(record) = flowtract_analyzer::precompiled() else {
        skipped("the_loading_engine_refuses_code_that_is_not_compiled_as_the_build_compiles");
        return;
    };
    let target = record.target;
    assert_eq!(load(&compile(&|c| { c.target(target).unwrap(); })), Ok(()), "compiled for the explicit target {}", target);
    #[cfg(target_arch = "x86_64")]
    {
        let refused = load(&compile(&|_| {})).expect_err("code compiled for the processor of this machine");
        assert!(refused.contains("has_"), "{}", refused);
    }
    let refused = load(&compile(&|c| { c.target(target).unwrap(); c.consume_fuel(false); })).expect_err("code compiled without fuel");
    assert!(refused.contains("fuel"), "{}", refused);
}


/// The record the compiler writes into compiled code is read as the crate reads it, and it follows the
/// settings: NaN canonicalization as it was set, and on x86-64 the CPU features of this machine when the code
/// is compiled for the processor of this machine (the default of the runtime), none when it is compiled for
/// an explicit target. This is the positive control of the check `the_record_of_the_compiler_in_the_embedded_code`
/// of the crate: a record that says "off" is read from code that could have said "on".
#[test]
fn the_record_of_the_compiler_follows_the_settings() {
    use wasmtime::{Config, Engine};
    let compile = |change: &dyn Fn(&mut Config)| {
        let mut config = Config::new();
        change(&mut config);
        Engine::new(&config).unwrap().precompile_module(&small_module()).unwrap()
    };
    let read = |code: &[u8]| flowtract_analyzer::record_of(code).expect("a readable record");
    let host = target_of_this_machine();
    for nan in [true, false] {
        let record = read(&compile(&|c| { c.target(&host).unwrap(); c.cranelift_nan_canonicalization(nan); }));
        assert_eq!(record.nan_canonicalization(), Some(nan));
        assert_eq!(record.cpu_features(), Vec::<String>::new(), "explicit target");
        assert_eq!(record.runtime_version, flowtract_analyzer::RUNTIME_VERSION.split('.').next().unwrap());
        assert!(!record.architecture.is_empty());
    }
    #[cfg(target_arch = "x86_64")]
    {
        // every x86-64 machine these tests run on has at least SSE3; the runtime looks at the processor
        let record = read(&compile(&|_| {}));
        assert!(record.cpu_features().iter().any(|f| f == "has_sse3"), "{:?}", record.cpu_features());
    }
    // bytes that are not compiled code have no record
    assert_eq!(flowtract_analyzer::record_of(b"not compiled code"), None);
    assert_eq!(flowtract_analyzer::record_of(&small_module()), None);
}

/// The target triple of the machine the tests run on, as the build of the crate names it (a build with a
/// bundle), or by the system for the three supported ones.
fn target_of_this_machine() -> String {
    if let Some(record) = flowtract_analyzer::precompiled() {
        return record.target.to_string();
    }
    let system = if cfg!(windows) {
        "pc-windows-msvc"
    } else if cfg!(target_os = "macos") {
        "apple-darwin"
    } else {
        "unknown-linux-gnu"
    };
    format!("{}-{}", std::env::consts::ARCH, system)
}

/// What the check of the crate adds to the checks of the runtime, on real compiled code: code compiled
/// without NaN canonicalization is loaded by the runtime (it does not compare that setting) and is refused
/// by the crate's reading of the record.
#[test]
fn the_check_of_the_record_refuses_what_the_runtime_accepts() {
    #[allow(dead_code)]
    #[path = "../../flowtract-analyzer/src/engine.rs"]
    mod engine;
    use wasmtime::{Config, Engine, Module};
    let host = target_of_this_machine();
    let compile = |nan: bool| {
        let mut config = Config::new();
        config.target(&host).unwrap();
        engine::shared(&mut config);
        config.cranelift_nan_canonicalization(nan);
        Engine::new(&config).unwrap().precompile_module(&small_module()).unwrap()
    };
    let loading = {
        let mut config = Config::new();
        engine::shared(&mut config);
        config.enable_compiler(false);
        // SAFETY: answers "no" for every feature, which only makes the runtime refuse more
        unsafe { config.detect_host_feature(engine::no_optional_cpu_feature) };
        Engine::new(&config).unwrap()
    };
    for nan in [true, false] {
        let code = compile(nan);
        // SAFETY: the bytes are the output of `precompile_module` of this same runtime, a moment ago
        assert!(unsafe { Module::deserialize(&loading, &code) }.is_ok(), "the runtime loads code compiled with NaN canonicalization {}", nan);
        let fault = flowtract_analyzer::record_fault(&flowtract_analyzer::record_of(&code).unwrap());
        assert_eq!(fault.is_none(), nan, "{:?}", fault);
    }
}

/// A module written by hand for these tests (no bundle needed): one page of memory with an answer block
/// `status 7, "ok"` at 256; `malloc` answers 16; `ft_analyze(ptr, len)` behaves by `len`: 0 the block,
/// 1 grows the memory by ten pages and executes `unreachable` if that is refused, 2 a block that leaves the
/// memory, 3 a block of size 0, 4 never ends, anything else recurses without end.
fn small_module() -> Vec<u8> {
    fn section(id: u8, body: &[u8]) -> Vec<u8> {
        assert!(body.len() < 128);
        [&[id, body.len() as u8], body].concat()
    }
    fn body(code: &[u8]) -> Vec<u8> {
        assert!(code.len() < 127);
        [&[code.len() as u8 + 1, 0], code].concat()
    }
    let analyze: &[u8] = &[
        0x20, 0x01, 0x45, 0x04, 0x40, 0x41, 0x80, 0x02, 0x0f, 0x0b, // len == 0: 256
        0x20, 0x01, 0x41, 0x01, 0x46, 0x04, 0x40, 0x41, 0x0a, 0x40, 0x00, 0x41, 0x7f, 0x46, 0x04, 0x40, 0x00, 0x0b, 0x41, 0x80, 0x02, 0x0f, 0x0b,
        0x20, 0x01, 0x41, 0x02, 0x46, 0x04, 0x40, 0x41, 0xfe, 0xff, 0x03, 0x0f, 0x0b, // len == 2: 65534
        0x20, 0x01, 0x41, 0x03, 0x46, 0x04, 0x40, 0x41, 0x80, 0x04, 0x0f, 0x0b, // len == 3: 512
        0x20, 0x01, 0x41, 0x04, 0x46, 0x04, 0x40, 0x03, 0x40, 0x0c, 0x00, 0x0b, 0x0b, // len == 4: loop
        0x20, 0x00, 0x20, 0x01, 0x10, 0x01, 0x0b, // call itself
    ];
    let code = [&[2u8][..], &body(&[0x41, 0x10, 0x0b]), &body(analyze)].concat();
    [
        b"\0asm\x01\0\0\0".to_vec(),
        section(1, &[2, 0x60, 1, 0x7f, 1, 0x7f, 0x60, 2, 0x7f, 0x7f, 1, 0x7f]),
        section(3, &[2, 0, 1]),
        section(5, &[1, 0, 1]),
        section(7, &[&[3u8, 6][..], b"memory", &[2, 0, 6], b"malloc", &[0, 0, 10], b"ft_analyze", &[0, 1]].concat()),
        section(10, &code),
        section(11, &[1, 0, 0x41, 0x80, 0x02, 0x0b, 7, 3, 0, 0, 0, 7, b'o', b'k']),
    ]
    .concat()
}

#[test]
fn what_a_module_does_is_a_value_never_a_panic() {
    let b = Bundle::load(small_module(), Vec::new()).unwrap();
    let limits = Limits { max_wasm_stack: 1 << 20, memory_limit: 4 * 65536, fuel: 1_000_000 };
    let call = |len: usize, limits: &Limits| b.call("ft_analyze", &vec![0u8; len], limits).unwrap();
    let trap = |len: usize, limits: &Limits| match call(len, limits) {
        Reply::Trap(t) => t,
        Reply::Answer { status, .. } => panic!("an answer with status {}", status),
    };
    // any status byte is passed on as it is
    assert_eq!(call(0, &limits), Reply::Answer { status: 7, payload: b"ok".to_vec() });
    // a refused growth of the memory, and the same request under a limit that allows it
    let refused = trap(1, &limits);
    assert!(refused.contains("unreachable") && refused.contains("refused"), "{}", refused);
    assert_eq!(call(1, &Limits { memory_limit: 11 * 65536, ..limits }), Reply::Answer { status: 7, payload: b"ok".to_vec() });
    assert!(trap(2, &limits).contains("malformed answer block"));
    assert!(trap(3, &limits).contains("malformed answer block"));
    assert!(trap(4, &limits).contains("fuel"));
    let deep = trap(5, &Limits { fuel: u64::MAX, ..limits });
    assert!(deep.contains("stack"), "{}", deep);
    // the same text on every run: nothing of the machine is in it
    assert_eq!(deep, trap(5, &Limits { fuel: u64::MAX, ..limits }));
    // the module has no identity entries, and no other export can be called
    assert!(b.identity(&limits).is_err());
    assert!(b.call("ft_extract_table_names", b"", &limits).is_err());
    assert!(b.call("memory", b"", &limits).is_err());
}
