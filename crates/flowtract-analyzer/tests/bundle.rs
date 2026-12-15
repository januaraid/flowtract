//! The trust boundary of this crate: bytes go into the module and come back unchanged, limits become traps,
//! nothing panics. What an answer means is not a matter of these tests.
//!
//! The requests in `tests/data` are copies of requests of the analyzer self-test (written by
//! `analyzer/selftest/make_requests.py` from `analyzer/selftest/selftest.json`: fictional schema, the settings
//! of the self-test, not of the product). The expected SHA-256 values are those of
//! `analyzer/selftest/expected-*.tsv`.
//!
//! Tests that run the analyzer module need a build with a bundle (`FLOWTRACT_ANALYZER_BUNDLE` at build time);
//! without one they print that they were skipped. They run the machine code the build script compiled and the
//! crate embeds, which is what the product runs.
//!
//! The tests are built with the feature `compile` of the crate (a development dependency of the crate on
//! itself switches it on), which the product is built without: `Bundle::load` compiles a module given as
//! bytes at run time. It is used for the module written by hand below, and once for the analyzer module, to
//! compare the embedded machine code (compiled at build time for the base instruction set) with a compilation
//! at run time for the processor of this machine: same answers, byte for byte.

use std::path::Path;

use flowtract_analyzer::{Bundle, Limits, Reply};
use flowtract_core::read::sha256_hex;

const LIMITS: Limits = Limits { max_wasm_stack: 8 << 20, memory_limit: 1 << 30, fuel: 10_000_000_000 };

fn bundle(test: &str) -> Option<Bundle> {
    match Bundle::embedded() {
        Some(b) => Some(b),
        None => {
            // written past the capture of the test framework, so that a run without a bundle shows it
            let _ = std::io::Write::write_all(
                &mut std::io::stderr(),
                format!("SKIPPED {}: this build contains no analyzer bundle (FLOWTRACT_ANALYZER_BUNDLE was not set at build time)\n", test).as_bytes(),
            );
            None
        }
    }
}

fn repo(rel: &str) -> String {
    std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(rel)).unwrap()
}

/// The expected SHA-256 of a case in one of the tables of the self-test.
fn expected(table: &str, case: &str) -> String {
    let text = repo(table);
    let line = text.lines().find(|l| l.split('\t').next() == Some(case)).unwrap();
    line.split('\t').nth(2).unwrap().to_string()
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

#[test]
fn the_bundle_is_the_pinned_one_and_states_its_identity() {
    let Some(b) = bundle("the_bundle_is_the_pinned_one_and_states_its_identity") else { return };
    let pinned = repo("analyzer/bundle.sha256");
    assert!(pinned.contains(&format!("{}  flowtract_analyzer.wasm", b.module_sha256())));
    assert!(pinned.contains(&format!("{}  flowtract_analyzer.desc", b.descriptor_sha256())));
    assert_eq!(b.descriptor_sha256(), sha256_hex(b.descriptor()));
    let id = b.identity(&LIMITS).unwrap();
    assert_eq!(id.abi_version, 1);
    assert_eq!(id.text.replace("\r\n", "\n"), repo("analyzer/selftest/expected-identity.txt").replace("\r\n", "\n"));
}

#[test]
fn answers_arrive_unchanged() {
    let Some(b) = bundle("answers_arrive_unchanged") else { return };
    let table = "analyzer/selftest/expected-answers.tsv";
    let (status, payload) = answer(&b, "ft_analyze", include_bytes!("data/a01_select_columns.request.pb"));
    assert_eq!((status, sha256_hex(&payload)), (0, expected(table, "a01_select_columns")));
    // a second call, in its own instance, gives the same bytes
    assert_eq!(answer(&b, "ft_analyze", include_bytes!("data/a01_select_columns.request.pb")), (status, payload));
    let (status, payload) = answer(&b, "ft_analyze", include_bytes!("data/r01_unknown_column.request.pb"));
    assert_eq!((status, sha256_hex(&payload)), (1, expected(table, "r01_unknown_column")));
    let (status, payload) = answer(&b, "ft_analyze", include_bytes!("data/i04_garbage.request.pb"));
    assert_eq!((status, sha256_hex(&payload)), (2, expected(table, "i04_garbage")));
    let (status, payload) = answer(&b, "ft_extract_table_names", include_bytes!("data/t01_join.request.pb"));
    assert_eq!((status, sha256_hex(&payload)), (0, expected("analyzer/selftest/expected-table-names.tsv", "t01_join")));
    // only the entries of the interface can be called
    assert!(b.call("malloc", b"", &LIMITS).is_err());
    assert!(b.call("ft_identity", b"", &LIMITS).is_err());
}

/// What the build recorded about the embedded machine code is what the bundle reports, and the module it
/// names is the pinned one.
#[test]
fn the_build_record_of_the_embedded_code() {
    let Some(b) = bundle("the_build_record_of_the_embedded_code") else { return };
    let record = flowtract_analyzer::precompiled().unwrap();
    assert_eq!(record.module_sha256, b.module_sha256());
    assert_eq!(record.architecture, flowtract_analyzer::ARCHITECTURE);
    assert!(record.target.starts_with(record.architecture), "{}", record.target);
    assert_eq!(record.code_sha256.len(), 64);
    assert!(flowtract_analyzer::CPU_FEATURES.is_empty());
    assert_eq!(flowtract_analyzer::MACHINE_CODE, "precompiled-embedded");
    // printed past the capture of the test framework: the record of this build
    let _ = std::io::Write::write_all(
        &mut std::io::stderr(),
        format!(
            "embedded machine code: {} bytes, sha256 {}, compiled for {} from the module sha256 {} ({} bytes)\n",
            record.code_bytes, record.code_sha256, record.target, record.module_sha256, record.module_bytes
        )
        .as_bytes(),
    );
}

/// The embedded machine code (compiled when this test program was built, for the base instruction set of the
/// architecture) and a compilation of the same module at run time (for the processor of this machine, as the
/// product did before the code was compiled at build time) give the same identity and the same answers.
#[cfg(flowtract_bundle)]
#[test]
fn the_embedded_code_answers_as_a_compilation_at_run_time() {
    let embedded = Bundle::embedded().unwrap();
    let module = std::fs::read(env!("FLOWTRACT_ANALYZER_MODULE_FILE")).unwrap();
    let descriptor = std::fs::read(env!("FLOWTRACT_ANALYZER_DESCRIPTOR_FILE")).unwrap();
    let at_run_time = Bundle::load(module, descriptor).unwrap();
    // the SHA-256 the build recorded is the one of the module file
    assert_eq!(embedded.module_sha256(), at_run_time.module_sha256());
    assert_eq!(embedded.descriptor_sha256(), at_run_time.descriptor_sha256());
    assert_eq!(embedded.identity(&LIMITS).unwrap(), at_run_time.identity(&LIMITS).unwrap());
    let requests: [(&str, &[u8]); 5] = [
        ("ft_analyze", include_bytes!("data/a01_select_columns.request.pb")),
        ("ft_analyze", include_bytes!("data/r01_unknown_column.request.pb")),
        ("ft_analyze", include_bytes!("data/i04_garbage.request.pb")),
        ("ft_analyze", include_bytes!("data/n01_sum_300_terms.request.pb")),
        ("ft_extract_table_names", include_bytes!("data/t01_join.request.pb")),
    ];
    for (entry, request) in requests {
        assert_eq!(answer(&embedded, entry, request), answer(&at_run_time, entry, request), "{}", entry);
    }
    // a limit becomes the same trap text on both
    let small = Limits { max_wasm_stack: 256 << 10, ..LIMITS };
    let request = include_bytes!("data/n01_sum_300_terms.request.pb");
    assert_eq!(embedded.call("ft_analyze", request, &small).unwrap(), at_run_time.call("ft_analyze", request, &small).unwrap());
}

/// Every request of the analyzer self-test, answered by the embedded machine code, with the SHA-256 of the
/// committed tables (`analyzer/selftest/expected-answers.tsv`, `expected-table-names.tsv`): the tables the
/// self-test of the module itself is compared with on every system.
///
/// The requests are not committed. The test runs when `FLOWTRACT_SELFTEST_REQUESTS` names a directory with
/// the two directories `analyze` and `table-names` that `analyzer/selftest/make_requests.py` wrote
/// (`python analyzer/selftest/make_requests.py analyzer/selftest/selftest.json <dir>/analyze <dir>/table-names`).
#[test]
fn the_embedded_code_gives_the_answers_of_the_self_test() {
    let name = "the_embedded_code_gives_the_answers_of_the_self_test";
    let Some(b) = bundle(name) else { return };
    let Some(dir) = std::env::var_os("FLOWTRACT_SELFTEST_REQUESTS") else {
        let _ = std::io::Write::write_all(&mut std::io::stderr(), format!("SKIPPED {}: FLOWTRACT_SELFTEST_REQUESTS names no directory of requests\n", name).as_bytes());
        return;
    };
    const KINDS: [&str; 4] = ["response.pb", "rejected.txt", "invalid.txt", "failure.txt"];
    let mut compared = 0;
    for (sub, entry, table) in [("analyze", "ft_analyze", "analyzer/selftest/expected-answers.tsv"), ("table-names", "ft_extract_table_names", "analyzer/selftest/expected-table-names.tsv")] {
        let text = repo(table);
        let rows: Vec<Vec<&str>> = text.lines().filter(|l| !l.trim().is_empty()).map(|l| l.split('\t').collect()).collect();
        for row in &rows {
            let request = std::fs::read(Path::new(&dir).join(sub).join(format!("{}.request.pb", row[0]))).unwrap_or_else(|e| panic!("{} {}: {}", sub, row[0], e));
            let (status, payload) = answer(&b, entry, &request);
            assert_eq!((KINDS[status as usize], sha256_hex(&payload).as_str()), (row[1], row[2]), "{} {}", entry, row[0]);
            compared += 1;
        }
        let requests = std::fs::read_dir(Path::new(&dir).join(sub)).unwrap().filter(|f| f.as_ref().unwrap().file_name().to_string_lossy().ends_with(".request.pb")).count();
        assert_eq!(requests, rows.len(), "{}: as many requests as rows of {}", sub, table);
    }
    let _ = std::io::Write::write_all(&mut std::io::stderr(), format!("{}: {} answers compared with the committed tables\n", name, compared).as_bytes());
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
    #[path = "../src/engine.rs"]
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
        let _ = std::io::Write::write_all(&mut std::io::stderr(), b"SKIPPED the_loading_engine_refuses_code_that_is_not_compiled_as_the_build_compiles: this build contains no analyzer bundle\n");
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

#[test]
fn limits_become_traps() {
    let Some(b) = bundle("limits_become_traps") else { return };
    let request = include_bytes!("data/n01_sum_300_terms.request.pb");
    let trap = |limits: Limits| match b.call("ft_analyze", request, &limits) {
        Ok(Reply::Trap(t)) => t,
        other => panic!("no trap under {:?}: {:?}", limits, other.map(|_| ())),
    };
    let fuel = trap(Limits { fuel: 1_000_000, ..LIMITS });
    assert!(fuel.contains("fuel"), "{}", fuel);
    let stack = trap(Limits { max_wasm_stack: 256 << 10, ..LIMITS });
    assert!(stack.contains("stack"), "{}", stack);
    // below what the module needs to start: no instance, an error
    assert!(b.call("ft_analyze", request, &Limits { memory_limit: 1 << 20, ..LIMITS }).is_err());
    // and with the limits back, the same bundle answers
    let (status, payload) = answer(&b, "ft_analyze", request);
    assert_eq!((status, sha256_hex(&payload)), (0, expected("analyzer/selftest/expected-answers.tsv", "n01_sum_300_terms")));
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
