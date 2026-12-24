//! The trust boundary of this crate: bytes go into the module and come back unchanged, limits become traps,
//! and the machine code that is embedded is what the build says it is. What an answer means is not a matter
//! of these tests.
//!
//! The requests in `tests/data` are copies of requests of the analyzer self-test (written by
//! `analyzer/selftest/make_requests.py` from `analyzer/selftest/selftest.json`: fictional schema, the settings
//! of the self-test, not of the product). The expected SHA-256 values are those of
//! `analyzer/selftest/expected-*.tsv`.
//!
//! These tests are built **as the product is built**: without the feature `compile` of the crate, so the test
//! program has no WebAssembly compiler and runs only the machine code the build script compiled and the
//! crate embeds. Tests that run the analyzer module need a build with a bundle
//! (`FLOWTRACT_ANALYZER_BUNDLE` at build time); without one they print that they were skipped.
//!
//! The tests that need a compiler at run time (a module written by hand, the comparison of the embedded code
//! with a compilation at run time, what the runtime refuses to load) are the package
//! `crates/flowtract-analyzer-compile-tests`, which is not a member of the workspace: a member that switched
//! the feature on would put the compiler into the executables of the product whenever they are built in the
//! same invocation.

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
fn the_bundle_is_the_pinned_one_and_states_its_identity() {
    let Some(b) = bundle("the_bundle_is_the_pinned_one_and_states_its_identity") else { return };
    let pinned = repo("analyzer/bundle.sha256");
    assert!(pinned.contains(&format!("{}  flowtract_analyzer.wasm", b.module_sha256())));
    assert!(pinned.contains(&format!("{}  flowtract_analyzer.desc", b.descriptor_sha256())));
    assert_eq!(b.descriptor_sha256(), sha256_hex(b.descriptor()));
    let id = b.identity(&LIMITS).unwrap();
    assert_eq!(id.abi_version, 2);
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

/// What the compiler recorded in the embedded machine code, read from the code itself: compiled by the major
/// version of the pinned runtime, NaN canonicalization on, every setting of the architecture off (no optional
/// CPU feature), for the architecture of this program. And this is what the bundle reports to the shell.
#[test]
fn the_record_of_the_compiler_in_the_embedded_code() {
    let Some(b) = bundle("the_record_of_the_compiler_in_the_embedded_code") else { return };
    let record = flowtract_analyzer::embedded_record().unwrap().expect("a readable record");
    assert_eq!(record.runtime_version, flowtract_analyzer::RUNTIME_VERSION.split('.').next().unwrap());
    assert_eq!(record.nan_canonicalization(), Some(true));
    assert!(flowtract_analyzer::NAN_CANONICALIZATION);
    assert_eq!(record.cpu_features(), Vec::<String>::new());
    // the record does name settings of the architecture (so "none is on" is not "none was read"), all off
    assert!(!record.architecture.is_empty());
    assert!(record.architecture.iter().all(|(_, v)| *v == flowtract_analyzer::Setting::Bool(false)), "{:?}", record.architecture);
    #[cfg(target_arch = "x86_64")]
    assert!(record.architecture.iter().any(|(name, _)| name == "has_sse41"), "{:?}", record.architecture);
    // (on AArch64 the names are printed below and not asserted: this test was written on an x86-64 machine)
    assert!(record.target.starts_with(flowtract_analyzer::ARCHITECTURE), "{}", record.target);
    let reported = b.compiled_as().unwrap();
    assert_eq!((reported.nan_canonicalization, reported.cpu_features), (true, Vec::new()));
    let _ = std::io::Write::write_all(
        &mut std::io::stderr(),
        format!("record of the compiler in the embedded code: runtime version {:?}, target {}, {} shared settings, {} settings of the architecture (all off: {})\n", record.runtime_version, record.target, record.shared.len(), record.architecture.len(), record.architecture.iter().map(|(name, _)| name.as_str()).collect::<Vec<_>>().join(" ")).as_bytes(),
    );
}

/// The check of the record, on records written here: each of these is refused, also the AArch64 settings the
/// runtime accepts without asking the processor, and a record of another major version of the runtime.
#[test]
fn a_record_that_is_not_the_expected_one_is_a_fault() {
    use flowtract_analyzer::{record_fault, Record, Setting};
    let major = flowtract_analyzer::RUNTIME_VERSION.split('.').next().unwrap().to_string();
    let good = Record {
        runtime_version: major.clone(),
        target: "aarch64-apple-darwin".into(),
        shared: vec![("enable_nan_canonicalization".into(), Setting::Bool(true))],
        architecture: ["has_lse", "sign_return_address", "sign_return_address_all", "sign_return_address_with_bkey", "use_bti"].iter().map(|f| (f.to_string(), Setting::Bool(false))).collect(),
    };
    assert_eq!(record_fault(&good), None);
    for on in 0..good.architecture.len() {
        let mut r = good.clone();
        r.architecture[on].1 = Setting::Bool(true);
        assert!(record_fault(&r).unwrap().contains(&good.architecture[on].0));
    }
    assert!(record_fault(&Record { shared: vec![("enable_nan_canonicalization".into(), Setting::Bool(false))], ..good.clone() }).is_some());
    assert!(record_fault(&Record { shared: Vec::new(), ..good.clone() }).is_some(), "no word about NaN canonicalization");
    assert!(record_fault(&Record { architecture: Vec::new(), ..good.clone() }).is_some(), "no setting of the architecture read");
    assert!(record_fault(&Record { architecture: vec![("pointer_width".into(), Setting::Name("pointer64".into()))], ..good.clone() }).is_some());
    assert!(record_fault(&Record { runtime_version: format!("{}0", major), ..good.clone() }).is_some());
    assert!(record_fault(&Record { runtime_version: flowtract_analyzer::RUNTIME_VERSION.into(), ..good }).is_some(), "the record holds the major version only");
}

/// Every request of the analyzer self-test, answered by the embedded machine code, with the SHA-256 of the
/// committed tables (`analyzer/selftest/expected-answers.tsv`, `expected-table-names.tsv`,
/// `expected-scripts.tsv`): the tables the
/// self-test of the module itself is compared with on every system.
///
/// The requests are not committed. The test runs when `FLOWTRACT_SELFTEST_REQUESTS` names a directory with
/// the three directories `analyze`, `table-names` and `scripts` that `analyzer/selftest/make_requests.py` wrote
/// (`python analyzer/selftest/make_requests.py analyzer/selftest/selftest.json <dir>/analyze <dir>/table-names <dir>/scripts`).
/// Without the variable it prints that it was skipped — except where the variable `CI` is set (GitHub Actions
/// sets it): there a build with a bundle and without the requests **fails**, so that a run of the workflows
/// cannot pass without this comparison.
#[test]
fn the_embedded_code_gives_the_answers_of_the_self_test() {
    let name = "the_embedded_code_gives_the_answers_of_the_self_test";
    let Some(b) = bundle(name) else { return };
    let Some(dir) = std::env::var_os("FLOWTRACT_SELFTEST_REQUESTS").filter(|d| !d.is_empty()) else {
        assert!(std::env::var_os("CI").is_none(), "{}: CI is set and FLOWTRACT_SELFTEST_REQUESTS names no directory of requests; the comparison must not be skipped here", name);
        let _ = std::io::Write::write_all(&mut std::io::stderr(), format!("SKIPPED {}: FLOWTRACT_SELFTEST_REQUESTS names no directory of requests\n", name).as_bytes());
        return;
    };
    const KINDS: [&str; 4] = ["response.pb", "rejected.txt", "invalid.txt", "failure.txt"];
    let mut compared = 0;
    for (sub, entry, table) in [("analyze", "ft_analyze", "analyzer/selftest/expected-answers.tsv"), ("table-names", "ft_extract_table_names", "analyzer/selftest/expected-table-names.tsv"), ("scripts", "ft_parse_script", "analyzer/selftest/expected-scripts.tsv")] {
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
