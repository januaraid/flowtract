//! The trust boundary of this crate: bytes go into the module and come back unchanged, limits become traps,
//! nothing panics. What an answer means is not a matter of these tests.
//!
//! The requests in `tests/data` are copies of requests of the analyzer self-test (written by
//! `analyzer/selftest/make_requests.py` from `analyzer/selftest/selftest.json`: fictional schema, the settings
//! of the self-test, not of the product). The expected SHA-256 values are those of
//! `analyzer/selftest/expected-*.tsv`.
//!
//! Tests that run the module need a build with a bundle (`FLOWTRACT_ANALYZER_BUNDLE` at build time); without
//! one they print that they were skipped.

use std::path::Path;

use flowtract_analyzer::{Bundle, Limits, Reply};
use flowtract_core::read::sha256_hex;

const LIMITS: Limits = Limits { max_wasm_stack: 8 << 20, memory_limit: 1 << 30, fuel: 10_000_000_000 };

fn bundle(test: &str) -> Option<Bundle> {
    match Bundle::embedded() {
        Some(b) => Some(b.expect("the embedded bundle loads")),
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
