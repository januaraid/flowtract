//! The trust boundary of `flowtract read` on this side: what is read from disk is what the
//! input document describes. Only structural facts are checked; what the artifacts mean is
//! decided by the Lean reader and is not a matter of these tests.

use std::fs;
use std::path::{Path, PathBuf};

use flowtract_cli::read::{input_document, options};
use flowtract_core::value::{parse, Value};

fn real(rel: &str) -> String {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testdata/shop/artifacts/real").join(rel).to_str().unwrap().to_string()
}

fn document(args: &[&str]) -> Value {
    let args: Vec<String> = args.iter().map(|s| s.to_string()).collect();
    let doc = input_document(&options(&args).unwrap());
    // the document is written in the fixed form and read back unchanged
    assert_eq!(parse(&doc.text()).unwrap(), doc);
    doc
}

fn s<'a>(v: &'a Value, key: &str) -> &'a str {
    v.get(key).and_then(Value::str).unwrap_or_else(|| panic!("no string {}", key))
}

fn n(v: &Value, key: &str) -> u64 {
    match v.get(key) {
        Some(Value::Num(t)) => t.parse().unwrap(),
        _ => panic!("no number {}", key),
    }
}

fn is_hex_digest(t: &str) -> bool {
    t.len() == 64 && t.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

#[test]
fn real_artifacts_are_described_as_they_are_on_disk() {
    let file = real("dataform/compile.json");
    let doc = document(&["--framework", "dataform", "--compiled", &file, "--framework", "x"]);
    assert_eq!(s(&doc, "schema"), "flowtract-read-input/2");
    assert_eq!(s(&doc, "operation"), "read");
    // options as typed: order and repetition kept, names without the dashes
    let typed: Vec<Vec<&str>> = doc.get("options").unwrap().arr().iter().map(|p| p.arr().iter().map(|x| x.str().unwrap()).collect()).collect();
    assert_eq!(typed, vec![vec!["framework", "dataform"], vec!["compiled", file.as_str()], vec!["framework", "x"]]);
    let arts = doc.get("artifacts").unwrap().arr();
    assert_eq!(arts.len(), 1);
    assert_eq!((s(&arts[0], "option"), s(&arts[0], "kind"), s(&arts[0], "detail")), ("compiled", "file", ""));
    assert!(arts[0].get("texts").unwrap().arr().is_empty());
    let files = arts[0].get("files").unwrap().arr();
    assert_eq!(files.len(), 1);
    assert_eq!((s(&files[0], "name"), s(&files[0], "error")), ("", ""));
    assert_eq!(n(&files[0], "bytes"), fs::metadata(&file).unwrap().len());
    assert!(is_hex_digest(s(&files[0], "sha256")));
    assert!(matches!(files[0].get("json").and_then(|v| v.get("o")), Some(Value::Arr(_))));

    let (creation, incremental) = (real("dbt/creation"), real("dbt/incremental"));
    let doc = document(&["--compiled-incremental", &incremental, "--compiled", &creation]);
    let arts = doc.get("artifacts").unwrap().arr();
    assert_eq!(arts.iter().map(|a| s(a, "option")).collect::<Vec<_>>(), vec!["compiled-incremental", "compiled"]);
    for (a, dir) in arts.iter().zip([&incremental, &creation]) {
        assert_eq!((s(a, "kind"), s(a, "detail")), ("directory", ""));
        let files = a.get("files").unwrap().arr();
        assert_eq!(files.iter().map(|f| s(f, "name")).collect::<Vec<_>>(), vec!["manifest.json", "run_results.json"]);
        for f in files {
            assert_eq!(n(f, "bytes"), fs::metadata(Path::new(dir).join(s(f, "name"))).unwrap().len());
            assert!(is_hex_digest(s(f, "sha256")) && s(f, "error").is_empty());
            assert!(matches!(f.get("json").and_then(|v| v.get("o")), Some(Value::Arr(_))));
        }
        let texts = a.get("texts").unwrap().arr();
        let paths: Vec<&str> = texts.iter().map(|t| s(t, "path")).collect();
        assert!(paths.contains(&"compiled/shop/models/mart/valid_orders.sql"));
        assert!(paths.windows(2).all(|w| w[0] < w[1]), "sorted, no repetition");
        for t in texts {
            let p = s(t, "path");
            assert!(p.starts_with("compiled/") && !p.contains('\\') && !p.contains(':'));
            let on_disk = fs::read(Path::new(dir).join(p)).unwrap();
            assert_eq!(n(t, "bytes"), on_disk.len() as u64);
            assert_eq!(s(t, "text").as_bytes(), &on_disk[..]);
            assert!(is_hex_digest(s(t, "sha256")) && s(t, "error").is_empty());
        }
    }
}

#[test]
fn what_cannot_be_read_is_described_and_never_guessed() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("read_input");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("compiled/a")).unwrap();
    fs::create_dir_all(dir.join("other")).unwrap();
    fs::write(dir.join("twice.json"), br#"{"nodes":{"a":1,"a":2}}"#).unwrap();
    fs::write(dir.join("latin1.json"), b"{\"a\":\"\xe9\"}").unwrap();
    fs::write(dir.join("trailing.json"), b"{} {}").unwrap();
    fs::write(dir.join("good.json"), b"{\"b\":[1.50,{}],\"a\":null}").unwrap();
    fs::write(dir.join("ignored.txt"), b"x").unwrap();
    fs::write(dir.join("other/ignored.json"), b"{}").unwrap();
    fs::write(dir.join("compiled/a/bad.sql"), b"SELECT '\xff'").unwrap();
    fs::write(dir.join("compiled/a/good.sql"), b"SELECT 1\r\n").unwrap();
    let d = dir.to_str().unwrap();
    let missing = dir.join("no-such").to_str().unwrap().to_string();
    let twice = dir.join("twice.json").to_str().unwrap().to_string();
    let doc = document(&["--compiled", d, "--compiled", &missing, "--compiled-incremental", &twice, "--target", "t"]);
    let arts = doc.get("artifacts").unwrap().arr();
    assert_eq!(arts.iter().map(|a| s(a, "kind")).collect::<Vec<_>>(), vec!["directory", "missing", "file"]);

    let files = arts[0].get("files").unwrap().arr();
    assert_eq!(files.iter().map(|f| s(f, "name")).collect::<Vec<_>>(), vec!["good.json", "latin1.json", "trailing.json", "twice.json"]);
    // the value in the order-keeping form: the members of an object as the file wrote them
    assert_eq!(files[0].get("json").unwrap().text(), r#"{"o":[["b",{"a":[1.50,{"o":[]}]}],["a",null]]}"#);
    for (f, reason) in files[1..].iter().zip(["not UTF-8", "after the value", "occurs twice"]) {
        assert!(f.get("json").is_none() && s(f, "error").contains(reason), "{}", f.text());
        assert!(is_hex_digest(s(f, "sha256")) && n(f, "bytes") > 0);
    }
    let texts = arts[0].get("texts").unwrap().arr();
    assert_eq!(texts.iter().map(|t| s(t, "path")).collect::<Vec<_>>(), vec!["compiled/a/bad.sql", "compiled/a/good.sql"]);
    assert!(texts[0].get("text").is_none() && s(&texts[0], "error").contains("not UTF-8"));
    assert_eq!((s(&texts[1], "text"), s(&texts[1], "error")), ("SELECT 1\r\n", ""));

    assert!(!s(&arts[1], "detail").is_empty() && arts[1].get("files").unwrap().arr().is_empty());
    // the document names no path beyond what was typed
    assert!(!s(&arts[1], "detail").contains("no-such"));

    let f = &arts[2].get("files").unwrap().arr()[0];
    assert!(f.get("json").is_none() && s(f, "error").contains("occurs twice"));

    // an argument list that is not pairs --name value is the only refusal on this side
    for bad in [vec!["--compiled"], vec!["compiled", "x"], vec!["--a", "b", "c"]] {
        let args: Vec<String> = bad.iter().map(|s| s.to_string()).collect();
        assert!(matches!(options(&args), Err(flowtract_cli::Outcome::Usage(_))));
    }
}
