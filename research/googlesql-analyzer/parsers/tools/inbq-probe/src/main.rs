//! inbq 0.18.0 on the corpus: a Rust-native BigQuery parser with column lineage over a catalog.
//! It has no type checker; "lineage" is the only stage that uses the schema.
//!
//! usage: inbq-probe <corpus dir> <output file>
use inbq::lineage::catalog::{Catalog, Column, SchemaObject, SchemaObjectKind};
use inbq::lineage::extract_lineage;
use serde_json::{json, Value};
use std::{env, fs, panic, path::Path};

fn first_line(s: &str) -> String {
    s.lines().next().unwrap_or("").chars().take(300).collect()
}

fn probe(sql: &str, catalog: &Catalog) -> Value {
    let r = panic::catch_unwind(|| {
        let mut scanner = inbq::scanner::Scanner::new(sql);
        if let Err(e) = scanner.scan() {
            return json!({"parse": {"verdict": "reject", "error": first_line(&e.to_string())}});
        }
        let mut parser = inbq::parser::Parser::new(scanner.tokens());
        let ast = match parser.parse() {
            Ok(a) => a,
            Err(e) => return json!({"parse": {"verdict": "reject", "error": first_line(&e.to_string())}}),
        };
        let lineage = match extract_lineage(&[&ast], catalog, false, false).pop() {
            Some(Ok(_)) => json!({"verdict": "accept"}),
            Some(Err(e)) => json!({"verdict": "reject", "error": first_line(&e.to_string())}),
            None => json!({"verdict": "none"}),
        };
        json!({"parse": {"verdict": "accept"}, "lineage": lineage})
    });
    r.unwrap_or_else(|_| json!({"parse": {"verdict": "crash", "error": "panic"}}))
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: inbq-probe <corpus dir> <output file>");
        std::process::exit(2);
    }
    panic::set_hook(Box::new(|_| {}));
    let corpus = Path::new(&args[1]);
    let read = |p: &str| -> Value { serde_json::from_str(&fs::read_to_string(corpus.join(p)).unwrap()).unwrap() };
    let schema = read("schema.json");
    let cases = read("cases.json");
    let project = schema["project"].as_str().unwrap();
    let mut objects = Vec::new();
    for t in schema["tables"].as_array().unwrap() {
        let columns = t["columns"]
            .as_array()
            .unwrap()
            .iter()
            .map(|c| Column { name: c["name"].as_str().unwrap().to_owned(), dtype: c["type"].as_str().unwrap().to_lowercase() })
            .collect();
        objects.push(SchemaObject {
            name: format!("{project}.{}.{}", t["dataset"].as_str().unwrap(), t["name"].as_str().unwrap()),
            kind: SchemaObjectKind::Table { columns },
        });
    }
    let catalog = Catalog { schema_objects: objects };
    let mut out = Vec::new();
    for c in cases.as_array().unwrap() {
        let file = c["file"].as_str().unwrap();
        let sql = fs::read_to_string(corpus.join(file)).unwrap();
        let mut e = probe(&sql, &catalog);
        e["id"] = c["id"].clone();
        e["file"] = json!(file);
        out.push(e);
    }
    fs::write(&args[2], serde_json::to_string_pretty(&out).unwrap() + "\n").unwrap();
    let n = |k: &str, v: &str| out.iter().filter(|e| e[k]["verdict"] == v).count();
    println!(
        "inbq 0.18.0: {} cases; parse accept {} reject {} crash {}; lineage accept {} reject {}",
        out.len(), n("parse", "accept"), n("parse", "reject"), n("parse", "crash"), n("lineage", "accept"), n("lineage", "reject")
    );
}
