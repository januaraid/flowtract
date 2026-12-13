//! Parses every case of the corpus with sqlparser-rs (BigQueryDialect) and writes, per case,
//! the AST as JSON or the error. No name resolution or typing happens here: the crate has none.
//!
//! usage: sqlparser-probe <corpus dir> <output file>
use sqlparser::dialect::BigQueryDialect;
use sqlparser::parser::Parser;
use std::{env, fs, path::Path};

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: sqlparser-probe <corpus dir> <output file>");
        std::process::exit(2);
    }
    let corpus = Path::new(&args[1]);
    let cases: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(corpus.join("cases.json")).expect("cases.json")).expect("json");
    let mut out = Vec::new();
    for c in cases.as_array().expect("array") {
        let file = c["file"].as_str().expect("file");
        let sql = fs::read_to_string(corpus.join(file)).expect("case file");
        let entry = match Parser::parse_sql(&BigQueryDialect {}, &sql) {
            Ok(stmts) => {
                let kinds: Vec<String> = stmts
                    .iter()
                    .map(|s| {
                        let v = serde_json::to_value(s).expect("serialize");
                        match &v {
                            serde_json::Value::Object(m) => m.keys().next().cloned().unwrap_or_default(),
                            serde_json::Value::String(s) => s.clone(),
                            _ => String::new(),
                        }
                    })
                    .collect();
                serde_json::json!({
                    "id": c["id"], "file": file, "verdict": "accept",
                    "statements": stmts.len(), "statement_kinds": kinds,
                    "ast": serde_json::to_value(&stmts).expect("serialize"),
                })
            }
            Err(e) => serde_json::json!({
                "id": c["id"], "file": file, "verdict": "reject", "error": e.to_string(),
            }),
        };
        out.push(entry);
    }
    let text = serde_json::to_string_pretty(&out).expect("serialize") + "\n";
    fs::write(&args[2], text).expect("write");
    let acc = out.iter().filter(|e| e["verdict"] == "accept").count();
    println!("sqlparser {}: {} cases, {} accepted, {} rejected", "0.64.0", out.len(), acc, out.len() - acc);
}
