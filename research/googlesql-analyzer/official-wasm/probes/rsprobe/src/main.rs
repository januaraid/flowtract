//! Feasibility prototype (not product code): the official GoogleSQL analyzer inside a Rust executable on
//! Windows through the third-party crate `googlesql` (wasmtime backend over goccy/googlesql-wasm).
//! usage: rsprobe <corpus dir> <out results.json>
use googlesql::{Catalog, ColumnDef, ColumnType, Module, NamedCatalog, ProductMode, QueryParameter, ResolvedNode, StructField, TableDef};
use serde_json::{json, Value};
use std::{env, fs, time::Instant};

fn parse_type(s: &str) -> ColumnType {
    let t = s.trim();
    let up = t.to_ascii_uppercase();
    if up.starts_with("ARRAY<") {
        return ColumnType::Array(Box::new(parse_type(&t[6..t.len() - 1])));
    }
    if up.starts_with("STRUCT<") {
        let inner = &t[7..t.len() - 1];
        let mut fields = vec![];
        let (mut depth, mut start) = (0, 0);
        let bytes = inner.as_bytes();
        for i in 0..=bytes.len() {
            let c = if i < bytes.len() { bytes[i] } else { b',' };
            match c {
                b'<' => depth += 1,
                b'>' => depth -= 1,
                b',' if depth == 0 => {
                    let part = inner[start..i].trim();
                    let (n, ty) = part.split_once(' ').unwrap();
                    fields.push(StructField { name: n.to_string(), ty: parse_type(ty) });
                    start = i + 1;
                }
                _ => {}
            }
        }
        return ColumnType::Struct(fields);
    }
    match up.as_str() {
        "INT64" => ColumnType::Int64,
        "STRING" => ColumnType::String,
        "BOOL" => ColumnType::Bool,
        "FLOAT64" => ColumnType::Float64,
        "BYTES" => ColumnType::Bytes,
        "DATE" => ColumnType::Date,
        "DATETIME" => ColumnType::Datetime,
        "TIME" => ColumnType::Time,
        "TIMESTAMP" => ColumnType::Timestamp,
        "NUMERIC" => ColumnType::Numeric,
        "BIGNUMERIC" => ColumnType::BigNumeric,
        "JSON" => ColumnType::Json,
        other => panic!("type {other}"),
    }
}

fn tree(node: &ResolvedNode, depth: usize, out: &mut String) {
    out.push_str(&"  ".repeat(depth));
    out.push_str(node.kind());
    if let Some(t) = node.type_name() {
        out.push_str(" : ");
        out.push_str(t);
    }
    if let Some(f) = node.function_name() {
        out.push_str(" fn=");
        out.push_str(f);
    }
    out.push('\n');
    for c in node.children() {
        tree(c, depth + 1, out);
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let corpus = &args[1];
    let schema: Value = serde_json::from_str(&fs::read_to_string(format!("{corpus}/schema.json")).unwrap()).unwrap();
    let cases: Value = serde_json::from_str(&fs::read_to_string(format!("{corpus}/cases.json")).unwrap()).unwrap();
    let project = schema["project"].as_str().unwrap();
    // tables: one quoted identifier `p.d.t` at the root, and p -> d -> t through nested catalogs
    let mut root = Catalog::default();
    let mut datasets: Vec<(String, Vec<TableDef>)> = vec![];
    for t in schema["tables"].as_array().unwrap() {
        let (ds, name) = (t["dataset"].as_str().unwrap(), t["name"].as_str().unwrap());
        let columns: Vec<ColumnDef> = t["columns"].as_array().unwrap().iter()
            .map(|c| ColumnDef { name: c["name"].as_str().unwrap().to_string(), ty: parse_type(c["type"].as_str().unwrap()) }).collect();
        root.tables.push(TableDef { name: format!("{project}.{ds}.{name}"), columns: columns.clone() });
        match datasets.iter_mut().find(|d| d.0 == ds) {
            Some(d) => d.1.push(TableDef { name: name.to_string(), columns }),
            None => datasets.push((ds.to_string(), vec![TableDef { name: name.to_string(), columns }])),
        }
    }
    let proj = Catalog {
        catalogs: datasets.into_iter().map(|(n, tables)| NamedCatalog { name: n, catalog: Catalog { tables, ..Catalog::default() } }).collect(),
        ..Catalog::default()
    };
    root.catalogs.push(NamedCatalog { name: project.to_string(), catalog: proj });

    let t0 = Instant::now();
    let mut module = Module::new().expect("module");
    module.set_product_mode(ProductMode::External);
    let init_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let mut results = vec![];
    let mut micros = vec![];
    let (mut acc, mut rej) = (0, 0);
    for c in cases.as_array().unwrap() {
        let file = c["file"].as_str().unwrap();
        let sql = fs::read_to_string(format!("{corpus}/{file}")).unwrap();
        let mut cat = root.clone();
        if let Some(ps) = c.get("parameters").and_then(|p| p.as_array()) {
            for p in ps {
                cat.parameters.push(QueryParameter { name: p["name"].as_str().unwrap().to_string(), ty: parse_type(p["type"].as_str().unwrap()) });
            }
        }
        let t1 = Instant::now();
        let r = module.resolved_tree_in(&sql, &cat);
        micros.push(t1.elapsed().as_micros() as u64);
        let name = file.trim_start_matches("cases/").trim_end_matches(".sql");
        match r {
            Ok(root_node) => {
                acc += 1;
                let mut s = String::new();
                if let Some(n) = &root_node { tree(n, 0, &mut s); }
                let cols = module.analyze_output_columns_in(&sql, &cat).ok().map(|v| v.iter().map(|c| json!({"name": c.name(), "type": c.type_name()})).collect::<Vec<_>>());
                results.push(json!({"case": name, "verdict": "accepted", "output_columns": cols, "tree": s}));
            }
            Err(e) => {
                rej += 1;
                results.push(json!({"case": name, "verdict": "rejected", "error": e.to_string()}));
            }
        }
    }
    micros.sort();
    fs::write(&args[2], serde_json::to_string_pretty(&json!({"tool": "rsprobe over crate googlesql 0.5.0 (wasmtime)", "cases": results})).unwrap()).unwrap();
    println!("cases={} accepted={} rejected={} init_ms={:.1} median_us={} p95_us={} max_us={} total_ms={:.0}",
        acc + rej, acc, rej, init_ms, micros[micros.len() / 2], micros[micros.len() * 95 / 100], micros[micros.len() - 1], t0.elapsed().as_secs_f64() * 1000.0);
}
