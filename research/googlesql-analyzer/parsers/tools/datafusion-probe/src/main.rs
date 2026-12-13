//! Plans every case of the corpus with Apache DataFusion's SQL planner (parser: sqlparser-rs,
//! BigQuery dialect; name resolution, typing and coercion: DataFusion's own, with Arrow types).
//! It records whether a logical plan is produced and the schema of that plan.
//! DataFusion does not claim GoogleSQL semantics; this probe measures how far its analysis
//! differs from BigQuery's on the corpus.
//!
//! usage: datafusion-probe <corpus dir> <output file>
use datafusion::arrow::datatypes::{DataType, Field, Fields, Schema, TimeUnit};
use datafusion::catalog::{CatalogProvider, MemoryCatalogProvider, MemorySchemaProvider, SchemaProvider};
use datafusion::datasource::empty::EmptyTable;
use datafusion::prelude::*;
use datafusion::sql::parser::DFParser;
use datafusion::sql::sqlparser::dialect::BigQueryDialect;
use serde_json::{json, Value};
use std::{env, fs, path::Path, sync::Arc};

fn scalar(t: &str) -> DataType {
    match t {
        "INT64" => DataType::Int64,
        "STRING" | "JSON" => DataType::Utf8, // no JSON type in Arrow: recorded as a difference
        "BOOL" => DataType::Boolean,
        "FLOAT64" => DataType::Float64,
        "NUMERIC" => DataType::Decimal128(38, 9),
        "DATE" => DataType::Date32,
        "TIMESTAMP" => DataType::Timestamp(TimeUnit::Microsecond, Some("UTC".into())),
        other => panic!("type not mapped: {other}"),
    }
}

fn column(c: &Value) -> Field {
    let name = c["name"].as_str().unwrap();
    let nullable = c["mode"] != "REQUIRED";
    if let Some(fields) = c.get("fields") {
        let fs: Vec<Field> = fields.as_array().unwrap().iter().map(column).collect();
        return Field::new(name, DataType::Struct(Fields::from(fs)), nullable);
    }
    if let Some(el) = c.get("element_type") {
        let item = Field::new("item", scalar(el.as_str().unwrap()), true);
        return Field::new(name, DataType::List(Arc::new(item)), nullable);
    }
    Field::new(name, scalar(c["type"].as_str().unwrap()), nullable)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: datafusion-probe <corpus dir> <output file>");
        std::process::exit(2);
    }
    let corpus = Path::new(&args[1]);
    let read = |p: &str| -> Value { serde_json::from_str(&fs::read_to_string(corpus.join(p)).unwrap()).unwrap() };
    let schema = read("schema.json");
    let cases = read("cases.json");

    let config = SessionConfig::new().set_str("datafusion.sql_parser.dialect", "BigQuery");
    let ctx = SessionContext::new_with_config(config);
    let catalog = Arc::new(MemoryCatalogProvider::new());
    for t in schema["tables"].as_array().unwrap() {
        let ds = t["dataset"].as_str().unwrap();
        if catalog.schema(ds).is_none() {
            catalog.register_schema(ds, Arc::new(MemorySchemaProvider::new())).unwrap();
        }
        let fields: Vec<Field> = t["columns"].as_array().unwrap().iter().map(column).collect();
        let table = EmptyTable::new(Arc::new(Schema::new(fields)));
        catalog.schema(ds).unwrap().register_table(t["name"].as_str().unwrap().to_string(), Arc::new(table)).unwrap();
    }
    ctx.register_catalog(schema["project"].as_str().unwrap(), catalog);

    let rt = tokio::runtime::Builder::new_current_thread().build().unwrap();
    let state = ctx.state();
    let mut out = Vec::new();
    for c in cases.as_array().unwrap() {
        let file = c["file"].as_str().unwrap();
        let sql = fs::read_to_string(corpus.join(file)).unwrap();
        let mut entry = json!({"id": c["id"], "file": file});
        match DFParser::parse_sql_with_dialect(&sql, &BigQueryDialect {}) {
            Err(e) => {
                entry["parse"] = json!({"verdict": "reject", "error": e.to_string()});
            }
            Ok(stmts) => {
                entry["parse"] = json!({"verdict": "accept", "statements": stmts.len()});
                let mut plan_entry = json!({"verdict": "accept", "output_columns": Value::Null});
                for s in stmts {
                    match rt.block_on(state.statement_to_plan(s)) {
                        Ok(plan) => {
                            let cols: Vec<Value> = plan
                                .schema()
                                .fields()
                                .iter()
                                .map(|f| json!({"name": f.name(), "arrow_type": f.data_type().to_string(), "nullable": f.is_nullable()}))
                                .collect();
                            plan_entry["output_columns"] = Value::Array(cols);
                        }
                        Err(e) => {
                            let msg: String = e.to_string().lines().next().unwrap_or("").chars().take(300).collect();
                            plan_entry = json!({"verdict": "reject", "error": msg});
                            break;
                        }
                    }
                }
                entry["plan"] = plan_entry;
            }
        }
        out.push(entry);
    }
    fs::write(&args[2], serde_json::to_string_pretty(&out).unwrap() + "\n").unwrap();
    let n = |k: &str, v: &str| out.iter().filter(|e| e[k]["verdict"] == v).count();
    println!(
        "datafusion 56.0.0: {} cases; parse accept {} reject {}; plan accept {} reject {}",
        out.len(), n("parse", "accept"), n("parse", "reject"), n("plan", "accept"), n("plan", "reject")
    );
}
