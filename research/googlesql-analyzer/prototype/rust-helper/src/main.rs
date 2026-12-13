//! gsql-handover — research code (prototype), NOT product code.
//!
//! Stages 2-4 of the experiment, in the shape a Rust CLI could have: give the official GoogleSQL
//! analyzer (third-party WebAssembly build redivis/googlesql-wasm, run with wasmtime) a catalog,
//! analyse statements, and write the Resolved AST in the official proto form (binary as returned,
//! and as proto JSON) for the hand-over to Lean.
//!
//! Each statement goes to the single-statement entry point of the module (`googlesql_analyze`);
//! only if that refuses it, the script entry point is tried, and the hand-over document says which
//! one answered (`entry_point`).
//!
//! The proto schema is compiled at run time from the `.proto` files (protox, no protoc); nothing
//! here knows a field of the Resolved AST. No SQL is parsed here.
//!
//! usage: gsql-handover --module <googlesql.wasm> --schemas <dir> --catalog <schema.json>
//!                      --statements <statements.json> --out <dir> [--module-cache <file>]
//!
//! `--module-cache`: a file holding wasmtime's compiled form of the module. It is written if it
//! does not exist and loaded otherwise. Loading it runs native code from that file: it must be a
//! file this program wrote for exactly this module and wasmtime version (trust boundary).

use prost::Message;
use prost_reflect::{DescriptorPool, DynamicMessage, MessageDescriptor, SerializeOptions, Value};
use serde_json::{json, Map, Value as J};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::Instant;
use wasmtime::{Caller, Engine, Extern, Instance, Linker, Memory, Module, Store};

type Res<T> = Result<T, Box<dyn std::error::Error>>;

const BUILD: &str = "redivis/googlesql-wasm v0.3.0";
const UDF_GROUP: &str = "flowtract_udf";

fn sha256_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn ms(t: Instant) -> f64 {
    (t.elapsed().as_secs_f64() * 1e6).round() / 1e3
}

// ---------------------------------------------------------------------------------------------
// Command line
// ---------------------------------------------------------------------------------------------

struct Args {
    module: PathBuf,
    schemas: PathBuf,
    catalog: PathBuf,
    statements: PathBuf,
    out: PathBuf,
    module_cache: Option<PathBuf>,
}

fn parse_args() -> Res<Args> {
    let mut m = std::collections::BTreeMap::new();
    let mut it = std::env::args().skip(1);
    while let Some(k) = it.next() {
        let v = it.next().ok_or(format!("option {k} has no value"))?;
        m.insert(k, PathBuf::from(v));
    }
    let mut take = |k: &str| m.remove(k).ok_or(format!("missing option {k}"));
    let args = Args {
        module: take("--module")?,
        schemas: take("--schemas")?,
        catalog: take("--catalog")?,
        statements: take("--statements")?,
        out: take("--out")?,
        module_cache: m.remove("--module-cache"),
    };
    if let Some(k) = m.keys().next() {
        return Err(format!("unknown option {k}").into());
    }
    Ok(args)
}

// ---------------------------------------------------------------------------------------------
// Proto schema: compiled from the .proto files, and identified by their content
// ---------------------------------------------------------------------------------------------

fn proto_files(root: &Path, dir: &Path, out: &mut Vec<String>) -> Res<()> {
    for entry in std::fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            proto_files(root, &path, out)?;
        } else if path.extension().is_some_and(|e| e == "proto") {
            let rel: Vec<_> = path.strip_prefix(root)?.iter().map(|p| p.to_string_lossy().into_owned()).collect();
            out.push(rel.join("/"));
        }
    }
    Ok(())
}

/// SHA-256 over one line `<sha256 of file>  <relative path>\n` per .proto file, sorted by path.
fn proto_schema_sha256(root: &Path) -> Res<String> {
    let mut files = Vec::new();
    proto_files(root, root, &mut files)?;
    files.sort_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
    let mut listing = String::new();
    for rel in files {
        listing += &format!("{}  {}\n", sha256_hex(&std::fs::read(root.join(&rel))?), rel);
    }
    Ok(sha256_hex(listing.as_bytes()))
}

/// Reads the .proto files of `--schemas` (and protox's bundled `google/protobuf/*.proto`).
///
/// protox does not read files written with `edition = "..."`. Such a file is read as proto2
/// after a textual adaptation (the `edition` line becomes `syntax = "proto2"`, the visibility
/// words `local` / `export` before `message` / `enum` are dropped). The adapted files are named
/// in analysis.json. In proto2 an enum is closed where the edition makes it open; nothing else
/// differs for the one file concerned in the confirmed schema (no field in it).
struct SchemaFiles {
    root: PathBuf,
    adapted: Arc<Mutex<Vec<String>>>,
}

impl protox::file::FileResolver for SchemaFiles {
    fn open_file(&self, name: &str) -> Result<protox::file::File, protox::Error> {
        let Ok(text) = std::fs::read_to_string(self.root.join(name)) else {
            return protox::file::GoogleFileResolver::new().open_file(name);
        };
        if !text.lines().any(|l| l.starts_with("edition")) {
            return protox::file::File::from_source(name, &text);
        }
        let mut out = String::new();
        for line in text.lines() {
            let indent = line.len() - line.trim_start().len();
            let body = line.trim_start();
            let body = body.strip_prefix("local ").or_else(|| body.strip_prefix("export ")).filter(|r| r.starts_with("message ") || r.starts_with("enum ")).unwrap_or(body);
            out += if body.starts_with("edition") { "syntax = \"proto2\";" } else { &line[..indent] };
            if !body.starts_with("edition") {
                out += body;
            }
            out.push('\n');
        }
        self.adapted.lock().unwrap().push(name.to_string());
        protox::file::File::from_source(name, &out)
    }
}

fn load_pool(schemas: &Path) -> Res<(DescriptorPool, Vec<String>)> {
    let adapted = Arc::new(Mutex::new(Vec::new()));
    let mut compiler = protox::Compiler::with_file_resolver(SchemaFiles { root: schemas.to_path_buf(), adapted: adapted.clone() });
    compiler.include_imports(true);
    compiler.open_file("googlesql/local_service/local_service.proto")?;
    // Through the encoded form: the typed descriptor set would drop the custom options of the
    // enum values (the annotations of LanguageFeature are extensions).
    let pool = DescriptorPool::decode(compiler.encode_file_descriptor_set().as_slice())?;
    let mut names = adapted.lock().unwrap().clone();
    names.sort();
    names.dedup();
    Ok((pool, names))
}

fn message(pool: &DescriptorPool, name: &str) -> Res<MessageDescriptor> {
    pool.get_message_by_name(name).ok_or_else(|| format!("message {name} is not in the schema").into())
}

/// `EnableMaximumLanguageFeatures`: every FEATURE_* that is ideally enabled (default true) and
/// not in development, read from the annotations of the enum values.
fn maximum_features(pool: &DescriptorPool) -> Res<Vec<i32>> {
    let features = pool.get_enum_by_name("googlesql.LanguageFeature").ok_or("enum LanguageFeature is missing")?;
    let ext = pool.get_extension_by_name("googlesql.language_feature_options").ok_or("extension language_feature_options is missing")?;
    let mut out = Vec::new();
    for v in features.values() {
        if !v.name().starts_with("FEATURE_") {
            continue;
        }
        let options = v.options();
        let flag = |name: &str, default: bool| {
            if !options.has_extension(&ext) {
                return default;
            }
            match options.get_extension(&ext).as_message().and_then(|m| m.get_field_by_name(name)) {
                Some(b) => b.as_bool().unwrap_or(default),
                None => default,
            }
        };
        if flag("ideally_enabled", true) && !flag("in_development", false) {
            out.push(v.number());
        }
    }
    Ok(out)
}

fn statement_kinds(pool: &DescriptorPool) -> Res<Vec<i32>> {
    let kinds = pool.get_enum_by_name("googlesql.ResolvedNodeKind").ok_or("enum ResolvedNodeKind is missing")?;
    Ok(kinds.values().filter(|v| v.name().ends_with("_STMT")).map(|v| v.number()).collect())
}

// ---------------------------------------------------------------------------------------------
// Types written as text in the catalog file (`INT64`, `ARRAY<STRING>`, `STRUCT<w INT64, h INT64>`)
// -> TypeProto as proto JSON. A reader of type names of a catalog file, not of SQL.
// ---------------------------------------------------------------------------------------------

struct TypeText<'a> {
    text: &'a str,
    pos: usize,
}

impl<'a> TypeText<'a> {
    fn parse(text: &'a str) -> Res<J> {
        let mut p = TypeText { text, pos: 0 };
        let t = p.ty()?;
        p.skip_ws();
        if p.pos != text.len() {
            return Err(p.error("unexpected text after the type"));
        }
        Ok(t)
    }
    fn error(&self, what: &str) -> Box<dyn std::error::Error> {
        format!("{what} in type \"{}\" at position {}", self.text, self.pos + 1).into()
    }
    fn peek(&self) -> Option<char> {
        self.text[self.pos..].chars().next()
    }
    fn skip_ws(&mut self) {
        while self.peek().is_some_and(char::is_whitespace) {
            self.pos += self.peek().unwrap().len_utf8();
        }
    }
    fn expect(&mut self, c: char) -> Res<()> {
        self.skip_ws();
        if self.peek() != Some(c) {
            return Err(self.error(&format!("expected \"{c}\"")));
        }
        self.pos += c.len_utf8();
        Ok(())
    }
    /// An identifier or type name, optionally backtick-quoted.
    fn word(&mut self) -> Res<String> {
        self.skip_ws();
        let mut word = String::new();
        if self.peek() == Some('`') {
            self.pos += 1;
            let mut chars = self.text[self.pos..].chars();
            while let Some(c) = chars.next() {
                self.pos += c.len_utf8();
                match c {
                    '`' => return Ok(word),
                    '\\' => {
                        if let Some(e) = chars.next() {
                            self.pos += e.len_utf8();
                            word.push(e);
                        }
                    }
                    _ => word.push(c),
                }
            }
            return Err(self.error("unclosed quoted name"));
        }
        while let Some(c) = self.peek() {
            let ok = c == '_' || c.is_ascii_alphabetic() || (!word.is_empty() && c.is_ascii_digit());
            if !ok {
                break;
            }
            word.push(c);
            self.pos += 1;
        }
        if word.is_empty() {
            return Err(self.error("expected a name"));
        }
        Ok(word)
    }
    fn ty(&mut self) -> Res<J> {
        let name = self.word()?.to_ascii_uppercase();
        match name.as_str() {
            "ARRAY" | "RANGE" => {
                self.expect('<')?;
                let element = self.ty()?;
                self.expect('>')?;
                Ok(if name == "ARRAY" {
                    json!({"typeKind": "TYPE_ARRAY", "arrayType": {"elementType": element}})
                } else {
                    json!({"typeKind": "TYPE_RANGE", "rangeType": {"elementType": element}})
                })
            }
            "STRUCT" => {
                self.expect('<')?;
                let mut fields = Vec::new();
                loop {
                    let field_name = self.word()?;
                    let field_type = self.ty()?;
                    fields.push(json!({"fieldName": field_name, "fieldType": field_type}));
                    self.skip_ws();
                    if self.peek() != Some(',') {
                        break;
                    }
                    self.pos += 1;
                }
                self.expect('>')?;
                Ok(json!({"typeKind": "TYPE_STRUCT", "structType": {"field": fields}}))
            }
            _ => {
                let kind = match name.as_str() {
                    "INT64" | "INT" | "INTEGER" | "SMALLINT" | "BIGINT" | "TINYINT" | "BYTEINT" => "TYPE_INT64",
                    "FLOAT64" | "FLOAT" => "TYPE_DOUBLE",
                    "BOOL" | "BOOLEAN" => "TYPE_BOOL",
                    "STRING" => "TYPE_STRING",
                    "BYTES" => "TYPE_BYTES",
                    "DATE" => "TYPE_DATE",
                    "DATETIME" => "TYPE_DATETIME",
                    "TIME" => "TYPE_TIME",
                    "TIMESTAMP" => "TYPE_TIMESTAMP",
                    "GEOGRAPHY" => "TYPE_GEOGRAPHY",
                    "NUMERIC" | "DECIMAL" => "TYPE_NUMERIC",
                    "BIGNUMERIC" | "BIGDECIMAL" => "TYPE_BIGNUMERIC",
                    "JSON" => "TYPE_JSON",
                    "INTERVAL" => "TYPE_INTERVAL",
                    _ => return Err(self.error(&format!("unknown type {name}"))),
                };
                // Parameterized types (STRING(10), NUMERIC(5, 2)) have the TypeProto of the plain type.
                self.skip_ws();
                if self.peek() == Some('(') {
                    let close = self.text[self.pos..].find(')').ok_or_else(|| self.error("unclosed type parameter list"))?;
                    self.pos += close + 1;
                }
                Ok(json!({ "typeKind": kind }))
            }
        }
    }
}

fn str_of<'a>(j: &'a J, key: &str) -> Res<&'a str> {
    j.get(key).and_then(J::as_str).ok_or_else(|| format!("key {key} is missing or not a string").into())
}

fn list_of<'a>(j: &'a J, key: &str) -> &'a [J] {
    j.get(key).and_then(J::as_array).map(Vec::as_slice).unwrap_or(&[])
}

fn column_type(column: &J) -> Res<J> {
    let text = str_of(column, "type")?;
    let repeated = column.get("mode").and_then(J::as_str).is_some_and(|m| m.eq_ignore_ascii_case("REPEATED"));
    if repeated && !text.to_ascii_uppercase().starts_with("ARRAY<") {
        return TypeText::parse(&format!("ARRAY<{text}>"));
    }
    TypeText::parse(text)
}

// ---------------------------------------------------------------------------------------------
// Catalog: SimpleCatalogProto (as proto JSON) from the catalog file. Every name form of a table
// is registered, as in the Node route: `p.d.t` as one name, `d.t`, and the nested catalogs.
// ---------------------------------------------------------------------------------------------

#[derive(Default)]
struct Cat {
    name: String,
    tables: Vec<J>,
    functions: Vec<J>,
    subs: Vec<Cat>,
}

impl Cat {
    fn sub(&mut self, parts: &[&str]) -> &mut Cat {
        let mut cur = self;
        for p in parts {
            let i = match cur.subs.iter().position(|c| c.name == *p) {
                Some(i) => i,
                None => {
                    cur.subs.push(Cat { name: p.to_string(), ..Default::default() });
                    cur.subs.len() - 1
                }
            };
            cur = &mut cur.subs[i];
        }
        cur
    }
    fn to_json(&self) -> J {
        let mut m = Map::new();
        m.insert("name".into(), json!(self.name));
        if !self.tables.is_empty() {
            m.insert("table".into(), J::Array(self.tables.clone()));
        }
        if !self.subs.is_empty() {
            m.insert("catalog".into(), J::Array(self.subs.iter().map(Cat::to_json).collect()));
        }
        if !self.functions.is_empty() {
            m.insert("customFunction".into(), J::Array(self.functions.clone()));
        }
        J::Object(m)
    }
}

/// Calls `add(catalog, name in that catalog)` for every name form of `project.dataset.name`.
fn register(root: &mut Cat, project: &str, dataset: &str, name: &str, mut add: impl FnMut(&mut Cat, String)) {
    add(root.sub(&[project, dataset]), name.to_string());
    add(root.sub(&[dataset]), name.to_string());
    add(root, format!("{project}.{dataset}.{name}"));
    add(root, format!("{dataset}.{name}"));
    add(root.sub(&[project]), format!("{dataset}.{name}"));
}

fn build_catalog(schema: &J) -> Res<J> {
    let project = str_of(schema, "project")?;
    let mut root = Cat { name: "root".into(), ..Default::default() };
    let add_table = |root: &mut Cat, t: &J, name: &str, extra_pseudo: &[J]| -> Res<()> {
        let dataset = str_of(t, "dataset")?;
        let mut columns = Vec::new();
        for c in list_of(t, "columns") {
            columns.push(json!({"name": str_of(c, "name")?, "type": column_type(c)?, "isWritableColumn": true}));
        }
        for c in list_of(t, "pseudo_columns").iter().chain(extra_pseudo) {
            columns.push(json!({"name": str_of(c, "name")?, "type": column_type(c)?, "isPseudoColumn": true, "isWritableColumn": false}));
        }
        let full = format!("{project}.{dataset}.{name}");
        register(root, project, dataset, name, |cat, leaf| {
            cat.tables.push(json!({"name": full, "column": columns, "nameInCatalog": leaf, "fullName": full}));
        });
        Ok(())
    };
    let mut families = Vec::new();
    for t in list_of(schema, "tables") {
        add_table(&mut root, t, str_of(t, "name")?, &[])?;
        // A wildcard family `events_*` is emulated as one more table with the pseudo-column _TABLE_SUFFIX.
        if let Some(family) = t.get("wildcard_family").and_then(J::as_str) {
            let key = format!("{}.{family}", str_of(t, "dataset")?);
            if !families.contains(&key) {
                families.push(key);
                add_table(&mut root, t, &format!("{family}*"), &[json!({"name": "_TABLE_SUFFIX", "type": "STRING"})])?;
            }
        }
    }
    for f in list_of(schema, "functions") {
        let fixed = |t: &str| -> Res<J> { Ok(json!({"kind": "ARG_KIND_EXPR_FIXED", "type": TypeText::parse(t)?, "numOccurrences": 1})) };
        let mut arguments = Vec::new();
        for a in list_of(f, "arguments") {
            arguments.push(fixed(str_of(a, "type")?)?);
        }
        let signature = json!({"argument": arguments, "returnType": fixed(str_of(f, "returns")?)?});
        register(&mut root, project, str_of(f, "dataset")?, str_of(f, "name")?, |cat, leaf| {
            cat.functions.push(json!({"namePath": [leaf], "group": UDF_GROUP, "mode": "SCALAR", "signature": [signature]}));
        });
    }
    Ok(root.to_json())
}

// ---------------------------------------------------------------------------------------------
// The module: the nine imports it needs, written by hand (no file system, no network, fixed clock)
// ---------------------------------------------------------------------------------------------

const WASI_ESUCCESS: i32 = 0;
const WASI_EBADF: i32 = 8;
const WASI_ENOSYS: i32 = 52;

/// What the module wrote to stdout / stderr.
#[derive(Default)]
struct Host {
    written: Vec<u8>,
}

fn memory_of(caller: &mut Caller<'_, Host>) -> wasmtime::Result<Memory> {
    match caller.get_export("memory") {
        Some(Extern::Memory(m)) => Ok(m),
        _ => Err(wasmtime::Error::msg("the module exports no memory")),
    }
}

fn read_u32(data: &[u8], at: usize) -> wasmtime::Result<u32> {
    let bytes = data.get(at..at + 4).ok_or_else(|| wasmtime::Error::msg("address outside the memory"))?;
    Ok(u32::from_le_bytes(bytes.try_into().unwrap()))
}

fn write_bytes(caller: &mut Caller<'_, Host>, at: i32, bytes: &[u8]) -> wasmtime::Result<()> {
    let memory = memory_of(caller)?;
    memory.write(caller, at as u32 as usize, bytes).map_err(|_| wasmtime::Error::msg("address outside the memory"))
}

fn link_imports(linker: &mut Linker<Host>) -> wasmtime::Result<()> {
    let wasi = "wasi_snapshot_preview1";
    linker.func_wrap(wasi, "fd_write", |mut caller: Caller<'_, Host>, fd: i32, iovs: i32, n: i32, written_ptr: i32| -> wasmtime::Result<i32> {
        if fd != 1 && fd != 2 {
            return Ok(WASI_EBADF);
        }
        let memory = memory_of(&mut caller)?;
        let mut chunk = Vec::new();
        {
            let data = memory.data(&caller);
            for i in 0..n as u32 as usize {
                let ptr = read_u32(data, iovs as u32 as usize + i * 8)? as usize;
                let len = read_u32(data, iovs as u32 as usize + i * 8 + 4)? as usize;
                chunk.extend_from_slice(data.get(ptr..ptr + len).ok_or_else(|| wasmtime::Error::msg("address outside the memory"))?);
            }
        }
        write_bytes(&mut caller, written_ptr, &(chunk.len() as u32).to_le_bytes())?;
        caller.data_mut().written.extend_from_slice(&chunk);
        Ok(WASI_ESUCCESS)
    })?;
    linker.func_wrap(wasi, "fd_read", |_: i32, _: i32, _: i32, _: i32| WASI_EBADF)?;
    linker.func_wrap(wasi, "fd_close", |_: i32| WASI_ESUCCESS)?;
    linker.func_wrap(wasi, "fd_seek", |_: i32, _: i64, _: i32, _: i32| WASI_ENOSYS)?;
    // A fixed clock: nothing the analyzer answers may depend on the time of the run.
    linker.func_wrap(wasi, "clock_time_get", |mut caller: Caller<'_, Host>, _: i32, _: i64, time_ptr: i32| -> wasmtime::Result<i32> {
        write_bytes(&mut caller, time_ptr, &0u64.to_le_bytes())?;
        Ok(WASI_ESUCCESS)
    })?;
    // An empty environment.
    linker.func_wrap(wasi, "environ_sizes_get", |mut caller: Caller<'_, Host>, count_ptr: i32, size_ptr: i32| -> wasmtime::Result<i32> {
        write_bytes(&mut caller, count_ptr, &0u32.to_le_bytes())?;
        write_bytes(&mut caller, size_ptr, &0u32.to_le_bytes())?;
        Ok(WASI_ESUCCESS)
    })?;
    linker.func_wrap(wasi, "environ_get", |_: i32, _: i32| WASI_ESUCCESS)?;
    linker.func_wrap(wasi, "proc_exit", |code: i32| -> wasmtime::Result<()> {
        Err(wasmtime::Error::msg(format!("the module exited with code {code}")))
    })?;
    linker.func_wrap("env", "emscripten_notify_memory_growth", |_: i32| {})?;
    Ok(())
}

struct Analyzer {
    store: Store<Host>,
    instance: Instance,
    memory: Memory,
}

impl Analyzer {
    fn new(engine: &Engine, module: &Module) -> Res<Analyzer> {
        let mut linker = Linker::new(engine);
        link_imports(&mut linker)?;
        let mut store = Store::new(engine, Host::default());
        let instance = linker.instantiate(&mut store, module)?;
        let memory = instance.get_memory(&mut store, "memory").ok_or("the module exports no memory")?;
        instance.get_typed_func::<(), ()>(&mut store, "googlesql_init")?.call(&mut store, ())?;
        Ok(Analyzer { store, instance, memory })
    }

    /// The upstream version the module reports (a NUL-terminated string).
    fn version(&mut self) -> Res<String> {
        let ptr = self.instance.get_typed_func::<(), i32>(&mut self.store, "googlesql_version")?.call(&mut self.store, ())? as u32 as usize;
        let data = self.memory.data(&self.store);
        let end = data[ptr..].iter().position(|b| *b == 0).ok_or("unterminated version string")?;
        Ok(String::from_utf8(data[ptr..ptr + end].to_vec())?)
    }

    /// One call of the module's ABI: request bytes in; `(status, payload)` out. The module answers
    /// with a block `u32 size (little endian), u8 status, payload of size - 1 bytes`.
    fn call(&mut self, function: &str, request: &[u8]) -> Res<(u8, Vec<u8>)> {
        let s = &mut self.store;
        let malloc = self.instance.get_typed_func::<i32, i32>(&mut *s, "malloc")?;
        let free = self.instance.get_typed_func::<i32, ()>(&mut *s, "free")?;
        let release = self.instance.get_typed_func::<i32, ()>(&mut *s, "googlesql_free")?;
        let run = self.instance.get_typed_func::<(i32, i32), i32>(&mut *s, function)?;
        let input = malloc.call(&mut *s, request.len() as i32)?;
        self.memory.write(&mut *s, input as u32 as usize, request)?;
        let result = run.call(&mut *s, (input, request.len() as i32));
        free.call(&mut *s, input)?;
        let out = result? as u32 as usize;
        let data = self.memory.data(&*s);
        let size = read_u32(data, out)? as usize;
        let status = data[out + 4];
        let payload = data[out + 5..out + 4 + size].to_vec();
        release.call(&mut *s, out as i32)?;
        Ok((status, payload))
    }
}

/// The compiled module: from the cache file if one is given and exists, else compiled now.
fn load_module(engine: &Engine, wasm: &[u8], cache: Option<&Path>) -> Res<(Module, &'static str)> {
    if let Some(path) = cache {
        if path.exists() {
            // SAFETY (trust boundary, see the header): the file is native code written by this program.
            return Ok((unsafe { Module::deserialize_file(engine, path)? }, "loaded from --module-cache"));
        }
    }
    let module = Module::from_binary(engine, wasm)?;
    if let Some(path) = cache {
        std::fs::write(path, module.serialize()?)?;
        return Ok((module, "compiled, then written to --module-cache"));
    }
    Ok((module, "compiled (no cache)"))
}

// ---------------------------------------------------------------------------------------------
// Response -> hand-over document
// ---------------------------------------------------------------------------------------------

/// The number of unknown fields in the message and in every message below it. A field the
/// schema does not know is not in the JSON; it must be seen here, or it would vanish silently.
fn unknown_fields(m: &DynamicMessage) -> usize {
    fn in_value(v: &Value) -> usize {
        match v {
            Value::Message(m) => unknown_fields(m),
            Value::List(xs) => xs.iter().map(in_value).sum(),
            Value::Map(kv) => kv.values().map(in_value).sum(),
            _ => 0,
        }
    }
    m.unknown_fields().count() + m.fields().map(|(_, v)| in_value(v)).sum::<usize>()
}

/// Proto JSON: lowerCamelCase names, enums by name, 64-bit integers as strings, bytes in base64;
/// a field with presence is written when present (also with its default value), else omitted.
fn proto_json(m: &DynamicMessage) -> Res<J> {
    let options = SerializeOptions::new().skip_default_fields(true).stringify_64_bit_integers(true).use_enum_numbers(false).use_proto_field_name(false);
    Ok(m.serialize_with_options(serde_json::value::Serializer, &options)?)
}

fn write(path: PathBuf, bytes: &[u8]) -> Res<()> {
    std::fs::write(&path, bytes).map_err(|e| format!("cannot write {}: {e}", path.display()).into())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("gsql-handover: {e}");
        std::process::exit(1);
    }
}

fn run() -> Res<()> {
    let args = parse_args()?;
    let t_start = Instant::now();

    // Schema of the protos and what identifies it.
    let t = Instant::now();
    let (pool, adapted_schema_files) = load_pool(&args.schemas)?;
    let schema_ms = ms(t);
    let request_desc = message(&pool, "googlesql.local_service.AnalyzeRequest")?;
    let response_desc = message(&pool, "googlesql.local_service.AnalyzeResponse")?;
    let features = maximum_features(&pool)?;
    let kinds = statement_kinds(&pool)?;
    let proto_schema_sha = proto_schema_sha256(&args.schemas)?;
    let resolved_ast_sha = sha256_hex(&std::fs::read(args.schemas.join("googlesql/resolved_ast/resolved_ast.proto"))?);

    // Inputs.
    let catalog_bytes = std::fs::read(&args.catalog)?;
    let catalog = build_catalog(&serde_json::from_slice(&catalog_bytes)?)?;
    let statements: J = serde_json::from_slice(&std::fs::read(&args.statements)?)?;
    std::fs::create_dir_all(&args.out)?;

    // The analyzer.
    let wasm = std::fs::read(&args.module)?;
    let t = Instant::now();
    let engine = Engine::default();
    let (module, module_how) = load_module(&engine, &wasm, args.module_cache.as_deref())?;
    let module_load_ms = ms(t);
    let t = Instant::now();
    let mut analyzer = Analyzer::new(&engine, &module)?;
    let init_ms = ms(t);

    let version = analyzer.version()?;
    let wasm_sha = sha256_hex(&wasm);
    let catalog_sha = sha256_hex(&catalog_bytes);
    let analyzer_json = |parameters: Option<&J>| {
        let mut a = Map::new();
        a.insert("build".into(), json!(BUILD));
        a.insert("route".into(), json!("rust-wasmtime"));
        a.insert("upstream_version".into(), json!(version));
        a.insert("wasm_sha256".into(), json!(wasm_sha));
        a.insert("proto_schema_sha256".into(), json!(proto_schema_sha));
        a.insert("resolved_ast_proto_sha256".into(), json!(resolved_ast_sha));
        let mut options = Map::new();
        options.insert("product_mode".into(), json!("PRODUCT_EXTERNAL"));
        options.insert("language_features".into(), json!("maximum-released"));
        options.insert("enabled_feature_count".into(), json!(features.len()));
        options.insert("statement_kinds".into(), json!("all"));
        options.insert("default_timezone".into(), json!("UTC"));
        if let Some(p) = parameters {
            options.insert("parameters".into(), p.clone());
        }
        a.insert("options".into(), J::Object(options));
        a.insert("catalog_sha256".into(), json!(catalog_sha));
        J::Object(a)
    };

    let mut cases = Vec::new();
    let mut timings = Vec::new();
    let mut first_result_ms = None;
    for statement in list_of(&statements, "statements") {
        let id = str_of(statement, "id")?;
        let sql = str_of(statement, "sql")?;
        let mut parameters = Vec::new();
        let mut query_parameters = Vec::new();
        for p in list_of(statement, "parameters") {
            let (name, ty) = (str_of(p, "name")?, str_of(p, "type")?);
            parameters.push(json!({"name": name, "type": ty}));
            query_parameters.push(json!({"name": name, "type": TypeText::parse(ty)?}));
        }

        let t = Instant::now();
        let request = json!({
            "options": {
                "languageOptions": {"productMode": "PRODUCT_EXTERNAL", "enabledLanguageFeatures": features, "supportedStatementKinds": kinds},
                "queryParameters": query_parameters,
                "errorMessageMode": "ERROR_MESSAGE_ONE_LINE",
                "defaultTimezone": "UTC",
            },
            "simpleCatalog": catalog,
            "sqlStatement": sql,
        });
        let request_bytes = DynamicMessage::deserialize(request_desc.clone(), request)?.encode_to_vec();
        let encode_ms = ms(t);

        let t = Instant::now();
        // The single-statement entry point first. Only if it refuses the input, the script entry
        // point is tried: it analyses several statements in order (a CREATE FUNCTION defines its
        // function for the later ones) and returns the LAST statement's tree only. Which entry
        // point answered is handed over, so that the reader can refuse a tree that depends on
        // statements it was not given.
        let mut entry_point = "googlesql_analyze";
        let (mut status, mut payload) = analyzer.call(entry_point, &request_bytes)?;
        if status != 0 {
            let (script_status, script_payload) = analyzer.call("googlesql_analyze_script", &request_bytes)?;
            if script_status == 0 {
                entry_point = "googlesql_analyze_script";
                (status, payload) = (script_status, script_payload);
            }
        }
        let analyze_ms = ms(t);

        let t = Instant::now();
        let mut doc = Map::new();
        doc.insert("format".into(), json!("flowtract-prototype-handover/1"));
        doc.insert("analyzer".into(), analyzer_json(Some(&J::Array(parameters))));
        doc.insert("statement".into(), json!({"id": id, "sql_sha256": sha256_hex(sql.as_bytes())}));
        let mut case = Map::new();
        case.insert("id".into(), json!(id));
        if status != 0 {
            let error = String::from_utf8_lossy(&payload).into_owned();
            doc.insert("verdict".into(), json!("rejected"));
            doc.insert("error".into(), json!(error));
            case.insert("verdict".into(), json!("rejected"));
            case.insert("error".into(), json!(error));
        } else {
            let response = DynamicMessage::decode(response_desc.clone(), payload.as_slice())?;
            let resume = response.get_field_by_name("resume_byte_position").filter(|_| response.has_field_by_name("resume_byte_position")).and_then(|v| v.as_i32());
            let rest_is_blank = match resume {
                Some(at) => json!(sql.as_bytes()[(at as usize).min(sql.len())..].iter().all(|b| b.is_ascii_whitespace() || *b == b';')),
                None => J::Null,
            };
            let resolved = match response.has_field_by_name("resolved_statement") {
                true => proto_json(response.get_field_by_name("resolved_statement").unwrap().as_message().ok_or("resolved_statement is not a message")?)?,
                false => J::Null,
            };
            doc.insert("verdict".into(), json!("accepted"));
            doc.insert("entry_point".into(), json!(entry_point));
            doc.insert("rest_is_blank".into(), rest_is_blank);
            doc.insert("unknown_fields".into(), json!(unknown_fields(&response)));
            doc.insert("resolved".into(), resolved);
            write(args.out.join(format!("{id}.response.pb")), &payload)?;
            case.insert("verdict".into(), json!("accepted"));
            case.insert("response_sha256".into(), json!(sha256_hex(&payload)));
            case.insert("response_bytes".into(), json!(payload.len()));
        }
        let handover = serde_json::to_string(&J::Object(doc))? + "\n";
        write(args.out.join(format!("{id}.handover.json")), handover.as_bytes())?;
        let to_json_ms = ms(t);
        first_result_ms.get_or_insert_with(|| ms(t_start));
        case.insert("handover_bytes".into(), json!(handover.len()));
        cases.push(J::Object(case));
        timings.push(json!({"id": id, "analyze_ms": analyze_ms, "encode_ms": encode_ms, "to_json_ms": to_json_ms}));
    }

    let analysis = json!({"analyzer": analyzer_json(None), "schema_files_read_as_proto2": adapted_schema_files, "cases": cases});
    write(args.out.join("analysis.json"), (serde_json::to_string_pretty(&analysis)? + "\n").as_bytes())?;
    let timing = json!({
        "note": "not deterministic; milliseconds",
        "proto_schema_compile_ms": schema_ms,
        "module_load_ms": module_load_ms,
        "module_load": module_how,
        "init_ms": init_ms,
        "start_to_first_result_ms": first_result_ms,
        "total_ms": ms(t_start),
        "module_output_bytes": analyzer.store.data().written.len(),
        "cases": timings,
    });
    write(args.out.join("timing.json"), (serde_json::to_string_pretty(&timing)? + "\n").as_bytes())?;
    if !analyzer.store.data().written.is_empty() {
        eprintln!("gsql-handover: the module wrote to stdout/stderr:\n{}", String::from_utf8_lossy(&analyzer.store.data().written));
    }
    Ok(())
}
