//! `flowtract read`: the document handed to the Lean reader, and the rendering of its
//! answer. Pure; no I/O.
//!
//! Nothing here knows a field of a Dataform or dbt artifact, a format version or an
//! option of the command: which field means what, what is unsupported, whether several
//! artifacts fit together, the dependency order, the outcome and the exit code are decided
//! by the definitions of the formal specification, run by the reader (`flowtract-read`).
//! This module only
//!
//! * describes the bytes of a file: length, SHA-256, and either the JSON value they are
//!   (read strictly, see `value`) or their text, or the reason why they are neither;
//! * puts these descriptions and the options as typed into the input document
//!   (`flowtract-read-input/2`). The JSON value of a file is handed over in a form that
//!   keeps the order of the members of every object as the file wrote it (`in_order`):
//!   the reader's JSON parser does not keep the order of the members of an object;
//! * checks that the answer has the envelope of `flowtract-read-output/2` and takes the
//!   exit code and the output format the answer states;
//! * renders the answer as plain text. The rendering is generic: every member of the
//!   answer is shown under the name it has, so that a field this code does not know stays
//!   visible. The only fields treated by name are listed in `HIDDEN_TEXT` (their text is
//!   not printed) and `FIRST` (they come first in their object; the reader writes the
//!   members of an object in alphabetical order).
//!
//! Trust boundary: SHA-256 (`sha256`), the JSON reader and writer (`value`), and the
//! rendering. The plain-text rendering is a convenience for people; the answer document
//! (`--format json`) is the result.

use crate::sha256::sha256;
use crate::value::{self, Res, Value};

pub const INPUT_SCHEMA: &str = "flowtract-read-input/2";
pub const OUTPUT_SCHEMA: &str = "flowtract-read-output/2";

/// Members of the answer whose text is not printed by the plain-text rendering (compiled
/// SQL): their length is shown instead. The digest the reader computed is a member of its
/// own and is shown like any other.
const HIDDEN_TEXT: &[&str] = &["createSql", "query"];

/// Members shown before the others of the same object, in this order. Order of display
/// only: no member is left out.
const FIRST: &[&str] = &["outcome", "exit", "message", "name", "id", "kind", "option", "path", "node", "feature"];

fn ordered(xs: &[(String, Value)]) -> Vec<&(String, Value)> {
    let mut out: Vec<&(String, Value)> = Vec::new();
    for name in FIRST {
        out.extend(xs.iter().filter(|(k, _)| k == name));
    }
    out.extend(xs.iter().filter(|(k, _)| !FIRST.contains(&k.as_str())));
    out
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    sha256(bytes).iter().map(|b| format!("{:02x}", b)).collect()
}

fn described(key: &str, name: &str, bytes: &[u8]) -> Vec<(String, Value)> {
    vec![
        (key.to_string(), Value::s(name)),
        ("sha256".to_string(), Value::s(&sha256_hex(bytes))),
        ("bytes".to_string(), Value::n(bytes.len())),
    ]
}

/// A JSON value in the form in which the input document carries the content of a file:
/// an object is `{"o":[[key, value], ...]}` with its members in the order of the file, an
/// array is `{"a":[...]}`, every other value is itself. Nothing is dropped, renamed or
/// reordered; the reader turns the form back into the value.
pub fn in_order(v: Value) -> Value {
    match v {
        Value::Obj(ms) => Value::Obj(vec![(
            "o".to_string(),
            Value::Arr(ms.into_iter().map(|(k, x)| Value::Arr(vec![Value::Str(k), in_order(x)])).collect()),
        )]),
        Value::Arr(xs) => Value::Obj(vec![("a".to_string(), Value::Arr(xs.into_iter().map(in_order).collect()))]),
        other => other,
    }
}

/// What is said of a file in UTF-16: `>` of Windows PowerShell 5.1 writes one.
const UTF16: &str = "the file is UTF-16 and not UTF-8 (Windows PowerShell writes UTF-16 with >); write it again through cmd, which keeps the bytes: cmd /c \"<the command> > <file>\"";

/// A file read as JSON: `json` (the value, in the form of `in_order`) if the bytes are one
/// JSON value, else `error`.
pub fn json_file(name: &str, bytes: &[u8]) -> Value {
    let mut m = described("name", name, bytes);
    let parsed = match std::str::from_utf8(bytes) {
        Ok(t) => value::parse(t),
        Err(_) if bytes.starts_with(&[0xff, 0xfe]) || bytes.starts_with(&[0xfe, 0xff]) => Err(UTF16.to_string()),
        Err(e) => Err(format!("not UTF-8 at byte {}", e.valid_up_to())),
    };
    match parsed {
        Ok(v) => {
            m.push(("json".to_string(), in_order(v)));
            m.push(("error".to_string(), Value::s("")));
        }
        Err(e) => m.push(("error".to_string(), Value::s(&e))),
    }
    Value::Obj(m)
}

/// A file read as text: `text` if the bytes are UTF-8, else `error`.
pub fn text_file(path: &str, bytes: &[u8]) -> Value {
    let mut m = described("path", path, bytes);
    match std::str::from_utf8(bytes) {
        Ok(t) => {
            m.push(("text".to_string(), Value::s(t)));
            m.push(("error".to_string(), Value::s("")));
        }
        Err(e) => m.push(("error".to_string(), Value::s(&format!("not UTF-8 at byte {}", e.valid_up_to())))),
    }
    Value::Obj(m)
}

/// An entry whose content was not read (`key` is `name` or `path`): no digest, no length,
/// no content, and the reason.
pub fn not_read(key: &str, name: &str, error: &str) -> Value {
    Value::Obj(vec![
        (key.to_string(), Value::s(name)),
        ("sha256".to_string(), Value::s("")),
        ("bytes".to_string(), Value::n(0)),
        ("error".to_string(), Value::s(error)),
    ])
}

/// What one `--compiled` / `--compiled-incremental` / `--compiled-full-refresh` names on disk.
pub fn artifact(option: &str, kind: &str, detail: &str, files: Vec<Value>, texts: Vec<Value>) -> Value {
    Value::Obj(vec![
        ("option".to_string(), Value::s(option)),
        ("kind".to_string(), Value::s(kind)),
        ("detail".to_string(), Value::s(detail)),
        ("files".to_string(), Value::Arr(files)),
        ("texts".to_string(), Value::Arr(texts)),
    ])
}

/// The input document: the options as typed, in order, and the artifacts.
pub fn input(options: &[(String, String)], artifacts: Vec<Value>) -> Value {
    Value::Obj(vec![
        ("schema".to_string(), Value::s(INPUT_SCHEMA)),
        ("operation".to_string(), Value::s("read")),
        (
            "options".to_string(),
            Value::Arr(options.iter().map(|(k, v)| Value::Arr(vec![Value::s(k), Value::s(v)])).collect()),
        ),
        ("artifacts".to_string(), Value::Arr(artifacts)),
    ])
}

/// The answer of the reader, as far as this side looks at it.
#[derive(Debug)]
pub struct Answer {
    /// The exit code the answer states: 0, 2, 3 or 4.
    pub exit: i32,
    /// Whether the answer asks to be printed as the document itself.
    pub json: bool,
    pub doc: Value,
}

/// Reads the answer document. An error means the reader did not answer in the form of
/// this version: a failure of the processing, never a statement about the input.
pub fn answer(text: &str) -> Res<Answer> {
    let doc = value::parse(text)?;
    match doc.get("schema").and_then(Value::str) {
        Some(OUTPUT_SCHEMA) => {}
        Some(other) => return Err(format!("the answer has the schema {:?}, expected {:?}", other, OUTPUT_SCHEMA)),
        None => return Err("the answer names no schema".to_string()),
    }
    if doc.get("outcome").and_then(Value::str).is_none() {
        return Err("the answer names no outcome".to_string());
    }
    let exit = match doc.get("exit") {
        Some(Value::Num(n)) => match n.as_str() {
            "0" => 0,
            "2" => 2,
            "3" => 3,
            "4" => 4,
            other => return Err(format!("the answer states the exit code {}, which the reading does not have", other)),
        },
        _ => return Err("the answer states no exit code".to_string()),
    };
    let json = doc.get("format").and_then(Value::str) == Some("json");
    Ok(Answer { exit, json, doc })
}

/// A string on one line, without characters that act on a terminal.
fn shown(s: &str) -> String {
    let mut o = String::new();
    for c in s.chars() {
        match c {
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            c if c.is_control() || matches!(c, '\u{2028}' | '\u{2029}' | '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}') => {
                o.push_str(&format!("\\u{{{:x}}}", c as u32))
            }
            c => o.push(c),
        }
    }
    o
}

/// A member that takes no line of its own.
fn scalar(key: &str, v: &Value) -> Option<String> {
    match v {
        Value::Null => Some("(none)".to_string()),
        Value::Bool(b) => Some(b.to_string()),
        Value::Num(n) => Some(n.clone()),
        Value::Str(s) if HIDDEN_TEXT.contains(&key) => Some(format!("(text of {} bytes, not shown)", s.len())),
        Value::Str(s) if s.is_empty() => Some("\"\"".to_string()),
        Value::Str(s) => Some(shown(s)),
        Value::Arr(xs) if xs.is_empty() => Some("(empty)".to_string()),
        Value::Obj(xs) if xs.is_empty() => Some("(empty)".to_string()),
        _ => None,
    }
}

/// A list or object written on the rest of a line, if all it holds are scalars.
fn inline(v: &Value) -> Option<String> {
    match v {
        // sentences are not joined: a list with an item that has a space takes a line per item
        Value::Arr(xs) => xs
            .iter()
            .map(|x| scalar("", x).filter(|t| !matches!(x, Value::Str(_)) || !t.contains(' ')))
            .collect::<Option<Vec<_>>>()
            .map(|p| p.join(", ")),
        Value::Obj(xs) => ordered(xs)
            .into_iter()
            .map(|(k, x)| scalar(k, x).map(|t| format!("{}={}", shown(k), t)))
            .collect::<Option<Vec<_>>>()
            .map(|p| p.join(", ")),
        _ => None,
    }
}

fn members(out: &mut String, indent: usize, xs: &[(String, Value)]) {
    for (k, v) in ordered(xs) {
        let pad = " ".repeat(indent);
        if let Some(t) = scalar(k, v).or_else(|| inline(v)) {
            out.push_str(&format!("{}{}: {}\n", pad, shown(k), t));
            continue;
        }
        out.push_str(&format!("{}{}:\n", pad, shown(k)));
        match v {
            Value::Obj(ys) => members(out, indent + 2, ys),
            Value::Arr(ys) => items(out, indent + 2, ys),
            _ => {}
        }
    }
}

fn items(out: &mut String, indent: usize, xs: &[Value]) {
    for x in xs {
        let pad = " ".repeat(indent);
        if let Some(t) = scalar("", x).or_else(|| inline(x)) {
            out.push_str(&format!("{}- {}\n", pad, t));
            continue;
        }
        match x {
            Value::Obj(ys) => {
                // the first member on the line of the dash
                let mut block = String::new();
                members(&mut block, indent + 2, ys);
                out.push_str(&pad);
                out.push_str("- ");
                out.push_str(&block[indent + 2..]);
            }
            Value::Arr(ys) => {
                out.push_str(&format!("{}-\n", pad));
                items(out, indent + 2, ys);
            }
            _ => {}
        }
    }
}

/// The answer as plain text: outcome, exit code and message first, then every other
/// member.
pub fn render(doc: &Value) -> String {
    let Value::Obj(xs) = doc else {
        return format!("{}\n", doc.text());
    };
    let mut out = String::new();
    members(&mut out, 0, xs);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rendering_keeps_every_member_and_no_control_character() {
        // the trust boundary of the plain-text rendering: nothing is dropped except the
        // text of the members named in HIDDEN_TEXT, and nothing acts on a terminal
        let text = r#"{"schema":"flowtract-read-output/2","format":"human","report":{"future":{"deep":[{"x":[1,[2]]}]},
            "nodes":[{"name":"a\u001b[31m","createSql":"SELECT 1\n","createSqlSha256":"ab","incremental":null,"deps":["p","q"],
            "method":{"kind":"mergeByKey","columns":["k"]}}],"order":null,"problems":[],"notes":["one sentence","two"]},"message":"m","exit":3,"outcome":"input"}"#;
        let a = answer(text).unwrap();
        assert_eq!((a.exit, a.json), (3, false));
        let r = render(&a.doc);
        assert!(r.starts_with("outcome: input\nexit: 3\nmessage: m\n"), "{}", r);
        for part in ["future:", "deep:", "x:", "- 2", "name: a\\u{1b}[31m", "createSql: (text of 9 bytes, not shown)", "createSqlSha256: ab",
            "incremental: (none)", "deps: p, q", "kind: mergeByKey", "columns: k", "order: (none)", "problems: (empty)", "notes:\n    - one sentence\n    - two\n", "schema: ", "format: human"]
        {
            assert!(r.contains(part), "missing {:?} in:\n{}", part, r);
        }
        assert!(!r.contains("SELECT") && !r.chars().any(|c| c.is_control() && c != '\n'));
        // an answer this version cannot act on is refused
        for bad in [
            r#"{"schema":"flowtract-read-output/1","outcome":"delivered","exit":0}"#,
            r#"{"schema":"flowtract-read-output/2","outcome":"delivered","exit":5}"#,
            r#"{"schema":"flowtract-read-output/2","outcome":"delivered","exit":"0"}"#,
            r#"{"schema":"flowtract-read-output/2","exit":0}"#,
            r#"{"outcome":"delivered","exit":0}"#,
            "",
        ] {
            assert!(answer(bad).is_err(), "accepted: {}", bad);
        }
    }
}
