//! The catalog data of one project, from the display model.
//!
//! The model is regrouped, not interpreted: what a person reads first (requirements,
//! purposes, the list of declarations) goes into `catalog.json`; the declarations a
//! person wrote go into one part per module (`decl/<n>.json`); complete forms and
//! generated declarations into `full/<n>.json`; declarations of libraries into
//! `external.json`;
//! what a comparison found into `diff.json`. Every declaration is held once.

use std::collections::HashMap;

use crate::sha256::sha256;
use crate::textdiff;
use crate::value::{Res, Value};

pub const FORMAT: &str = "flowtract-catalog-2";
pub const MODEL_FORMAT: &str = "flowtract-display-6";

pub struct Options {
    pub id: String,
    pub title: String,
    pub about: String,
    /// Group name and heading of each index of requirements.
    pub groups: Vec<(String, String)>,
    /// How the data was made: label and text.
    pub made: Vec<(String, String)>,
    /// What the caller calls the revision of the requirements (for example a commit
    /// identifier) and that of the baseline; empty: not given. Shown as given: nothing
    /// here reads a version control system or checks the label.
    pub revision: String,
    pub baseline_revision: String,
    /// The saved verification results the caller named, each with what it was compared with, as the verifier
    /// gave them (`Flowtract.Verify.Saved.shownJson`); carried unread as the part `results.json`, which
    /// `catalog.json` then names in its member `savedResults`.
    pub saved_results: Option<Value>,
    /// The states of proof the saved results give, as the verifier computed them by the definitions of the
    /// specification (`Flowtract.Verify.Status`): carried unread as the member `status` of `catalog.json`.
    pub saved_status: Option<Value>,
    /// Which projects (`project`, `baseline`) were read from compiled modules that are not known to be those of
    /// their present sources; the member `notCurrent` of `project` is there only if there is one.
    pub not_current: Vec<&'static str>,
}

pub fn hex(d: &[u8]) -> String {
    d.iter().map(|b| format!("{:02x}", b)).collect()
}

fn obj(xs: Vec<(&str, Value)>) -> Value {
    Value::Obj(xs.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}

fn need(v: &mut Value, key: &str) -> Res<Value> {
    v.take(key).ok_or_else(|| format!("model: {} is missing", key))
}

/// The rows of the comparison of two source texts. Same, removed and added lines are
/// named by their numbers; a replaced line also carries both lines cut into the pieces
/// that differ and the pieces that do not.
fn text_rows(old: &str, new: &str) -> Value {
    let a: Vec<&str> = old.lines().collect();
    let b: Vec<&str> = new.lines().collect();
    let pieces = |line: &str, flags: &[bool]| -> Value {
        let mut out: Vec<Value> = Vec::new();
        let mut cur = String::new();
        let mut state: Option<bool> = None;
        for (c, f) in line.chars().zip(flags.iter()) {
            if state != Some(*f) {
                if let Some(s) = state {
                    out.push(Value::Arr(vec![Value::Bool(s), Value::Str(std::mem::take(&mut cur))]));
                }
                state = Some(*f);
            }
            cur.push(c);
        }
        if let Some(s) = state {
            out.push(Value::Arr(vec![Value::Bool(s), Value::Str(cur)]));
        }
        Value::Arr(out)
    };
    Value::Arr(
        textdiff::rows(&a, &b)
            .into_iter()
            .map(|r| match r {
                textdiff::Row::Same(i, j) => Value::Arr(vec![Value::s("="), Value::n(i), Value::n(j)]),
                textdiff::Row::Removed(i) => Value::Arr(vec![Value::s("-"), Value::n(i), Value::Null]),
                textdiff::Row::Added(j) => Value::Arr(vec![Value::s("+"), Value::Null, Value::n(j)]),
                textdiff::Row::Changed(i, j) => {
                    let (da, db) = textdiff::within(a[i - 1], b[j - 1]);
                    Value::Arr(vec![Value::s("~"), Value::n(i), Value::n(j), pieces(a[i - 1], &da), pieces(b[j - 1], &db)])
                }
            })
            .collect(),
    )
}

/// The files of the catalog data, by relative path, in a fixed order; `catalog.json`
/// last, because it lists the others with their digests.
pub fn split(mut model: Value, opts: &Options) -> Res<Vec<(String, String)>> {
    if model.get("format").and_then(Value::str) != Some(MODEL_FORMAT) {
        return Err(format!("model: not a display model of this version ({})", MODEL_FORMAT));
    }
    let mut files: Vec<(String, String)> = Vec::new();
    let mut index: Vec<Value> = Vec::new();
    let mut sources: HashMap<String, String> = HashMap::new();
    let mut modules_out: Vec<Value> = Vec::new();

    let flags = |d: &Value| -> usize {
        let Some(v) = d.get("views") else { return 0 };
        let has = |k: &str| v.get(k).map_or(false, |x| !x.is_null());
        let table = v.get("table").map_or(false, |t| !t.is_null() && t.get("none").is_none());
        (has("tree") as usize) | ((table as usize) << 1) | ((has("fields") as usize) << 2)
    };
    let entry = |d: &Value, module: i64, part: usize, index: &mut Vec<Value>| {
        let name = d.get("name").and_then(Value::str).unwrap_or("").to_string();
        index.push(Value::Arr(vec![
            Value::Str(name),
            Value::Num(module.to_string()),
            Value::n(part),
            d.get("kind").cloned().unwrap_or(Value::Null),
            Value::n(flags(d)),
        ]));
    };

    let Value::Arr(modules) = need(&mut model, "modules")? else { return Err("model: modules".into()) };
    for (mi, mut m) in modules.into_iter().enumerate() {
        let Value::Arr(decls) = need(&mut m, "decls")? else { return Err("model: decls".into()) };
        let mut written: Vec<Value> = Vec::new();
        let mut forms: Vec<(String, Value)> = Vec::new();
        let mut generated: Vec<Value> = Vec::new();
        let mut texts = 0;
        let mut names = 0;
        let mut readings: Vec<(String, Value)> = Vec::new();
        for mut d in decls {
            // the readings are a part of their own: a page without them reads nothing of it
            let reading = d.take("reading").filter(|r| !r.is_null());
            if let (Some(r), Some(name)) = (reading, d.get("name").and_then(Value::str)) {
                readings.push((name.to_string(), r));
            }
            match d.get("shown").and_then(Value::str) {
                Some("texts") => texts += 1,
                Some("name") => names += 1,
                _ => {}
            }
            let is_generated = d.get("parent").map_or(false, |p| !p.is_null());
            if is_generated {
                entry(&d, mi as i64, 1, &mut index);
                generated.push(d);
            } else {
                entry(&d, mi as i64, 0, &mut index);
                let name = d.get("name").and_then(Value::str).unwrap_or("").to_string();
                if let Some(s) = d.get("source").and_then(Value::str) {
                    sources.insert(name.clone(), s.to_string());
                }
                let tf = d.take("typeForm").unwrap_or(Value::Null);
                let vf = d.take("valueForm").unwrap_or(Value::Null);
                if d.get("shown").and_then(Value::str) == Some("content") {
                    forms.push((name, Value::Arr(vec![tf, vf])));
                }
                written.push(d);
            }
        }
        modules_out.push(obj(vec![
            ("name", m.take("name").unwrap_or(Value::Null)),
            ("file", m.take("file").unwrap_or(Value::Null)),
            ("docs", m.take("docs").unwrap_or(Value::Null)),
            ("imports", m.take("imports").unwrap_or(Value::Null)),
            ("written", Value::n(written.len())),
            ("texts", Value::n(texts)),
            ("names", Value::n(names)),
            ("generated", Value::n(generated.len())),
        ]));
        files.push((format!("decl/{}.json", mi), Value::Arr(written).text()));
        files.push((
            format!("full/{}.json", mi),
            obj(vec![("forms", Value::Obj(forms)), ("generated", Value::Arr(generated))]).text(),
        ));
        files.push((format!("reading/{}.json", mi), Value::Obj(readings).text()));
    }
    let Value::Arr(unplaced) = need(&mut model, "unplaced")? else { return Err("model: unplaced".into()) };
    // the goal of normal execution, the content of a proposition of the catalog, has a reading although it is declared
    // outside the project
    let mut readings: Vec<(String, Value)> = Vec::new();
    let unplaced: Vec<Value> = unplaced
        .into_iter()
        .map(|mut d| {
            let reading = d.take("reading").filter(|r| !r.is_null());
            if let (Some(r), Some(name)) = (reading, d.get("name").and_then(Value::str)) {
                readings.push((name.to_string(), r));
            }
            entry(&d, -1, 2, &mut index);
            d
        })
        .collect();
    files.push(("external.json".into(), Value::Arr(unplaced).text()));
    files.push(("reading/external.json".into(), Value::Obj(readings).text()));

    files.push(("readings.json".into(), need(&mut model, "readings")?.text()));
    // the quality check of the readings (`Flowtract.Reading.Quality`): for programs a part of
    // the catalog data, for people a text file beside it (not a part: the page does not read it)
    files.push(("quality.json".into(), need(&mut model, "quality")?.text()));
    let quality_text = match need(&mut model, "qualityText")? {
        Value::Str(s) => s,
        _ => return Err("model: qualityText is not a text".into()),
    };

    let reqs_out = need(&mut model, "requirements")?;
    if !matches!(reqs_out, Value::Arr(_)) {
        return Err("model: requirements".into());
    }

    // the comparison
    let diff = need(&mut model, "diff")?;
    let compared = !diff.is_null();
    if compared {
        let mut texts: Vec<(String, Value)> = Vec::new();
        for o in diff.get("oldDecls").map(Value::arr).unwrap_or(&[]) {
            let (Some(name), Some(old)) = (o.get("name").and_then(Value::str), o.get("source").and_then(Value::str)) else {
                continue;
            };
            if let Some(new) = sources.get(name) {
                if new != old {
                    texts.push((name.to_string(), text_rows(old, new)));
                }
            }
        }
        files.push((
            "diff.json".into(),
            obj(vec![
                ("diff", diff),
                ("declChanges", need(&mut model, "declChanges")?),
                ("declKinds", need(&mut model, "declKinds")?),
                ("textChanges", need(&mut model, "textChanges")?),
                ("text", Value::Obj(texts)),
            ])
            .text(),
        ));
    }

    if let Some(saved) = &opts.saved_results {
        files.push(("results.json".into(), saved.text()));
    }
    let parts: Vec<Value> = files
        .iter()
        .map(|(p, c)| Value::Arr(vec![Value::s(p), Value::Str(hex(&sha256(c.as_bytes()))), Value::n(c.len())]))
        .collect();
    files.push(("quality.txt".into(), quality_text));
    let pairs = |xs: &[(String, String)]| Value::Arr(xs.iter().map(|(a, b)| Value::Arr(vec![Value::s(a), Value::s(b)])).collect());
    let mut cat = vec![
        ("format", Value::s(FORMAT)),
        (
            "project",
            obj([vec![
                ("id", Value::s(&opts.id)),
                ("title", Value::s(&opts.title)),
                ("about", Value::s(&opts.about)),
                ("groups", pairs(&opts.groups)),
                ("requirements", Value::n(reqs_out.arr().len())),
                ("made", pairs(&opts.made)),
                ("lean", need(&mut model, "lean")?),
                ("roots", need(&mut model, "roots")?),
                ("compared", Value::Bool(compared)),
                ("revision", Value::s(&opts.revision)),
                ("baselineRevision", Value::s(&opts.baseline_revision)),
            ], if opts.not_current.is_empty() { vec![] } else { vec![("notCurrent", Value::Arr(opts.not_current.iter().map(|n| Value::s(n)).collect()))] }].concat()),
        ),
        ("requirements", reqs_out),
    ];
    for k in ["targets", "goals", "goalItems", "conditionCounts", "outline", "unlinked", "bareGoals", "diagnostics", "symbols", "supportedFunctions", "words", "premises", "schemas", "contracts", "runs", "projectDescription", "descriptionProblems"] {
        cat.push((k, need(&mut model, k)?));
    }
    if opts.saved_results.is_some() {
        cat.push(("savedResults", Value::s("results.json")));
    }
    if let Some(status) = &opts.saved_status {
        cat.push(("status", status.clone()));
    }
    cat.push(("modules", Value::Arr(modules_out)));
    cat.push(("index", Value::Arr(index)));
    cat.push(("parts", Value::Arr(parts)));
    files.push(("catalog.json".into(), obj(cat).text()));
    Ok(files)
}
