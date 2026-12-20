//! `docs --results`: the I/O around the reading of saved verification results.
//!
//! What this code does: it reads the files `*.flowtract-result.json` that lie directly in the directory named
//! (untrusted input: bytes to this code, apart from that they are UTF-8) and, if
//! `--compiled...` options are given, the compiled artifacts as `read` does, and hands both to the verifier
//! (`flowtract-verify --saved-results`) with the search path of the compiled project. Whether the command line
//! is acceptable, whether a saved result can be read, what it is compared with and what the comparison says
//! are decided there, by the definitions of the formal specification (`Flowtract.Verify.Saved`). Nothing is
//! built, translated or proved, and nothing is written here but, for the question to lake below, a temporary file that is removed (it stays when the program is killed). `flowtract verify` does not use this module:
//! there is no way from a saved result to a verification.
//!
//! **How much is read** is not limited by this code. The files are held whole in the memory of this program, which
//! needs about eight times their size (measured once, with 70 MB); the limits of the command line hold for the
//! programs it starts and not for itself.
//!
//! Also handed over: the source files of the project as they are now (`area::present_files`, the rule by which
//! `verify` copies them), which the verifier compares with the list a saved result recorded, so that an edited
//! source that was not compiled again is never passed over. Where the Lean sources differ and the answer matters,
//! the verifier asks (`askLake`, `Flowtract.Verify.Saved.asksLake`): this code then has `lake` say whether the
//! compiled project is up to date (`workspace::up_to_date`) and calls the verifier again with the answer, which
//! `Flowtract.Verify.Saved.compiledIsPresent` judges. No `lake` is started otherwise. Before the verifier is started
//! the packages are looked at (`packages::advice`): what to do, should the compiled modules not be loadable, is handed
//! over, so that the verifier has no words of its own for it.
//!
//! Decided here, because no definition does: a directory without such a file, a file that is not UTF-8, and a project without a `[verify]` table are unusable input (3).

use std::fs;
use std::path::Path;

use flowtract_core::value::{self, Value};

use crate::area;
use crate::bounded::{self, Bounds, Stopped};
use crate::read::{exchange_with, stable_input_document};
use crate::translate::{obj, protocol_of, values};
use crate::places::Places;
use crate::packages::{self, Lake};
use crate::{workspace, as_typed, shown, Outcome, Project};

/// The end of the name of a file with a saved result (`Verify.Saved.fileSuffix`).
const SUFFIX: &str = ".flowtract-result.json";

const VERIFIER: &str = "verifier flowtract-verify";

/// The options of `docs` that only serve the showing of saved results.
pub(crate) const OPTIONS: [&str; 7] = ["results", "framework", "dialect", "engine", "compiled", "compiled-incremental", "compiled-full-refresh"];

/// The files with a saved result directly in `dir`, sorted by name: name and content.
fn files(dir: &Path) -> Result<Vec<(String, String)>, Outcome> {
    let refused = |what: String| Outcome::Input(format!("--results {}: {}", shown(dir), what));
    let mut found = Vec::new();
    for entry in fs::read_dir(dir).map_err(|e| refused(e.to_string()))? {
        let entry = entry.map_err(|e| refused(e.to_string()))?;
        let Some(name) = entry.file_name().to_str().map(str::to_string) else { continue };
        if !name.ends_with(SUFFIX) {
            continue;
        }
        let path = entry.path();
        let meta = fs::metadata(&path).map_err(|e| refused(format!("{}: {}", name, e)))?;
        if !meta.is_file() {
            return Err(refused(format!("{} is not a file", name)));
        }
        let bytes = fs::read(&path).map_err(|e| refused(format!("{}: {}", name, e)))?;
        found.push((name.clone(), String::from_utf8(bytes).map_err(|_| refused(format!("{} is not UTF-8 text", name)))?));
    }
    if found.is_empty() {
        return Err(refused(format!("there is no saved verification result in it (a file *{}, written by flowtract verify --save-result)", SUFFIX)));
    }
    found.sort();
    Ok(found)
}

/// The saved results as the catalog carries them (a JSON array), and the states of proof they give as the
/// verifier computed them (`Flowtract.Verify.Status`; carried unread). `options`: the options of `docs` as typed.
pub(crate) fn results(p: &Project, places: &Places, options: &[(String, String)], verifier: &Path, bounds: &Bounds, stopped: impl Fn(Stopped) -> Outcome) -> Result<(Value, Value), Outcome> {
    let protocol = |what: &str| protocol_of(VERIFIER, what);
    let (whole, unknown) = places.whole.as_ref().ok_or_else(|| protocol("the saved results were asked for without the places of the sources"))?;
    let saved = match values(options, "results").first() {
        Some(dir) => files(Path::new(dir))?,
        // the verifier refuses the command line
        None => Vec::new(),
    };
    let Some(v) = &p.manifest.verify else {
        return Err(Outcome::Input(format!(
            "flowtract.toml of {} has no [verify] table (systems, evidence, specification, proofs, goals): there is nothing a saved verification result could be compared with",
            shown(&p.typed)
        )));
    };
    let read = if values(options, "compiled").is_empty() { Value::Null } else { stable_input_document(options).map_err(Outcome::Input)? };
    let sources = match unknown.clone().map_or_else(|| area::present_files(whole), Err) {
        Ok(files) => Value::Arr(
            files
                .iter()
                .map(|(f, text)| obj(vec![("place", Value::s(&f.place)), ("path", Value::s(&f.path)), ("sha256", Value::s(&f.sha256)), ("text", text.as_deref().map(Value::s).unwrap_or(Value::Null))]))
                .collect(),
        ),
        Err(why) => Value::s(&format!("the source files of the project could not be listed: {}", why)),
    };
    let advice = packages::advice(&p.dir, Lake::Modules);
    let list = |xs: &[String]| Value::Arr(xs.iter().map(|x| Value::s(x)).collect());
    // `compiled`: what lake said; null: it was not asked, true: up to date, a text: why not
    let document = |compiled: Value| obj(vec![
        ("schema", Value::s("flowtract-saved-input/7")),
        ("options", Value::Arr(options.iter().map(|(k, v)| Value::Arr(vec![Value::s(k), Value::s(v)])).collect())),
        (
            "project",
            obj(vec![
                ("systems", Value::s(&v.systems)),
                ("evidence", Value::s(&v.evidence)),
                ("specification", list(&v.specification)),
                ("proofs", list(&v.proofs)),
                ("schemas", p.manifest.schemas.as_deref().map(Value::s).unwrap_or(Value::Null)),
                // the purposes and goals, over which the states of proof are counted (`Flowtract.Verify.Status`)
                ("goals", p.manifest.goals.as_deref().map(Value::s).unwrap_or(Value::Null)),
                // the root modules of the catalog, from which the goals are read when the specification and
                // the proofs do not declare them (the tree the catalog shows and its counts: one constant)
                ("roots", list(&p.manifest.roots)),
                // the source files as they are now, by the rule verify copies them by: compared with the list
                // the saved result recorded; a text says why there is none
                ("sources", sources.clone()),
                ("compiled", compiled),
                // what to do where the compiled modules cannot be loaded, right for the state of the packages
                ("advice", Value::s(&advice)),
            ]),
        ),
        ("files", Value::Arr(saved.iter().map(|(n, c)| obj(vec![("name", Value::s(n)), ("content", Value::s(c))])).collect())),
        ("read", read.clone()),
    ]);
    let verifier = verifier.canonicalize().map_err(|e| Outcome::Failed(format!("the {} could not be started (it is expected beside this executable): {}", VERIFIER, e)))?;
    let ask = |compiled: Value| -> Result<Value, Outcome> {
        let mut cmd = bounded::command(&verifier, &["--saved-results"]);
        // with the toolchain of this program (as the generator) and the compiled modules the catalog is generated from
        cmd.current_dir(&p.dir);
        crate::toolchain::as_sysroot(&mut cmd);
        let libs = std::iter::once(p.lib.clone()).chain(places.package_libs.iter().cloned()).map(|l| shown(&l));
        cmd.env("LEAN_PATH", std::env::join_paths(libs).map_err(|e| Outcome::Input(format!("the compiled modules of {}: {}", shown(&p.typed), e)))?);
        value::parse(&exchange_with(cmd, VERIFIER, document(compiled).text(), Some(bounds), &stopped)?).map_err(|e| protocol(&e))
    };
    let mut step = ask(Value::Null)?;
    if step.get("kind").and_then(Value::str) == Some("askLake") {
        let modules: Vec<String> = v.specification.iter().chain(&v.proofs).cloned().collect();
        step = ask(match workspace::up_to_date(&p.dir, &modules, bounds, &stopped)? {
            None => Value::Bool(true),
            Some(why) => Value::s(&why),
        })?;
    }
    let text = |key: &str| step.get(key).and_then(Value::str).ok_or_else(|| protocol(&format!("no text {}", key)));
    match text("kind")? {
        "results" => Ok((value::parse(text("results")?).map_err(|e| protocol(&e))?, value::parse(text("status")?).map_err(|e| protocol(&e))?)),
        "usage" => Err(Outcome::Usage(text("message")?.to_string())),
        "refused" => Err(Outcome::Input(as_typed(text("message")?, &[(&p.lib, &p.typed), (&p.dir, &p.typed)]))),
        other => Err(protocol(&format!("kind {}", other))),
    }
}
