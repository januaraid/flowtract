//! `flowtract import-bq-schema <Constant>`: the importer of table metadata, run through this program.
//!
//! The importer is the mode `--import-bq-schema` of `flowtract-translate` (formal/Translator), which converts
//! the JSON of `bq show --format=json` or the rows of `INFORMATION_SCHEMA.COLUMNS` on the standard input into the Lean source of a schema declaration and
//! connects to nothing. A Lean program needs the shared libraries of the Lean toolchain, which this program
//! finds (`toolchain`); so a user starts it here and not by itself. Nothing is decided here: the standard input
//! goes to the importer as it is, its standard output and its exit class come back.
//!
//! Like `build-record` and `--version` it is no operation of the formal specification (`Flowtract.Cli`,
//! `Flowtract.Effects`): those describe the operations on a pipeline and on a Lean project, with their options,
//! permissions and judgements, and this is an aid before them with no judgement of its own. What it does stays
//! within the bounds stated there for every operation: it starts one program of the closed list (the
//! translator), opens no file, writes none and connects to nothing; the limits are the defaults.

use std::io::Read;
use std::path::Path;
use std::time::Instant;

use flowtract_core::value::Value;

use crate::bounded::{self, Ended, DEFAULT_LIMITS};
use crate::Outcome;

pub fn import_bq_schema(args: &[String], translator: &Path) -> Outcome {
    let [constant] = args else {
        return Outcome::Usage("import-bq-schema takes one argument, the Lean constant to declare, and the table metadata (the JSON of bq show --format=json <project>:<dataset>.<table>, not of bq show --schema, or the rows of INFORMATION_SCHEMA.COLUMNS as a JSON array) on the standard input: flowtract import-bq-schema <Constant> < <file>".into());
    };
    let mut metadata = Vec::new();
    if let Err(e) = std::io::stdin().lock().read_to_end(&mut metadata) {
        return Outcome::Input(format!("the table metadata on the standard input could not be read: {}", e));
    }
    let failed = |m: String| Outcome::Failed(format!("the importer flowtract-translate {}", m));
    let cmd = bounded::command(translator, &["--import-bq-schema", constant]);
    match bounded::run_lean(cmd, metadata, Some(&DEFAULT_LIMITS.bounds(Instant::now()))) {
        Err(e) => failed(e.to_string()),
        Ok(Ended::Stopped(by)) => DEFAULT_LIMITS.interrupted(by, "no declaration is printed"),
        Ok(Ended::Exited { status, stdout, stderr, .. }) => {
            let said = String::from_utf8_lossy(&stderr).trim().to_string();
            match (status.code(), String::from_utf8(stdout)) {
                (Some(0), Ok(source)) => Outcome::Final { code: 0, stdout: Some(source), stderr: String::new() },
                (Some(3), _) => Outcome::Input(said),
                (Some(0), Err(_)) => failed("gave an answer that is not UTF-8".into()),
                (Some(c), _) => failed(format!("failed (exit {}): {}", c, said)),
                (None, _) => failed(format!("{}: {}", bounded::without_code(&status), said)),
            }
        }
    }
}

/// `flowtract describe [--format human|json]`: the description of the command line and of the work.
///
/// The options as typed go to the mode `--describe` of `flowtract-translate`, which judges them with
/// `Flowtract.Cli.parse` (2 for wrong use) and prints `Flowtract.SelfDescription.text` or `.json` of
/// `Flowtract.Cli.describe` and `Flowtract.Assist.workDescription`, the definitions run as they are (the
/// obligation OBL-CLI-004). Nothing is decided here: the output and the exit class come back. It reads no
/// file, writes none and connects to nothing; the limits are those of the options, by default the defaults.
pub fn describe(args: &[String], translator: &Path) -> Outcome {
    let options = match crate::read::options_of("describe", args) {
        Ok(o) => o,
        Err(o) => return o,
    };
    let typed = Value::Arr(options.iter().map(|(k, v)| Value::Arr(vec![Value::s(k), Value::s(v)])).collect()).text();
    printed(translator, &["--describe"], typed.into_bytes(), &crate::read::limits_of(&options))
}

/// The texts of `Flowtract.Help`, written out by Lean (`Flowtract.Help.table`): the help is asked for before the
/// Lean toolchain is there, so no Lean program can print it.
const HELP: &str = include_str!("../../../formal/Flowtract/Help/Table.json");

/// `flowtract --help` and `flowtract <operation> --help`. A word the table does not have: wrong use (2).
pub fn help(word: Option<&str>) -> Outcome {
    let table = match flowtract_core::value::parse(HELP) {
        Ok(t) => t,
        Err(e) => return Outcome::Failed(format!("the built-in help cannot be read ({})", e)),
    };
    let text = match word {
        None => table.get("overview"),
        Some(w) => table.get("words").map(Value::arr).unwrap_or(&[]).iter().find(|e| e.get("word").and_then(Value::str) == Some(w)).and_then(|e| e.get("text")),
    };
    match text.and_then(Value::str) {
        Some(t) => Outcome::Final { code: 0, stdout: Some(t.to_string()), stderr: String::new() },
        None => Outcome::Usage(format!("unknown operation: {}; flowtract --help lists the operations", word.unwrap_or(""))),
    }
}

/// The text a mode of `flowtract-translate` prints about the command line, with its exit class.
fn printed(translator: &Path, args: &[&str], input: Vec<u8>, limits: &bounded::Limits) -> Outcome {
    let failed = |m: String| Outcome::Failed(format!("the describer flowtract-translate {}", m));
    let cmd = bounded::command(translator, args);
    match bounded::run_lean(cmd, input, Some(&limits.bounds(Instant::now()))) {
        Err(e) => failed(e.to_string()),
        Ok(Ended::Stopped(by)) => limits.interrupted(by, "nothing is printed"),
        Ok(Ended::Exited { status, stdout, stderr, .. }) => {
            let said = String::from_utf8_lossy(&stderr).trim().to_string();
            match (status.code(), String::from_utf8(stdout)) {
                (Some(0), Ok(text)) => Outcome::Final { code: 0, stdout: Some(text), stderr: String::new() },
                (Some(2), _) => Outcome::Usage(said),
                (Some(0), Err(_)) => failed("gave an answer that is not UTF-8".into()),
                (Some(c), _) => failed(format!("failed (exit {}): {}", c, said)),
                (None, _) => failed(format!("{}: {}", bounded::without_code(&status), said)),
            }
        }
    }
}
