//! `flowtract import-bq-schema <Constant>`: the importer of table metadata, run through this program.
//!
//! The importer is the mode `--import-bq-schema` of `flowtract-translate` (formal/Translator), which converts
//! the JSON of `bq show --format=json` on the standard input into the Lean source of a schema declaration and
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

use crate::bounded::{self, Ended, DEFAULT_LIMITS};
use crate::Outcome;

pub fn import_bq_schema(args: &[String], translator: &Path) -> Outcome {
    let [constant] = args else {
        return Outcome::Usage("import-bq-schema takes one argument, the Lean constant to declare, and the table metadata (JSON of bq show --format=json) on the standard input: flowtract import-bq-schema <Constant> < <file>".into());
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
