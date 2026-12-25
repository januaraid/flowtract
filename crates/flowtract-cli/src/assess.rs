//! `flowtract assess`: the I/O around the diagnosis of a pipeline (`Flowtract.Assess`).
//!
//! What this code does, in this order:
//! 1. takes the options as typed and asks `flowtract-translate --check-options assess` for the judgement of
//!    the command line and the limits of the run (`Flowtract.Assess.proceed?`);
//! 2. **only if `--project` is given**: copies and builds the modules of that project that declare the schemas,
//!    and reads the declared schemas and contracts, exactly as `translate` does (`translate::schemas`, `workspace`). Without
//!    it nothing is built and nothing is written anywhere;
//! 3. reads the compiled artifacts as `read` does, and the file `--metadata` names as text (UTF-8, or UTF-16
//!    with a byte order mark: Windows PowerShell writes that with `>`);
//! 4. starts the diagnosis, one process for the whole run (`flowtract-translate --assess`, whose head comment
//!    in `Translator.Assess` describes the protocol), runs the analyzer module built into this program on
//!    every request it states, and prints the end it decides.
//!
//! It judges nothing about SQL, schemas, the supported range or the classes. The answers of the analyzer go to
//! the diagnosis only. With `--summary` the texts printed come from the last step of the diagnosis alone; what
//! this program or a Lean program writes to the standard error when something fails can name files and nodes:
//! `--summary` with an exit code other than 0 prints no summary.
//!
//! No network: this code opens no connection, and the analyzer module has no imports. Without the Lean
//! toolchain of this release nothing is started (exit code 5; `flowtract setup` has it fetched). With `--project` the
//! modules are built by `lake`; if the one on `PATH` belongs to elan and the project names another toolchain, elan
//! may fetch that one.

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::time::Instant;

use flowtract_analyzer::Bundle;
use flowtract_core::value::{self, Value};

use crate::bounded::{self, Stopped, Watched};
use crate::read::{options_of, stable_input_document};
use crate::translate::{bundle, bundle_document, command_line, constant_document, failed, final_step, hex, obj, protocol_of, refused, schema_modules, schemas, values, Answers, Run, Tools};
use crate::workspace::{self, Workspace};
use crate::{shown, Outcome};

/// What `assess` does and what it does not say, as stated in the usage text.
pub const ASSESS_BOUNDARY: &str = "assess: diagnoses how far a compiled project, or one target with its dependency closure, lies within the supported range, before any requirement or proof exists. It reads the compiled artifacts as read does and the metadata file, runs the analyzer module built into this program on the compiled SQL, and prints a diagnosis; it verifies nothing, and exit code 0 is not a verification result. It writes no file and connects to nothing. Only with --project does it build Lean modules (those that declare the schemas, as translate does, in the build area of that project; if the lake on PATH belongs to elan and that project names another toolchain, elan may fetch it). Without the Lean toolchain of this release it ends with exit code 5 and fetches nothing: flowtract setup has it fetched. The diagnosis names tables and quotes messages about the SQL; the output of --summary is made from a fixed vocabulary and numbers only.";

const PROGRAM: &str = "diagnosis flowtract-translate --assess";
const STEP_SCHEMA: &str = "flowtract-assess-step/1";

/// `flowtract assess`.
pub fn assess(args: &[String], tools: &Tools) -> Outcome {
    let started = Instant::now();
    let options = match options_of("assess", args) {
        Ok(o) => o,
        Err(o) => return o,
    };
    let run = match command_line(&options, &["--check-options", "assess"], tools, started) {
        Ok(r) => r,
        Err(o) => return o,
    };
    let (on_time, deadline) = (run.stopped(Stopped::Time), run.bounds.deadline);
    let tools = tools.clone();
    bounded::within(deadline, "diagnosis", on_time, move |_| match inner(&options, &tools, run) {
        Ok(o) | Err(o) => o,
    })
}

/// The text of a file that a shell or a tool of the user wrote: UTF-8, or UTF-16 with a byte order mark.
fn text_of(bytes: Vec<u8>) -> Option<String> {
    let units = |from: fn([u8; 2]) -> u16| -> Option<String> {
        let rest = &bytes[2..];
        (rest.len() % 2 == 0).then(|| rest.chunks(2).map(|p| from([p[0], p[1]])).collect::<Vec<u16>>()).and_then(|u| String::from_utf16(&u).ok())
    };
    match bytes[..] {
        [0xff, 0xfe, ..] => units(u16::from_le_bytes),
        [0xfe, 0xff, ..] => units(u16::from_be_bytes),
        [0xef, 0xbb, 0xbf, ..] => String::from_utf8(bytes[3..].to_vec()).ok(),
        _ => String::from_utf8(bytes).ok(),
    }
}

fn inner(options: &[(String, String)], tools: &Tools, run: Run) -> Result<Outcome, Outcome> {
    let bundle = bundle(tools)?;
    let (read, declared, contracts) = match values(options, "project").first().map(PathBuf::from) {
        None => (stable_input_document(options).map_err(Outcome::Input)?, Value::Null, Value::Null),
        Some(project) => {
            let looked = workspace::look(&project).map_err(refused)?;
            let mut workspace = Workspace::open(&looked, &run, "nothing was diagnosed", Some(options)).map_err(refused)?;
            let Some(read) = workspace.sources.read.take() else {
                return Err(failed("the compiled artifacts were not read with the sources"));
            };
            let roots = schema_modules(&workspace.settings);
            workspace.build(&roots.iter().collect::<Vec<_>>(), "the modules that declare the schemas", &run).map_err(refused)?;
            let (bytes, contract_bytes) = schemas(&workspace, &tools.generator, &run, &roots)?;
            let settings = &workspace.settings;
            let contracts = match &contract_bytes {
                None => Value::Null,
                Some(bytes) => constant_document("contracts", &settings.contracts, bytes)?,
            };
            (read, constant_document("schemas", &settings.schemas, &bytes)?, contracts)
        }
    };
    let metadata = match values(options, "metadata").first().map(PathBuf::from) {
        None => Value::Null,
        Some(path) => {
            let bytes = fs::read(&path).map_err(|e| Outcome::Input(format!("the file --metadata names cannot be read: {}: {}", shown(&path), e)))?;
            let text = text_of(bytes).ok_or_else(|| Outcome::Input(format!("the file --metadata names is neither UTF-8 nor UTF-16 text: {}", shown(&path))))?;
            Value::s(&text)
        }
    };
    let document = obj(vec![
        ("schema", Value::s("flowtract-assess-input/2")),
        ("read", read),
        ("schemas", declared),
        ("contracts", contracts),
        ("metadata", metadata),
        ("bundle", bundle_document(&bundle)?),
        ("descriptor", Value::s(&hex(bundle.descriptor()))),
    ])
    .text();

    let bounds = run.bounds;
    let (on_time, on_memory) = (run.stopped(Stopped::Time), run.stopped(Stopped::Memory));
    let cmd = bounded::command(&tools.translator, &["--assess"]);
    let talk = move |stdin, stdout| {
        let (step, _) = conversation(PROGRAM, STEP_SCHEMA, stdin, BufReader::new(stdout), document, &bundle, &run)?;
        if step.get("kind").and_then(Value::str) != Some("final") {
            return Err(protocol_of(PROGRAM, "a step that is neither need nor final"));
        }
        let (code, stdout, stderr) = final_step(&step)?;
        Ok(Outcome::Final { code, stdout: Some(stdout), stderr })
    };
    match bounded::converse_lean(cmd, Some(&bounds), talk).map_err(|e| failed(format!("the {} {}", PROGRAM, e)))? {
        Watched::Stopped(Stopped::Time) => Err(on_time),
        Watched::Stopped(Stopped::Memory) => Err(on_memory),
        Watched::Exited { status, said, stderr, .. } => {
            let stderr = String::from_utf8_lossy(&stderr).trim().to_string();
            match status.code() {
                Some(0) => said.unwrap_or_else(|| Err(failed(format!("the conversation with the {} did not end normally", PROGRAM)))),
                // when this code gave the conversation up (the analyzer failed), the program ends with 1 as well,
                // because its input ended: both are said
                Some(c) => Err(failed(format!(
                    "the {} failed (exit {}): {}{}",
                    PROGRAM,
                    c,
                    stderr,
                    match said {
                        Some(Err(Outcome::Failed(why))) => format!("; {}", why),
                        _ => String::new(),
                    }
                ))),
                None => Err(failed(format!("the {} {}: {}", PROGRAM, bounded::without_code(&status), stderr))),
            }
        }
    }
}

/// The conversation: a line out, a line in, until a step that asks for nothing.
/// Its last line has the schema `last`; what it says and the answers of the analyzer are given back.
pub(crate) fn conversation(program: &str, last: &str, mut stdin: impl Write, mut stdout: impl BufRead, document: String, bundle: &Bundle, run: &Run) -> Result<(Value, Answers), Outcome> {
    let protocol = |what: String| protocol_of(program, what);
    let gone = |e: std::io::Error| protocol(format!("the conversation broke off: {}", e));
    let mut send = |line: String| -> std::io::Result<()> {
        stdin.write_all(line.as_bytes())?;
        stdin.write_all(b"\n")?;
        stdin.flush()
    };
    send(document).map_err(gone)?;
    let mut answers = Answers::default();
    loop {
        let mut line = String::new();
        stdout.read_line(&mut line).map_err(gone)?;
        let step = value::parse(line.trim_end()).map_err(protocol)?;
        let need = step.get("kind").and_then(Value::str) == Some("need");
        let schema = if need { STEP_SCHEMA } else { last };
        if step.get("schema").and_then(Value::str) != Some(schema) {
            return Err(protocol(format!("its schema is not {}", schema)));
        }
        if !need {
            return Ok((step, answers));
        }
        let n = answers.call(program, &step, bundle, run)?;
        send(format!("{{\"responses\":[{}]}}", answers.responses[answers.responses.len() - n..].join(","))).map_err(gone)?;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn metadata_written_by_powershell_is_text() {
        let utf16: Vec<u8> = [0xff, 0xfe].into_iter().chain("[1]é".encode_utf16().flat_map(u16::to_le_bytes)).collect();
        assert_eq!(text_of(utf16).as_deref(), Some("[1]é"));
        assert_eq!(text_of("\u{feff}[1]".as_bytes().to_vec()).as_deref(), Some("[1]"));
        assert_eq!(text_of(b"[1]".to_vec()).as_deref(), Some("[1]"));
        assert_eq!(text_of(vec![0xff, 0xfe, 0x31]), None);
        assert_eq!(text_of(vec![0xc3]), None);
    }
}
