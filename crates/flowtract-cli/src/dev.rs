//! `flowtract-dev` — development tool, **not part of the product**.
//!
//! Generates the catalog of this repository's own projects like `flowtract docs`, with
//! two things the product command does not have: the path of the generator
//! (`--generator`; with `--results` also that of the verifier, `--verifier`) and labels of the revisions. The trust boundary is the same as for
//! `flowtract docs`: the generator loads the compiled Lean modules it is given, and
//! nothing here restricts what Lean code of the project can do.
//!
//! `--revision` and `--baseline-revision` are labels the caller gives (the workflow that
//! shares the catalog of this repository passes commit identifiers). They are shown in
//! the catalog as given. The product command `flowtract docs` has no such option: its
//! options are those of the formal specification (`Flowtract.Cli`).
//!
//! `read-input` takes the arguments of `flowtract read` and prints the input document
//! that `read` would hand to the reader (`flowtract-read`), without starting it: the files
//! named by `--compiled` / `--compiled-incremental` / `--compiled-full-refresh` are read, nothing is judged, nothing
//! is written. It is the means to run the reader by hand
//! (`flowtract-dev read-input ... | flowtract-read`). `read --reader <flowtract-read>
//! <the options of flowtract read>` is `flowtract read` with the path of the reader given
//! (first, as for `catalog --generator`) instead of the reader beside the executable.
//!
//! `assess` takes the same first options as `translate` and is `flowtract assess` otherwise.
//!
//! `translate --translator <flowtract-translate> --generator <flowtract-model> [--analyzer-bundle <dir>]
//! <the options of flowtract translate>` is `flowtract translate` with the paths of the two Lean executables
//! given (first, in any order). `--analyzer-bundle` names the directory with the `flowtract_analyzer.wasm`
//! and `flowtract_analyzer.desc` the executable is expected to have been built from: the two files are hashed
//! and compared with what the build recorded, a difference ends the run with 5, and nothing of the directory
//! is run (the analyzer module is compiled to machine code when the executable is built; no code is loaded at
//! run time from a file). The product command has no such option and needs no file for the analyzer. `translate-input` takes the same arguments,
//! runs the same loop and prints, instead of the end of the run, the document of the last round (the complete
//! hand-over to the translator, with every answer of the analyzer module): the means to run the translator by
//! hand (`flowtract-translate < document`). It writes no file.
//!
//! `build-record` is the product operation of the same name (the record of the build of this executable;
//! the two executables of one build embed the same machine code).
//!
//! `catalog-record` reads a JSON array of texts from the standard input and prints what the code of `docs` and
//! `docs-site` reads from each as the record of a catalog (an array of names, or null): the counterpart of
//! `flowtract-translate --catalog-record`, with which scripts/check_translate.py compares it.
//!
//! `verify`, `check` and `instruct` with `--verifier <flowtract-verify> --generator <flowtract-model>
//! [--analyzer-bundle <dir>]` first are the product operations of the same names with the paths of the Lean
//! executables given.

use std::path::PathBuf;

use flowtract_cli::{assess, build_record, catalog_records, describe, docs, init, upgrade, finish, parse_docs, read, read_input, translate, verify, Labels, Outcome, Tools, VerifyTools, LIMITS_BOUNDARY, TRUST_BOUNDARY};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let outcome = match args.first().map(String::as_str) {
        Some("catalog") => match parse_docs(&args[1..], &["--generator", "--verifier", "--revision", "--baseline-revision"]) {
            Ok((a, extra)) => {
                let get = |k: &str| extra.iter().find(|(x, _)| x == k).map(|(_, v)| v.clone());
                match get("--generator") {
                    Some(g) => {
                        let labels = Labels { revision: get("--revision"), baseline_revision: get("--baseline-revision") };
                        docs(&a, &labels, &PathBuf::from(g), &PathBuf::from(get("--verifier").unwrap_or_else(|| "flowtract-verify".into())))
                    }
                    None => Outcome::Usage("flowtract-dev catalog needs --generator <flowtract-model>".into()),
                }
            }
            Err(o) => o,
        },
        Some("setup") => flowtract_cli::setup(&args[1..]),
        Some("describe") => match (args.get(1).map(String::as_str), args.get(2)) {
            (Some("--translator"), Some(translator)) => describe(&args[3..], &PathBuf::from(translator)),
            _ => Outcome::Usage("flowtract-dev describe needs --translator <flowtract-translate> as its first option".into()),
        },
        Some(op @ ("init" | "upgrade")) => match (args.get(1).map(String::as_str), args.get(2)) {
            (Some("--translator"), Some(translator)) => {
                // the release tag a test gives (a build from source has none)
                let (tag, rest) = match (args.get(3).map(String::as_str), args.get(4)) {
                    (Some("--release-tag"), Some(t)) => (Some(t.as_str()), &args[5..]),
                    _ => (None, &args[3..]),
                };
                if op == "init" { init(rest, &PathBuf::from(translator), tag) } else { upgrade(rest, &PathBuf::from(translator), tag) }
            }
            _ => Outcome::Usage(format!("flowtract-dev {} needs --translator <flowtract-translate> as its first option", op)),
        },
        Some("build-record") => build_record(&args[1..]),
        Some("catalog-record") => catalog_records(),
        Some("read-input") => read_input(&args[1..]),
        Some("read") => match (args.get(1).map(String::as_str), args.get(2)) {
            (Some("--reader"), Some(reader)) => read(&args[3..], &PathBuf::from(reader)),
            _ => Outcome::Usage("flowtract-dev read needs --reader <flowtract-read> as its first option".into()),
        },
        Some(op @ ("translate" | "translate-input" | "assess")) => {
            let print_last_input = op == "translate-input";
            // the options of the development tool come first, each once
            let (mut translator, mut generator, mut bundle) = (None, None, None);
            let mut at = 1;
            while let (Some(key), Some(value)) = (args.get(at), args.get(at + 1)) {
                let slot = match key.as_str() {
                    "--translator" => &mut translator,
                    "--generator" => &mut generator,
                    "--analyzer-bundle" => &mut bundle,
                    _ => break,
                };
                if slot.replace(PathBuf::from(value)).is_some() {
                    break;
                }
                at += 2;
            }
            match (translator, generator) {
                (Some(translator), Some(generator)) if op == "assess" => assess(&args[at..], &Tools { translator, generator, analyzer_bundle: bundle, print_last_input }),
                (Some(translator), Some(generator)) => translate(&args[at..], &Tools { translator, generator, analyzer_bundle: bundle, print_last_input }),
                _ => Outcome::Usage("flowtract-dev translate and flowtract-dev assess need --translator <flowtract-translate> and --generator <flowtract-model> as its first options ([--analyzer-bundle <dir>] with them)".into()),
            }
        }
        Some(op @ ("verify" | "check" | "instruct")) => {
            let (mut verifier, mut generator, mut bundle) = (None, None, None);
            let mut at = 1;
            while let (Some(key), Some(value)) = (args.get(at), args.get(at + 1)) {
                let slot = match key.as_str() {
                    "--verifier" => &mut verifier,
                    "--generator" => &mut generator,
                    "--analyzer-bundle" => &mut bundle,
                    _ => break,
                };
                if slot.replace(PathBuf::from(value)).is_some() {
                    break;
                }
                at += 2;
            }
            match (verifier, generator) {
                (Some(verifier), Some(generator)) => {
                    // as in the product, the translator lies beside the verifier
                    let translator = verifier.with_file_name(format!("flowtract-translate{}", std::env::consts::EXE_SUFFIX));
                    verify(op, &args[at..], &VerifyTools { verifier, pipeline: Tools { translator, generator, analyzer_bundle: bundle, print_last_input: false } })
                }
                _ => Outcome::Usage(format!("flowtract-dev {} needs --verifier <flowtract-verify> and --generator <flowtract-model> as its first options ([--analyzer-bundle <dir>] with them)", op)),
            }
        }
        _ => Outcome::Usage(format!(
            "usage: flowtract-dev catalog --requirements <dir> --out <dir> --generator <flowtract-model> [--verifier <flowtract-verify>] [--baseline <dir>] [--results <dir> [--framework <dataform|dbt> --dialect googlesql --engine bigquery --compiled <path> [--compiled-incremental <path>] [--compiled-full-refresh <path>]]] [--overwrite yes] [--time-limit <seconds>] [--memory-limit <megabytes>] [--revision <label>] [--baseline-revision <label>] | flowtract-dev read-input <the options of flowtract read> (prints the input document of the reader; starts nothing) | flowtract-dev read --reader <flowtract-read> <the options of flowtract read> | flowtract-dev translate --translator <flowtract-translate> --generator <flowtract-model> [--analyzer-bundle <dir>] <the options of flowtract translate> | flowtract-dev assess <the same three> <the options of flowtract assess> | flowtract-dev translate-input <the same> (prints the last hand-over to the translator) | flowtract-dev describe --translator <flowtract-translate> [--format human|json] | flowtract-dev setup <the options of flowtract setup> | flowtract-dev init|upgrade --translator <flowtract-translate> [--release-tag <tag>] <the options of flowtract init|upgrade> | flowtract-dev verify|check|instruct --verifier <flowtract-verify> --generator <flowtract-model> [--analyzer-bundle <dir>] <the options of the operation>. {} {}",
            TRUST_BOUNDARY, LIMITS_BOUNDARY
        )),
    };
    std::process::exit(finish(outcome));
}
