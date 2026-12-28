//! `flowtract` — the product command line.
//!
//! This version implements `docs` and `docs-site` for Lean projects, and `read` for
//! compiled artifacts of Dataform and dbt. `read`, `translate` and `docs` run under the resource limits
//! `--time-limit` and `--memory-limit` (`flowtract_cli::LIMITS_BOUNDARY` says what is enforced on which system). `docs` runs the
//! model generator (`flowtract-model`, expected beside this executable) and, for saved verification results
//! (`--results`), the verifier (`flowtract_cli`, module `saved`), which load the
//! compiled Lean modules of the project given; what Lean code of the project can do is
//! not restricted here, and the usage text states this trust boundary. `docs-site` reads generated catalog data
//! only and runs nothing. `read` reads the artifact files named and starts the reader
//! (`flowtract-read`, expected beside this executable), which runs the definitions of the
//! formal specification: the options of `read`, the content of the artifacts, the outcome
//! and the exit code are decided there, not here (`flowtract_cli::read`). `translate` reads the same
//! artifacts, asks the model generator for the schemas the project declares, runs the analyzer module built
//! into this executable (a WebAssembly module without imports, compiled to machine code when the executable
//! was built; a build without one says so and ends with 5) and starts
//! the translator (`flowtract-translate`, expected beside this executable), which decides the outcome
//! (`flowtract_cli::translate`). `assess` does the same for a diagnosis of a whole project or of a target
//! (`flowtract_cli::assess`). `verify`, `check` and `instruct` build the Lean project with `lake`, prepare the
//! hand-over of `translate` and start the verifier (`flowtract-verify`, expected beside this executable), which
//! runs the translation step and the verification of the formal specification and asks the Lean kernel about
//! the theorems of the project (`flowtract_cli::verify`). The Lean programs are started with the shared
//! libraries of the Lean toolchain, which this executable finds itself (`flowtract_cli`, module `toolchain`).
//! `describe` prints the description of the command line and of the work, which `flowtract-translate` computes from
//! the definitions of the specification (`flowtract_cli::describe`). `import-bq-schema` runs the importer of `flowtract-translate` (`flowtract_cli::import_bq_schema`). `build-record` prints what this executable was built
//! from and for (the analyzer module, the machine code compiled from it, the target); it reads no file, starts
//! no program and judges nothing (`flowtract_cli::build_record`).

use flowtract_cli::{assess, build_record, describe, docs, docs_site, finish, help, import_bq_schema, init, upgrade, setup, parse_docs, parse_site, read, translate, verify, Labels, Outcome, Tools, VerifyTools, ASSESS_BOUNDARY, LIMITS_BOUNDARY, READ_BOUNDARY, TRANSLATE_BOUNDARY, TRUST_BOUNDARY, VERIFY_BOUNDARY};

/// An executable of Flowtract beside this one. Where this executable was started through a symbolic link (the
/// way a package manager puts a program on the search path), "beside" means beside the file the link names.
fn beside(name: &str) -> std::path::PathBuf {
    std::env::current_exe()
        .ok()
        .map(|p| p.canonicalize().unwrap_or(p))
        .and_then(|p| p.parent().map(|d| d.join(format!("{}{}", name, std::env::consts::EXE_SUFFIX))))
        .unwrap_or_default()
}

/// What `flowtract --version` prints: where this executable comes from.
///
/// The version is provenance, not identification: what a result is bound to is identified by content (the
/// digests in the answers of `translate` and in the report of `verify`). A release build is given its tag and
/// its commit by whoever builds it, in the environment variables `FLOWTRACT_RELEASE_TAG` and
/// `FLOWTRACT_RELEASE_COMMIT` (the release workflow of this repository does; this program reads no version
/// control system). A release is a development build; there is no stable version.
fn version_text() -> String {
    let package = env!("CARGO_PKG_VERSION");
    let mut lines = Vec::new();
    match (option_env!("FLOWTRACT_RELEASE_TAG"), option_env!("FLOWTRACT_RELEASE_COMMIT")) {
        (Some(tag), commit) if !tag.is_empty() => {
            lines.push(format!("flowtract {} (development build, not a stable version)", tag.strip_prefix('v').unwrap_or(tag)));
            lines.push(format!("release tag: {}", tag));
            lines.push(format!("commit: {}", commit.filter(|c| !c.is_empty()).unwrap_or("not recorded")));
            lines.push(format!(
                "Lean package of this release, as a Lean project requires it in its lakefile.toml (flowtract init writes it, flowtract upgrade changes it): [[require]] name = \"flowtract-formal\", git = \"https://github.com/januaraid/flowtract\", rev = \"lean-v{}\"",
                tag.strip_prefix('v').unwrap_or(tag)
            ));
        }
        _ => {
            lines.push(format!("flowtract {} (development build from source, not a stable version; not a release: no tag and no commit were recorded when it was built)", package));
        }
    }
    match flowtract_analyzer::Bundle::embedded() {
        Some(bundle) => lines.push(format!("analyzer module: sha256 {} (descriptor set: sha256 {})", bundle.module_sha256(), bundle.descriptor_sha256())),
        None => lines.push("analyzer module: none (this build contains no analyzer bundle)".to_string()),
    }
    lines.push("The version is provenance. What a result is bound to is identified by content: see the identification in the answers of translate and in the report of verify.".to_string());
    lines.join("\n")
}

fn main() {
    let Ok(args) = std::env::args_os().skip(1).map(|a| a.into_string()).collect::<Result<Vec<String>, _>>() else {
        std::process::exit(finish(Outcome::Usage("an argument is not Unicode text".into())));
    };
    if args.len() == 1 && args[0] == "--version" {
        println!("{}", version_text());
        std::process::exit(0);
    }
    // what is printed is a definition of the specification (`flowtract_cli::help`)
    let asks = |a: &String| a == "--help" || a == "-h";
    if args.iter().any(asks) || args.first().is_some_and(|a| a == "help") {
        let word = args.iter().find(|a| !asks(a) && *a != "help").map(String::as_str);
        std::process::exit(finish(help(word)));
    }
    let outcome = match args.first().map(String::as_str) {
        Some("docs") => match parse_docs(&args[1..], &[]) {
            Ok((a, _)) => docs(&a, &Labels::default(), &beside("flowtract-model"), &beside("flowtract-verify")),
            Err(o) => o,
        },
        Some("read") => read(&args[1..], &beside("flowtract-read")),
        Some("translate") => translate(
            &args[1..],
            &Tools { translator: beside("flowtract-translate"), generator: beside("flowtract-model"), analyzer_bundle: None, print_last_input: false },
        ),
        Some("assess") => assess(
            &args[1..],
            &Tools { translator: beside("flowtract-translate"), generator: beside("flowtract-model"), analyzer_bundle: None, print_last_input: false },
        ),
        Some(op @ ("verify" | "check" | "instruct")) => verify(
            op,
            &args[1..],
            &VerifyTools {
                verifier: beside("flowtract-verify"),
                pipeline: Tools { translator: beside("flowtract-translate"), generator: beside("flowtract-model"), analyzer_bundle: None, print_last_input: false },
            },
        ),
        // the description of the command line and of the work: the definitions run as they are (`flowtract_cli::describe`)
        Some("describe") => describe(&args[1..], &beside("flowtract-translate")),
        // a new Lean project, and the upgrade of one to this release: `Flowtract.Setup` run as it is (`flowtract_cli::setup`)
        Some("init") => init(&args[1..], &beside("flowtract-translate"), option_env!("FLOWTRACT_RELEASE_TAG")),
        Some("upgrade") => upgrade(&args[1..], &beside("flowtract-translate"), option_env!("FLOWTRACT_RELEASE_TAG")),
        // the Lean toolchain of this release: the table of `Flowtract.Provision` (`flowtract_cli::provision`)
        Some("setup") => setup(&args[1..]),
        // decided here, by no definition of the specification: the record of the build of this executable
        Some("build-record") => build_record(&args[1..]),
        // the importer of flowtract-translate, started with the libraries it needs (`flowtract_cli::import_bq_schema`)
        Some("import-bq-schema") => import_bq_schema(&args[1..], &beside("flowtract-translate")),
        Some("docs-site") => match parse_site(&args[1..]) {
            Ok(a) => docs_site(&a),
            Err(o) => o,
        },
        Some(op) => Outcome::Usage(format!("operation {} is not available in this version; flowtract --help explains the operations; available: setup, describe, init, upgrade, docs, docs-site, read, assess, translate, verify, check, instruct, import-bq-schema, build-record", op)),
        None => Outcome::Usage(format!(
            "flowtract --help lists the operations, flowtract <operation> --help explains one; for an existing project start with flowtract assess --help. usage: flowtract --version | flowtract setup [--plan yes] [--archive <file>] [--time-limit <seconds>] [--memory-limit <megabytes>] [--format <human|json>] (once after unpacking: has the Lean toolchain of this release fetched, by elan or curl, if it is not there; --plan yes only shows what it would do) | flowtract describe [--time-limit <seconds>] [--memory-limit <megabytes>] [--format <human|json>] | flowtract init --out <dir> [--name <Module>] [--time-limit <seconds>] [--memory-limit <megabytes>] [--format <human|json>] (writes a new Lean project; never replaces a file) | flowtract upgrade --project <dir> [--apply yes] [--time-limit <seconds>] [--memory-limit <megabytes>] [--format <human|json>] (without --apply yes changes nothing) | flowtract docs --requirements <dir> --out <dir> [--baseline <dir>] [--results <dir> [--framework <dataform|dbt> --dialect googlesql --engine bigquery --compiled <path> [--compiled-incremental <path>] [--compiled-full-refresh <path>]]] [--overwrite yes] [--time-limit <seconds>] [--memory-limit <megabytes>] | flowtract docs-site --catalogs <dir> --out <dir> [--overwrite yes] | flowtract read --framework <dataform|dbt> --dialect googlesql --engine bigquery --compiled <path> [--compiled-incremental <path>] [--compiled-full-refresh <path>] [--target <name>] [--format <human|json>] [--time-limit <seconds>] [--memory-limit <megabytes>] | flowtract assess --framework <dataform|dbt> --dialect googlesql --engine bigquery --compiled <path> [--compiled-incremental <path>] [--compiled-full-refresh <path>] [--target <name>] [--metadata <file>] [--project <dir>] [--summary <counts|presence>] [--format <human|json>] [--time-limit <seconds>] [--memory-limit <megabytes>] | flowtract translate --framework <dataform|dbt> --dialect googlesql --engine bigquery --project <dir> --compiled <path> [--compiled-incremental <path>] [--compiled-full-refresh <path>] --target <name> [--format <json|lean>] [--out <dir>] [--overwrite yes] [--time-limit <seconds>] [--memory-limit <megabytes>] | flowtract verify --framework <dataform|dbt> --dialect googlesql --engine bigquery --project <dir> --compiled <path> [--compiled-incremental <path>] [--compiled-full-refresh <path>] --target <name> [--format <human|json>] [--out <dir>] [--save-result <dir>] [--overwrite yes] [--time-limit <seconds>] [--memory-limit <megabytes>] | flowtract check --artifact requirement --project <dir> [--target <name>] [--format <human|json>] | flowtract check --artifact proof <the pipeline options of verify> [--format <human|json>] | flowtract instruct --task prove <the pipeline options of verify> [--format <human|json>] [--out <dir>] [--overwrite yes] | flowtract instruct --task formalize|amend --project <dir> --target <name> [--format <human|json>] [--out <dir>] [--overwrite yes] | flowtract instruct --task repair --artifact requirement --project <dir> [--target <name>] [--format <human|json>] [--out <dir>] [--overwrite yes] | flowtract import-bq-schema <Constant> (table metadata JSON on the standard input, the Lean declaration on the standard output; connects to nothing) | flowtract build-record. docs: {} docs --results reads the saved verification results (*.flowtract-result.json, written by verify --save-result) directly in the directory named, lists the source files of the project and of the packages it requires by a local path as they are now, by the rule verify copies them by, and starts the verifier flowtract-verify, which compares them, the compiled project and, if compiled artifacts are named, these with what each saved result recorded, and puts them into the catalog with what the comparison says at that moment (it corresponds; it needs re-verification; it cannot be confirmed); nothing is built or proved, and a saved result shows neither who wrote it nor that it is right; the catalog then contains the content of the saved results (compiled SQL included, which can be confidential), and docs says so in a warning when it has written it. docs-site reads generated catalog data only and runs no Lean code. {} {} {} {} {} Exit codes: 0 delivered (verify: the verification is established; check: no problem found), 1 (verify and check only) a proposition is not proved or a product has a problem, 2 wrong use, 3 input not usable (for docs also an option this version does not have), 4 unsupported (read and translate: a feature, version or combination that is not supported), 5 a failure of the processing itself (the model generator, the reader or the translator could not be started, reported a failure of its own processing, ended abnormally or gave an answer that cannot be used; writing the output failed; for translate also: this build contains no analyzer bundle, or the analyzer module failed) or a run that a resource limit stopped.",
            TRUST_BOUNDARY, READ_BOUNDARY, ASSESS_BOUNDARY, TRANSLATE_BOUNDARY, VERIFY_BOUNDARY, LIMITS_BOUNDARY
        )),
    };
    std::process::exit(finish(outcome));
}
