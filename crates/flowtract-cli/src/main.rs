//! `flowtract` — the product command line.
//!
//! This version implements `docs` and `docs-site` for Lean projects. `docs` runs the
//! model generator (`flowtract-model`, expected beside this executable), which loads the
//! compiled Lean modules of the project given; what Lean code of the project can do is
//! not restricted here, and the usage text states this trust boundary. `docs-site` reads generated catalog data
//! only and runs nothing.

use flowtract_cli::{docs, docs_site, finish, parse_docs, parse_site, Labels, Outcome, TRUST_BOUNDARY};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let outcome = match args.first().map(String::as_str) {
        Some("docs") => match parse_docs(&args[1..], &[]) {
            Ok((a, _)) => {
                let generator = std::env::current_exe()
                    .ok()
                    .and_then(|p| p.parent().map(|d| d.join(format!("flowtract-model{}", std::env::consts::EXE_SUFFIX))))
                    .unwrap_or_default();
                docs(&a, &Labels::default(), &generator)
            }
            Err(o) => o,
        },
        Some("docs-site") => match parse_site(&args[1..]) {
            Ok(a) => docs_site(&a),
            Err(o) => o,
        },
        Some(op) => Outcome::Usage(format!("operation {} is not available in this version; available: docs, docs-site", op)),
        None => Outcome::Usage(format!(
            "usage: flowtract docs --requirements <dir> --out <dir> [--baseline <dir>] [--overwrite yes] | flowtract docs-site --catalogs <dir> --out <dir> [--overwrite yes]. docs: {} docs-site reads generated catalog data only and runs no Lean code. Exit codes: 0 delivered, 2 wrong use, 3 input not usable (also an option this version does not have), 5 a failure of the processing itself (the model generator could not be started, reported a failure of its own processing or ended abnormally, writing the output failed).",
            TRUST_BOUNDARY
        )),
    };
    std::process::exit(finish(outcome));
}
