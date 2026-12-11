//! `flowtract` — the product command line.
//!
//! This version implements `docs` and `docs-site` for Lean projects. `docs` runs the
//! model generator only where the isolation of that process can be enforced; otherwise
//! it refuses. `docs-site` reads generated catalog data only and runs nothing.

use flowtract_cli::{docs, docs_site, finish, parse_docs, parse_site, Isolation, Labels, Outcome};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let outcome = match args.first().map(String::as_str) {
        Some("docs") => match parse_docs(&args[1..], &[]) {
            Ok((a, _)) => {
                let generator = std::env::current_exe()
                    .ok()
                    .and_then(|p| p.parent().map(|d| d.join(format!("flowtract-model{}", std::env::consts::EXE_SUFFIX))))
                    .unwrap_or_default();
                docs(&a, &Labels::default(), Isolation::Required, &generator)
            }
            Err(o) => o,
        },
        Some("docs-site") => match parse_site(&args[1..]) {
            Ok(a) => docs_site(&a),
            Err(o) => o,
        },
        Some(op) => Outcome::Usage(format!("operation {} is not available in this version; available: docs, docs-site", op)),
        None => Outcome::Usage("usage: flowtract docs --requirements <dir> --out <dir> [--baseline <dir>] [--overwrite yes] | flowtract docs-site --catalogs <dir> --out <dir> [--overwrite yes]".into()),
    };
    std::process::exit(finish(outcome));
}
