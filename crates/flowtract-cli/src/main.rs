//! `flowtract` — the product command line.
//!
//! This version implements `docs` for a Lean project. It runs the model generator only
//! where the isolation of that process can be enforced; otherwise it refuses.

use flowtract_cli::{docs, finish, parse_docs, Isolation, Outcome};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let outcome = match args.first().map(String::as_str) {
        Some("docs") => match parse_docs(&args[1..], &[]) {
            Ok((a, _)) => {
                let generator = std::env::current_exe()
                    .ok()
                    .and_then(|p| p.parent().map(|d| d.join(format!("flowtract-model{}", std::env::consts::EXE_SUFFIX))))
                    .unwrap_or_default();
                docs(&a, Isolation::Required, &generator)
            }
            Err(o) => o,
        },
        Some(op) => Outcome::Usage(format!("operation {} is not available in this version; available: docs", op)),
        None => Outcome::Usage("usage: flowtract docs --requirements <dir> --out <dir> [--baseline <dir>] [--overwrite yes]".into()),
    };
    std::process::exit(finish(outcome));
}
