//! `flowtract-dev` — development tool, **not part of the product**.
//!
//! Generates the catalog of Flowtract's own formal specification without isolation, so
//! that the screens can be reviewed while the isolation of the product command is not
//! implemented yet. It must only be pointed at code that is trusted: the generator
//! loads the compiled Lean modules it is given.

use std::path::PathBuf;

use flowtract_cli::{docs, finish, parse_docs, Isolation, Outcome};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let outcome = match args.first().map(String::as_str) {
        Some("catalog") => match parse_docs(&args[1..], &["--generator", "--trusted-own-code"]) {
            Ok((a, extra)) => {
                let get = |k: &str| extra.iter().find(|(x, _)| x == k).map(|(_, v)| v.clone());
                match (get("--generator"), get("--trusted-own-code").as_deref()) {
                    (Some(g), Some("yes")) => {
                        eprintln!("flowtract-dev: development run on trusted own code, without isolation; not a product run");
                        docs(&a, Isolation::TrustedOwnCode, &PathBuf::from(g))
                    }
                    _ => Outcome::Usage(
                        "flowtract-dev catalog needs --generator <flowtract-model> and --trusted-own-code yes".into(),
                    ),
                }
            }
            Err(o) => o,
        },
        _ => Outcome::Usage(
            "usage: flowtract-dev catalog --requirements <dir> --out <dir> --generator <flowtract-model> --trusted-own-code yes [--baseline <dir>] [--overwrite yes]".into(),
        ),
    };
    std::process::exit(finish(outcome));
}
