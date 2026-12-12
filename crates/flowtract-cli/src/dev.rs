//! `flowtract-dev` — development tool, **not part of the product**.
//!
//! Generates the catalog of this repository's own projects like `flowtract docs`, with
//! two things the product command does not have: the path of the generator
//! (`--generator`) and labels of the revisions. The trust boundary is the same as for
//! `flowtract docs`: the generator loads the compiled Lean modules it is given, and
//! nothing here restricts what Lean code of the project can do.
//!
//! `--revision` and `--baseline-revision` are labels the caller gives (the workflow that
//! shares the catalog of this repository passes commit identifiers). They are shown in
//! the catalog as given. The product command `flowtract docs` has no such option: its
//! options are those of the formal specification (`Flowtract.Cli`).

use std::path::PathBuf;

use flowtract_cli::{docs, finish, parse_docs, Labels, Outcome, TRUST_BOUNDARY};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let outcome = match args.first().map(String::as_str) {
        Some("catalog") => match parse_docs(&args[1..], &["--generator", "--revision", "--baseline-revision"]) {
            Ok((a, extra)) => {
                let get = |k: &str| extra.iter().find(|(x, _)| x == k).map(|(_, v)| v.clone());
                match get("--generator") {
                    Some(g) => {
                        let labels = Labels { revision: get("--revision"), baseline_revision: get("--baseline-revision") };
                        docs(&a, &labels, &PathBuf::from(g))
                    }
                    None => Outcome::Usage("flowtract-dev catalog needs --generator <flowtract-model>".into()),
                }
            }
            Err(o) => o,
        },
        _ => Outcome::Usage(format!(
            "usage: flowtract-dev catalog --requirements <dir> --out <dir> --generator <flowtract-model> [--baseline <dir>] [--overwrite yes] [--revision <label>] [--baseline-revision <label>]. {}",
            TRUST_BOUNDARY
        )),
    };
    std::process::exit(finish(outcome));
}
