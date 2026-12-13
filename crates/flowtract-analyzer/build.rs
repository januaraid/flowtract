//! Embeds the analyzer bundle, if one is named at build time.
//!
//! `FLOWTRACT_ANALYZER_BUNDLE` names a directory with `flowtract_analyzer.wasm` and `flowtract_analyzer.desc`
//! (the output of `analyzer/build.sh`). With it, both files become part of the crate (`include_bytes!`) and the
//! configuration flag `flowtract_bundle` is set. Without it the crate builds with no bundle, and
//! `Bundle::embedded` answers `None`. A variable that is set and does not name both files fails the build: a
//! build that was asked for a bundle never silently gets none.
//!
//! Nothing is downloaded, and nothing but the two files is read. The path is used at compile time only; it is
//! not written into the crate (`include_bytes!` keeps the bytes, not the path).

use std::path::PathBuf;

fn main() {
    println!("cargo::rerun-if-env-changed=FLOWTRACT_ANALYZER_BUNDLE");
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rerun-if-changed=Cargo.toml");
    println!("cargo::rustc-check-cfg=cfg(flowtract_bundle)");

    // The version of the runtime, from the one place it is pinned (the dependency line of Cargo.toml).
    let manifest = std::fs::read_to_string("Cargo.toml").expect("Cargo.toml of flowtract-analyzer");
    let version = manifest
        .lines()
        .find_map(|l| l.trim().strip_prefix("wasmtime = { version = \"=")?.split('"').next().map(str::to_owned))
        .expect("Cargo.toml pins wasmtime as: wasmtime = { version = \"=x.y.z\", ...");
    println!("cargo::rustc-env=FLOWTRACT_WASMTIME_VERSION={version}");

    let Some(dir) = std::env::var_os("FLOWTRACT_ANALYZER_BUNDLE").filter(|d| !d.is_empty()) else {
        return;
    };
    let dir = PathBuf::from(dir);
    let dir = dir
        .canonicalize()
        .unwrap_or_else(|e| panic!("FLOWTRACT_ANALYZER_BUNDLE = {}: {}", dir.display(), e));
    for (file, var) in [
        ("flowtract_analyzer.wasm", "FLOWTRACT_ANALYZER_MODULE_FILE"),
        ("flowtract_analyzer.desc", "FLOWTRACT_ANALYZER_DESCRIPTOR_FILE"),
    ] {
        let path = dir.join(file);
        if !path.is_file() {
            panic!("FLOWTRACT_ANALYZER_BUNDLE names {}, which has no file {}", dir.display(), file);
        }
        println!("cargo::rerun-if-changed={}", path.display());
        println!("cargo::rustc-env={}={}", var, path.display());
    }
    println!("cargo::rustc-cfg=flowtract_bundle");
}
