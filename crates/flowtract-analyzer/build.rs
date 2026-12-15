//! Embeds the analyzer bundle, if one is named at build time: the descriptor set as it is, and the analyzer
//! module **compiled to machine code here**, for the target the crate is built for.
//!
//! `FLOWTRACT_ANALYZER_BUNDLE` names a directory with `flowtract_analyzer.wasm` and `flowtract_analyzer.desc`
//! (the output of `analyzer/build.sh`). With it, this script
//!
//! 1. reads the module once and computes the SHA-256 of exactly the bytes it then compiles;
//! 2. compiles them with the pinned runtime (the build dependency `wasmtime`, the same exact version as the
//!    dependency the crate runs the code with) under the settings of `src/engine.rs`, for the target of the
//!    crate (`TARGET`), named explicitly: with an explicit target the compiler does not look at the processor
//!    of the build machine, and no CPU feature is enabled (`engine::CPU_FEATURES`);
//! 3. writes the compiled code into `OUT_DIR` and hands the crate its path, its SHA-256, the SHA-256 of the
//!    module it was compiled from, and the target. The crate embeds the code (`include_bytes!`) and the
//!    descriptor set, **not the module**: the WebAssembly bytes are not part of the executable.
//!
//! The configuration flag `flowtract_bundle` is set. Without the variable the crate builds with no bundle,
//! and `Bundle::embedded` answers `None`. A variable that is set and does not name both files, a module that
//! cannot be compiled, and a target of another architecture than the one this script runs on (the compiler
//! is built for the architecture of the build machine only) fail the build: a build that was asked for a
//! bundle never silently gets none.
//!
//! Nothing is downloaded, and nothing but the two files is read. Paths are used at compile time only; they
//! are not written into the crate (`include_bytes!` keeps the bytes, not the path), and the compiled code
//! holds no path (no debug information is made).

use std::path::PathBuf;

#[allow(dead_code)]
#[path = "src/engine.rs"]
mod engine;

/// The module compiled to machine code for `target`.
fn compile(module: &[u8], target: &str) -> Vec<u8> {
    let mut config = wasmtime::Config::new();
    // an explicit target: the CPU features of the build machine are not detected, and none is enabled
    config.target(target).unwrap_or_else(|e| panic!("the WebAssembly compiler does not know the target {target}: {e}"));
    engine::shared(&mut config);
    config.cranelift_nan_canonicalization(engine::NAN_CANONICALIZATION);
    config.debug_info(false);
    // no `cranelift_flag_enable`: no CPU feature beyond the base of the architecture (`engine::CPU_FEATURES`)
    let engine = wasmtime::Engine::new(&config).unwrap_or_else(|e| {
        panic!(
            "the WebAssembly compiler cannot be set up for the target {target}: {e:#}. The analyzer module is compiled by this build script, \
             which can compile for the architecture of the build machine only: build on a machine of the target architecture"
        )
    });
    engine.precompile_module(module).unwrap_or_else(|e| panic!("the analyzer module could not be compiled: {e:#}"))
}

fn main() {
    println!("cargo::rerun-if-env-changed=FLOWTRACT_ANALYZER_BUNDLE");
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rerun-if-changed=src/engine.rs");
    println!("cargo::rerun-if-changed=Cargo.toml");
    println!("cargo::rustc-check-cfg=cfg(flowtract_bundle)");

    // The version of the runtime, from the one file it is pinned in: the dependency line (the crate runs the
    // compiled code with it), the build-dependency line (this script compiles with it) and the line of the
    // tests must name the same.
    let manifest = std::fs::read_to_string("Cargo.toml").expect("Cargo.toml of flowtract-analyzer");
    let versions: Vec<&str> = manifest.lines().filter_map(|l| l.trim().strip_prefix("wasmtime = { version = \"=")?.split('"').next()).collect();
    let [version, build_version, test_version] = versions[..] else {
        panic!("Cargo.toml pins wasmtime three times (dependency, build dependency, tests), each as: wasmtime = {{ version = \"=x.y.z\", ...");
    };
    assert!(
        version == build_version && version == test_version,
        "the runtime that runs the compiled analyzer module and the one that compiles it must be the same version"
    );
    println!("cargo::rustc-env=FLOWTRACT_WASMTIME_VERSION={version}");

    let Some(dir) = std::env::var_os("FLOWTRACT_ANALYZER_BUNDLE").filter(|d| !d.is_empty()) else {
        return;
    };
    let dir = PathBuf::from(dir);
    let dir = dir.canonicalize().unwrap_or_else(|e| panic!("FLOWTRACT_ANALYZER_BUNDLE = {}: {}", dir.display(), e));
    let (module_file, descriptor_file) = (dir.join("flowtract_analyzer.wasm"), dir.join("flowtract_analyzer.desc"));
    for path in [&module_file, &descriptor_file] {
        if !path.is_file() {
            panic!("FLOWTRACT_ANALYZER_BUNDLE names {}, which has no file {}", dir.display(), path.file_name().unwrap().to_string_lossy());
        }
        println!("cargo::rerun-if-changed={}", path.display());
    }

    let target = std::env::var("TARGET").expect("TARGET");
    let architecture = std::env::var("CARGO_CFG_TARGET_ARCH").expect("CARGO_CFG_TARGET_ARCH");
    // read once: the bytes that are hashed are the bytes that are compiled
    let module = std::fs::read(&module_file).unwrap_or_else(|e| panic!("{}: {}", module_file.display(), e));
    let code = compile(&module, &target);
    let code_file = PathBuf::from(std::env::var_os("OUT_DIR").expect("OUT_DIR")).join("flowtract_analyzer.code");
    std::fs::write(&code_file, &code).unwrap_or_else(|e| panic!("{}: {}", code_file.display(), e));

    println!("cargo::rustc-env=FLOWTRACT_ANALYZER_CODE_FILE={}", code_file.display());
    println!("cargo::rustc-env=FLOWTRACT_ANALYZER_CODE_SHA256={}", flowtract_core::read::sha256_hex(&code));
    println!("cargo::rustc-env=FLOWTRACT_ANALYZER_CODE_TARGET={target}");
    println!("cargo::rustc-env=FLOWTRACT_ANALYZER_CODE_ARCHITECTURE={architecture}");
    println!("cargo::rustc-env=FLOWTRACT_ANALYZER_MODULE_SHA256={}", flowtract_core::read::sha256_hex(&module));
    println!("cargo::rustc-env=FLOWTRACT_ANALYZER_MODULE_BYTES={}", module.len());
    // for the tests of the crate only (the comparison with a compilation at run time); the crate itself does
    // not read it, so the path is in no executable of the product
    println!("cargo::rustc-env=FLOWTRACT_ANALYZER_MODULE_FILE={}", module_file.display());
    println!("cargo::rustc-env=FLOWTRACT_ANALYZER_DESCRIPTOR_FILE={}", descriptor_file.display());
    println!("cargo::rustc-cfg=flowtract_bundle");
}
