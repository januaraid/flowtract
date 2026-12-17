//! Embeds the analyzer bundle, if one is named at build time: the descriptor set as it is, and the analyzer
//! module **compiled to machine code here**, for the target the crate is built for.
//!
//! `FLOWTRACT_ANALYZER_BUNDLE` names a directory with `flowtract_analyzer.wasm` and `flowtract_analyzer.desc`
//! (the output of `analyzer/build.sh`). With it, this script
//!
//! 1. reads both files once, computes the SHA-256 of exactly the bytes it then compiles and embeds, and fails
//!    the build unless they are the ones `analyzer/bundle.sha256` of this repository names: no build, of a
//!    developer or of a workflow, embeds another analyzer than the pinned one without saying so (who adopts a
//!    new analyzer build changes that file first, and the pin of the specification with it). A module that
//!    declares an import is refused too (the crate refuses it again when the code is loaded);
//! 2. compiles them with the pinned runtime (the build dependency `wasmtime`, the same exact version as the
//!    dependency the crate runs the code with) under the settings of `src/engine.rs`, for the target of the
//!    crate (`TARGET`), named explicitly: with an explicit target the compiler does not look at the processor
//!    of the build machine, and no CPU feature is enabled;
//! 3. reads back what the compiler recorded in the compiled code (`src/inspect.rs`) and fails the build
//!    unless the record says: compiled by the major version of the pinned runtime, with NaN canonicalization
//!    on, and with every setting of the architecture off (no optional CPU feature; on AArch64 also no
//!    `sign_return_address…` and no `use_bti`, which the runtime would accept without asking the processor);
//! 4. writes the compiled code into `OUT_DIR` and hands the crate its path, its SHA-256, the SHA-256 of the
//!    module it was compiled from, and the target. The crate embeds the code (`include_bytes!`) and the
//!    descriptor set, **not the module**: the WebAssembly bytes are not part of the executable.
//!
//! The configuration flag `flowtract_bundle` is set. Without the variable the crate builds with no bundle,
//! and `Bundle::embedded` answers `None`. A variable that is set and does not name both files, a module that
//! cannot be compiled, a file that is not the pinned one, and a target of another architecture than the one this script runs on (the compiler
//! is built for the architecture of the build machine only) fail the build: a build that was asked for a
//! bundle never silently gets none.
//!
//! When this script runs again is decided by Cargo: when `build.rs`, `src/engine.rs`, `src/inspect.rs` or
//! `Cargo.toml` of the crate, `analyzer/bundle.sha256`, the variable, or one of the two files of the bundle changed — for files by their
//! modification time, not by their content. A bundle file replaced by other bytes with an unchanged
//! modification time is therefore not compiled again. The build then stays consistent, not current: the
//! embedded code and the SHA-256 the executable reports both belong to the module that was compiled, and the
//! specification compares that SHA-256 with the pinned one.
//!
//! Nothing is downloaded, and nothing but `Cargo.toml` of the crate, `analyzer/bundle.sha256` and the two files is read. Paths are used at compile time only; they
//! are not written into the crate (`include_bytes!` keeps the bytes, not the path), and the compiled code
//! holds no path (no debug information is made).

use std::path::PathBuf;

#[allow(dead_code)]
#[path = "src/engine.rs"]
mod engine;
#[allow(dead_code)]
#[path = "src/inspect.rs"]
mod inspect;

/// The SHA-256 that `pins` (`analyzer/bundle.sha256`, in the form of `sha256sum`) names for the file `name`.
fn pinned<'a>(pins: &'a str, name: &str) -> &'a str {
    let named: Vec<&str> = pins.lines().filter_map(|l| l.split_once(char::is_whitespace)).filter(|(_, file)| file.trim_start().trim_start_matches('*').trim_end() == name).map(|(sha, _)| sha).collect();
    match named[..] {
        [sha] => sha,
        _ => panic!("analyzer/bundle.sha256 does not name {name} exactly once"),
    }
}

/// The module compiled to machine code for `target`.
fn compile(module: &[u8], target: &str) -> Vec<u8> {
    let mut config = wasmtime::Config::new();
    // an explicit target: the CPU features of the build machine are not detected, and none is enabled
    config.target(target).unwrap_or_else(|e| panic!("the WebAssembly compiler does not know the target {target}: {e}"));
    engine::shared(&mut config);
    config.cranelift_nan_canonicalization(engine::NAN_CANONICALIZATION);
    config.debug_info(false);
    // no `cranelift_flag_enable`: no CPU feature beyond the base of the architecture (checked below, from the
    // record of the compiler)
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
    println!("cargo::rerun-if-changed=src/inspect.rs");
    println!("cargo::rerun-if-changed=Cargo.toml");
    println!("cargo::rustc-check-cfg=cfg(flowtract_bundle)");

    // The version of the runtime, from the one file it is pinned in: the dependency line (the crate runs the
    // compiled code with it) and the build-dependency line (this script compiles with it) must name the same.
    // (Cargo resolves one release of the runtime for both, since the requirements are exact; the lock file
    // records it.)
    let manifest = std::fs::read_to_string("Cargo.toml").expect("Cargo.toml of flowtract-analyzer");
    let versions: Vec<&str> = manifest.lines().filter_map(|l| l.trim().strip_prefix("wasmtime = { version = \"=")?.split('"').next()).collect();
    let [version, build_version] = versions[..] else {
        panic!("Cargo.toml pins wasmtime twice (dependency, build dependency), each as: wasmtime = {{ version = \"=x.y.z\", ...");
    };
    assert!(version == build_version, "the runtime that runs the compiled analyzer module and the one that compiles it must be the same version");
    println!("cargo::rustc-env=FLOWTRACT_WASMTIME_VERSION={version}");

    // the target of the build, for the record of the build the command line prints (also without a bundle)
    let target = std::env::var("TARGET").expect("TARGET");
    println!("cargo::rustc-env=FLOWTRACT_ANALYZER_TARGET={target}");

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

    let architecture = std::env::var("CARGO_CFG_TARGET_ARCH").expect("CARGO_CFG_TARGET_ARCH");
    // read once: the bytes that are hashed are the bytes that are compiled (and embedded: the descriptor set
    // is written into OUT_DIR from here)
    let read = |path: &PathBuf| std::fs::read(path).unwrap_or_else(|e| panic!("{}: {}", path.display(), e));
    let (module, descriptors) = (read(&module_file), read(&descriptor_file));
    let pins_file = PathBuf::from("../../analyzer/bundle.sha256");
    println!("cargo::rerun-if-changed={}", pins_file.display());
    let pins = std::fs::read_to_string(&pins_file).unwrap_or_else(|e| panic!("analyzer/bundle.sha256: {e}"));
    for (path, bytes) in [(&module_file, &module), (&descriptor_file, &descriptors)] {
        let name = path.file_name().unwrap().to_string_lossy();
        let (found, expected) = (flowtract_core::read::sha256_hex(bytes), pinned(&pins, &name));
        assert!(
            found == expected,
            "{} is not the analyzer build this repository pins: its SHA-256 is {found}, and analyzer/bundle.sha256 names {expected}. Give the pinned build (analyzer/README.md); a new analyzer build is adopted by changing the pins first",
            path.display()
        );
    }
    match inspect::declared_imports(&module) {
        Some(0) => {}
        Some(n) => panic!("the analyzer module declares {n} import(s); a module that asks its host for anything is not compiled"),
        None => panic!("{} is not a WebAssembly binary this version can read", module_file.display()),
    }
    let code = compile(&module, &target);
    // what the compiler recorded in the code it made: the build fails unless it is what the product runs
    let record = inspect::record(&code).unwrap_or_else(|| panic!("the record of the compiler in the compiled code cannot be read (the layout of the pinned runtime is expected)"));
    if let Some(fault) = inspect::fault(&record, version, engine::NAN_CANONICALIZATION) {
        panic!("the compiled analyzer module is not code the product runs: {fault}");
    }
    let code_file = PathBuf::from(std::env::var_os("OUT_DIR").expect("OUT_DIR")).join("flowtract_analyzer.code");
    std::fs::write(&code_file, &code).unwrap_or_else(|e| panic!("{}: {}", code_file.display(), e));

    println!("cargo::rustc-env=FLOWTRACT_ANALYZER_CODE_FILE={}", code_file.display());
    println!("cargo::rustc-env=FLOWTRACT_ANALYZER_CODE_SHA256={}", flowtract_core::read::sha256_hex(&code));
    println!("cargo::rustc-env=FLOWTRACT_ANALYZER_CODE_TARGET={target}");
    println!("cargo::rustc-env=FLOWTRACT_ANALYZER_CODE_ARCHITECTURE={architecture}");
    println!("cargo::rustc-env=FLOWTRACT_ANALYZER_MODULE_SHA256={}", flowtract_core::read::sha256_hex(&module));
    println!("cargo::rustc-env=FLOWTRACT_ANALYZER_MODULE_BYTES={}", module.len());
    let descriptor_copy = code_file.with_file_name("flowtract_analyzer.desc");
    std::fs::write(&descriptor_copy, &descriptors).unwrap_or_else(|e| panic!("{}: {}", descriptor_copy.display(), e));
    println!("cargo::rustc-env=FLOWTRACT_ANALYZER_DESCRIPTOR_FILE={}", descriptor_copy.display());
    println!("cargo::rustc-cfg=flowtract_bundle");
}
