"""Writes THIRD-PARTY.md of this crate from the data of Cargo, without any library.

usage (in the repository root; `--locked`: Cargo.lock as committed):
    cargo tree --locked -p flowtract-analyzer --target all -e normal,build --prefix none --format "{p}|{l}|{r}" > all.txt
    cargo tree --locked -p flowtract-analyzer --target all -e normal --no-dedupe --prefix depth --format "|{p}|{l}|{r}" > normal.txt
    python crates/flowtract-analyzer/third-party.py all.txt normal.txt > crates/flowtract-analyzer/THIRD-PARTY.md

Listed: every package Cargo builds for `flowtract-analyzer` on any platform, with the licence expression of
its manifest and how it is reached: `normal` (linked into the program on at least one platform) or `build`
(runs or is expanded at build time only: build scripts, procedural macros and what only they need). Packages
that Cargo.lock names but no enabled feature uses are not built and not listed. The text below the table is
fixed text of this script. Nothing is downloaded and no licence text is read: the expressions are what the
manifests state.
"""
import re
import sys

ACCEPTED = {"MIT", "Apache-2.0", "BSD-2-Clause", "BSD-3-Clause", "Unicode-3.0", "Unicode-DFS-2016", "Zlib", "ISC", "CC0-1.0"}
# an exception to Apache-2.0 that only widens what is allowed
EXCEPTIONS = {"LLVM-exception"}

FIXED = """
## Runtime features

`wasmtime` is used twice, each time with `default-features = false`, in the same exact version.

As a dependency of the crate (linked into the executables of the product), with exactly these features:

| feature | why |
| --- | --- |
| `runtime` | running a module at all: loading the machine code the build script compiled, and running it |
| `std` | required by it |

No compiler is linked into the product: the packages `cranelift-*`, `regalloc2` and `rayon*` are in the table
below as `build`.

As a build dependency (used by the build script `build.rs` only, which compiles the analyzer module to machine
code when the crate is built), with exactly these features:

| feature | why |
| --- | --- |
| `cranelift` | the compiler |
| `parallel-compilation` | compiles the functions of the module on several threads (the crates `rayon`, `rayon-core`, `crossbeam-*`, `either`). Measured on the development machine (16 logical processors) when the module was still compiled at every start: about 3 s to compile the analyzer module with it, about 22 s without. The code produced does not depend on it |
| `std` | required by the two above |

The feature `compile` of this crate adds `cranelift` and `parallel-compilation` to the dependency of the crate
itself. No package of the workspace switches it on, so it is off in every build of the workspace, `cargo test`
included. Its only user is the package `crates/flowtract-analyzer-compile-tests` (tests that need a compiler
at run time), which is outside the workspace and has a lock file of its own.

Off, although on by default in the runtime: `cache` (compiled code on disk), `wat` (text format), `profiling`,
`addr2line`, `coredump`, `debug`, `debug-builtins`, `demangle`, `backtrace`, `component-model`,
`component-model-async`, `wit-parser`, `compile-time-builtins`, `gc`, `gc-drc`, `gc-null`, `gc-copying`,
`threads`, `stack-switching`, `pooling-allocator`, `async`, `anyhow`. No WASI crate is a dependency.

What was checked about network access, and how: the table has no HTTP, TLS, DNS or socket package (by its
names), and this crate links no WASI. `libc`, `rustix` and `windows-sys` are bindings of the operating
system; `rustix` is built with its features `fs`, `mm` and `param` (not `net`), and it asks `windows-sys` for
the declarations of WinSock, which are declarations only. The source of the packages was not read for this
statement.
"""


def accepted(expression):
    """Whether every licence of the expression is in ACCEPTED, for some choice of each OR."""
    def term(t):
        t = t.strip().strip("()").strip()
        parts = [p.strip() for p in t.split(" WITH ")]
        return parts[0] in ACCEPTED and all(p in EXCEPTIONS for p in parts[1:])
    alternatives = re.split(r"\s+OR\s+|/", expression)
    return any(all(term(t) for t in re.split(r"\s+AND\s+", a)) for a in alternatives)


def package(field):
    """name, version, whether it is a procedural macro, whether it is a package of this repository."""
    words = field.split(" ")
    return words[0], words[1].lstrip("v"), "(proc-macro)" in words, any(w.startswith("(") and w != "(proc-macro)" and w != "(*)" for w in words)


def main():
    info, normal = {}, set()
    for line in open(sys.argv[1], encoding="utf-8"):
        if line.strip():
            p, licence, repository = line.rstrip("\n").split("|")
            name, version, _, local = package(p)
            if not local:
                info[(name, version)] = (licence or "(none stated)", repository)
    cut = None                     # depth of the procedural macro whose dependencies are being skipped
    for line in open(sys.argv[2], encoding="utf-8"):
        if not line.strip():
            continue
        depth, p = line.split("|")[0:2]
        depth = int(depth)
        if cut is not None and depth > cut:
            continue
        name, version, proc_macro, local = package(p)
        cut = depth if proc_macro else None
        if not proc_macro and not local:
            normal.add((name, version))
    rows = sorted((n, v, info[(n, v)][0], "normal" if (n, v) in normal else "build", info[(n, v)][1]) for n, v in info)
    out = ["# Third-party packages of flowtract-analyzer", "",
           "Generated by `third-party.py` in this directory from the output of `cargo tree` (see the head of the script);",
           "not edited by hand. The licence column is the expression each package states in its manifest.", "",
           "%d packages from crates.io are built for this crate over all platforms (Cargo.lock pins each by" % len(rows),
           "checksum): %d are linked into the program on at least one platform, %d are used at build time only."
           % (sum(r[3] == "normal" for r in rows), sum(r[3] == "build" for r in rows)), "",
           "| package | version | licence | use | source |", "| --- | --- | --- | --- | --- |"]
    out += ["| %s | %s | %s | %s | %s |" % r for r in rows]
    other = [r for r in rows if not accepted(r[2])]
    out += ["", "## Licences", ""]
    counts = {}
    for r in rows:
        counts[r[2]] = counts.get(r[2], 0) + 1
    out += ["| licence expression | packages |", "| --- | --- |"]
    out += ["| %s | %d |" % kv for kv in sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))]
    out += ["", "Checked by the script: whether each expression can be satisfied with licences of this list alone — "
            + ", ".join(sorted(ACCEPTED)) + " (with the exception " + ", ".join(sorted(EXCEPTIONS)) + " allowed)."]
    if other:
        out += ["", "**Not satisfied by that list:**", ""] + ["- %s %s: %s" % r[:3] for r in other]
    else:
        out += ["Every package satisfies it."]
    out += ["", "The licence texts are not collected here. A release archive carries them: scripts/release_package.py",
            "copies the licence files of every package linked for the system of the archive from the package",
            "sources into `licenses/rust-crates/` of the archive, with the list of those packages."]
    sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    print("\n".join(out) + "\n" + FIXED, end="")


main()
