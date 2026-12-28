# Third-party software in a Flowtract release

Flowtract itself is Copyright 2026 Flowtract authors (`NOTICE`) and licensed under the Apache License,
Version 2.0 (`LICENSE`). That line is about Flowtract's own work only; the notices of the authors named below
stay as they are. The executables of a release also contain software of other authors. This file says which part of a release contains what, under which licence,
and where in the archive the licence text is. It was written by the implementer of Flowtract from what the
build links; it is not a legal opinion, and the points that are not settled are listed at the end.

Nothing in a release is a product of, or endorsed by, the authors named here. In particular the analyzer
module is Flowtract's own WebAssembly build of the official GoogleSQL source: Google neither provides it nor
guarantees its behaviour.

## `bin/flowtract`

| what | licence | text |
| --- | --- | --- |
| The analyzer module, compiled to machine code when the executable was built: GoogleSQL, Abseil, Protocol Buffers, ICU, RE2, the IANA time zone database, the Emscripten system libraries and the other components listed in `licenses/analyzer-module/THIRD-PARTY-NOTICES.md`; with two patches from redivis/googlesql-wasm (MIT) and two of Flowtract's own | per component: Apache-2.0, BSD-3-Clause, Unicode-3.0, MIT, zlib, public domain, Apache-2.0 WITH LLVM-exception | `licenses/analyzer-module/` (the list, and one file per component in `LICENSES/`) |
| The WebAssembly runtime Wasmtime (its `runtime` feature only; no compiler is linked) and the other Rust packages linked into the executable | per package, as its manifest states: mostly `MIT OR Apache-2.0`, `Apache-2.0 WITH LLVM-exception`, also `Zlib`, `MIT`, `Unlicense OR MIT` and, on macOS, `BSD-2-Clause OR MIT OR Apache-2.0` | `licenses/rust-crates/`: `PACKAGES.md` lists every package linked for this system with its licence expression; one directory per package holds the licence files the package itself ships |
| The program of the catalog page, a WebAssembly module: definitions and runtime parts of Lean 4, wasi-libc (with parts of musl and cloudlibc), libc++, libc++abi and compiler-rt. Every page `flowtract docs-site` writes contains the module and the same notices | `Apache-2.0`, `MIT`, `BSD-2-Clause`, `Apache-2.0 WITH LLVM-exception` | `licenses/viewer-module/NOTICES.txt` |
| The Rust standard library | `MIT OR Apache-2.0`; what it contains of other authors is in the account of the Rust project | `licenses/rust-crates/rust-std/` (`COPYRIGHT-library.html`, and the standard licence texts in `licenses/`) |
| On Windows: the C runtime of Microsoft Visual C++, linked statically | Microsoft's terms; which of them apply is not established | no text ships; see "Not settled" |
| On Linux: start-up code of the C compiler of the build system (GCC); the GNU C Library and `libgcc_s` are shared libraries of the system and not part of the executable | GPL-3.0-or-later with the GCC Runtime Library Exception 3.1 | `licenses/lean/gcc-COPYING.RUNTIME.txt`, `licenses/lean/GPL-3.0.txt` |

The Rust packages that only run when the executable is built (the WebAssembly compiler Cranelift among them)
are not part of the executable; `crates/flowtract-analyzer/THIRD-PARTY.md` of the source repository lists
them as `build`.

## `bin/flowtract-read`, `bin/flowtract-translate`, `bin/flowtract-model`, `bin/flowtract-verify`

They are Lean programs, compiled and linked by the Lean toolchain named in `VERSION`. **They use the shared
libraries of the Lean toolchain installed on your machine, and those libraries are not in this archive.** So the
archive contains neither the Lean runtime nor what it brings: the GNU MP library (GMP), mimalloc, libuv, CaDiCaL,
OpenSSL and the C++ runtime of LLVM. You get them, with their notices, with the Lean toolchain
(https://github.com/leanprover/lean4), which elan installs.

The versions below are the ones of Lean 4.36.0. What is in the programs besides Flowtract's own code:

| what | licence | text |
| --- | --- | --- |
| Code of the Lean 4 distribution that the Lean compiler copies into a program (inline functions of the header `lean.h`, functions of `Init`, `Std`, `Lean` and `Lake` specialised for the program) | Apache-2.0 | `licenses/lean/LICENSE` |
| On Windows: start-up code of the runtime of mingw-w64 (the files `crt/`, `cfguard/`, `misc/` and three small files of `stdio/` of `mingw-w64-crt`, read from the debug information in the programs) | the licence of the mingw-w64 runtime and those of the parts it includes | `licenses/lean/mingw-w64-runtime-COPYING.txt` |
| On Linux: start-up code of the GNU C Library 2.26 (`start.S`, `crti.S`, `elf-init.c`); the library itself is the one of the system | LGPL-2.1-or-later; each of these files carries a permission to distribute programs linked with it without restriction coming from its use | `licenses/lean/LICENSES` (the Lean distribution bundles the library) |
| On macOS: nothing further; the C and C++ libraries are the ones of the system | | |

`licenses/lean/LICENSE` and `licenses/lean/LICENSES` are the two files the Lean distribution itself ships,
copied unchanged from the toolchain the release was built with. `LICENSES` covers what a binary release of Lean
bundles, which is much more than what is in these programs.

### Where the other files of `licenses/lean/` come from

Copied unchanged from the source of each component. A file that differs from the SHA-256 here stops the
packaging of a release. Every file ships in the archive of every system.

| file | source | SHA-256 |
| --- | --- | --- |
| `licenses/lean/GPL-3.0.txt` | `COPYINGv3` of GMP 6.3.0 (the text of the GNU General Public License, to which the GCC Runtime Library Exception refers) | e6037104443f9a7829b2aa7c5370d0789a7bda3ca65a0b904cdc0c2e285d9195 |
| `licenses/lean/gcc-COPYING.RUNTIME.txt` | `COPYING.RUNTIME` of GCC 7.3.0 (https://github.com/gcc-mirror/gcc at `releases/gcc-7.3.0`; the same at 5.3.0 and 11.4.0) | 9d6b43ce4d8de0c878bf16b54d8e7a10d9bd42b75178153e3af6a815bdc90f74 |
| `licenses/lean/mingw-w64-runtime-COPYING.txt` | `COPYING.MinGW-w64-runtime/COPYING.MinGW-w64-runtime.txt` of https://github.com/mingw-w64/mingw-w64 at e3d18511f | 1db8da07b436c68833c0673ffee3d9fcb2526047f3820b81661865dfedc79a1f |

The mingw-w64 libraries of the Windows toolchain come from a package of MSYS2 that the build of Lean does not
pin; the commit e3d18511f is the one the MSYS2 recipe named when Lean 4.36.0 was built (2026-11-16), which is an
inference and not a record of that build. The licence file is the same at that commit and at 14.0.0; the one of
releases before 14 lacks one notice.

## `lib/package`

The compiled modules of the Flowtract Lean package (Flowtract's own work). Besides it they contain:

| what | licence | text |
| --- | --- | --- |
| Definitions of the Lean 4 distribution (`Init`, `Std`, `Lean`) that the Lean compiler specialised or copied into a module | Apache-2.0 | `licenses/lean/LICENSE` |

## `examples/`

Fictional sample projects of Flowtract's own repository (Apache-2.0, `LICENSE`); the compiled artifacts in
`examples/shop/artifacts/` were written by the command lines of Dataform and dbt from those fictional
projects (`PROVENANCE.md` there) and contain no real data.

## Not settled

These are stated as open, not decided by the implementer, and nobody with legal training has looked at them:

* **The Microsoft C runtime (Windows).** `bin/flowtract.exe` contains it, linked statically, as many published Rust
  programs do. Which of Microsoft's terms apply to it in this form was not established; that others do the same
  is no statement that it is permitted. No text of Microsoft ships.
* **The exact version of the mingw-w64 start-up code (Windows)**, as said above.
* **Rust packages without a licence file of their own.** They are named in
  `licenses/rust-crates/PACKAGES.md` with their licence expression. All of them are parts of the Wasmtime
  repository, whose licence file ships in the directory of the package `wasmtime`.
