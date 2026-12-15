# Third-party software in a Flowtract release

Flowtract itself is licensed under the Apache License, Version 2.0 (`LICENSE`). The executables of a release
also contain software of other authors. This file says which executable contains what, under which licence,
and where in the archive the licence text is. It was written by the implementer of Flowtract from what the
build links; it is not a legal opinion, and the points that are not settled are listed at the end.

Nothing in a release is a product of, or endorsed by, the authors named here. In particular the analyzer
module is Flowtract's own WebAssembly build of the official GoogleSQL source: Google neither provides it nor
guarantees its behaviour.

## `bin/flowtract`

| what | licence | text |
| --- | --- | --- |
| The analyzer module, compiled to machine code when the executable was built: GoogleSQL, Abseil, Protocol Buffers, ICU, RE2, the IANA time zone database, the Emscripten system libraries and the other components listed in `licenses/analyzer-module/THIRD-PARTY-NOTICES.md`; with two patches from redivis/googlesql-wasm (MIT) and one of Flowtract's own | per component: Apache-2.0, BSD-3-Clause, Unicode-3.0, MIT, zlib, public domain, Apache-2.0 WITH LLVM-exception | `licenses/analyzer-module/` (the list, and one file per component in `LICENSES/`) |
| The WebAssembly runtime Wasmtime (its `runtime` feature only; no compiler is linked) and the other Rust packages linked into the executable | per package, as its manifest states: mostly `MIT OR Apache-2.0`, `Apache-2.0 WITH LLVM-exception`, also `Zlib`, `Unicode-3.0`, `BSD-2-Clause OR MIT OR Apache-2.0` and `Unlicense OR MIT` | `licenses/rust-crates/`: `PACKAGES.md` lists every package linked for this system with its licence expression; one directory per package holds the licence files the package itself ships |
| The Rust standard library | `MIT OR Apache-2.0`; what it contains of other authors is in the account of the Rust project | `licenses/rust-crates/rust-std/` (`COPYRIGHT-library.html`, and the standard licence texts in `licenses/`) |
| On Windows: the C runtime of Microsoft Visual C++, linked statically | Microsoft's terms for the redistributable code of Visual Studio | no text ships; see "Not settled" |

The Rust packages that only run when the executable is built (the WebAssembly compiler Cranelift among them)
are not part of the executable; `crates/flowtract-analyzer/THIRD-PARTY.md` of the source repository lists
them as `build`.

## `bin/flowtract-read`, `bin/flowtract-translate`, `bin/flowtract-model`, `bin/flowtract-verify`

These are Lean programs, compiled and linked by the Lean toolchain named in `VERSION`. What the toolchain
links into them:

| what | licence | text |
| --- | --- | --- |
| The Lean runtime and the libraries `Init`, `Std` and `Lean` of the Lean 4 distribution | Apache-2.0 | `licenses/lean/LICENSE` |
| The GNU MP library (GMP), linked statically | LGPL-3.0-or-later or GPL-2.0-or-later (dual) | `licenses/lean/LICENSES` (section "The GNU MP library"), `licenses/lean/LGPL-3.0.txt`, `licenses/lean/GPL-3.0.txt` |
| libuv, linked statically | MIT, with the notices of the parts it includes | `licenses/lean/libuv-LICENSE.txt`, `licenses/lean/libuv-LICENSE-extra.txt` |
| CaDiCaL, linked statically | MIT | `licenses/lean/LICENSES` (section "CaDiCaL") |
| The C++ runtime of LLVM (libc++, libc++abi, libunwind), linked statically | Apache-2.0 WITH LLVM-exception | `licenses/lean/LICENSES` (section "The LLVM Project") |
| On Windows: the mingw-w64 C runtime start-up code | the mingw-w64 runtime licence (public domain and permissive parts) | no text ships; see "Not settled" |
| On Linux: the GNU C Library is used as a shared library of the system and is not part of the executables | — | (its licence is in `licenses/lean/LICENSES` because the Lean distribution bundles it) |

Which of the four programs contain which of these differs by system:

* Windows x86_64 (determined from the executables: their import tables and the text inside them):
  `flowtract-read` and `flowtract-translate` are linked statically and contain all of the above;
  `flowtract-model` and `flowtract-verify` are linked against the shared libraries of the Lean toolchain
  (`libleanshared.dll`, `libleanshared_1.dll`, `libleanshared_2.dll`, `libInit_shared.dll`,
  `libLake_shared.dll`), which are **not** in the archive — they are the ones of the Lean toolchain installed
  on the machine — and contain none of GMP, libuv, CaDiCaL and the C++ runtime themselves.
* Linux x86_64 (determined from executables built by the same recipe on a development machine): all four
  are linked statically against the Lean libraries; of the system they need only the GNU C Library.
* macOS arm64: not determined from an executable when this file was written; the recipe is the same, and the
  licence files above ship in every archive.

`licenses/lean/LICENSE` and `licenses/lean/LICENSES` are the two files the Lean distribution itself ships,
copied unchanged from the toolchain the release was built with. `LICENSES` covers everything a binary
release of Lean bundles, which is more than what is linked into these programs (the LLVM compiler and the
programs `leantar`, `lean4lean`, `nanoda` and others are not in a Flowtract release).

GMP, relinking: Flowtract is open source, and the programs above can be built again from the source of the
release (the tag named in `VERSION`) with a modified GMP by replacing the library in the Lean toolchain and
running `lake build flowtract-read flowtract-translate flowtract-model flowtract-verify` in `formal/` of the
source. The source of GMP is at https://gmplib.org/; the Lean project builds its distribution from it.

## `lib/lean/`

The compiled modules of Flowtract's own formal specification (Lean; Apache-2.0, `LICENSE`). No third-party
software.

## `examples/`

Fictional sample projects of Flowtract's own repository (Apache-2.0, `LICENSE`); the compiled artifacts in
`examples/shop/artifacts/` were written by the command lines of Dataform and dbt from those fictional
projects (`PROVENANCE.md` there) and contain no real data.

## Paths of other build machines in the Lean programs

The four programs Lean links contain, from the static libraries of the Lean distribution, source paths of the
machines the Lean project built that distribution on (for example `.../work/lean4/lean4/src/runtime/io.cpp`
and `.../work/lean-llvm/lean-llvm/llvm-project/libcxxabi/...` under the home directory of a hosted build
runner). They are not paths of the machine that built Flowtract; the release checks count them and let
nothing else of that kind through.

## Not settled

These are stated as open, not decided by the implementer:

* **GMP under the LGPL.** The implementer's reading is that shipping the licence texts, naming the library
  and offering the complete source with which the programs can be relinked meets the conditions of the LGPL
  for a statically linked library; this has not been confirmed by anyone with legal training. The Lean
  distribution links GMP in the same way.
* **Versions of GMP, libuv and CaDiCaL.** The Lean distribution does not state which versions it bundles, and
  its `LICENSES` file does not mention libuv. The libuv licence files in `licenses/lean/` are the ones of
  the libuv repository (branch `v1.x`) and were not compared with the version actually bundled.
* **mingw-w64 and the Microsoft C runtime (Windows).** No licence text is shipped for the start-up code of
  mingw-w64 linked into the Lean programs, nor for the statically linked Microsoft C runtime in `flowtract.exe`;
  the Lean distribution ships none for mingw-w64 either. Whether a notice is required was not settled.
* **Rust packages without a licence file of their own.** Where a package ships no licence file, only its
  licence expression is listed in `licenses/rust-crates/PACKAGES.md`, which names those packages; the standard
  texts of the Apache License 2.0 and of the MIT License are in `licenses/rust-crates/rust-std/licenses/`.
* **The copyright holder of Flowtract** is not stated beyond what `LICENSE` says.
