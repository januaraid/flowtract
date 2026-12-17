# Third-party software in a Flowtract release

Flowtract itself is Copyright 2026 Flowtract authors (`NOTICE`) and licensed under the Apache License,
Version 2.0 (`LICENSE`). That line is about Flowtract's own work only; the notices of the authors named below
stay as they are. The executables of a release also contain software of other authors. This file says which executable contains what, under which licence,
and where in the archive the licence text is. It was written by the implementer of Flowtract from what the
build links; it is not a legal opinion, and the points that are not settled are listed at the end.

Nothing in a release is a product of, or endorsed by, the authors named here. In particular the analyzer
module is Flowtract's own WebAssembly build of the official GoogleSQL source: Google neither provides it nor
guarantees its behaviour.

## `bin/flowtract`

| what | licence | text |
| --- | --- | --- |
| The analyzer module, compiled to machine code when the executable was built: GoogleSQL, Abseil, Protocol Buffers, ICU, RE2, the IANA time zone database, the Emscripten system libraries and the other components listed in `licenses/analyzer-module/THIRD-PARTY-NOTICES.md`; with two patches from redivis/googlesql-wasm (MIT) and one of Flowtract's own | per component: Apache-2.0, BSD-3-Clause, Unicode-3.0, MIT, zlib, public domain, Apache-2.0 WITH LLVM-exception | `licenses/analyzer-module/` (the list, and one file per component in `LICENSES/`) |
| The WebAssembly runtime Wasmtime (its `runtime` feature only; no compiler is linked) and the other Rust packages linked into the executable | per package, as its manifest states: mostly `MIT OR Apache-2.0`, `Apache-2.0 WITH LLVM-exception`, also `Zlib`, `MIT`, `Unlicense OR MIT` and, on macOS, `BSD-2-Clause OR MIT OR Apache-2.0` | `licenses/rust-crates/`: `PACKAGES.md` lists every package linked for this system with its licence expression; one directory per package holds the licence files the package itself ships |
| The Rust standard library | `MIT OR Apache-2.0`; what it contains of other authors is in the account of the Rust project | `licenses/rust-crates/rust-std/` (`COPYRIGHT-library.html`, and the standard licence texts in `licenses/`) |
| On Windows: the C runtime of Microsoft Visual C++, linked statically | Microsoft's terms; which of them apply is not settled | no text ships; see "Not settled" |
| On Linux: start-up code of the C compiler of the build system (GCC); the GNU C Library and `libgcc_s` are shared libraries of the system and not part of the executable | GPL-3.0-or-later with the GCC Runtime Library Exception 3.1 | `licenses/lean/gcc-COPYING.RUNTIME.txt`, `licenses/lean/GPL-3.0.txt` |

The Rust packages that only run when the executable is built (the WebAssembly compiler Cranelift among them)
are not part of the executable; `crates/flowtract-analyzer/THIRD-PARTY.md` of the source repository lists
them as `build`.

## `bin/flowtract-read`, `bin/flowtract-translate`, `bin/flowtract-model`, `bin/flowtract-verify`

**These programs use the GNU MP library (GMP), and GMP and its use are covered by the GNU Lesser General
Public License, version 3** (or a later version; GMP may also be used under the GNU General Public License,
version 2 or later). See "GMP" below.

They are Lean programs, compiled and linked by the Lean toolchain named in `VERSION`. The versions below are
the ones of Lean 4.36.0. What the toolchain links into them:

| what | version | licence | text |
| --- | --- | --- | --- |
| The Lean runtime and the libraries `Init`, `Std` and `Lean` of the Lean 4 distribution | 4.36.0 | Apache-2.0 | `licenses/lean/LICENSE` |
| The GNU MP library (GMP), linked statically | Windows and Linux 6.3.0; macOS not confirmed (see "GMP") | LGPL-3.0-or-later or GPL-2.0-or-later (dual) | `licenses/lean/LGPL-3.0.txt`, `licenses/lean/GPL-3.0.txt`; the list of the Lean distribution, `licenses/lean/LICENSES` (section "The GNU MP library") |
| mimalloc, linked statically | 3.4.5 | MIT, "Copyright (c) 2018-2025 Microsoft Corporation, Daan Leijen" | `licenses/lean/mimalloc-LICENSE.txt` (the `LICENSES` of the Lean distribution does not name mimalloc) |
| libuv, linked statically | Windows 1.52.1, Linux 1.48.0; macOS not confirmed | MIT, with the notices of the parts it includes | `licenses/lean/libuv-LICENSE.txt`, `licenses/lean/libuv-LICENSE-extra.txt` |
| CaDiCaL, linked statically | 2.1.2 | MIT | `licenses/lean/cadical-LICENSE.txt`, the file of CaDiCaL itself (the section "CaDiCaL" of `licenses/lean/LICENSES` lacks one of its copyright lines) |
| The C++ runtime of LLVM (libc++, libc++abi, libunwind): linked statically on Windows and Linux; on macOS libc++ is the shared library of the system | Linux and Windows: the LLVM build 23.1.1 of the Lean project | Apache-2.0 WITH LLVM-exception | `licenses/lean/LICENSES` (section "The LLVM Project") |
| On Windows: the runtime of mingw-w64, linked statically (start-up code in all four programs; also the conversion of floating-point numbers, gdtoa, in `flowtract-read` and `flowtract-translate`; which other parts was not determined) | not stated by the Lean distribution; presumably the commit e3d18511f after 14.0.0 (see below) | the licence of the mingw-w64 runtime and those of the parts it includes | `licenses/lean/mingw-w64-runtime-COPYING.txt` |
| On Windows: winpthreads of mingw-w64. The toolchain has it and may link it; no trace of it was found in the programs | as above | MIT and BSD-3-Clause | `licenses/lean/winpthreads-COPYING.txt` |
| On Linux: the GNU C Library is a shared library of the system. Its start-up objects (`start.S`, `crti.S`) and small parts made to be linked statically (`elf-init.c`, `pthread_atfork.c`) are in the programs | 2.26 | LGPL-2.1-or-later; each of the four files named carries a permission to distribute programs linked with it without restriction coming from its use | `licenses/lean/LICENSES` (the Lean distribution bundles the library) |
| On Linux: start-up code of GCC. None was found in the programs, which contain the version text of GCC 5.3.0 and 7.3.0 (parts of the GNU C Library were compiled with it) | — | GPL-3.0-or-later with the GCC Runtime Library Exception 3.1 | `licenses/lean/gcc-COPYING.RUNTIME.txt`, `licenses/lean/GPL-3.0.txt` |

Every file named here ships in the archive of every system, also where the table says that the component is
in the programs of one system only.

Which of the four programs contain which of these differs by system. Determined from the executables of the
release `v0.1.0-dev.2` (import tables, symbols and the text inside them):

* Windows x86_64: `flowtract-read` and `flowtract-translate` are linked statically and contain all of the
  above; `flowtract-model` and `flowtract-verify` are linked against the shared libraries of the Lean
  toolchain (`libleanshared.dll`, `libleanshared_1.dll`, `libleanshared_2.dll`, `libInit_shared.dll`,
  `libLake_shared.dll`), which are **not** in the archive — they are the ones of the Lean toolchain installed
  on the machine — and of the above contain the start-up code of mingw-w64 only. The C library itself is
  `ucrtbase.dll` of the system.
* Linux x86_64: all four are linked statically against the Lean libraries and contain GMP, mimalloc, libuv,
  CaDiCaL and the C++ runtime; of the system they need only the GNU C Library.
* macOS arm64: all four are linked statically against the Lean libraries and contain GMP, mimalloc, libuv and
  CaDiCaL; libc++ and the C library are shared libraries of the system.

OpenSSL is in the Lean toolchain, and no code of it was found in any of the programs.

`licenses/lean/LICENSE` and `licenses/lean/LICENSES` are the two files the Lean distribution itself ships,
copied unchanged from the toolchain the release was built with. `LICENSES` covers what a binary release of
Lean bundles, which is more than what is linked into these programs (the LLVM compiler and the programs
`leantar`, `lean4lean`, `nanoda` and others are not in a Flowtract release) and, as said above, not all of it.

### Where the other files of `licenses/lean/` come from

Copied unchanged from the source of each component. A file that differs from the SHA-256 here stops the
packaging of a release.

| file | source | SHA-256 |
| --- | --- | --- |
| `licenses/lean/GPL-3.0.txt` | `COPYINGv3` of GMP 6.3.0 (`gmp-6.3.0.tar.xz`) | e6037104443f9a7829b2aa7c5370d0789a7bda3ca65a0b904cdc0c2e285d9195 |
| `licenses/lean/LGPL-3.0.txt` | `COPYING.LESSERv3` of GMP 6.3.0 | a853c2ffec17057872340eee242ae4d96cbf2b520ae27d903e1b2fef1a5f9d1c |
| `licenses/lean/cadical-LICENSE.txt` | `LICENSE` of https://github.com/arminbiere/cadical at `rel-2.1.2` | faf8e28f930684e3fbaf50a03c0c0b6b2373977cd74988efec19144241f0667c |
| `licenses/lean/gcc-COPYING.RUNTIME.txt` | `COPYING.RUNTIME` of GCC 7.3.0 (https://github.com/gcc-mirror/gcc at `releases/gcc-7.3.0`; the same at 5.3.0 and 11.4.0) | 9d6b43ce4d8de0c878bf16b54d8e7a10d9bd42b75178153e3af6a815bdc90f74 |
| `licenses/lean/libuv-LICENSE-extra.txt` | `LICENSE-extra` of https://github.com/libuv/libuv at `v1.52.1` | 262c44bd2cdba037e6d2a82fba15f5800d292bc993a6f5d6b6ea487744d02836 |
| `licenses/lean/libuv-LICENSE.txt` | `LICENSE` of https://github.com/libuv/libuv at `v1.52.1` | 16de0c32b265cb7d46a6d3bd614f259dd4d693a5e26b3407b04aae8d73041f0c |
| `licenses/lean/mimalloc-LICENSE.txt` | `LICENSE` of https://github.com/microsoft/mimalloc at `v3.4.5` | 82ade5d7d9b029044b5fbbc326207fc47c2d44ee4dd71e8a559c36d728217de9 |
| `licenses/lean/mingw-w64-runtime-COPYING.txt` | `COPYING.MinGW-w64-runtime/COPYING.MinGW-w64-runtime.txt` of https://github.com/mingw-w64/mingw-w64 at e3d18511f | 1db8da07b436c68833c0673ffee3d9fcb2526047f3820b81661865dfedc79a1f |
| `licenses/lean/winpthreads-COPYING.txt` | `mingw-w64-libraries/winpthreads/COPYING` of https://github.com/mingw-w64/mingw-w64 at e3d18511f | 63263614cdd29f2f93cba85e992f041b31f9fc7b4033692f31269489a8a1b177 |

The versions are those the source of Lean 4.36.0 names (`CMakeLists.txt` for mimalloc and CaDiCaL, `flake.nix`
for GMP and libuv on Linux) and, on Windows, the version text inside the `libgmp.a` and `libuv.a` of the
toolchain. The licence files of libuv are the same at 1.48.0, 1.52.1 and 1.53.0. The Windows
libraries of mingw-w64 and GMP come from packages of MSYS2 that the build of Lean does not pin; the
commit e3d18511f is the one the MSYS2 recipe named when Lean 4.36.0 was built (2026-11-16), which is an
inference and not a record of that build. The licence files of mingw-w64 are the same at that commit and at
14.0.0; those of releases before 14 lack one notice.

### GMP

* Licence: the texts are `licenses/lean/LGPL-3.0.txt` and, because the LGPL adds to it,
  `licenses/lean/GPL-3.0.txt`.
* Source: GMP 6.3.0 is `gmp-6.3.0.tar.xz`, SHA-256
  `a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898`, at https://gmplib.org/download/gmp/ and
  https://ftp.gnu.org/gnu/gmp/. Flowtract does not change GMP; the library is the one in the Lean toolchain.
* Windows: 6.3.0 (the version text is in the library). It is the static library of the MSYS2 package
  `mingw-w64-clang-x86_64-gmp`, whose recipe applies patches to the source above. The recipe in force when
  Lean 4.36.0 was built is revision 6.3.0-2, with the two patches `do-not-use-dllimport.diff` and
  `gmp-staticlib.diff`:
  https://github.com/msys2/MINGW-packages/tree/c9e5b84b9bd7ac93517ffc177522606b9762c1e5/mingw-w64-gmp .
  That this is the revision in the toolchain is inferred from the dates and not confirmed.
* Linux: 6.3.0 according to the source of Lean (`flake.nix` and `flake.lock` at v4.36.0: the GMP source of
  nixpkgs 88d3861acdd3, built with the recipe of an older nixpkgs). The programs contain no version text.
* macOS: built by Homebrew and not pinned by Lean, which requires 6.3.0 or later. The Homebrew recipe named
  6.3.0, the source above without a patch, when Lean 4.36.0 was built. The exact version was not confirmed.
* Relinking with a modified GMP: the complete source of these programs is the source of Flowtract at the tag
  named in `VERSION`. Put the modified static library in place of `libgmp.a` in the directory `lib` of the
  Lean toolchain and run `lake build flowtract-read flowtract-translate flowtract-model flowtract-verify` in
  `formal/` of that source (programs that are already built have to be removed first). On Windows
  `flowtract-model` and `flowtract-verify` contain no GMP; they use the shared libraries of the toolchain on
  the machine. **These steps have not been tried.**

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

These are stated as open, not decided by the implementer, and nobody with legal training has looked at them:

* **GMP under the LGPL.** Whether what ships — the notice, the licence texts, the identification of the source
  of GMP at the servers of others, and the complete source and the steps for relinking — meets section 4 of
  the LGPL for a statically linked library. The steps have not been tried, the exact package on Windows and
  the version on macOS are not confirmed, and no source of GMP is offered beside the archives.
* **The Microsoft C runtime (Windows).** `bin/flowtract.exe` contains it, linked statically. Which of
  Microsoft's terms apply to it in this form, and whether a release under the Apache License 2.0 meets them,
  is not known. No text of Microsoft ships.
* **The exact mingw-w64 (Windows) and libuv (macOS)**, and which parts of the mingw-w64 runtime are in the
  programs, as said above. The notice of the mingw-w64 runtime ships whole.
* **Rust packages without a licence file of their own.** They are named in
  `licenses/rust-crates/PACKAGES.md` with their licence expression. All of them are parts of the Wasmtime
  repository, whose licence file ships in the directory of the package `wasmtime`.
