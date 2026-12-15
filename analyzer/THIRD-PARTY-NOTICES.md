# Third-party software in the analyzer module — DRAFT

Draft for review; not a legal statement and not complete enough to ship with a distribution yet.

How this list was made: `bazel cquery 'deps(//:flowtract_analyzer)' --notool_deps` at the pinned state of this
directory (the dependency closure of the linked binary in the target configuration, without build tools), then
the licence file of every repository that contributes a `cc_library`, `cc_proto_library` or source file to it.
The licence names below are what those files say at their head; the SHA-256 is of the file that was read.
Versions are the ones `MODULE.bazel.lock` resolved (`bazel mod graph`) or the official source's own
`bazel/http_archive_deps.bzl` pins.

Being in this closure means "given to the linker"; the linker drops what nothing refers to. Which entries are
certainly in the module was checked in two ways, and the list says which applies:

* **by construction**: the module cannot exist without it (the analyzer itself, what its headers and generated
  code use everywhere, the embedded data, the C/C++ runtime);
* **strings found**: text that only this component contains is in the module file (searched in the binary:
  error messages, namespaces, file names of descriptors). This shows that some of it is linked, not how much;
* **no evidence**: in the closure, but no such string was found. That is not evidence of absence.

## Compiled into the module (closure of the linked binary)

| component | version | licence (head of the licence file) | licence file, SHA-256 | certainly linked? |
| --- | --- | --- | --- | --- |
| GoogleSQL (google/googlesql) | tag 2026.12.2 | Apache License 2.0 | `LICENSE` cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30 | by construction |
| Abseil C++ | 20260817.0 | Apache License 2.0 | `LICENSE` c79a7fea0e3cac04cd43f20e7b648e5a0ff8fa5344e644b0ee09ca1162b62747 | by construction; strings found (`absl::`) |
| Protocol Buffers | 37.0-rc3 | BSD-style, "Copyright 2008 Google Inc." | `LICENSE` 6e5e117324afd944dcf67f36cf329843bc1a92229a8cd9bb573d7a83130fea7d | by construction; strings found (`google.protobuf.`) |
| utf8_range (inside Protocol Buffers) | with protobuf | MIT | `third_party/utf8_range/LICENSE` 02de69b64fc36d9e938f418e52723e42f0b2b226d58a9cb3c8dcbdf7059f5074 | no evidence (no distinctive string searched) |
| ICU (ICU4C) | 76.1 | Unicode License V3 (the file also carries the notices of the software ICU includes) | `LICENSE` 01edac20612b1e590c1c1cfb02b7218c6adc7b0a944eda7a1e03aeee10725aed | strings found (`icudt`, `nfkc_cf`, `U_ZERO_ERROR`) |
| RE2 | 2025-11-05.bcr.1 | BSD-style, "Copyright (c) 2009 The RE2 Authors" | `LICENSE` 6040cda75d90b1738292a631d89934c411ef7ffd543c4d6a1b7edfc8edf29449 | strings found (its error messages, `re2/`) |
| BoringSSL | 0.20260413.0 | Apache License 2.0 (file of 238 lines; further notices in it were not read through) | `LICENSE` 827c8d8fc207c2392794eef9e00fe246f9f61fdcc132556c275be3dd8c3cd97f | no evidence (`BoringSSL`, `OPENSSL`, `crypto/` not found) |
| zlib | 1.3.2 | zlib licence | `LICENSE` e32ff4e00d9d94930537635291da39e7e612703334bf6fde8c7f1686fe8a45a2 | no evidence (its version and error strings not found) |
| gloop | 20260708.rc1 | Apache License 2.0 | `LICENSE` 58d1e17ffe5109a7ae296caafcadfdbe6a7d176f0bc4ab01e12a689b0499d8bd | no evidence (`gloop` not found; what it contributes was not examined) |
| nlohmann/json | 3.12.0.bcr.1 | MIT | `LICENSE.MIT` 46a65cffd1ea955132d95a8dd921640714a8d6b537d2e4e482d31145ae95b603 | strings found (`json.exception`, `nlohmann`) |
| GoogleTest (2 `cc_library` targets in the closure) | 1.18.0 | BSD-style, "Copyright 2008, Google Inc." | `LICENSE` 9702de7e4117a8e2b20dafab11ffda58c198aede066406496bef670d40a22138 | no evidence (`gtest` not found; probably headers only) |
| Google differential-privacy (C++ library and protos) | 4.0.0 | Apache License 2.0 | `LICENSE` 75c0d40e796249529a7c22731df145993ea4a6ebf1e77961069f36b9a37590d9 (of the proto repository; the `cc` sub-archive has no licence file of its own) | strings found (`differential_privacy`) |
| googleapis (protos) | 0.0.0-20260929-28769825 | Apache License 2.0 | `LICENSE` c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4 | strings found (`google/type/` descriptor file names) |
| IANA time zone database (tzdata; compiled by tzcode's `zic`) | 2026f | public domain ("Unless specified below, all files in the tz code and data ... are in the public domain") | `LICENSE` 0613408568889f5739e5ae252b722a2659c02002839ad970a63dc5e9174b27cf | by construction; strings found (`TZif`, zone names) |
| Emscripten system libraries (linked by the toolchain) | Emscripten 7.0.5 | "available under 2 licenses, the MIT license and the University of Illinois/NCSA Open Source License" | `LICENSE` 620a78084fc7ca97c0b5dea9abf891f3ffcadfdbf305276f099c9c4e12fc1d86 | by construction (C and C++ runtime) |
| — musl libc, libc++, libc++abi, compiler-rt, libunwind, llvm-libc, the allocator (inside Emscripten's `system/lib`) | with Emscripten | each has its own file (`libc/musl/COPYRIGHT`, `libcxx/LICENSE.TXT`, `libcxxabi/LICENSE.TXT`, `compiler-rt/LICENSE.TXT`, ...) | **not read yet**; which of them are linked was not determined | by construction for libc and libc++; the others not determined |

## Derived files in this directory

| file | origin | licence |
| --- | --- | --- |
| `patches/icu_disable_tools.patch`, `patches/internal_utils_int64_shift.patch` | redivis/googlesql-wasm v0.3.0, unchanged | MIT, `LICENSES/redivis-googlesql-wasm-MIT.txt` |
| `patches/abseil_no_host_time_zone.patch` | Flowtract's own change to two files of Abseil (the context lines are Abseil's) | Apache License 2.0 |

## Build tools (not part of the module)

Used to build and not linked: Bazel and its rule sets, the Emscripten compiler, LLVM, Node.js, Python, the Go
SDK, protoc, and — to configure and build ICU — GNU m4 and GNU make (both GPL-3.0, executed only) and pkgconf.
They appear in the full closure (`deps(//:flowtract_analyzer_wasm)`), not in the linked one.

The dependency graph of the official source also contains the Bazel module `aspect_tools_telemetry`, which
reports build usage to its vendor unless `DO_NOT_TRACK` is set; `.bazelrc` sets it.

## The self-test runner (not part of the module)

`selftest/runner` links wasmtime 51.0.1 and its Rust dependencies (`Cargo.lock`). Their licences belong to the
notice of whatever product embeds wasmtime and are not listed here.

## Open

* The notices inside the long licence files (ICU, BoringSSL, Emscripten's bundled libraries) must be read and
  reproduced where they require it.
* What the linker actually kept, for the entries marked "no evidence" (a link map would settle it).
* The form in which notices ship with a Flowtract distribution (the form of distribution is not decided).
