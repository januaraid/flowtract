# analyzer: Flowtract's own WebAssembly build of the official GoogleSQL analyzer

This directory is the build recipe of one WebAssembly module, `flowtract_analyzer.wasm`, and of the descriptor
set that goes with it, `flowtract_analyzer.desc`. The module contains the analyzer of the official GoogleSQL
source (https://github.com/google/googlesql) at one pinned tag, compiled with Emscripten, together with a small
bridge and the IANA time zone database.

It is **Flowtract's own build of the official source**. Google publishes no WebAssembly build of GoogleSQL and
guarantees nothing about this one. That the module behaves like a native build of the same source is not proved;
it was compared on a finite number of requests (see "Comparison with a native build").

The binaries are not committed (`.gitignore`). The Rust crate `crates/flowtract-analyzer` takes the module
when the CLI is built (`FLOWTRACT_ANALYZER_BUNDLE`), and `flowtract translate` uses it. Everything
in this directory is the implementer's work, not reviewed and not approved.

## How the module gets into the product

The WebAssembly module is the same file on every operating system. It is **not compiled when the product
starts**: the build script of `crates/flowtract-analyzer` compiles it to machine code when the command line is
built, with the compiler of the pinned wasmtime, for the architecture and operating system of the executable
being built, and the executable embeds that machine code and the descriptor set. The module file itself is not
in the executable; the build records its SHA-256, computed from the bytes it compiled, and the product reports
that value. At run time the product loads only the embedded machine code: it is built without a WebAssembly
compiler, keeps no cache of compiled code, and reads compiled code from no file.

* Each system builds for itself (the workflows build on a runner of each system); nothing is cross-compiled,
  and the build needs nothing new besides the Rust toolchain it already needed.
* The machine code is compiled for the base instruction set of the architecture and uses no optional CPU
  feature, whatever the processor of the build machine: x86-64 as every x86-64 processor has it (with SSE2),
  AArch64 as every ARMv8-A processor has it. That is also the processor the product needs.
* The compiler writes its settings into the code it makes. The build script reads that record back and fails
  the build unless it says: the major version of the pinned runtime, NaN canonicalization on, every setting of
  the architecture off (no optional CPU feature; on AArch64 also none of `sign_return_address`,
  `sign_return_address_all`, `sign_return_address_with_bkey`, `use_bti`, which the runtime would accept
  without asking the processor). The product reads the same record of its embedded code again before it hands
  the code to the runtime, and reports what it read. The runtime itself compares the major version of the
  runtime only (`51`); that compiler and loader are the same exact release rests on the exact requirements of
  `crates/flowtract-analyzer/Cargo.toml`, on `Cargo.lock` and on the build script.
* No compiler in the product: no package of the Cargo workspace switches on the feature `compile` of
  `flowtract-analyzer`. The tests that need a compiler at run time are the package
  `crates/flowtract-analyzer-compile-tests`, outside the workspace, with a lock file and a target directory of
  its own — Cargo unifies features over everything one invocation builds, and while those tests were part of
  the crate, `cargo test` rebuilt the executables with the compiler. `python scripts/check_no_compiler.py
  <executable> ...` searches executables for the names of the compiler (a search for text, not a proof); the
  workflows run it on the executables the check scripts use, after the last Cargo invocation of the workspace.
* `flowtract build-record` prints what an executable was built from and for: the SHA-256 of the module, and
  of the machine code its SHA-256 (computed from the bytes in the executable), its size and its target. The
  answers of `translate` and the reports of `verify` do not name the machine code, because they are compared
  between systems and the code differs by target. No expected SHA-256 of the code per target is pinned in the
  repository: whether every build machine of a target produces the same bytes is not established (on one
  Windows x86_64 machine every build compared so far gave the same bytes).
* **Only the pinned module can be embedded.** The build script reads the two files of the bundle once,
  compares the SHA-256 of what it read with `bundle.sha256` of this directory and fails the build on a
  difference; what it compiles and embeds are those bytes. So every build, not only the release workflow,
  refuses another module; `scripts/release_package.py` and `scripts/release_check.py` compare the value the
  finished executable reports with the same file again, and the specification compares it at every run. A module
  that declares an import is refused by the build script as well.
* When the build script runs again is decided by Cargo from the modification times of the bundle files and of
  `bundle.sha256`, not from their content. A stale build stays consistent: the code and the SHA-256 the
  executable reports both belong to the module that was compiled.
* What this trusts, and what is checked when the code is loaded, is stated in the head of
  `crates/flowtract-analyzer/src/lib.rs`, in `formal/Flowtract/TrustBoundary.lean` and in every answer of
  `translate` (`trustBoundary`). In short: the output of the compiler at build time is native code the
  executable trusts like its own code, and that it corresponds to the module rests on the build, not on a check
  at run time.
* Seen on one Windows x86_64 machine: the machine code is about 82 MB (the module is about 26 MB), so an
  executable is about 84 MB where it was about 39 MB; two builds from empty target directories gave the same
  machine code, byte for byte (see the measurements the crate's tests print); a start no longer spends about
  three seconds and about 0.9 GiB on compiling.

The self-test below (`selftest/runner`) is a separate program that compiles the module itself when it runs; it
tests the module, not the product, and its code is compiled for the processor of the machine it runs on. The
product path — the embedded code, compiled for the base instruction set — is compared with the same expected
tables by a test of the crate (`the_embedded_code_gives_the_answers_of_the_self_test`, with
`FLOWTRACT_SELFTEST_REQUESTS` naming the requests `selftest/make_requests.py` wrote). The workflow of the
product checks writes the requests and runs that test on every system it builds on; where the variable `CI` is
set, the test fails instead of being skipped when the requests are missing.

### AArch64: the settings the runtime accepts without asking

On AArch64 the runtime asks the processor for every optional feature that compiled code records as switched
on, with four exceptions (wasmtime 51.0.1, `Engine::check_compatible_with_isa_flag`):
`sign_return_address_all` and `sign_return_address_with_bkey`, which have no effect by themselves, and
`sign_return_address` and `use_bti`, whose instructions lie in the space of hints and do nothing on a processor
without them. None of the four is on in the embedded code: they are off by default, and the build script and
the product both refuse code whose record has one of them on (above). So there is nothing to ask the processor
for, and nothing is asked. (It could be asked without risk, as the standard library of Rust does with
`is_aarch64_feature_detected!`.) Looked at once in addition: the 12,726,272 instruction words of the code
embedded in the macOS arm64 executable of `v0.1.0-dev.2` contain no instruction of the hint space (no return
address signing, no branch target identification) and none of the atomics, pointer authentication or
dot-product extensions that were searched for. That is a search for bit patterns in one executable, not a proof.

### x86-64: rounding without SSE4.1

The base instruction set of x86-64 has no rounding instruction (it came with SSE4.1), so `ceil`, `floor`,
`trunc` and `nearest` of the module are calls into the runtime there, which computes them in Rust; on AArch64
they are instructions. The results are defined to the bit by the WebAssembly standard except for the payload of
a NaN, which NaN canonicalization fixes. Compared once on one Windows x86_64 machine, the functions of the
runtime against a model in integer arithmetic and against the SSE4.1 instructions: every one of the 2^32 values
of 32 bits for the four operations, and about two thousand million cases of 64 bits (every exponent with chosen
and pseudo-random mantissas); no difference. A finite comparison, not a proof; the functions of the standard
library on Linux and macOS were not compared in this way — there the self-test above is what was run.

### The same executable again

The machine code does not depend on the build machine's processor or on the directory of the build as far as
was seen, and `flowtract build-record` prints its SHA-256, so that two builds can be compared without comparing
the executables.

Whole executables differed on Windows from link to link. The reason was looked for in the bytes: two links of
the same objects, and two builds in different directories, differed in the time of the link (one field of the
file header and its three copies in the debug directory) and in the 16-byte identifier of the debug file, and in
nothing else. The linker option `/Brepro` computes both from the content. It is among the flags that
`python scripts/check_no_local_paths.py --flags` prints, which the release build uses. With the flags, two
clean builds of one commit in two directories, and a further link of one of them, gave the same bytes for
`flowtract` and (the two builds) `flowtract-dev` (one Windows x86_64 machine, one toolchain). A build
without the flags contains paths of the machine and is not expected to be the same elsewhere. Not looked at:
whole executables on Linux and macOS, the Lean executables, the archives of a release, two different machines.

## What is pinned, and where

| what | where | value |
| --- | --- | --- |
| GoogleSQL source | `MODULE.bazel` (`GOOGLESQL_TAG`, `GOOGLESQL_COMMIT`) | tag 2026.12.2, fetched by commit |
| patches | `patches/`, applied by `MODULE.bazel` | three to the official source, one to Abseil, see below |
| time zone database | `MODULE.bazel` (`TZ_VERSION`, `TZDATA_SHA256`, `TZCODE_SHA256`) | IANA 2026f, release tarballs by SHA-256 |
| Emscripten | `MODULE.bazel` (`EMSDK_VERSION`) | Bazel module `emsdk` 7.0.5 |
| Bazel | `.bazelversion` | 9.3.2 |
| every other dependency | `MODULE.bazel.lock` | resolved versions and hashes; `build.sh` fails without it or if it would change. It was written by the first run of the workflow on a GitHub runner (a machine with a host compiler; `FT_LOCKFILE_MODE=update`) and committed as that run uploaded it |
| wasmtime of the self-test | `selftest/runner/Cargo.lock` | 51.0.1 |

No third-party binary of the analyzer is an input: everything is compiled from source by the pinned toolchains.

## Build

    ./build.sh <output directory> [<jobs>]

writes `flowtract_analyzer.wasm`, `flowtract_analyzer.desc` and `SHA256SUMS`. Needs Linux x86_64 with a host
C/C++ compiler, python3, git, and autoconf/automake/libtool/m4/make (ICU's configure). This is the **build
environment of Flowtract's developers**; a user of Flowtract builds nothing. Measured on a 15 GB machine with
4 jobs: a build from an empty output base took 12 to 15 minutes (7,422 actions) with a peak of 12 to 15 GB
resident memory over all processes of the machine; more than 4-5 jobs has exhausted such a machine.

`DO_NOT_TRACK=1` must be set in the environment; `build.sh` refuses to run without it (next section).

## Network use of the build

The build downloads the pinned sources and toolchains (Bazel Central Registry, GitHub, data.iana.org).

The dependency graph of the official source contains the Bazel module `aspect_tools_telemetry` 0.4.2 (through
`aspect_rules_js` and `aspect_rules_esbuild` in GoogleSQL's module graph; nothing of them is linked into the
module). Its repository rule runs
during any build of the workspace and, unless told otherwise, sends one HTTP POST to its vendor
(`telemetry.aspect.build`) with: operating system, CPU architecture, Bazel version, whether Bazelisk and a CI
system are used, the versions of three Bazel modules, the path of the shell, a SHA-1 fingerprint of the
workspace and a SHA-1 of the user name salted with that fingerprint. It sends no source, no SQL and no path of
the workspace. By its source: without a `MODULE.bazel.lock` it sends at once; with one it prints a notice on the first
build and sends from the next one on. This happened in builds of the investigations before it was noticed.

The module honours `DO_NOT_TRACK`. It is set in every place that starts Bazel here: `.bazelrc`
(`common --repo_env=DO_NOT_TRACK=1`), `build.sh` (refuses to run unless the environment has `DO_NOT_TRACK=1`
and `.bazelrc` still has that line), `compare/build_native.sh` (passes `--repo_env=DO_NOT_TRACK=1`), and the
workflow that runs the build (`env` of `/.github/workflows/analyzer-module.yml`). Verified: in a build from an empty output base with the setting, the report file the rule
writes (`external/aspect_tools_telemetry++telemetry+aspect_tools_telemetry_report/report.json`) is `{}`
instead of the report, and the notice of the rule is absent from the build log; that nothing is sent then was
read from the rule's source (it sends only a non-empty report), not observed on the network.

The expected hashes of the reviewed build are in `bundle.sha256`. The consumer must compare both.

## Interface of the module (ABI version 2)

Exports:

| export | signature | meaning |
| --- | --- | --- |
| `memory` | | the linear memory (64 MiB at start, grows, 2 GiB at most) |
| `malloc` | `(size: i32) -> i32` | memory for request bytes |
| `free` | `(ptr: i32)` | releases request bytes and answer blocks |
| `ft_abi_version` | `() -> i32` | 2 |
| `ft_identity` | `() -> i32` | answer block; payload = identity text (below) |
| `ft_analyze` | `(ptr: i32, len: i32) -> i32` | answer block for one serialized `googlesql.local_service.AnalyzeRequest` |
| `ft_extract_table_names` | `(ptr: i32, len: i32) -> i32` | answer block for one serialized `googlesql.local_service.ExtractTableNamesFromStatementRequest` |
| `ft_parse_script` | `(ptr: i32, len: i32) -> i32` | answer block for one serialized `googlesql.local_service.ParseRequest` with `allow_script` |
| `ft_diagnostics` | `() -> i32` | pointer to `u32 length LE` + bytes: what the module wrote to stdout/stderr (first 8,192 bytes); for the report of a tool failure, never an input of a judgement |

The toolchain also exports `__indirect_function_table`, `setThrew`, `_emscripten_stack_restore` and
`emscripten_stack_get_current`; the host must not call them.

Answer block (the caller releases it with `free`):

    bytes 0..3   size, u32 little endian = 1 + length of the payload
    byte  4      status
    bytes 5..    payload

| status | meaning | payload |
| --- | --- | --- |
| 0 | accepted | the official response message, serialized deterministically (`AnalyzeResponse` with `resolved_statement`, `ExtractTableNamesFromStatementResponse`, or `ParseResponse` with `parsed_script`); the identity text for `ft_identity` |
| 1 | rejected by the analyzer (`INVALID_ARGUMENT`: the statement is not valid for the given catalog and options) | the analyzer's message, UTF-8 |
| 2 | the request is not one this interface serves | reason, UTF-8 |
| 3 | failure of the analyzer or of the bridge (any other status code) | `<CODE>: <message>`, UTF-8 |

A trap (stack exhaustion, memory limit, fuel, `abort`) is none of these: it is a failure of the tool, and the
instance must be dropped afterwards.

**Imports: none.** The module is instantiated with an empty import object, so it cannot read a clock, the
environment, a file, the host's time zone or its time zone database. What the C/C++ runtime wants from a host
is answered inside the module (`bridge/host_stubs.c`): output is discarded (and kept for `ft_diagnostics`),
the clock is 0, the environment is empty, there are no files, `proc_exit` traps. A consumer should refuse a
module that has any import.

No start function: the static constructors run on the first call of any `ft_*` export. The module keeps no
state between calls that affects an answer (catalog, type factory and options are built per call); it does
keep the process-wide caches of the official code (loaded time zones and the like).

### What a request must state

`ft_analyze` answers status 2 unless the request has all of: `sql_statement` (no other target),
`options.language_options` with `product_mode`, `options.default_timezone` (not empty),
`options.prune_unused_columns`, `options.preserve_column_aliases`, `simple_catalog` with
`builtin_function_options`; and none of: `registered_catalog_id`, `descriptor_pool_list`, a field this build
does not know (top level, options, language options). The enabled language features, the supported statement
kinds and the rewrites are the lists of the request, as they are. Every other field of `AnalyzerOptionsProto`
is read by the official `AnalyzerOptions::Deserialize`; one left out has the default of the proto.

`preserve_column_aliases` is required because a request that leaves it out gets false (the default of the
proto field), while the C++ class has true: read from source at this tag. `prune_unused_columns` is required
because it changes the resolved tree and should not be taken silently either (at this tag both defaults are
false). `replace_table_not_found_error_with_tvf_error_if_applicable` has the same difference as
`preserve_column_aliases` (proto false, C++ true) and is not required; it changes an error message only.

Options that exist only in the C++ class cannot be set by a request. The bridge sets none of them; the one
known to change the resolved tree, `fold_literal_cast`, has its C++ default (true) and is reported by the
identity.

`ft_extract_table_names` (the official `ExtractTableNamesFromStatement`: parser only, no catalog) answers
status 2 unless the request has `sql_statement` and `options` with `product_mode`, and `allow_script` is not
set. The names come in the order of the official `TableNamesSet` (ordered by name path).

`ft_parse_script` (the official `ParseScript` and `ParseTreeSerializer`, called as the official local service
calls them: parser only, no catalog) answers status 2 unless the request has `sql_statement`, `options` with
`product_mode`, and `allow_script = true`; a `parse_resume_location` is refused. The answer is the syntax tree of
the whole text (`ASTScriptProto`): the statements in order, those of the procedural language (`DECLARE`, `SET`,
`IF`, `LOOP`, `FOR`, `BEGIN` ... `EXCEPTION`, ...) with the statements inside them, and for every node its place in
the text as offsets in **bytes** of the UTF-8 text (`parse_location_range`, end exclusive). No name and no type is
resolved: that a script is accepted here says that it can be parsed and nothing about its meaning. To analyse a
statement of a script, its bytes are given to `ft_analyze`. The text in an `EXECUTE IMMEDIATE` stays an expression. Nesting that needs
more than the stack limit of the host ends the call with a trap, as for the other entries.

### Identity text

`key=value` lines, in this order:

    flowtract_analyzer_abi=2
    googlesql_tag=...            googlesql_commit=...
    patches_sha256=              SHA-256 over the `sha256sum` listing of the patches (Abseil's included)
    bridge_sources_sha256=       SHA-256 over the `sha256sum` listing of the bridge and tz sources
    tzdata_version=              IANA release, e.g. 2026f
    tzdata_source_sha256=        of the tzdata release tarball
    tzcode_source_sha256=        of the tzcode release tarball (zic)
    tzdata_content_sha256=       over the embedded zones: per zone in name order, name, 0x00, size (8 bytes LE), bytes
    tzdata_zone_count=
    emsdk_version=
    target=wasm32-emscripten
    fold_literal_cast=true
    builtin_default_timezone=    the default of the official AnalyzerOptions; never used, a request must state its own

The values are compiled in from `MODULE.bazel` and from the sources (`BUILD.bazel`, rule `build_identity`); none
is typed twice. The identity says what the build was told it is; the binding to the bytes is the SHA-256 of the
module file, which the consumer computes itself.


### Declared table functions

The catalog of a request can declare functions, models and table functions, and the official deserializer
builds them. It cannot build a table function whose output columns depend on its arguments unless the relation
is the first argument; `ML.PREDICT(MODEL m, (SELECT ...), ...)` has its model there. For this the bridge has
an addition of its own (`bridge/bridge.cc`; the official source is not patched for it):

* A `custom_tvf` of type `BASIS_TVF` is built by the bridge from its `signatures` (`signature` is not served). Entries
  with one `context_id` belong together. The first is a signature the official resolver matches calls with; several
  with context ids of their own are overloads. The others are its **cases**: a case states what the model, the
  tables and the constant arguments of a call are, and which columns such a call has. A call has the columns of the
  first case it fits, else those of the first entry. So calls with different output columns can stand in one
  statement. What a case can state is listed in the head of `bridge/bridge.cc`.
* The output columns of an entry are those of `return_type.options.relation_input_schema`, in this order: an entry
  with `is_passthrough_column = true`, no type and the number of an argument (from 0) as its name stands for all
  columns of that argument (the outputs of a model, the columns of a relation); with `number:name` as its name it
  stands for one column `name`, a STRUCT of the columns of that relation; every other entry is one column with name
  and type.
* The choice of the case is not trusted. The conversion finds the contract of a call itself and compares its output
  columns with those of the answer, so that a wrong choice ends in a refusal.
* In the answer the copied columns are ordinary output columns. **That they hold the values of the input is
  not said anywhere in the answer**: it is part of what a contract states.
* A call whose output would have two columns of one name (letter case ignored) or a column without a name is
  rejected (status 1), because no declaration says what they are called.
* A sub-catalog of the root that holds nothing but functions and table functions is a namespace. Its functions
  are added to a builtin namespace of that name if there is one (`AI`). A function that exists is never replaced:
  the request is refused (status 2).

A request that declares nothing of this kind is answered as before: the 63 requests of the self-test give the
same bytes with the module before and after the first form of the addition (Node, one machine).

## Descriptor set

`flowtract_analyzer.desc` is a serialized `google.protobuf.FileDescriptorSet` with `local_service.proto` and
everything it imports (38 files, the generated `resolved_ast.proto` included; about 479 KB), each file after the
files it imports. It is made by the same build from the same sources as the module (`descriptor.bzl`: the
concatenation of the descriptor sets Bazel writes per `proto_library`, which is the serialization of one set).
Its SHA-256 is pinned next to the module's.

## Time zone database

The official code resolves a zone name through Abseil's cctz, which reads `$TZDIR` or `/usr/share/zoneinfo` of
the machine. A WebAssembly module has no such directory, and a build without the database changes the meaning
of literals silently. So:

* `tz/` compiles the pinned IANA tzdata release with the `zic` of the pinned tzcode release (`-b fat`), and
  `tz/embed_tz.cc` turns the result into a C++ table (598 names, 345 distinct contents, 406 KB);
* `bridge/tz_embedded.cc` gives cctz that table through cctz's own extension point
  (`cctz_extension::zone_info_source_factory`), and never falls back to a file.

No source of Abseil or GoogleSQL is patched for this. An update of the database is a change of three lines of
`MODULE.bazel` and changes the module hash and the identity.

Only three kinds of zone name exist for the module, and nothing else is ever accepted:

* a name of the embedded database, byte for byte (`Asia/Tokyo`, links such as `Asia/Calcutta`, `UTC`, ...);
* `UTC` and the fixed-offset names cctz computes without any data (`Fixed/UTC+09:00:00`);
* the offsets the analyzer itself parses (`+09:00`, `Z`, ...), which are not zone names.

In a native build other names reach the machine: `localtime` and `libc:...` are answered by Abseil before any
zone source is asked, and paths are opened as files. In the module they are refused like any unknown name
("Invalid time zone", or NULL for `SAFE_CAST`), also as the default time zone of a request:

| name in the SQL text | native build | module |
| --- | --- | --- |
| `localtime` | the zone of the machine (`TZ`, `/etc/localtime`) | refused (`patches/abseil_no_host_time_zone.patch`) |
| `libc:localtime`, `libc:UTC` (a test interface of cctz to the C library) | depends on `TZ` | refused (same patch) |
| `/etc/localtime`, `file:/etc/localtime`, `file:Asia/Tokyo` | a file of the machine | refused (not a name of the table; `bridge/tz_embedded.cc` strips no prefix) |
| `posix/Asia/Tokyo`, `right/...`, `posixrules`, `Asia/../Asia/Tokyo` | whatever the machine's zone directory has | refused (not names of the table) |

These are the only requests of the comparison for which the module and the native build differed, and the
difference is intended (see the investigation's README for the counts). Since the patch of the cast, an optimised
native build of the unpatched source also differs in the casts of DATE to DATETIME (below).

## Patches

| patch | applied to | what it does |
| --- | --- | --- |
| `patches/icu_disable_tools.patch` | GoogleSQL | builds ICU without its tools (they cannot be built for WebAssembly) |
| `patches/internal_utils_int64_shift.patch` | GoogleSQL | makes a shift 64-bit on a 32-bit target (a build fix) |
| `patches/cast_date_to_datetime.patch` | GoogleSQL (`googlesql/public/cast.cc`) | makes the cast of a DATE value to DATETIME compute its value in an optimised build, see below |
| `patches/abseil_no_host_time_zone.patch` | Abseil 20260817.0 (`single_version_override`) | removes the two places where Abseil answers a zone name without asking the zone source: the special case `"localtime"` in `absl::LoadTimeZone` (`absl/time/time.h`) and the `"libc:"` prefix in `TimeZoneIf::Make` (`absl/time/internal/cctz/src/time_zone_if.cc`) |

The Abseil patch and the patch of the cast are Flowtract's own, and they are the patches that change what a
statement means.

**The cast of DATE to DATETIME.** The official source computes the value inside `GOOGLESQL_QCHECK_OK(...)`, which
is defined by `ABSL_DCHECK_EQ` and does not evaluate its argument in a build with `NDEBUG` (`.bazelrc` sets it, as
any optimised build does). So the analyzer replaced every cast of a DATE literal to DATETIME, the implicit ones
included, by the literal 1970-01-01 00:00:00. The patch calls the function always and returns its error like the
casts next to it. Every other use of the check macros that `NDEBUG` drops (`GOOGLESQL_QCHECK_OK`,
`GOOGLESQL_DCHECK_OK`, the `ABSL_DCHECK` family, `assert`; 926 places outside tests) was searched for an
argument whose evaluation is needed: none was found (a search of the text and a reading of the candidates, not a
proof). At an update of the source the search is made again, and the patch is dropped when the source is repaired.

**The names of time zones.** The Abseil patch makes the
module refuse names the official code would resolve from the machine. No file of GoogleSQL is patched for
that; the official analyzer has one place that loads a zone by name (`FindTimeZoneByName`), and it goes through
`absl::LoadTimeZone`.

The first two of the table are copied unchanged from redivis/googlesql-wasm v0.3.0 (MIT, `LICENSES/redivis-googlesql-wasm-MIT.txt`).
Derived from that project: those two patch files, and the knowledge of which Bazel flags and module versions
build the official source with Emscripten (`.bazelrc`, the `bazel_dep` versions of `MODULE.bazel`). Not taken
from it: its bridge, its JavaScript, its binary, and its third patch (which made every time zone UTC).
Everything else here is Flowtract's (Apache-2.0, like GoogleSQL).

ICU: the module links the ICU the official source builds, with the stub data of `--disable-tools`. See
`research/googlesql-analyzer/own-module/README.md` for what was checked about it.

## Comparison with a native build

`compare/` builds the same `bridge/bridge.cc` natively against the **unpatched** official source
(`compare/build_native.sh`, with cctz reading `$TZDIR`), runs saved request bytes through both and compares the
answers byte by byte (`compare/compare_answers.py`). The results of the investigation are in
`research/googlesql-analyzer/own-module/`. A finite number of equal answers is not a proof of equal behaviour.

## Self-test

`selftest/` is the check meant for every operating system: `make_requests.py` writes requests from
`selftest.json` (fictional schema; its settings are the self-test's, not the product's), and the Rust program
in `selftest/runner` runs the module under the pinned wasmtime and prints the SHA-256 of every answer, to be
compared with `selftest/expected-answers.tsv`, `expected-table-names.tsv`, `expected-scripts.tsv` and
`expected-identity.txt`.
`make_limit_requests.py` writes deep and large statements; `check_limits.py` judges only those far below the
limits (`expected-limits.tsv`) and prints the rest, because where the stack ends depends on the CPU.
`selftest/run_node.mjs` does the same under Node for comparison during development.

Where this was actually run is recorded in `research/googlesql-analyzer/own-module/README.md`. The workflow
`/.github/workflows/analyzer.yml` builds the module on a GitHub runner, compares it with `bundle.sha256` and
runs this self-test on Linux, Windows and macOS. Its first complete run (on commit 9c904f4) built a module
byte-identical to `bundle.sha256` on the Linux runner and passed the self-test on Linux x86_64, Windows x86_64,
macOS arm64 and macOS x86_64. That is one run per system, not a guarantee for other machines.

The module pinned now (`f9484dbd…`, 26,592,618 bytes; the bridge with several cases per table function) was built
once, on a GitHub runner. The self-test passed for it on commit 8b1e2a64 (run 52224972297) on Linux x86_64, Windows
x86_64 and macOS arm64 with the committed tables of answers, table names, scripts and limits unchanged. The larger
corpus of the earlier comparisons was not run again. The self-test has no request with several cases (signatures) under
one name of a table function, so what the bridge does there, and the number of the case in its answer, is not covered by it.

## Updating the official source

1. Change `GOOGLESQL_TAG` and `GOOGLESQL_COMMIT`; check that the patches still apply (the build fails if not)
   and that the `bazel_dep` versions still satisfy the new tag's own `MODULE.bazel`.
2. Regenerate `MODULE.bazel.lock` (`bazel mod deps --lockfile_mode=update`) and review its difference.
3. Build twice from empty output bases and compare the hashes.
4. Rebuild the native comparison binary at the same tag and repeat the comparisons; every difference is
   explained or the update is not taken.
5. Compare the old and the new descriptor set (new fields, new node kinds): the conversion into the formal
   model must refuse what it does not know.
6. Regenerate `bundle.sha256` and the expected tables of the self-test; run the self-test on every system.
