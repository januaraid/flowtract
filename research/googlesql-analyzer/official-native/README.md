# Official GoogleSQL analyzer: the native Linux binaries (research material)

Part of the investigation recorded in `docs/googlesql-analyzer-investigation.md` (chapter 16).
The sibling directory `official-wasm/` ran third-party WebAssembly builds of the official
analyzer on Windows and could not say whether they behave like the official native build.
This directory answers that on a finite set of statements, by running the official Linux
binaries and a native build of the official source.

**This is not product code and it decides nothing.** Everything here was run in WSL2
(Ubuntu 22.04, x86_64) on one Windows 11 desktop, as a normal user without root and without
Docker. WSL is a development and verification environment only: the product must not require
it, and nothing here makes it a requirement. **Nothing here is a proof**: every number is about
239 corpus cases plus 148 + 57 probe cases and says nothing about SQL outside them.

## Layout

    README.md
    probes-tz/              57 cases around a literal with a named time zone (section 4.1); scripts/build_probes_tz.py
    wasmtime-harness/       Rust program that runs saved requests through the module under wasmtime (section 4.4)
    probes/                 148 extra cases (time zones, non-ASCII identifiers, collation, literal folding,
                            number parsing/printing, 128-bit numerics, deep nesting); written by
                            scripts/build_probes.py; same layout as ../corpus; no expectations
    scripts/
      fetch.sh              download the two official release binaries (not committed)
      run_corpus.py         run a corpus through a pre-built execute_query, one process per case
      run_all.sh            the runs of this directory (both releases; corpus, probes, variants)
      measure.sh            start-up time, memory, offline run, repeat runs, TZ environment
      astcmp.py             Resolved AST debug text and Resolved AST proto (JSON) -> one canonical form
      redivis_requests.mjs  copy of ../official-wasm/probes/redivis_dump.mjs that also writes every
                            AnalyzeRequest and the raw answer of the WebAssembly module
      build_native.sh       native Bazel build of the official source (execute_query), as a user
      setup_sysroot.sh      only for a machine without libc6-dev and without root (see "Build")
      build_bridge_native.sh  native build of the UNPATCHED official source behind the entry point
                            of the WebAssembly module (AnalyzeRequest bytes -> AnalyzeResponse bytes)
      run_bridge.sh, compare_bridge.py   same request bytes to both builds, answers compared byte by byte
      build_wasm_attempt.sh own WebAssembly build of another release tag with the redivis recipe (time-boxed)
      compare_native.py     writes comparison/native-vs-*.md and comparison.json
      probe_table.py        writes comparison/probes.md and probes.json
      feature_sets.py       "maximum" feature list of two releases from options.proto
      build_probes.py       writes probes/
      build_probes_tz.py, tz_table.py, decode_responses.mjs   second probe corpus and its table
      rerun_bridge_all.sh   every byte comparison in one go (writes results/bridge-*.json and *.hashes.tsv)
      run_wasmtime.sh       the same requests under wasmtime
      check_selfbuilt.sh    self-built execute_query against the release binary
    results/
      results.native-<release>.json                   corpus, text as it is
      results.native-<release>.rewritten-paths.json   corpus, table paths rewritten (see below)
      probes.native-<release>.json                    probes, default time zone of the tool
      probes.native-<release>.utc-script.json         probes that read no table, default time zone UTC
      bridge-native-vs-redivis.{corpus,probes}.json   byte comparison of the answers, release 2026.10.3
      bridge-native-vs-own-wasm-2026.12.2.{corpus,probes}.json   the same for the module built here
      feature_sets.json                               maximum features 2026.10.3 / 2026.12.2
      <any comparison>.hashes.tsv                     per request: sha256 of the request and of both answers
      wasmtime-*.json, wasmtime-*.node.json           module under wasmtime against native / against Node
      *.fold-off.*, probes-tz.*                       section 4.1
      selfbuilt-execute_query-2026.12.2.txt           output of check_selfbuilt.sh
      builds.json                                     what the builds needed (measured here)
    comparison/
      native-vs-wasm.md      native 2026.10.3 against redivis (same upstream release) and goccy
      native-vs-native.md    release 2026.10.3 against release 2026.12.2
      native-vs-bigquery.md  same columns as ../comparison/official-vs-bigquery.md
      probes.md              the probe cases, all four runs side by side
      comparison.json, probes.json

The result files contain, per case: verdict, error text, exit code of the tool, and per
statement the Resolved AST as the tool prints it (`ResolvedNode::DebugString`) and the output
columns with their types.

## What is not here

No binary is committed: not the downloaded `execute_query` files, not the self-built ones, no
Bazel cache, no toolchain, no `.deb`, no `.wasm`. The redivis and goccy outputs the comparison
scripts read (`ast/*.resolved.json`, `ast/*.ast.txt`, request and response bytes) are not
committed either; they are regenerated by the probes named below. Build logs are not committed
(they contain local paths); what they showed is in `results/builds.json` and in this file.
`bridge_native.cc` is not committed: `build_bridge_native.sh` derives it from `bridge.cc` of
redivis/googlesql-wasm (MIT licence) at build time.

## Versions

| item | version / identification |
|---|---|
| official binary `execute_query_linux`, release 2026.10.3 | 93,212,360 bytes, sha256 `2ae22e017e31badcffc77cf51662b281315bf6a0991df107d89422bf837ca912` |
| official binary `execute_query_linux`, release 2026.12.2 | 95,948,264 bytes, sha256 `029697282843fb331334a028d1dc3bd309c9c1c251f1742a7a967a42394ffb2e` |
| google/googlesql tag 2026.10.3 / 2026.12.2 | commit `a09b0bd95dd55dba9478eb8f20a3971bc9e30b70` / `2222014a4f44d99f2e2029f7fc315329ba451efd` |
| redivis/googlesql-wasm | v0.3.0, commit `2d618fc31108f4489dbf7fdba6ecb9520726e6b8` (module built from 2026.10.3 with 3 patches) |
| goccy/googlesql-wasm | v0.4.0 (upstream commit of 2026-01-30), through goccy/go-googlesql v0.4.0 |
| machine | WSL2, Ubuntu 22.04, glibc 2.35, tzdata 2025b, 16 logical CPUs, 15 GB RAM given to WSL |
| build tools | bazelisk v1.31.0; Bazel 9.3.2 (tag 2026.12.2) and 7.6.1 (tag 2026.10.3) as `.bazelversion` says; LLVM 21.1.0 fetched by the repository's `toolchains_llvm` |

## 1. Running the official binaries

    bash scripts/fetch.sh <work>/bin
    bash scripts/run_all.sh <work> <research/googlesql-analyzer> <out dir>
    bash scripts/measure.sh <work> <research/googlesql-analyzer> <out dir>

Measured:

* Both binaries start on stock Ubuntu 22.04 as a normal user. They link dynamically only
  `libc.so.6`, `libm.so.6` and the loader (the C++ runtime is linked statically); the highest glibc
  symbol version they need is `GLIBC_2.34`. No package had to be installed; `tzdata` was present.
* tzdata is REQUIRED: with `TZDIR` pointing to an empty directory the tool aborts in
  `analyzer_options.cc:330` (`FindTimeZoneByName("America/Los_Angeles")`, exit code 134).
* Offline: the whole corpus under `unshare -rn` (no network interface) gives exactly the result
  of the run with network.
* One statement per process: median 7–9 ms wall, 27–31 MB peak RSS. The 239 cases, one process
  each including a 22-statement catalog prelude: about 3 s.
* Repeat runs: verdict, error text and AST text byte-identical (239 + 148 cases, both releases),
  also with `TZ=Asia/Tokyo` and `TZ=UTC` in the environment (the `TZ` variable has no effect; the
  default time zone of the analyzer is built in). Only one day was available: "different days"
  was not tested. One thing is NOT stable from run to run: a log line of release 2026.12.2 on
  stderr (`=== Source Location Trace: ===` with or without a trailing blank; 3 of 8 runs). It is
  a diagnostic of the tool, not analyzer output; `run_corpus.py` strips trailing blanks, time and
  process id from stderr.

### Flags used, and how they were made equal to the WebAssembly probes

    execute_query --mode=analyze --catalog=none --product_mode=external
                  --enabled_language_features=MAXIMUM --sql_mode=query --use_box_glyphs=false
                  --prune_unused_columns=false --enabled_ast_rewrites=NONE --fold_literal_cast=true
                  [--parameters='name=CAST(NULL AS TYPE);...'] --sql_file=<prelude + sentinel + case>

* `--prune_unused_columns` is `true` by default in the tool and `false` in an `AnalyzerOptions`
  read from a proto; `--enabled_ast_rewrites` is `ALL_MINUS_DEV` by default in the tool, while the
  redivis probe's request enables none (PIVOT stays a `PivotScan`). Both were set to the values of
  the redivis probe. (The Go probe leaves the default rewrites on; 3 of its ASTs differ from the
  native text for that reason only: cases 073, 132, 133.)
* An explicit feature list can be pinned: `--enabled_language_features=NONE,+PIPES,+...`
  (names without `FEATURE_`; an unknown name is an error). `MAXIMUM` = 261 features in
  2026.10.3 and 265 in 2026.12.2 (`results/feature_sets.json`).

### Unavoidable differences of `execute_query` from the WebAssembly probes

The tool is a demonstration program, not an API. These limits are the tool's, not the analyzer's:

1. **Catalog.** A table can only be created by `CREATE TABLE` under ONE name
   (`CREATE TABLE \`p\`.d.t` fails: "Table names with sub-catalogs are not supported"). The
   prelude registers `` `project.dataset.table` `` as one quoted name; a case that writes the path
   as `` `p`.`d`.`t` ``, `` `p`.d.t `` or `p.d.t` is rejected with "Table not found" (16 cases, all
   dbt fixtures plus 124 and 125). `--rewrite-paths` rewrites such paths in the case text to the
   one-name form; those results are in separate files and are NOT the corpus text.
2. **Pseudo-columns** (`_PARTITIONTIME`, `_TABLE_SUFFIX`) cannot be declared (cases 136, 138).
   The wildcard table is registered as an ordinary table named `` `...events_*` ``.
3. **UDF.** The persistent UDF is created by `CREATE FUNCTION`; its function group is
   `Lazy_resolution_function` and its argument is named, where the redivis probe registers a
   `custom_function` in group `flowtract_udf` (cases 155, 156 differ in that text only).
4. **Default time zone** is America/Los_Angeles and no flag changes it. A TIMESTAMP literal
   without zone folds to `08:00:00+00`. Only `SET @@time_zone = 'UTC'` in `--sql_mode=script
   --mode=analyze,execute` changes it, and a script cannot contain the `CREATE TABLE` prelude
   (`--utc-script`, used for the probes that read no table).
5. **`preserve_column_aliases`** is `true` in the tool (C++ default) and `false` in options read
   from a proto: the internal column of a pipe `AGGREGATE SUM(x) AS total` is named `total`
   instead of `$agg1` (case 134; same column id).
6. **Scripts.** `--mode=analyze` does not accept `--sql_mode=script`; the corpus is run in query
   mode, where the tool analyses `;`-separated statements one by one and registers
   `CREATE TEMP FUNCTION`.
7. **After analysis** the tool applies DDL to its own catalog; case 151 (`CREATE TABLE ...
   PARTITION BY ... AS SELECT`) is analysed (the AST is on stderr) and then refused by the tool
   ("UNIMPLEMENTED ... not accessed").
8. The tool prints the AST as debug text only; there is no flag for the proto form, and the exit
   code is 0 also when a statement is rejected (the verdict is taken from the `ERROR:` lines).

Because of 1–8 the pre-built tool cannot be compared one to one with the WebAssembly probes.
The exact comparison is section 2.

## 2. Same request bytes to a native build of the unpatched source

    bash scripts/build_bridge_native.sh <work> 2026.10.3 6        # see "Build"
    node scripts/redivis_requests.mjs <redivis package dir> <options.proto of 2026.10.3> ../corpus <dirA>
    bash scripts/run_bridge.sh <work> 2026.10.3 corpus <dirA> results/bridge-native-vs-redivis.corpus.json

`bridge_native` is the official source at the commit of release 2026.10.3, without any of the
three patches of the WebAssembly build, compiled for x86_64 with the repository's own toolchain,
behind the same function the module exports (`googlesql_analyze_script`). It reads the request
bytes the Node probe sent to the module and writes its answer. So catalog, options, feature list,
default time zone (UTC, set in the request) and statement are identical on both sides, and the
answers (serialized `AnalyzeResponse` = Resolved AST proto, or the error text) are compared
byte by byte.

| request set | requests | both accept, identical bytes | both accept, different bytes | both reject, identical text | one accepts, the other rejects |
|---|---|---|---|---|---|
| corpus | 239 | 152 | 0 | 87 | 0 |
| probes | 148 | 99 | 2 | 39 | 8 |

All 10 probe differences have one cause: the module has no time zone database (it knows `UTC`
and fixed offsets only). 8 times it rejects what the native build accepts (a TIMESTAMP or
RANGE literal, or a coerced STRING literal, with a named zone). Once it keeps a
`Cast(STRING -> TIMESTAMP)` that the native build folds (p08). **Once it changes the meaning
without a diagnostic (p83):** `SAFE_CAST('2026-01-01 00:00:00 Asia/Tokyo' AS TIMESTAMP)` is the
literal `2025-12-31 15:00:00+00` in the native build and the literal `NULL` in the module. The
goccy module, which reads a tz database from its host, folds to the native value.

Nothing else differed: non-ASCII identifiers (neither build folds case outside ASCII: `` `ä` ``
does not match `` `Ä` `` in the official native binary either), `COLLATE` (function not found in
both), number parsing and printing, NUMERIC/BIGNUMERIC boundaries, INTERVAL/JSON/RANGE literals,
a 2,000-element IN list, 200 nested parentheses, 60 nested subqueries.

A side finding for whoever reads the proto: the answers for a 400-term sum, 60 nested CASE and
60 nested subqueries are valid but nested deeper than 100 messages, and the protobuf library of
the Node host refuses to decode them at its default limit.

## 3. Other comparisons (comparison/*.md)

    python scripts/compare_native.py <research/googlesql-analyzer> <redivis out dir> <goccy out dir> comparison
    python scripts/probe_table.py probes results/probes.native-2026.10.3.json \
           results/probes.native-2026.10.3.utc-script.json <goccy out dir> <redivis out dir> comparison/probes.md comparison/probes.json

* Pre-built 2026.10.3 against redivis, corpus text as it is: same verdict in 220 of 239; the 19
  differences are tool limits 1, 2 and 7 above. With table paths rewritten: 236 of 239 (limits 2
  and 7). Error texts of the 87 cases both reject: equal in 85, the other 2 differ in catalog
  names only. Of the 149 cases both accept, the canonical form of `astcmp.py` (which compares
  less than the whole tree; see its header) is equal in 147; the other 2 are limits 3 and 5.
* Pre-built 2026.10.3 against pre-built 2026.12.2: verdict, error text and AST text identical in
  all 239 corpus cases and all 148 probe cases. Between the two tags lie 5 upstream commits
  touching 677 files; "maximum" gained 4 features. That nothing changed here says only that the
  corpus does not reach what changed.
* Pre-built against BigQuery: 231 of 239 verdicts equal with rewritten paths (215 as it is); the
  redivis run has 234. The differences are the ones of `../comparison/official-vs-bigquery.md`
  plus the tool limits.
* Native debug text against the goccy text (upstream of 2026-01-30): byte-identical in 140 of
  147 cases both accept; the 7 others are probe settings (rewrites, UDF group).

## Build (as a normal user, no root, no Docker)

    bash scripts/setup_sysroot.sh <work>/sysroot      # ONLY on a machine without libc6-dev
    git clone https://github.com/google/googlesql.git <work>/src/googlesql
    bash scripts/build_native.sh <work> 2026.12.2 5 //googlesql/tools/execute_query:execute_query

What was missing on the stock WSL image and needs root to install: `libc6-dev` and
`linux-libc-dev` (C library headers and start files). Nothing else: the repository's LLVM
toolchain brings compiler, linker, libc++ and runtime; Bazel brings JDK and Python; m4, bison,
flex, make and ICU are built from source. Instead of installing, `setup_sysroot.sh` unpacks the
Ubuntu packages `libc6-dev`, `libc6`, `linux-libc-dev`, `libcrypt-dev`, `libgcc-s1` into a
directory of the user with `dpkg -x`, and the build scripts add `llvm.sysroot(path = ...)` to
`MODULE.bazel` of the checkout (a local edit of a build setting, not a source patch). On a
machine with `build-essential` neither is needed.

Measured (`results/builds.json`):

* `execute_query` at 2026.12.2, `-c opt --dynamic_mode=off` (the options of the official
  `docker_build.sh release`): 7,984 actions. With `--jobs=12` on 15 GB the first 7,860 actions
  took about 12 minutes; then twelve of the largest translation units ran at once, memory was
  exhausted and the virtual machine stopped answering (it had to be terminated). Resumed with
  `--jobs=5`: 373 s, peak 11.2 GB. Single files need more than 2 GB each.
* **The binary built here is byte-identical to the official release binary** (same sha256
  `0296…fb2e`, 95,948,264 bytes), although it was built against unpacked headers of another
  glibc patch level.
* `bridge_native` at 2026.10.3 (2,865 actions, cold, other Bazel version): 849 s with
  `--jobs=6`, peak 13.8 GB.
* `bridge_native` at 2026.12.2 (7,540 actions): 699 s with `--jobs=5`, peak 13.4 GB.
* Bazel output directory: 17 GB after the first build, 46 GB after all builds of this directory.
* At tag 2026.10.3 Bazel resolved newer versions than `MODULE.bazel` names (protobuf 33.5
  instead of 33.4, rules_cc 0.2.15, ...): without a committed lock file an old tag does not
  rebuild with the same dependency versions by itself.

### Own WebAssembly build of release 2026.12.2

    git clone https://github.com/redivis/googlesql-wasm.git <work>/src/googlesql-wasm
    bash scripts/build_wasm_attempt.sh <work> 2026.12.2 4 5400 9.3.2 7.0.5
    bash scripts/build_bridge_native.sh <work> 2026.12.2 5

The recipe of redivis/googlesql-wasm v0.3.0 (made for 2026.10.3) was pointed at tag 2026.12.2.
Measured:

* The three source patches apply unchanged to 2026.12.2 (`git apply --check`).
* Three things outside the source had to change, each found by a failed run
  (`results/builds.json`): the Emscripten module (4.0.17 does not load under Bazel 9.3.2, which
  the tag requires; 7.0.5 does), the default Python version of the root module (3.11), and the
  Go link mode that googlesql's own `.bazelrc` sets. `bridge.cc` compiled unchanged.
* The build then succeeded as a normal user: 7,386 actions, about 17 minutes in two runs with
  `--jobs=4` on a warm repository cache, peak 9 GB; module 26,335,409 bytes (redivis v0.3.0:
  25,425,871).
* The module built here was run by the unchanged Node probe (same request bytes as in section
  2) and compared with `bridge_native` built from the unpatched source of the same tag:
  corpus 152/152 answers byte-identical, 87/87 error texts identical; probes: the same ten
  time-zone differences as at 2026.10.3, nothing else
  (`results/bridge-native-vs-own-wasm-2026.12.2.*.json`).
* Not done: a build on a CI runner; a module with a time zone database (section 4.5: one attempt failed).
  A second build on the same machine gave the same file (section 4.3).

## 4. Follow-up measurements (after the second review of the investigation document)

### 4.1 Literals with a named time zone: can the difference be silent, and what removes it (probes-tz, 57 cases)

`scripts/build_probes_tz.py` writes `probes-tz/`; table: `comparison/probes-tz.md` (`scripts/tz_table.py`).
Same request bytes to `bridge_native` 2026.12.2 and to the module built here (no time zone database), UTC:

| class | cases |
|---|---|
| A. both accept, the module has NULL where native has a value, and NO node or column of type TIMESTAMP exists in either tree | 11 |
| B. the same, but the TIMESTAMP type occurs somewhere in the tree (the literal itself, or only a table column) | 22 |
| C. the module keeps an unfolded `Cast` over the STRING literal (same expression, other tree) | 5 |
| D. the module rejects with an error text | 3 |
| identical answers | 16 |

* Class A answers the question "can a statement whose Resolved AST contains no TIMESTAMP-typed node differ
  silently": **yes**. `CAST(SAFE_CAST('2026-01-01 00:00:00 Asia/Tokyo' AS TIMESTAMP) AS STRING)` is the STRING
  literal `2025-12-31 15:00:00+00` natively and the STRING literal NULL in the module; likewise to DATE, DATETIME,
  TIME, BYTES, through RANGE and ARRAY, and in the VALUES of an INSERT. The analyzer folds the inner SAFE_CAST to a
  NULL literal and then folds the outer cast over it.
* `has_explicit_type` does not tell the two apart: it is TRUE on the native literal and on the module's NULL.
  A NULL literal with `has_explicit_type` is also what an ordinary `CAST(NULL AS T)` gives.
* Not evaluated while analysing, hence identical: `SAFE.TIMESTAMP(..)`, `SAFE.PARSE_TIMESTAMP(..)`, `SAFE.DATE(..)`,
  `CAST(.. FORMAT ..)`, `TIMESTAMP(string, zone)`; a zone-carrying string cast to DATE/DATETIME/TIME (both give NULL
  or both reject).
* **Named default time zone in the request** (`Asia/Tokyo`, `America/Los_Angeles`): the module answers EVERY
  request with the error `Invalid time zone: <name>` (57 of 57). It does not fall back to UTC silently.
* **Literal folding off.** `AnalyzerOptions::fold_literal_cast` is a C++ option; `AnalyzerOptionsProto` has no
  field for it, so a request cannot switch it off. The bridge was therefore built a second time with one added
  line (`options.set_fold_literal_cast(false)`, `FT_NO_FOLD=1` in both build scripts), natively and as a module,
  and the same comparison repeated (`results/*.fold-off.*`):
  probes-tz 57/57 answers byte-identical; the 148 probes: 105 + 38 identical, 5 differences, all of them the module
  REJECTING a typed literal with a zone name (`TIMESTAMP '.. Asia/Tokyo'`, `RANGE<TIMESTAMP> '[..)'`); corpus
  153 + 86 identical. With folding off every one of the 41 differing probes-tz cases keeps a `Cast` node, and the
  TIMESTAMP type is in the tree (checked mechanically on the module's answers).
  Price of folding off, measured: corpus case 051 (`'abc' + 1`) is no longer rejected while analysing (BigQuery
  rejects it), 4 probes likewise (a zone-carrying string compared with a TIMESTAMP column: accepted with a Cast
  node), and 13 of the 152 commonly accepted corpus trees change shape (casts of literals stay as `Cast` nodes
  that a converter must then give a meaning or refuse).
* Not shown by this: that SAFE_CAST is the only route. The list of shapes is finite and was written by hand.

### 4.2 The three recipe patches and what the agreement says about each

`bridge_native` is built WITHOUT the three patches of redivis/googlesql-wasm; the modules are built WITH them.

* `analyzer_options_utc.patch` (default time zone of a default-constructed `AnalyzerOptions`: UTC instead of
  America/Los_Angeles). Every request of these comparisons sets `default_timezone` explicitly, so the patched
  default is overwritten on both sides: the agreement says NOTHING about this patch. Its effect was measured
  separately with the pre-built tool (default time zone changes folded values, section 1).
* `internal_utils_int64_shift.patch` (`1L << 62` -> `int64_t{1} << 62` in `RoundUpToNextPowerOfTwo`,
  `googlesql/public/types/internal_utils.h`). From the source: the function is used only by the estimates of the
  memory a type occupies (`GetRawHashSetCapacityEstimateFromExpectedSize` and the `GetEstimatedOwnedMemoryBytesSize`
  family); the patched expression is evaluated on every call, the patched branch only for a capacity of 2^62 or
  more. No field of an AnalyzeResponse carries such an estimate, so no probe can show its value; none was added.
  The agreement shows only that the patched code does not disturb the answers.
* `icu_disable_tools.patch` (ICU configured with `--disable-tools`; the ICU data library of the module is a stub).
  A build change by form, but with a run-time consequence: code that needs ICU data would behave differently. No
  such difference appeared (non-ASCII identifiers, `COLLATE`, string functions, which the analyzer does not
  evaluate). This is what the probes cover, not a statement about all ICU use.
* Toolchains differ as well: the native side of 2026.10.3 was built with Bazel 7.6.1 (the tag's `.bazelversion`),
  and Bazel resolved newer dependency versions than the tag's `MODULE.bazel` names (protobuf 33.5 for 33.4, ...);
  the redivis module of 2026.10.3 was built by its authors with Bazel 8.5.0 and their own pins. At 2026.12.2 both
  sides were built here with Bazel 9.3.2 and the pins of the tag.

### 4.3 Second build of the module (reproducibility on one machine)

`build_wasm_attempt.sh ft 2026.12.2 4 5400 9.3.2 7.0.5 -b` builds in another directory, i.e. with another, empty
Bazel output base (all 7,386 actions executed, no action cache hit; downloads taken from the shared repository
cache): 786 s with `--jobs=4`, while light native jobs ran beside it. Result: `googlesql_bridge.wasm` has the
same sha256 as the first build (`864551c7...dbcc`, 26,335,409 bytes), and so has the JS loader. One machine, one
user, same toolchain downloads, same day: nothing is shown about another machine or a CI runner.
The "about 17 minutes" reported for the first build was the sum of two runs into one output base (410 s that
ended in the Go link error after 5,854 actions, then 618 s that reused 5,800 cached actions); the clean figure is
the 786 s above. Disk: one output base of the module build 1.5 GB; the shared cache directory under the output
user root 28 GB (downloads and extracted toolchains of all builds of this directory); everything together 46-48 GB.
`scripts/check_selfbuilt.sh` compares the self-built `execute_query` with the release binary
(`results/selfbuilt-execute_query-2026.12.2.txt`).

### 4.4 The module under wasmtime

`wasmtime-harness/` (Rust, wasmtime 51.0.1, the nine imports of `prototype/rust-helper`) gives the saved request
bytes to the module and writes the answers; `scripts/run_wasmtime.sh` compares them with `bridge_native` and with
the answers of the same module under Node. Run on Windows x86_64.

    cd wasmtime-harness && CARGO_TARGET_DIR=<work>/rs-target cargo build --release
    bash scripts/run_wasmtime.sh <work>/rs-target/release/bridge-wasmtime <module.wasm> <set dir> <native answers> <new dir> results/wasmtime-<name>.json <label> [<stack KiB>]

* Corpus (239) and probes-tz (57), both modules: every answer under wasmtime is byte-identical to the answer under
  Node; against native: corpus 152 + 87 identical, probes-tz as under Node.
* Probes (148): 147 identical to Node; **p145 (a sum of 400 terms) ends in the trap `call stack exhausted`** with
  wasmtime's default limit of the WebAssembly stack (512 KiB); V8 answers it. With `max_wasm_stack` 1024 KiB all 148
  are identical to Node. Left-deep sums: default limit answers 250 terms and traps at 300; 1024 KiB answers 400 and
  traps at 800; 2048 KiB answers 800 (not tried beyond; Node itself throws at 1,600). A value above wasmtime's
  `async_stack_size` (2 MiB by default) is refused by wasmtime. A trap is an error of the call, not a wrong answer;
  the harness drops the instance after a trap.
* Compiling the module: about 2.3 s per start without a cache; instantiation and `googlesql_init`: 2-4 ms; 239
  requests: about 0.7 s; linear memory stayed at its initial 64 MB; nothing written to stdout/stderr.

### 4.5 Time zone database inside the module: one attempt, failed

`FT_EMBED_TZ=/usr/share/zoneinfo` replaces `-sNO_FILESYSTEM=1` by `-sWASMFS=1 --embed-file=<dir>@/usr/share/zoneinfo`.
The link step fails inside the Bazel Emscripten toolchain: `file_packager` calls `.../emscripten/emcc`, which does
not exist in the sandboxed layout of the `emsdk` module. Not pursued further. So there is no cheap switch in the
recipe; whether a module with a time zone database removes the differences is NOT measured.

## Reading the results

* "accepted" by the pre-built tool means the analyzer resolved names and types under the tool's
  catalog and options; see the eight limits above before comparing it with anything.
* The byte comparison is about two WebAssembly modules of one recipe (redivis v0.3.0 at
  2026.10.3, the module built here at 2026.12.2), each against the native build of its release. It says nothing about another module, another release, or other statements.
* A finite number of agreeing runs is not a proof. That the module agrees with the native build
  elsewhere stays an assumption.
