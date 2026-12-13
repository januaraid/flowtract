# GoogleSQL analyzer investigation (before phase E2) — research material

Probes, a shared SQL corpus, results and a prototype of the investigation recorded in
`docs/googlesql-analyzer-investigation.md`: whether the official GoogleSQL analyzer can be used
on Windows, macOS and Linux, how the cross-platform parsers compare with it and with BigQuery on
the same statements, and how an analysis result can reach the Lean formal model.

**This is not product code and it decides nothing.** No product crate, no Lean definition of the
specification and no check script of this repository refers to this directory. No parser or
analyzer has been adopted. Nothing here is a proof: every number is about a finite corpus of 239
cases (plus 148 probe cases in `official-native/`), run on one Windows 11 x64 desktop (the
native Linux binaries inside WSL2 on the same machine), and says nothing about other SQL.

## Layout

    corpus/                  the shared corpus (see corpus/README.md)
      schema.json            fictional catalog
      cases/, cases.json     239 cases with the expectation written before any tool was run
      bigquery/results.json  what BigQuery answered (dry run of every case; 28 cases also executed)
      tools/                 build_corpus.py, corpus_cases.py (regenerate the corpus),
                             bq_reference.py (obtains bigquery/results.json with a project of your own),
                             sanitize_reference.py (removes positions and the dataset location from
                             BigQuery's messages; run it on new output before sharing it)
    parsers/                 cross-platform candidate parsers
      tools/                 probes: sqlparser-rs, Apache DataFusion, inbq (Rust); SQLGlot, SQLFluff,
                             polyglot-sql (Python); compare.py, reduce_raw.py
      results/               output of each probe and comparison.{md,json} (candidates against BigQuery)
    official-wasm/           the official analyzer through third-party WebAssembly builds
      probes/gsqldump/       Go: goccy/go-googlesql v0.4.0 (module goccy/googlesql-wasm v0.4.0)
      probes/redivis_dump.mjs  Node: redivis/googlesql-wasm v0.3.0 (official protos in and out)
      probes/rsprobe/        Rust: crate googlesql 0.5.0 with the wasmtime backend
      probes/compare.py, cross.py   against the corpus expectation / one run against another
      probes/wasm_info.js    lists imports and exports of a module, runs nothing
      probes/run_dump.sh     how the Go probe was started (TZDIR must point to an IANA tz database)
      probes/win.bazelrc, win-clangcl.bazelrc   the Bazel settings of the native Windows build attempts
      probes/wsl_next.sh     NOT RUN and superseded by official-native/scripts; kept as a record
                             (two of its assumptions were wrong, see its header)
      results/               results.goccy.json, results.redivis.json, results.rust-wasmtime.json
      sample-ast/            Resolved ASTs of six cases in both forms (debug text; official proto as JSON)
    official-native/         the official Linux binaries and native builds of the official source,
                             run in WSL2 (development environment only; see official-native/README.md):
      scripts/               fetch, run, measure, build (native and WebAssembly), byte comparison
                             (rerun_bridge_all.sh redoes every byte comparison; check_selfbuilt.sh
                             compares the self-built execute_query with the release binary)
      probes/                148 extra cases (time zones, non-ASCII identifiers, numbers, nesting)
      probes-tz/             57 extra cases around a string literal with a named time zone
                             (SAFE_CAST, nested casts, DML), added after the second review
      wasmtime-harness/      Rust source only (no build output): gives the saved request bytes to
                             a module under wasmtime
      results/               results of the native runs; byte comparisons native against
                             WebAssembly (Node and wasmtime), with literal folding on and off;
                             *.hashes.tsv = per case the sha256 of the request and of each answer
                             (the request and answer bytes themselves are not committed);
                             what the builds needed; selfbuilt-execute_query-2026.12.2.txt
      comparison/            native-vs-wasm.md, native-vs-native.md, native-vs-bigquery.md,
                             probes.md, probes-tz.md
    comparison/              compare_all.py and its output: official-vs-bigquery.md, all-candidates.md,
                             comparison.json — every candidate against BigQuery on the same cases
    prototype/               SQL of `flowtract read` -> official analyzer (WebAssembly, in a Rust
                             helper) -> hand-over document -> Lean conversion (see prototype/README.md)

## What is not here

Third-party binaries are not committed: no `.wasm` module, no `node_modules`, no Go or Rust build
output, no Bazel cache, no downloaded toolchain. The versions and, where recorded, the hashes
are named in `prototype/README.md` and in the document. The build logs of the native Windows
attempts are not committed (they contain local paths); their content is summarised in the
document. Of the Resolved ASTs only a small sample is kept.

## Re-running

    # corpus (deterministic; needs testdata/shop of this repository)
    python corpus/tools/build_corpus.py corpus <path of testdata/shop>

    # candidate parsers: see the commands in the header of each probe; then
    python parsers/tools/compare.py corpus <raw outputs> parsers/results

    # official analyzer through the WebAssembly builds (modules fetched by the package managers
    # or from the release pages of the third parties; nothing is fetched by these scripts)
    go build -o gsqldump ./official-wasm/probes/gsqldump         # then see run_dump.sh
    node official-wasm/probes/redivis_dump.mjs ...                # see the header of the script
    cargo run --release --manifest-path official-wasm/probes/rsprobe/Cargo.toml -- ...

    # every candidate against BigQuery
    python comparison/compare_all.py . comparison

`bq_reference.py` is the only script that talks to BigQuery. It needs a project and a dataset of
your own, named through the environment variables `FLOWTRACT_BQ_PROJECT`, `FLOWTRACT_BQ_DATASET`
and `FLOWTRACT_BQ_PREFIX`. No product code and no CI of this repository runs it.

## What was done to the material before it was committed

The BigQuery reference run was made in a private development environment. Nothing specific to
that environment is in this directory:

* every name is fictional: the project id `flowtract-fixture`, the datasets `raw`, `staging`,
  `mart`, `lib`, the tables and the rows. The reference script renames the fictional names to
  objects of the private environment when a statement is sent and renames them back in
  everything it stores;
* `bigquery/results.json` carries no job id, time, byte count or cost. The positions
  `at [line:column]` (they referred to the renamed text) and the location of the dataset were
  removed from BigQuery's messages by `corpus/tools/sanitize_reference.py`, also in the tables
  derived from them;
* local paths, account names and machine details were not copied. The timing files and build
  logs of the probes were left out.

The stored BigQuery answers are therefore **not** unmodified API output.

## Reading the results

* The reference is BigQuery's own answer, not the expectation in `cases.json` (the expectation
  was wrong in 12 of the 239 cases; `comparison/official-vs-bigquery.md` lists them).
* A BigQuery dry run is not the published analyzer: it does not check that query parameters
  were supplied, it applies engine limits, and it returns no schema for a script.
* "accept" by a parser means only that it produced a tree. "accept" by the official analyzer
  means that names and types resolved under the options and the catalog the probe gave it,
  which are not BigQuery's (BigQuery's enabled feature set is not published).
* The official-analyzer runs in `official-wasm/` use third-party WebAssembly builds of the
  official source. `official-native/` compares one of them, and a module built here, with a
  native build of the unpatched official source on the same request bytes: identical answers on
  the corpus, ten differences on the probes, all from the missing time zone database of the
  module, one of them a silent change of meaning. That is a finite comparison, not a proof.
* `official-wasm/probes/run_dump.sh` and `win-clangcl.bazelrc` refer to files that are not in the
  repository; they are records of what was run, not runnable as they are.
* The column "cause" in `comparison/official-vs-bigquery.md` is a note written by a person;
  "untested explanation" marks a cause that was not checked by changing the setting it names.
