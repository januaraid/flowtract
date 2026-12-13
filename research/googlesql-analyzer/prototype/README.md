# Prototype: official GoogleSQL analyzer → hand-over → Lean formal model

**Research code. Not product code, not part of the formal specification, nothing here is a
decision.** No product crate depends on this directory, and it changes nothing in `formal/`,
`crates/`, `scripts/`, `testdata/` or `docs/`. It was written for the technical check that
precedes phase E2 (which SQL analyzer, and how its result reaches the Lean model).

It runs the eight steps end to end on Windows without Node, WSL, Docker or a C++ toolchain:

| step | what | done by |
| --- | --- | --- |
| 1 | take the SQL from the output of `flowtract-dev read … --format json` | `run.py fixture` |
| 2 | give the analyzer a catalog | `run.py` (see "Where the schema comes from") |
| 3–4 | analyse with the official analyzer (WebAssembly build), get the Resolved AST as the official `AnyResolvedStatementProto`, turn it into proto JSON | `rust-helper/` → `gsql-handover` (Rust, wasmtime) |
| 5 | hand over: one JSON document per statement | file written by `gsql-handover`, path passed to the Lean executable |
| 6 | parse the document in Lean | `lean/Main.lean` |
| 7 | convert what the current model expresses into `Flowtract.Sql.Query` (the type of `formal/Flowtract/Sql`, no parallel model) and print the term | `lean/Convert.lean` |
| 8 | reject everything else, naming node and field | `lean/Convert.lean` |

No SQL is parsed by code of this directory. The formal model was not extended.

## Layout

    rust-helper/     gsql-handover: catalog + statements -> hand-over documents (own Cargo package, outside the workspace)
    lean/            gsql-convert: Lake package with a path dependency on ../../../../formal (same lean-toolchain)
    run.py           driver: fixture / corpus / similar / terms / mutate (standard library only)
    fixture/         sources.schema.json — HAND-WRITTEN schema of the fixture's external tables
    experiments/     similar.json (groups of deliberately similar statements), catalog.json
    samples/         results of the runs described below (no local paths, fictional names only)

## Third-party module (not in the repository)

The analyzer is the third-party WebAssembly build `redivis/googlesql-wasm` **v0.3.0** (MIT
wrapper; official GoogleSQL source of upstream release `2026.10.3`, Apache-2.0, with three
one-line patches according to its authors: ICU stub data, default time zone UTC, a 32-bit
`long` fix). From the release `v0.3.0` of `github.com/redivis/googlesql-wasm` two files are
needed, kept outside the repository:

    googlesql.wasm   25,425,871 bytes  sha256 38f7cecc379407447d43dfa87aa9bbe629b1ead357e272763449f13f1684c6e4
    schemas.tar.gz      244,202 bytes  sha256 c7899dd3fef05ca45404887dfb432fa5affbcdb3939baf578c025402f5df2750
                     (the analyzer's .proto files; unpack; the directory that contains `googlesql/` is `--schemas`)

Identification the helper computes and the converter pins (`lean/Main.lean`, `pinned`):
`googlesql_version()` = `2026.10.3`; hash over all `.proto` files
`f663f6ffa90a491353123c0feb2bc3bedc1c14a01920b5130b0a1a65e103ebac`; hash of
`resolved_ast.proto` `aee87d196ec262e8121f462526a4929e5774bf7b33f0067d5b144c41e5a45d5e`.

Nobody has compared this build with the official native binary (that needs Linux or macOS),
and upstream runs no test suite on a WebAssembly build. That the module behaves like the
official analyzer, and that the official analyzer behaves like BigQuery, are trust
boundaries; nothing here reduces them.

## Build and run

    # Rust helper (target directory outside the repository)
    cd rust-helper && CARGO_TARGET_DIR=<work>/rs-target cargo build --release

    # Lean converter (compiles into lean/.lake, git-ignored; uses the built formal/.lake)
    cd lean && lake build

    COMMON="--helper <work>/rs-target/release/gsql-handover --converter lean/.lake/build/bin/gsql-convert
            --module <googlesql.wasm> --schemas <schemas dir> --work <work>/out"
    python run.py fixture $COMMON --flowtract-dev target/release/flowtract-dev \
           --reader formal/.lake/build/bin/flowtract-read --shop testdata/shop [--module-cache <work>/module.cwasm]
    python run.py corpus  $COMMON --corpus <corpus dir with schema.json, cases.json, cases/>
    python run.py similar $COMMON
    python run.py terms   $COMMON      # elaborates every rendered term with `lake env lean`
    python run.py mutate  $COMMON --handover <one hand-over document>

`gsql-convert` exits 0 when every document was processed, whatever the verdicts. These are
verdicts of a prototype converter; none of them is a verification result.

## The hand-over document

One JSON document per statement (`samples/valid_orders.handover.json`, pretty-printed there):

    format, analyzer { build, route, upstream_version, wasm_sha256, proto_schema_sha256,
                       resolved_ast_proto_sha256, options { product_mode, language_features,
                       enabled_feature_count, statement_kinds, default_timezone, parameters },
                       catalog_sha256 },
    statement { id, sql_sha256 }, verdict, error | entry_point, rest_is_blank, unknown_fields, resolved

`resolved` is the canonical proto JSON of the analyzer's answer. The helper knows no field
of the Resolved AST: it decodes the answer with the descriptors compiled from the `.proto`
files and counts the fields the descriptors do not know (`unknown_fields`).

## The rule of the converter: every field is accounted for

`lean/Convert.lean` reads a JSON object only through `object`, which hands out the members
one by one and **fails if a member is left over**. A member is either

* consumed into the term (`take`),
* required to have the one value the model means (`expect` if that value is the proto
  default, `require` otherwise),
* compared with something already consumed (a column reference must repeat the id, labels
  and type of its definition; node types must agree with the signature), or
* dropped by an `ignore` call that carries its reason.

Everything else is a rejection that names the path, e.g.
`unconsumed-field … resolvedTableScanNode.forSystemTimeExpr` or
`unsupported-node … resolvedAggregateScanBaseNode`.

The complete `ignore` list for the Resolved AST is two fields:

| field | reason given |
| --- | --- |
| `ResolvedTableScan.alias` | used by name resolution only; every reference is already a column id |
| `FunctionSignatureOptions.uses_operation_collation` | collation exists for STRING operands only; all operand types were checked to be BOOL or INT64 |

Function calls pass two lists: the analyzer's function name with its signature id must be
in `builtins` (eight entries, valid for the pinned analyzer version only), and the call
must have a usable entry in `Registry.core` (`Registry.entry`, the specification's own
definition). The finished query must pass `lowerQ Registry.core`. The schema of the source
table is checked with `Flowtract.Pipeline.typeQ` when it is expressible.

Supported shape today: `SELECT <expressions> FROM <one table> [WHERE <condition>]` over
BOOL and INT64 with `+ = < NOT AND OR IS NULL ABS` (binary `AND`/`OR` only) — what
`Flowtract.Sql.Query` and `Registry.core` have.

### Mechanical check of the rule (`run.py mutate`, `samples/mutate.results.json`)

Every field of the hand-over document of `mart.valid_orders` (dbt) was altered in turn, 570
altered documents:

| alteration | rejected | different result | same result |
| --- | --- | --- | --- |
| an unknown member added to one object (130) | 130 | 0 | 0 |
| a scalar value changed (167) | 155 | 10 | 2 — `alias`, `usesOperationCollation`: the `ignore` list |
| a member removed (273) | 244 | 1 — the literal's value: an empty value is NULL | 28 — fields whose value was the proto default |

The first version of the converter failed this check in one place (an added member inside
a type the model does not have was not noticed); the test found it, and the type is now
carried verbatim. It is a test of one document, not a proof about the converter.

### proto2, absent fields, and what has to be bound

The analyzer's protos are **proto2**: optional fields have presence, and the analyzer writes
every field of a node it serialises, so `isOrdered: false` and `alias: ""` are visible in
the JSON and get consumed. What remains invisible:

1. **A field that is absent** reads as its default. `expect` therefore accepts an absent
   field only where the wanted value *is* the proto default; each such use was checked
   against the `.proto` files by hand. One was wrong at first:
   `extra_relation_input_columns_allowed` has no declared default (so it is `false`), but
   the analyzer always writes `true`; it is now `require`d. This check is manual and tied
   to one version of the `.proto` files.
2. **A field the decoder's descriptors do not know** (a newer module with older `.proto`
   files) is silently dropped by an ordinary proto→JSON conversion. The helper counts
   unknown fields and the converter refuses a document unless the count is 0.
3. **A field added upstream that still has its default value** is invisible in any case,
   and so is a change of meaning of an existing field or of a function id. Against this
   there is only binding: the converter refuses every document whose analyzer build,
   upstream version, module hash, hash of the `.proto` set and option set differ from the
   ones its rules were written for. A new analyzer version therefore means: re-read the
   diff of `resolved_ast.proto`, `function.proto`, `builtin_function.proto`, re-run the
   corpus, then change the pinned values.

What interprets a statement, and so would have to be part of the identity of a verified
object if this shape were adopted: the module bytes, upstream version, `.proto` set
(descriptor), product mode, the enabled language features (the list itself, not its count —
the prototype only pins the count 261, which is too weak), statement kinds, default time
zone, the analyzer options left at their defaults (`fold_literal_cast`,
`preserve_unnecessary_cast`, `prune_unused_columns`, …), the catalog (tables, column order,
types, name forms, functions), query parameters, the converter's own tables (`builtins`,
the `ignore` list) and the entry point used.

## Results

A finite corpus proves nothing about the converter or the analyzer. Numbers are from one
Windows 11 x64 desktop, one run each unless stated.

### Fixture (`samples/fixture.results.md`)

`flowtract-dev read` exit 0 for both frameworks and both targets. `mart.valid_orders`
(closure: itself; source `raw.orders`): the analyzer accepts, and the Dataform query and
the dbt query convert to **the same term**

```lean
{ source := "flowtract-fixture.raw.orders", select := [(.col 0), (.col 1), (.col 2)],
  filter := (.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩
    [(.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.col 3)]),
     (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.lit .int64 (some (.int (0)))), (.col 2)])]),
  orderBy := [], limit := none }
```

which elaborates against the specification and lowers (`run.py terms`: 40 distinct terms of
all runs, `lean` exit 0, `lowerQ` gives a plan for each).

**What the model lacks for this table.** The query term is complete, but the *source
table* is not expressible: `raw.orders` has two TIMESTAMP columns (`ordered_at`,
`updated_at`) that the query does not read. `SqlType` has BOOL and INT64 only, and a `Row`
is a list of `Value`s, so a row of `raw.orders` cannot be written down, and no `Schema`
for it exists. The verdict is therefore `converted-query-only`, not `converted`. Over a
table with only the four BOOL/INT64 columns (`experiments`, group `inside_model`) the same
query is `converted`, and `typeQ` returns the output types. Missing, exactly: either the
type TIMESTAMP (values need not be interpreted for this query), or a way to state "a
column of a type outside the model that the query does not read". Also outside the query
term: output column names (the conversion result carries them; `Query` has none by design).

`mart.customer_revenue` (closure of three nodes) shows the chaining: the catalog of each
node is the source schema plus the output columns the analyzer derived for the nodes
before it. Its nodes are rejected by the converter (STRING column; aggregation and join).

### Where the schema comes from

| needed by the analyzer | Dataform artifact | dbt artifact | output of `flowtract read` |
| --- | --- | --- | --- |
| columns of external sources (names, order, types) | absent (a declaration has no columns) | names and `data_type` only if the project wrote them in `sources.yml`; documentation that dbt does not check; the order is the order written | absent (sources are a list of names) |
| columns of the nodes | absent | only documented columns, types optional (`valid_orders`: three; most nodes: none) | present where the artifact has them, **sorted by name** (the order is lost) |

So the schema of the three external tables is the hand-written
`fixture/sources.schema.json`; for this fixture it equals what `sources.yml` declares (names,
order, types compared). For the nodes nothing hand-written was needed: the analyzer derives
their output columns in dependency order. For a real project the schemas of the external
inputs have to be supplied from outside the compiled artifacts (and are then an assumption:
nothing checks them against the warehouse), and for incremental nodes the schema of the
existing table is a further input.

### Corpus (`samples/corpus.results.md`; 239 cases of the shared comparison corpus)

| verdict | cases |
| --- | --- |
| analyzer rejected | 87 |
| analyzer accepted | 152 |
| – converted (query and source schema) | 0 |
| – converted, query only (source table has a column type outside the model) | 15 |
| – rejected: node kind without a rule | 79 |
| – rejected: type outside the model | 43 |
| – rejected: function not in the converter's list | 5 |
| – rejected: no usable registry entry (3-ary `AND`) | 3 |
| – rejected: script of several statements | 4 |
| – rejected: field without a rule (`forSystemTimeExpr`) | 1 |
| – rejected: value without a rule (`hasExplicitType`) | 1 |
| – rejected: query parameters | 1 |

The analyzer's verdicts and the 152 Resolved ASTs equal those of the Node run of the same
module made by the preceding investigation (compared as JSON values; with the script entry
point that run used, the proto answers were byte-equal too).

### Similar statements (`samples/similar.results.md`; 113 statements in 23 groups)

**Different ASTs, same conversion result** (what the converter merges) — three pairs, two causes:

* table alias (`FROM t` / `FROM t AS o`): the `ignore`d field;
* no `WHERE` / `WHERE TRUE`: the model's `Query` always has a condition, and the converter
  writes the literal TRUE for a statement without one. Harmless by the meaning of WHERE,
  but it is a choice of this prototype; the alternative is to refuse one of the two forms.

Statements that differ in an output name only share the `Query` term (which has no names)
and differ in the conversion result.

**Identical ASTs** (lost in the analyzer, invisible to any converter), as observed:

| lost difference | example | class |
| --- | --- | --- |
| whitespace, comments, keyword and identifier case, quoting, redundant parentheses, hex literal | `0xA` / `10` | lexical; no meaning |
| `!=` / `<>`; `ALL` / nothing; function name case | | spelling of the same operator |
| `SELECT *` (also `* EXCEPT`) / the explicit list | | defined expansion; **depends on the catalog given** |
| `x IS NOT NULL` / `NOT (x IS NULL)` | | rewrite into `$not($is_null)`; equal by definition |
| `-12` / `- 12`; `+12` / `12` | | sign folded into the literal (but `-(12)` stays `$unary_minus`) |
| cast to the type the operand has: `CAST(x AS INT64)`, also `SAFE_CAST` | | removed (`preserve_unnecessary_cast` off); relies on the analyzer |
| implicit coercion / explicit cast: `f < i` / `f < CAST(i AS FLOAT64)` | | both a `Cast` node; relies on the analyzer's coercion rules being BigQuery's |
| `CAST('12' AS INT64)` / `CAST(12 AS INT64)` | | both folded to a literal 12 with `hasExplicitType` (`fold_literal_cast` on); relies on the analyzer's folding |
| `TIMESTAMP '…00:00:00'` / `'…00:00:00+00'` / `'…09:00:00+09'` | | folded with the analyzer's default time zone (here UTC); **depends on an option** |

Kept apart by the analyzer (different ASTs): explicit-type literal against plain literal
(`hasExplicitType`), `12` coerced to FLOAT64 against `12.0` (`floatLiteralId`), `6 + 6`
against `12` (no arithmetic folding), `NOT (a = b)` against `a != b`, `a < b` against
`b > a`, `BETWEEN`/`IN` against their expansions, `IFNULL`/`COALESCE`/`IF`/`CASE` (own
functions), `a AND b AND c` (one 3-ary call) against the parenthesised forms (nested binary
calls), operand order, `CAST`/`SAFE_CAST` of another type, DISTINCT, ORDER BY and LIMIT
(also inside a subquery), join kinds, hints, `SELECT AS STRUCT/VALUE`, `SAFE.` prefix.

Every such difference ended in different terms or in a rejection. `hasExplicitType = true`
is rejected although upstream documents the field as bookkeeping that engines should
ignore; ignoring it would merge `CAST('12' AS INT64)` with `12`. That is left as a decision.

Differences between this analyzer build and what BigQuery is documented to accept, seen
here: `x = NULL` is refused; a TIMESTAMP literal with a named time zone
(`… America/Los_Angeles`) is refused (the build has no time zone data).

### Sizes and times

| | |
| --- | --- |
| `googlesql.wasm` | 25.4 MB |
| `gsql-handover.exe` (wasmtime + cranelift inside) | 14.3 MB; cold `cargo build --release` about 100 s |
| `gsql-convert.exe` | 112 MB (as large as `flowtract-read.exe`: the Lean runtime and library are linked in) |
| compiled-module cache (optional) | 74 MB, specific to CPU and wasmtime version |
| hand-over JSON per accepted statement | median 5.3 kB, max 22 kB (proto binary: median 1.1 kB, max 4.8 kB); `valid_orders`: 6.7 kB |
| helper start: compile the module | 1.8–2.0 s on every start; 2–8 ms with the cache |
| helper, one statement, whole process | 2.0 s; 0.14 s with the cache |
| per statement: build request / analyse / decode + JSON + write | median 0.9 / 2.4 / 0.6 ms (the catalog is rebuilt per statement) |
| per statement in Lean: parse JSON / convert + render | median 0.03 / 0.03 ms; whole process for one document 40 ms |
| corpus, 239 statements | helper 3.0 s, converter 0.4 s |
| `flowtract-dev read` on the fixture | 0.2–0.8 s |
| determinism | two runs byte-identical: corpus 631 files, similar 336 files (hand-over documents, proto answers, conversion results) |

What a user would need installed in this shape: nothing besides the Flowtract executables
and the module file — no Node, no JVM, no C++ toolchain; the WebAssembly runtime is inside
the Rust executable. (Node was used only by the preceding investigation.) Python is used
by the driver of this prototype only.

## Limits and what was not done

* Windows x64 only. That the module gives the same answers on macOS and Linux follows from
  identical module bytes only as far as the host functions (the helper fixes clock and
  environment) do not matter; not measured.
* Module and `.proto` files are read from files at run time; the `.proto` files are compiled
  at every start (one file uses `edition = "2024"`, which the Rust proto compiler cannot
  read, and is adapted textually — a descriptor set built at development time would be the
  cleaner shape). Embedding the module, ahead-of-time compilation, resource limits of the
  runtime: not tried. A trap in the module ends the helper.
* Rust (`gsql-handover`) and Lean (`gsql-convert`) are two processes joined by files and a
  Python driver; in the product shape Rust would hand the document to the Lean executable
  as `flowtract read` does.
* `Lean.Json.parse` does not detect a repeated object key; the helper cannot write one, but
  the Lean side does not check it.
* The enabled language features are pinned by count, not by list. "Maximum released
  features" is not BigQuery's feature set, which is not published.
* The catalog registers every name form of a table; pseudo-columns, wildcard tables, a UDF:
  as in the preceding investigation, emulated, not BigQuery's behaviour.
* The converter covers one statement shape. UPDATE of an incremental node (MERGE, INSERT),
  joins, aggregation, subqueries, casts, every type but BOOL and INT64: rejected, not
  attempted. Nothing about the *correctness* of the conversion is proved; it is ordinary
  Lean code outside the specification.
* No comparison with BigQuery was made here.
* Licences of the 136 Rust packages in `Cargo.lock` were not audited.
