# Altered artifacts (negative cases)

Written by `python testdata/shop/tools/make_altered.py`, which derives the files below
`altered/` from the real artifacts in `real/` (of dbt: `real/dbt/creation` and
`real/dbt/incremental`). The files themselves are not committed (about 40 MB; the
script is deterministic); this list is. **None of these files is the output of
Dataform or dbt.** Each one differs from a real artifact in exactly the way its
description says. Do not edit by hand; change the script and run it again.

A Dataform case is one file, given as `--compiled`. Every dbt case is a directory with
a complete pair `creation/` and `incremental/` (each `manifest.json`,
`run_results.json`, `compiled/`), given as `--compiled` and `--compiled-incremental`.

*Outcome* is the outcome and exit code of `flowtract read --framework ... --dialect
googlesql --engine bigquery` for the case, with `--target` where one is named. It is
what the reader of the formal specification answers (`scripts/check_read.py` compares
every run with this list), not a decision made here. *Earlier proposal* is filled where
the author of the case had expected another class before the reader existed.

A node outside the supported range does not change the outcome of a reading without
`--target` (the reading is delivered and the node is listed as unsupported); it makes
the outcome *unsupported* when the node is in the closure of the target. The cases
with a target below are of this kind: without `--target` their outcome is delivered (0).

None of the cases is a wrong use of the command line (exit code 2): that class concerns
the options (for example `--compiled-incremental` with Dataform), not an artifact.

| Artifact (below `altered/`) | Derived from | What was changed | Target | Outcome | Earlier proposal |
| --- | --- | --- | --- | --- | --- |
| `dataform/dangling-dependency.json` | `real/dataform/compile.json` | The view staging.stg_orders is removed although mart.daily_revenue and others depend on it. |  | unusable input (3) |  |
| `dataform/unknown-dependency.json` | `real/dataform/compile.json` | mart.daily_revenue lists a dependency target that no action or declaration has. |  | unusable input (3) |  |
| `dataform/missing-query.json` | `real/dataform/compile.json` | The table mart.valid_orders has no `query` (no compiled SQL). |  | unusable input (3) |  |
| `dataform/duplicate-target.json` | `real/dataform/compile.json` | Two tables have the target mart.daily_revenue, with different queries. |  | unusable input (3) |  |
| `dataform/dependency-cycle.json` | `real/dataform/compile.json` | staging.stg_orders depends on mart.daily_revenue, which depends on staging.stg_orders. |  | unusable input (3) |  |
| `dataform/incremental-query-missing.json` | `real/dataform/compile.json` | The incremental table staging.order_events_log has no `incrementalQuery`. |  | unusable input (3) |  |
| `dataform/unknown-table-type.json` | `real/dataform/compile.json` | mart.valid_orders has the unknown type `external` / enumType `EXTERNAL`. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |  |
| `dataform/type-and-enum-type-disagree.json` | `real/dataform/compile.json` | mart.valid_orders has type `table` but enumType `INCREMENTAL`. |  | unusable input (3) |  |
| `dataform/unknown-incremental-strategy.json` | `real/dataform/compile.json` | mart.orders_current has the unknown incrementalStrategy `DELETE_INSERT`. | `flowtract-fixture.mart.orders_current` | unsupported (4) |  |
| `dataform/unknown-core-version.json` | `real/dataform/compile.json` | dataformCoreVersion is 99.0.0 (a version whose output format is not known). |  | unusable input (3) | unsupported (4) |
| `dataform/unknown-top-level-key.json` | `real/dataform/compile.json` | The graph has an unknown top-level list of actions, `futureActions`. |  | unsupported (4) |  |
| `dataform/source-and-table.json` | `real/dataform/compile.json` | raw.orders is a declaration (source) and also the target of a table. |  | unusable input (3) |  |
| `dataform/truncated.json` | `real/dataform/compile.json` | The first three fifths of the bytes: not valid JSON. |  | unusable input (3) |  |
| `dataform/not-json.json` | `(written by the script)` | Human-readable CLI output instead of JSON (`--json` forgotten). |  | unusable input (3) |  |
| `dataform/empty-query.json` | `real/dataform/compile.json` | The table mart.valid_orders has the empty `query`. |  | unusable input (3) |  |
| `dataform/unknown-nested-key.json` | `real/dataform/compile.json` | The `target` of mart.valid_orders has the unknown key `futureKey`. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |  |
| `dataform/jit-compilation-mode.json` | `real/dataform/compile.json` | The `actionDescriptor` of mart.valid_orders has `compilationMode` (the field of core.proto for compilation at run time; no real artifact with it was observed, the value is invented). | `flowtract-fixture.mart.valid_orders` | unsupported (4) |  |
| `dataform/duplicate-key-columns.json` | `real/dataform/compile.json` | mart.orders_current has the uniqueKey `[order_id, order_id]`. | `flowtract-fixture.mart.orders_current` | unsupported (4) |  |
| `dbt/dangling-dependency/` | `real/dbt/creation/ and real/dbt/incremental/ (the same change in both)` | The node model.shop.stg_orders is removed although model.shop.daily_revenue and others depend on it. |  | unusable input (3) |  |
| `dbt/node-not-compiled/` | `real/dbt/creation/ and real/dbt/incremental/ (the same change in both)` | model.shop.valid_orders is not compiled: `compiled` false, no `compiled_code`. |  | unusable input (3) |  |
| `dbt/duplicate-relation/` | `real/dbt/creation/ and real/dbt/incremental/ (the same change in both)` | A second model, model.shop.daily_revenue_copy, has the relation of mart.daily_revenue (same database, schema, alias, relation_name). |  | unusable input (3) |  |
| `dbt/dependency-cycle/` | `real/dbt/creation/ and real/dbt/incremental/ (the same change in both)` | model.shop.stg_orders depends on model.shop.daily_revenue, which depends on model.shop.stg_orders. |  | unusable input (3) |  |
| `dbt/unknown-resource-type/` | `real/dbt/creation/ and real/dbt/incremental/ (the same change in both)` | model.shop.valid_orders has the unknown resource_type `future_model`. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |  |
| `dbt/unknown-materialization/` | `real/dbt/creation/ and real/dbt/incremental/ (the same change in both)` | model.shop.valid_orders has the unknown materialization `future_table`. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |  |
| `dbt/unknown-schema-version/` | `real/dbt/creation/ and real/dbt/incremental/ (the same change in both)` | metadata.dbt_schema_version is manifest/v99 (a format that is not known). |  | unusable input (3) | unsupported (4) |
| `dbt/other-adapter/` | `real/dbt/creation/ and real/dbt/incremental/ (the same change in both)` | metadata.adapter_type is `snowflake` (not the adapter the fixture was compiled with). |  | unusable input (3) | unsupported (4) |
| `dbt/source-and-model/` | `real/dbt/creation/ and real/dbt/incremental/ (the same change in both)` | The model model.shop.orders (with its compiled file) has the relation of the source raw.orders. |  | unusable input (3) |  |
| `dbt/empty-compiled-code/` | `real/dbt/creation/ and real/dbt/incremental/ (the same change in both)` | model.shop.valid_orders has the empty `compiled_code` (and an empty compiled file). |  | unusable input (3) |  |
| `dbt/macro-override-merge/` | `real/dbt/creation/ and real/dbt/incremental/ (the same change in both)` | The project has the macro `bigquery__get_merge_sql` (macro.shop.bigquery__get_merge_sql): it replaces the built-in macro that writes the MERGE statement. |  | unsupported (4) |  |
| `dbt/is-incremental-override/` | `real/dbt/creation/ and real/dbt/incremental/ (the same change in both)` | The project has the macro `is_incremental` (macro.shop.is_incremental): it replaces the built-in macro that chooses the branch. |  | unsupported (4) |  |
| `dbt/package-macro-star/` | `real/dbt/creation/ and real/dbt/incremental/ (the same change in both)` | The invented package `shop_utils` has the macro `default__star` (macro.shop_utils.default__star): no built-in macro of dbt or dbt-bigquery is named `star`, so nothing built-in is replaced. |  | delivered (0) |  |
| `dbt/args-defer/` | `real/dbt/creation/ and real/dbt/incremental/ (the same change in both)` | run_results.json says the compile was made with `args.defer: true`. |  | unusable input (3) |  |
| `dbt/args-select/` | `real/dbt/creation/ and real/dbt/incremental/ (the same change in both)` | run_results.json says the compile was made with `args.select: [valid_orders]`. |  | unusable input (3) |  |
| `dbt/duplicate-json-key/` | `real/dbt/creation/; real/dbt/incremental/ unchanged` | In the creation manifest the key model.shop.valid_orders occurs twice in the JSON object `nodes`, with different compiled SQL. |  | unusable input (3) |  |
| `dbt/truncated/` | `real/dbt/creation/; real/dbt/incremental/ unchanged` | The first three fifths of the bytes of the creation manifest: not valid JSON. |  | unusable input (3) |  |
| `dbt/compiled-file-disagrees/` | `real/dbt/creation/; real/dbt/incremental/ unchanged` | In the creation artifact compiled/shop/models/mart/valid_orders.sql says `0 <= amount_cents`; compiled_code in the unchanged manifest says `0 < amount_cents`. |  | unusable input (3) |  |
| `dbt/compiled-file-missing/` | `real/dbt/creation/; real/dbt/incremental/ unchanged` | In the creation artifact compiled/shop/models/mart/valid_orders.sql is missing; the unchanged manifest names it in compiled_path. |  | unusable input (3) |  |
| `dbt/pair-incremental-branch-missing/` | `real/dbt/creation/ (unchanged) and real/dbt/incremental/` | In the incremental artifact the incremental model model.shop.orders_current is not compiled (no compiled_code): its incremental query is missing. |  | unusable input (3) |  |
| `dbt/pair-incremental-branch-not-rendered/` | `real/dbt/creation/ (unchanged) and real/dbt/incremental/` | In the incremental artifact model.shop.order_events_log has the SQL of the creation branch (also in compiled/): both artifacts show the same branch. |  | delivered (0) | unusable input (3) |
| `dbt/pair-different-project-state/` | `real/dbt/creation/ (unchanged) and real/dbt/incremental/` | The two artifacts come from different project states: in the incremental artifact model.shop.valid_orders has another raw_code, compiled_code (also in compiled/) and checksum. |  | unusable input (3) |  |
| `dbt/pair-different-macro/` | `real/dbt/creation/ (unchanged) and real/dbt/incremental/` | The two artifacts come from different project states: in the incremental artifact the macro macro.shop.generate_schema_name has another macro_sql. |  | unusable input (3) |  |
| `dbt/pair-different-project/` | `real/dbt/creation/ (unchanged) and real/dbt/incremental/` | The two artifacts belong to different projects: metadata.project_name and project_id differ. |  | unusable input (3) |  |
| `dbt/pair-different-dbt-version/` | `real/dbt/creation/ (unchanged) and real/dbt/incremental/` | The two artifacts were written by different dbt versions (metadata.dbt_version). |  | unusable input (3) |  |

`dbt/package-macro-star/` is delivered: a macro of another package is refused only when
its name (without a leading `default__` / `bigquery__`) is the name of a built-in macro
or starts with `materialization_`; `star` is neither.

`dbt/pair-incremental-branch-not-rendered/` is delivered: a model whose incremental
SQL equals its creation SQL is a legitimate model, so nothing in the two artifacts
tells that the second one was not compiled in the incremental state. Which directory
holds which branch is the caller's statement (a trust boundary the report names). With
a target whose closure has such a model, the report lists it in `target.sameBranches`.

## Real artifacts, read in other ways than the real pair

Unmodified CLI output, committed in `real/` (see `real/PROVENANCE.md`). The first three
are artifacts a reader has to reject. The creation set of dbt alone is readable: each
incremental model is then a node outside the supported range, which matters only for
a target whose closure has one.

| Artifact (below `real/`) | What it is | Read as | Target | Outcome | Earlier proposal |
| --- | --- | --- | --- | --- | --- |
| `dataform/compile-with-errors.json` | The compile result of a project that does not compile (`graphErrors`). | `--compiled` |  | unusable input (3) |  |
| `dbt/incremental-empty-flag/` | Compiled with `--empty`: every `ref` and `source` is rewritten into an empty subquery. | `--compiled-incremental`, with `dbt/creation/` as `--compiled` |  | unusable input (3) |  |
| `dbt/parse/` | `dbt parse` only: a manifest without compiled SQL and without run results. | `--compiled`, with `dbt/incremental/` as `--compiled-incremental` |  | unusable input (3) |  |
| `dbt/creation/` | The real creation set: the incremental SQL of the incremental models is not given. | `--compiled`, no `--compiled-incremental` |  | delivered (0) | unusable input (3) |
| `dbt/creation/` | The real creation set: the incremental SQL of the incremental models is not given. | `--compiled`, no `--compiled-incremental` | `flowtract-fixture.mart.valid_orders` | delivered (0) | unusable input (3) |
| `dbt/creation/` | The real creation set: the incremental SQL of the incremental models is not given. | `--compiled`, no `--compiled-incremental` | `flowtract-fixture.staging.order_events_log` | unsupported (4) | unusable input (3) |
| `dbt/creation/` | The real creation set given twice: one compile result cannot be both states. | `--compiled` and `--compiled-incremental` (the same directory) |  | unusable input (3) |  |
