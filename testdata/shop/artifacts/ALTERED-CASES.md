# Altered artifacts (negative cases)

Written by `python testdata/shop/tools/make_altered.py`, which derives the files below
`altered/` from the real artifacts in `real/` (of dbt: `real/dbt/creation`,
`real/dbt/incremental` and `real/dbt/full-refresh`). The files themselves are not committed (large; the
script is deterministic); this list is. **None of these files is the output of
Dataform or dbt.** Each one differs from a real artifact in exactly the way its
description says. Do not edit by hand; change the script and run it again.

A Dataform case is one file, given as `--compiled`. Every dbt case is a directory with
a complete triple `creation/`, `incremental/` and `full-refresh/` (each `manifest.json`,
`run_results.json`, `compiled/`), given as `--compiled`, `--compiled-incremental` and
`--compiled-full-refresh`.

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
| `dataform/missing-query.json` | `real/dataform/compile.json` | The table mart.valid_orders has no `query` (no compiled SQL). |  | unusable input (3) |  |
| `dataform/duplicate-target.json` | `real/dataform/compile.json` | Two tables have the target mart.daily_revenue, with different queries. |  | unusable input (3) |  |
| `dataform/dependency-cycle.json` | `real/dataform/compile.json` | staging.stg_orders depends on mart.daily_revenue, which depends on staging.stg_orders. |  | unusable input (3) |  |
| `dataform/incremental-query-missing.json` | `real/dataform/compile.json` | The incremental table staging.order_events_log has no `incrementalQuery`. |  | unusable input (3) |  |
| `dataform/unknown-table-type.json` | `real/dataform/compile.json` | mart.valid_orders has the unknown type `external` / enumType `EXTERNAL`. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |  |
| `dataform/type-and-enum-type-disagree.json` | `real/dataform/compile.json` | mart.valid_orders has type `table` but enumType `INCREMENTAL`. |  | unusable input (3) |  |
| `dataform/unknown-incremental-strategy.json` | `real/dataform/compile.json` | mart.orders_current has the unknown incrementalStrategy `DELETE_INSERT`. | `flowtract-fixture.mart.orders_current` | unsupported (4) |  |
| `dataform/unknown-core-version.json` | `real/dataform/compile.json` | dataformCoreVersion is 99.0.0 (a version that was not examined; every key of the document is one the reading rules know, so it is read with a warning). |  | delivered (0) | unsupported (4) |
| `dataform/blank-core-version.json` | `real/dataform/compile.json` | dataformCoreVersion is a blank text: the document names no tool version, which is its provenance. |  | unusable input (3) |  |
| `dataform/core-version-without-digit.json` | `real/dataform/compile.json` | dataformCoreVersion is one no-break space (U+00A0): a text without any digit names no tool version. |  | unusable input (3) |  |
| `dataform/unknown-top-level-key.json` | `real/dataform/compile.json` | The graph has an unknown top-level list of actions, `futureActions`. |  | unsupported (4) |  |
| `dataform/source-and-table.json` | `real/dataform/compile.json` | raw.orders is a declaration (source) and also the target of a table. |  | unusable input (3) |  |
| `dataform/truncated.json` | `real/dataform/compile.json` | The first three fifths of the bytes: not valid JSON. |  | unusable input (3) |  |
| `dataform/not-json.json` | `(written by the script)` | Human-readable CLI output instead of JSON (`--json` forgotten). |  | unusable input (3) |  |
| `dataform/number-huge-exponent.json` | `real/dataform/compile.json` | A member `zzNumber` with the number `1e999999999` is inserted: a number the reader cannot represent. The strict JSON parsing of the shell refuses a number whose exponent has more than four digits. |  | unusable input (3) |  |
| `dataform/empty-query.json` | `real/dataform/compile.json` | The table mart.valid_orders has the empty `query`. |  | unusable input (3) |  |
| `dataform/unknown-nested-key.json` | `real/dataform/compile.json` | The `target` of mart.valid_orders has the unknown key `futureKey`. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |  |
| `dataform/jit-compilation-mode.json` | `real/dataform/compile.json` | The `actionDescriptor` of mart.valid_orders has `compilationMode` `ACTION_COMPILATION_MODE_JIT` (compilation at run time) although the table has a `query`. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |  |
| `dataform/duplicate-key-columns.json` | `real/dataform/compile.json` | mart.orders_current has the uniqueKey `[order_id, order_id]`. | `flowtract-fixture.mart.orders_current` | delivered (0) | unsupported (4) |
| `dataform/settings-accepted.json` | `real/dataform/compile.json` | mart.valid_orders has tags, `bigquery.labels` and `bigquery.clusterBy`: settings with no effect on the result, or with a fact to confirm outside. | `flowtract-fixture.mart.valid_orders` | delivered (0) |  |
| `dataform/partition-expiration.json` | `real/dataform/compile.json` | mart.valid_orders is partitioned and has `bigquery.partitionExpirationDays` 30: rows disappear by age; the model allows the loss of every row that can be old enough. | `flowtract-fixture.mart.valid_orders` | delivered (0) |  |
| `dbt/dangling-dependency/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | The node model.shop.stg_orders is removed although model.shop.daily_revenue and others depend on it. |  | unusable input (3) |  |
| `dbt/node-not-compiled/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | model.shop.valid_orders is not compiled: `compiled` false, no `compiled_code`. |  | unusable input (3) |  |
| `dbt/duplicate-relation/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | A second model, model.shop.daily_revenue_copy, has the relation of mart.daily_revenue (same database, schema, alias, relation_name). |  | unusable input (3) |  |
| `dbt/dependency-cycle/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | model.shop.stg_orders depends on model.shop.daily_revenue, which depends on model.shop.stg_orders. |  | unusable input (3) |  |
| `dbt/unknown-resource-type/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | model.shop.valid_orders has the unknown resource_type `future_model`. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |  |
| `dbt/unknown-materialization/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | model.shop.valid_orders has a materialization that is not one of dbt, `future_table`: a macro of the project makes the table. `read` carries it with its code; `translate` asks for an external contract. | `flowtract-fixture.mart.valid_orders` | delivered (0) |  |
| `dbt/settings-accepted/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | model.shop.valid_orders has tags, labels, `cluster_by`, `persist_docs`, a `sql_header` and an enforced contract with data types and a NOT NULL column. | `flowtract-fixture.mart.valid_orders` | delivered (0) |  |
| `dbt/hook-rendered-at-run-time/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | model.shop.valid_orders has a post-hook with `{{ run_started_at }}`: the text that is sent is known only when the model runs. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |  |
| `dbt/own-config-key/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | model.shop.valid_orders has the config key `shop_owner`, which the project invented. | `flowtract-fixture.mart.valid_orders` | delivered (0) |  |
| `dbt/own-config-key-unconfirmed-version/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | The same key in artifacts of dbt 1.11.0, another version of dbt 1: accepted with a fact to confirm, because the key may be a setting of that version. | `flowtract-fixture.mart.valid_orders` | delivered (0) |  |
| `dbt/unknown-schema-version/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | metadata.dbt_schema_version is manifest/v99 (a format that is not known). |  | unusable input (3) | unsupported (4) |
| `dbt/other-adapter/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | metadata.adapter_type is `snowflake` (not the adapter the fixture was compiled with). |  | unusable input (3) | unsupported (4) |
| `dbt/source-and-model/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | The model model.shop.orders (with its compiled file) has the relation of the source raw.orders. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |  |
| `dbt/empty-compiled-code/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | model.shop.valid_orders has the empty `compiled_code` (and an empty compiled file). |  | unusable input (3) |  |
| `dbt/macro-override-merge/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | The project has the macro `bigquery__get_merge_sql` (macro.shop.bigquery__get_merge_sql): by its name it can replace the built-in macro that writes the MERGE statement. |  | delivered (0) | unsupported (4) |
| `dbt/is-incremental-override/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | The project has the macro `is_incremental` (macro.shop.is_incremental): by its name it can replace the built-in macro that chooses the branch. |  | delivered (0) | unsupported (4) |
| `dbt/package-macro-star/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | The invented package `shop_utils` has the macro `default__star` (macro.shop_utils.default__star): no built-in macro of dbt or dbt-bigquery is named `star`, so nothing built-in is replaced. |  | delivered (0) |  |
| `dbt/args-defer/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | run_results.json says the compile was made with `args.defer: true`. |  | unusable input (3) |  |
| `dbt/duplicate-json-key/` | `real/dbt/creation/; real/dbt/incremental/ and real/dbt/full-refresh/ unchanged` | In the creation manifest the key model.shop.valid_orders occurs twice in the JSON object `nodes`, with different compiled SQL. |  | unusable input (3) |  |
| `dbt/truncated/` | `real/dbt/creation/; real/dbt/incremental/ and real/dbt/full-refresh/ unchanged` | The first three fifths of the bytes of the creation manifest: not valid JSON. |  | unusable input (3) |  |
| `dbt/compiled-file-disagrees/` | `real/dbt/creation/; real/dbt/incremental/ and real/dbt/full-refresh/ unchanged` | In the creation artifact compiled/shop/models/mart/valid_orders.sql says `0 <= amount_cents`; compiled_code in the unchanged manifest says `0 < amount_cents`. |  | unusable input (3) |  |
| `dbt/compiled-file-missing/` | `real/dbt/creation/; real/dbt/incremental/ and real/dbt/full-refresh/ unchanged` | In the creation artifact compiled/shop/models/mart/valid_orders.sql is missing; the unchanged manifest names it in compiled_path. |  | unusable input (3) |  |
| `dbt/pair-incremental-branch-missing/` | `real/dbt/incremental/; real/dbt/creation/ and real/dbt/full-refresh/ unchanged` | In the incremental artifact the incremental model model.shop.orders_current is not compiled (no compiled_code): its incremental query is missing. |  | unusable input (3) |  |
| `dbt/pair-incremental-branch-not-rendered/` | `real/dbt/incremental/; real/dbt/creation/ and real/dbt/full-refresh/ unchanged` | In the incremental artifact model.shop.order_events_log has the SQL of the creation branch (also in compiled/): both artifacts show the same branch. |  | delivered (0) | unusable input (3) |
| `dbt/pair-different-column-order/` | `real/dbt/incremental/; real/dbt/creation/ and real/dbt/full-refresh/ unchanged` | In the incremental artifact the declared columns of model.shop.valid_orders are listed in the reverse order (the same columns with the same content). |  | unusable input (3) |  |
| `dbt/pair-different-project-state/` | `real/dbt/incremental/; real/dbt/creation/ and real/dbt/full-refresh/ unchanged` | The two artifacts come from different project states: in the incremental artifact model.shop.valid_orders has another raw_code, compiled_code (also in compiled/) and checksum. |  | unusable input (3) |  |
| `dbt/pair-different-macro/` | `real/dbt/incremental/; real/dbt/creation/ and real/dbt/full-refresh/ unchanged` | The two artifacts come from different project states: in the incremental artifact the macro macro.shop.generate_schema_name has another macro_sql. |  | unusable input (3) |  |
| `dbt/pair-different-project/` | `real/dbt/incremental/; real/dbt/creation/ and real/dbt/full-refresh/ unchanged` | The two artifacts belong to different projects: metadata.project_name and project_id differ. |  | unusable input (3) |  |
| `dbt/pair-different-dbt-version/` | `real/dbt/incremental/; real/dbt/creation/ and real/dbt/full-refresh/ unchanged` | The two artifacts were written by different dbt versions (metadata.dbt_version). |  | unusable input (3) |  |
| `dbt/creation-with-flag/` | `real/dbt/creation/; real/dbt/incremental/ and real/dbt/full-refresh/ unchanged` | The run_results.json of the creation artifact says `args.full_refresh: true`. |  | unusable input (3) |  |
| `dbt/refresh-different-project-state/` | `real/dbt/full-refresh/; real/dbt/creation/ and real/dbt/incremental/ unchanged` | The full-refresh artifact comes from another project state: model.shop.valid_orders has another raw_code, compiled_code (also in compiled/) and checksum. |  | unusable input (3) |  |
| `dbt/refresh-code-missing/` | `real/dbt/full-refresh/; real/dbt/creation/ and real/dbt/incremental/ unchanged` | In the full-refresh artifact the incremental model model.shop.events_since_cutoff is not compiled (no compiled_code): its full-refresh query is missing. |  | unusable input (3) |  |
| `dbt/hook-path-parent-segment/` | `real/dbt/creation/; real/dbt/incremental/ and real/dbt/full-refresh/ unchanged` | In the creation manifest the compiled_path of an on-run hook has a `..` segment (`hooks\..\` inserted): the reader does not resolve `..`, so no compiled file is found under that path. |  | unusable input (3) |  |
| `dbt/unconfirmed-dbt-version/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | metadata.dbt_version is 1.11.0 in all three artifacts (manifest v12; a version that was not examined). |  | delivered (0) |  |
| `dbt/dbt-version-without-digit/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | metadata.dbt_version is one no-break space (U+00A0) in all three artifacts: a text without any digit names no tool version. |  | unusable input (3) |  |
| `dbt/blank-dbt-version/` | `real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ (the same change in all three)` | metadata.dbt_version is empty in all three artifacts: the manifests name no tool version, which is their provenance. |  | unusable input (3) |  |

`dbt/macro-override-merge/` and `dbt/is-incremental-override/` are delivered with the
warning `macro_may_replace_builtin` for the macro (owner decision 2026-12-13, seventh
directive: a macro is not a reason to refuse; that the update follows the standard
processing is an outside confirmation). `dbt/package-macro-star/` is delivered without
that warning: `star` is not the name of a built-in macro. `dataform/unknown-core-version.json`
and `dbt/unconfirmed-dbt-version/` are delivered with the warning `version_not_confirmed`
(no refusal for a version number alone); a document that names no version at all
(`dataform/blank-core-version.json`, `dbt/blank-dbt-version/`; a text without any digit
counts as no version: `dataform/core-version-without-digit.json`,
`dbt/dbt-version-without-digit/`) is unusable input. Which
warning a case gets is defined by the specification and is not asserted by
`scripts/check_read.py`, which compares the exit codes of this list only.

`dbt/pair-incremental-branch-not-rendered/` is delivered: a model whose incremental
SQL equals its creation SQL is a legitimate model, so nothing in the two artifacts
tells that the second one was not compiled in the incremental state. Which directory
holds which branch is the caller's statement (a trust boundary the report names). With
a target whose closure has such a model, the report lists it in `target.sameBranches`.

## Real artifacts, read in other ways than the real pair

Unmodified CLI output, committed in `real/` (see `real/PROVENANCE.md`). The first three
are artifacts a reader has to reject. The creation set of dbt alone is readable: each
incremental model is then not read as an incremental node, which matters only for a
target whose closure has one — for such a target a required compile result is missing,
and the outcome is unusable input (3), not unsupported (owner decision 2026-12-13,
eighth directive). The same holds without the full-refresh set for the
incremental models whose full refresh is allowed (`staging.order_events_log`); a model
declared never to be rebuilt (`mart.events_protected`) needs no full-refresh set. With
all three sets, a model whose code under the flag fits no query of the model
(`mart.events_protected_flag_branch`, `mart.orders_flag_table`) is outside the
supported range.

| Artifact (below `real/`) | What it is | Read as | Target | Outcome | Earlier proposal |
| --- | --- | --- | --- | --- | --- |
| `dataform/compile-with-errors.json` | The compile result of a project that does not compile (`graphErrors`). | `--compiled` |  | unusable input (3) |  |
| `dbt/incremental-empty-flag/` | Compiled with `--empty`: every `ref` and `source` is rewritten into an empty subquery. | `--compiled-incremental`, with `dbt/creation/` as `--compiled` |  | unusable input (3) |  |
| `dbt/parse/` | `dbt parse` only: a manifest without compiled SQL and without run results. | `--compiled`, with `dbt/incremental/` as `--compiled-incremental` |  | unusable input (3) |  |
| `dbt/creation/` | The real creation set: the incremental SQL of the incremental models is not given. | `--compiled`, no `--compiled-incremental` |  | delivered (0) | unusable input (3) |
| `dbt/creation/` | The real creation set: the incremental SQL of the incremental models is not given. | `--compiled`, no `--compiled-incremental` | `flowtract-fixture.mart.valid_orders` | delivered (0) | unusable input (3) |
| `dbt/creation/` | The real creation set: the incremental SQL of the incremental models is not given. | `--compiled`, no `--compiled-incremental` | `flowtract-fixture.staging.order_events_log` | unusable input (3) |  |
| `dbt/creation/` | The real creation set given twice: one compile result cannot be both states. | `--compiled` and `--compiled-incremental` (the same directory) |  | unusable input (3) |  |
| `dbt/creation/` | The real creation and incremental sets without the full-refresh set: the full-refresh SQL of the incremental models whose full refresh is allowed is not given. | `--compiled` and `--compiled-incremental`, no `--compiled-full-refresh` |  | delivered (0) |  |
| `dbt/creation/` | The real creation and incremental sets without the full-refresh set: the full-refresh SQL of the incremental models whose full refresh is allowed is not given. | `--compiled` and `--compiled-incremental`, no `--compiled-full-refresh` | `flowtract-fixture.mart.valid_orders` | delivered (0) |  |
| `dbt/creation/` | The real creation and incremental sets without the full-refresh set: the full-refresh SQL of the incremental models whose full refresh is allowed is not given. | `--compiled` and `--compiled-incremental`, no `--compiled-full-refresh` | `flowtract-fixture.staging.order_events_log` | unusable input (3) |  |
| `dbt/creation/` | The real creation and incremental sets without the full-refresh set: the full-refresh SQL of the incremental models whose full refresh is allowed is not given. | `--compiled` and `--compiled-incremental`, no `--compiled-full-refresh` | `flowtract-fixture.mart.events_protected` | delivered (0) |  |
| `dbt/creation/` | The real creation set, read with the real incremental and full-refresh sets. | `--compiled`, with `dbt/incremental/` and `dbt/full-refresh/` | `flowtract-fixture.mart.events_since_cutoff` | delivered (0) |  |
| `dbt/creation/` | The real creation set, read with the real incremental and full-refresh sets. | `--compiled`, with `dbt/incremental/` and `dbt/full-refresh/` | `flowtract-fixture.mart.events_protected_flag_branch` | unsupported (4) |  |
| `dbt/creation/` | The real creation set, read with the real incremental and full-refresh sets. | `--compiled`, with `dbt/incremental/` and `dbt/full-refresh/` | `flowtract-fixture.mart.orders_flag_table` | unsupported (4) |  |
| `dbt/full-refresh/` | Compiled with `--full-refresh`, given as the incremental state: the recorded flag does not fit the role. | `--compiled-incremental`, with `dbt/creation/` as `--compiled` |  | unusable input (3) |  |
| `dbt/incremental/` | Compiled without `--full-refresh`, given as the full-refresh result (with another copy of itself it would also be the same invocation; here with the real creation set only). | `--compiled-full-refresh`, with `dbt/creation/` as `--compiled` |  | unusable input (3) |  |
| `dataform/compile.json` | The real compile result: `mart.jit_event_summary` is compiled at run time (`jitCode`), the artifact has no query for it. `read` carries the table with its program; `translate` asks for an external contract and refuses the target without one (4; TRANSLATE-CASES.md). | `--compiled` | `flowtract-fixture.mart.jit_event_summary` | delivered (0) |  |
| `dataform/compile.json` | The real compile result: the SQL of the view `mart.daily_revenue_ambiguous` (`definitions/invalid/`) is invalid in BigQuery (the column `amount_cents` is ambiguous). `read` analyses no SQL, so the reading is delivered. `flowtract translate` refuses this target as outside the supported range (4; TRANSLATE-CASES.md) - in the present version already because of a node the view depends on (`staging.stg_orders`, an expression of type DATE), so the analysis does not reach the ambiguous column itself. | `--compiled` | `flowtract-fixture.mart.daily_revenue_ambiguous` | delivered (0) |  |
