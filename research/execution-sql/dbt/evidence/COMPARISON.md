# Comparison per case (dbt-core 1.12.8, dbt-bigquery 1.12.5; real runs against a development warehouse)

Columns: **compiled** = what `dbt compile` gives (`target/compiled`, `compiled_code`); **sent** = what BigQuery
received in the real run (events + recorded REST calls; file in `real/`); **target/run** = the file dbt writes
while running; **stand-in** = statements recorded from a run against the stand-in with a declared state
(`compare/`), "identical" meaning equal per node after ignoring the query comment, whitespace and temp-table
digits; **job history** = `INFORMATION_SCHEMA.JOBS_BY_USER`.

| Case (real run) | compiled | sent to BigQuery | target/run | stand-in (declared state) | non-SQL changes | result in the table |
| --- | --- | --- | --- | --- | --- | --- |
| target absent, table / incremental (r01) | the SELECT | 1 x `create or replace table ... OPTIONS(...) as (SELECT)` | that statement | identical, 19 of 19 nodes (`absent`) | none (with `persist_docs`: 2 x tables.patch) | rows of the SELECT |
| view (r01) | SELECT | `create or replace view ... OPTIONS() as SELECT;` | same | identical | none | - |
| incremental present, 0 rows or rows, no key (r02, r03) | incremental-branch SELECT | `merge into T using (SELECT) on (FALSE) when not matched then insert (cols) values (cols)` | same | identical (`present`) | none | appended; duplicates kept |
| incremental present, `unique_key=['k']` (r02-r04) | SELECT | `merge ... on (S.k = D.k) when matched then update set (all columns) when not matched then insert` | same | identical | none | matched rows replaced in all columns |
| NULL key (r03, r04) | - | same MERGE text | same | same text | none | NULL-key row inserted again on every run (2 rows after r04) |
| duplicate key already in target (r04) | - | same MERGE text | same | same text | none | both target rows k=3 kept (both updated), no error |
| duplicate key in source (r05) | - | same MERGE text | same (file written although the job failed) | same text | none | job fails `UPDATE/MERGE must match at most one source row`; table unchanged; exit 1 |
| other column order in incremental SELECT (r03) | `select w, v, k` | MERGE with the target's column list `k, v, w`, values by name | same | identical | none | rows correct by name |
| `insert_overwrite`, `require_partition_filter` (r03, r05) | SELECT | ONE script job: `declare` array, `create or replace table ..__dbt_tmp<N>` (12 h expiry), `set (...) = (select as struct array_agg(distinct date(d) IGNORE NULLS) ...)`, `merge ... on FALSE when not matched by source and date(D.d) in unnest(...) then delete when not matched then insert`, `drop table if exists` tmp | the whole script | identical text; the stand-in cannot say which partitions are replaced | none | partitions of the new rows replaced (4 child jobs in the job history: CREATE_TABLE_AS_SELECT, SELECT, MERGE, DROP_TABLE) |
| `on_schema_change=ignore`, column added (r06) | SELECT with `w2` | MERGE with the old column list (w2 not written) | same | identical (`present-shape-added`) | none | new column ignored |
| `append_new_columns`, column added (r06) | same | `create or replace table tmp as (SELECT)`; then **tables.patch (schema + w2)**; MERGE `using (select * from tmp)` with 4 columns; **tables.delete tmp** | only the MERGE | identical incl. both API calls - but only because the temp table's columns were declared by hand | patch + delete, in no SQL, no job history | w2 added, old rows NULL |
| `sync_all_columns`, column added (r06) | same | as append_new_columns | only the MERGE | identical | patch + delete | same |
| `fail`, any change (r06, r08, r10) | same | `create or replace table tmp`, then dbt stops with a compilation error | **no file** | identical | **temp table left behind** (12 h expiry) | unchanged |
| `ignore`, column removed (r08) | `select k, v` | MERGE naming w -> BigQuery error `Name w not found` | MERGE | not run | none | unchanged, exit 1 |
| `append_new_columns`, column removed (r08) | same | tmp; MERGE over `k, v` only; delete tmp | MERGE | not run | delete | w keeps its old value in matched rows |
| `sync_all_columns`, column removed (r08) | same | tmp; **`alter table T drop column w`** (SQL); MERGE; delete tmp | MERGE | not run | delete | column w gone for all rows |
| `sync_all_columns`, type change INT64 -> STRING (r10) | `cast(w as string)` | tmp; **`create or replace table T as (select cast(...) from T)`** (whole table rewritten); MERGE; delete tmp | MERGE | not run | delete | w is STRING |
| `append_new_columns` / `ignore`, type change (r10) | same | (tmp;) MERGE -> error `Value of type STRING cannot be assigned to w` | MERGE | not run | append: **temp table left behind** | unchanged, exit 1 |
| `--full-refresh`, ordinary incremental (r07, r11) | creation-branch SELECT | `create or replace table ... as (SELECT)` | same | identical, 19 of 19 (`present`, `--full-refresh`) | none | rebuilt |
| `--full-refresh`, `full_refresh: false` (r11) | incremental branch | still `merge ... on (FALSE)` | same | identical | none | rows appended again |
| `--full-refresh`, partitioning changed day -> month (r11) | SELECT | **tables.delete T** (API), then `create or replace table ... partition by date_trunc(d, month)` | only the CREATE | identical (needs the old partitioning in the state) | delete, not in the job history | rebuilt |
| table / incremental target exists as a view (r12) | SELECT | **tables.delete** (API), then `create or replace table` | only the CREATE | not run | delete | table |
| view target exists as a table (r12, r13) | SELECT | without `--full-refresh`: nothing sent, compilation error; with it: **tables.delete**, `create or replace view` | r12: no file | not run | delete | view |
| pre-hook / post-hooks (r01, r14) | hooks are NOT compiled (manifest holds unrendered Jinja) | pre-hook, CREATE, post-hook 1, post-hook 2: four separate jobs | only the CREATE | identical | - | r14 (second post-hook fails): table replaced, pre-hook and first post-hook effective, node ERROR |
| on-run-start / on-run-end (every run) | `target/compiled/<project>/dbt_project.yml/hooks/*.sql`, manifest `operation.*` nodes | one job each, on connection `master` | none | identical | - | a failing on-run-start skips every node (r00) |
| project override of `get_merge_sql` (r15) | unchanged | the overridden MERGE (`when matched and ...`, `when not matched by source then delete`) | the overridden MERGE | identical | none | rows deleted / conditionally updated as the override says |
| custom materialization `probe_mat` (r01, r02) | SELECT | absent: `create table T as (SELECT)`; present: `truncate table T` then `insert into T (cols) SELECT` | only `main` (the INSERT); the TRUNCATE is not there | identical | none | replaced |
| SQL text depends on data (`run_query`, r16/r17) | **already contains the data-dependent text** (`n_a, n_b` -> after a new source row `n_a, n_b, n_c`); compile itself runs the query | introspective SELECT + CREATE | CREATE | **different**: the stand-in answers with the rows written in its state file | none | follows the data |
| SQL text depends on metadata (`adapter.get_columns_in_relation`) | contains the column list read from the warehouse (tables.get, no SQL) | CREATE | CREATE | identical if the declared columns are right | none | - |
| `persist_docs` + `labels` (r01) | - | `OPTIONS(description=..., labels=[...])` in the CREATE, then **tables.patch description**, **tables.patch schema** (column descriptions) | only the CREATE | identical incl. both patches | 2 patches | - |
| seed (r01a, r18) | not compiled | absent: **load job** (file upload, WRITE_TRUNCATE, schema in the job), `alter table ... set OPTIONS()`; present: **tables.delete**, load job, alter | a file that contains no statement | identical | delete + load job (no `dbt_invocation_id` label) | 2 rows |
| snapshot (r01s, r03s) | SELECT | first: 2 schema probes (`... where false limit 0`), CREATE with `dbt_scd_id`...; later: staging table, probes, MERGE on `dbt_scd_id`, **tables.delete staging** | the main statement | identical, after declaring the columns of the probes by hand | delete | SCD rows |
| `--fail-fast` (r19) | - | nodes already started finish; the rest is skipped ("Skipping due to fail_fast") | - | - | - | exit 1 |
