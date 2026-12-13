# dbt incremental models whose body depends on the full-refresh request — observations on a real BigQuery

Scope: dbt-core 1.12.8 with dbt-bigquery 1.12.5 only, local CLI, one fictional probe project
(`probe/`), a two-row fictional input table. The runs were made against a real BigQuery project of
the development environment. In everything below the project id is replaced by `flowtract-fixture`
and the dataset names by `probe_source` (input) and `probe_dbt` (output); temp-table suffixes, job
ids, times and statistics are removed. The texts are therefore not unmodified CLI output.

These are observations of a finite number of runs, not a proof, and they say nothing about other
dbt or adapter versions, other materializations, other incremental strategies or project-level
macro overrides.

Marks: [run] observed in these runs; [source] read in the installed packages (path relative to
`site-packages`, line numbers of the versions above).

## Probe models (`probe/models`)

| model | config | what the body reads |
|---|---|---|
| `x17fr_flag` | incremental, `unique_key=['k']` | `flags.FULL_REFRESH`, then `is_incremental()` |
| `x17fr_sfr` | same | `should_full_refresh()`, then `is_incremental()` |
| `x17fr_cfg_none` | same | renders all three values as string columns, plus the branch of `x17fr_flag` |
| `x17fr_cfg_false` | same + `full_refresh=false` | as `x17fr_cfg_none` |
| `x17fr_cfg_true` | same + `full_refresh=true` | as `x17fr_cfg_none` |
| `x17fr_plain` | incremental, `unique_key=['k']` | only `is_incremental()` (a WHERE clause); no read of the request |

Input: `probe_source.x17fr_src` with rows `(1,'a')`, `(2,'b')`, unchanged during all runs.

## Runs (in this order; every command ended with exit code 0)

| case | command | state of the six target tables before |
|---|---|---|
| a1 | `dbt compile` | absent |
| a2 | `dbt run` | absent |
| b1 | `dbt compile` | present (tables) |
| b2 | `dbt run` | present |
| c1 | `dbt compile --full-refresh` | present |
| c2 | `dbt run --full-refresh` | present |
| (the six tables dropped by hand) | | |
| d1 | `dbt compile --full-refresh` | absent |
| d2 | `dbt run --full-refresh` | absent |
| e2 | `dbt compile` with environment variable `DBT_FULL_REFRESH=true` | present |

`dbt compile --no-full-refresh` ended with exit code 2 (`No such option '--no-full-refresh'`) [run].

Statements were recorded from the `SQLQuery` events of dbt (programmatic entry point `dbtRunner`
with a callback) and compared with `target/run` and with the query texts of the BigQuery job
history of the same invocation (jobs labelled `dbt_invocation_id`).

## Observations

1. [run] In every one of the eight cases and for every model, the file in `target/compiled`
   written by `dbt compile` was byte-equal (after normalising line endings) to the file in
   `target/compiled` written by the following `dbt run` with the same flag in the same state of
   the warehouse (a1=a2, b1=b2, c1=c2, d1=d2).
2. [run] In every run case and for every model exactly one statement was sent for the model, and
   the compiled SELECT was contained verbatim in it: inside `create or replace table ... as ( ... )`
   or inside `merge into ... using ( ... )`. The text of `target/run/.../<model>.sql` (leading comment
   removed) appeared in the statement sent, and the job history listed one job per statement with the same text
   (6 statements and 6 jobs per run, no script child jobs). See `evidence/sent/`.
3. [run] The SELECT sent by `run --full-refresh` was the SELECT of `compile --full-refresh` made
   in the same warehouse state (c1/c2, d1/d2). For five of the six models the text with the flag did
   not depend on whether the table existed (c1 = d1). It did depend on it for `x17fr_cfg_false`:
   there `is_incremental()` is true with the flag when the table exists.
4. [run] `flags.FULL_REFRESH` in the model body follows the command line only: true with
   `--full-refresh` (also when the table is absent, also when the model has `full_refresh=false`),
   false without it (also when the model has `full_refresh=true`).
5. [run] [source `dbt/include/global_project/macros/materializations/configs.sql` lines 6-12]
   `should_full_refresh()` in the model body is the model config `full_refresh` when that is set,
   otherwise the flag.
6. [run] [source `dbt/include/global_project/macros/materializations/models/incremental/is_incremental.sql`
   lines 2-13] `is_incremental()` is true when the relation exists as a table, the model is
   incremental and `should_full_refresh()` is false.
7. [run] Model with `full_refresh=false`, run with `--full-refresh`, table present (c2): the
   materialization stayed incremental — a `MERGE` was sent, the table was not replaced — while the
   body was rendered with `flags.FULL_REFRESH` true, `should_full_refresh()` false and
   `is_incremental()` true. The SELECT inside the MERGE was the `full_refresh_flag` text, a text
   that no compile without the flag produces. The table afterwards held the rows of that text.
8. [run] Model with `full_refresh=true`, run without the flag, table present (b2): the
   materialization rebuilt the table (`create or replace table`), while the body was rendered with
   `flags.FULL_REFRESH` false, `should_full_refresh()` true, `is_incremental()` false; the branch on
   the flag therefore rendered the `creation` text. Its compiled text was the same in a1, a2, b1, b2.
9. [run] With the table absent and `--full-refresh` (d1, d2), the branch on the flag rendered the
   `full_refresh_flag` text, not the `creation` text: the SELECT of a first creation differs between
   a run with and a run without the flag for a model that reads the flag (or `should_full_refresh()`).
10. [run] Model without any read of the request (`x17fr_plain`): the compiled text of
    `compile --full-refresh` (table present and table absent) was byte-equal, after normalising
    nothing but line endings, to the compiled text of `compile` without the flag in the absent
    state; the text of `compile` without the flag in the present state differed (WHERE clause).
11. [source `dbt/include/bigquery/macros/materializations/incremental.sql` lines 75, 104-124] the
    incremental materialization takes the create branch when the relation does not exist, and the
    replace branch when `should_full_refresh()` is true; this is the same macro the body can call.

Summary per model and case: `evidence/summary-table.md`. Distinct compiled texts: `evidence/compiled-texts.md`.
Table contents after each run: `evidence/table-contents.txt`.

## What the artifacts record

- [run] `run_results.json`: `args.full_refresh` was `true` in the four cases with `--full-refresh`
  and in the case with `DBT_FULL_REFRESH=true`; in the four cases without the flag the key
  `full_refresh` was absent from `args` (not `false`). `args.which` was `compile` or `run`.
  `args.invocation_command` also differed. In the environment-variable case the `env` objects of
  the metadata of `run_results.json` and `manifest.json` were empty; only `args.full_refresh` showed it.
- [run] `manifest.json`: compared between a compile with and without the flag in the same state,
  after removing `generated_at`, the invocation ids and `created_at`, the only differing paths were
  the `compiled_code` of the models. The manifest has no record of the flag. The node `config.full_refresh`
  holds the model config (`null`, `false`, `true`) in every case, independent of the flag.
- [run] The raw model text (`raw_code`) is in the manifest, so a read of `flags.FULL_REFRESH` or a
  call of `should_full_refresh()` written directly in the model file is visible there as text; a
  read made inside a macro the model calls was not examined.

## Not checked

Other versions; `dbt build`; models that read the request through a project macro, through
`invocation_args_dict` or through `var`/`env_var`; the project-level `flags:` or `full_refresh`
set in `dbt_project.yml` instead of the model; partitioned tables and the other incremental
strategies (`insert_overwrite`, `microbatch`), where the SELECT is first written to a temp table;
`on_schema_change`; views or non-table relations in place of the target; snapshots and seeds;
`--empty`, `--sample`, `--defer`; dbt Cloud.
