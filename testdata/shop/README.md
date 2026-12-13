# Shop fixture (Dataform and dbt)

Two small pipeline projects with the same business content, and compiled artifacts made
from them. They are the test input for reading compiled artifacts (phase E1) and are meant
to be reused for SQL analysis (E2) and the first end-to-end verification (E3).

**Everything is fictional**: an invented online shop, the invented GCP project id
`flowtract-fixture`, no real data, no company asset, no credentials. The stored artifacts were produced
offline, without any warehouse (see "Offline artifacts and the later comparison" below).

    dataform/            the Dataform project (workflow_settings.yaml, Dataform Core 3.x)
    dbt/                 the dbt project (dbt-bigquery)
    artifacts/real/      exact output of the official CLIs  -> PROVENANCE.md
    artifacts/altered/   negative cases derived by tools/make_altered.py; generated, not
                         committed  -> artifacts/ALTERED-CASES.md (the list; committed)
    tools/               make_altered.py and the helpers used to compile dbt offline

## Real and altered artifacts

* `artifacts/real/` holds only what `dataform compile --json` and `dbt parse` /
  `dbt compile` wrote, byte for byte. Commands, versions and environment are in
  `artifacts/real/PROVENANCE.md`. Two of the real sets are real output that a reader has to
  reject (`dataform/compile-with-errors.json`, `dbt/incremental-empty-flag/`).
* `artifacts/altered/` holds files that **no CLI produced**. Each is a real artifact with
  one deliberate defect (a missing node, a cycle, a missing branch, ...). The files are
  not in the repository (about 75 MB, ignored by `.gitignore`); generate them with

      python testdata/shop/tools/make_altered.py

  (standard library only, deterministic; it reads `artifacts/real/dataform/compile.json`,
  `artifacts/real/dbt/creation`, `artifacts/real/dbt/incremental` and
  `artifacts/real/dbt/full-refresh`). The list of the
  cases, each with a one-line description and the outcome of `flowtract read` for it, is
  `artifacts/ALTERED-CASES.md`; the script rewrites it, and it is committed. Every dbt
  case is a complete triple `creation/` + `incremental/` + `full-refresh/`.

`python scripts/check_read.py <flowtract executable> <flowtract-read executable> testdata/shop` reads the
real artifacts and every case with the product and compares the answers with the files
and with that list.

### Offline artifacts and the later comparison

Two different things:

* The stored artifacts (`artifacts/real/`) were produced offline: no connection to Google
  Cloud, no warehouse, no credential. Nothing of the fixture itself was run against
  BigQuery to make them.
* Separately, during the investigation of phase E1, the compiled SQL and the update
  behaviour of these models were compared with compiles and runs on a private development
  project. They agreed for all models that were run. No detail and no output of that
  project is stored here.

## Tables

Datasets: `raw` (external inputs), `staging`, `mart`. The same names, columns and SQL in
both projects, as far as the frameworks allow.

| Table | Kind | Case it covers |
| --- | --- | --- |
| `raw.orders`, `raw.customers`, `raw.order_events` | declared source | external input tables |
| `staging.stg_orders`, `staging.stg_customers` | view | a view; first stage of a multi-stage dependency |
| `staging.order_events_log` | incremental, no unique key | incremental append; the incremental filter reads the table's own previous state |
| `mart.valid_orders` | table (full refresh) | **the one inside Flowtract's current SQL semantics**: one source, `SELECT` of columns, `WHERE NOT is_cancelled AND 0 < amount_cents` (INT64 and BOOL columns; `NOT`, `AND`, `<` only) |
| `mart.daily_revenue` | table | final table over a view (aggregation) |
| `mart.customer_revenue` | table | final table that reads another final table (`mart.valid_orders`) |
| `mart.orders_current` | incremental, unique key `order_id` (in dbt written as the list `['order_id']`) | incremental MERGE by key |
| `mart.event_type_counts` | table | final table that reads an upstream incremental table (`staging.order_events_log`) |
| `mart.shipped_events` | incremental | a dependency (`mart.valid_orders`) that appears only in the incremental branch |
| `mart.order_ids_seen` | incremental | a dependency (`staging.stg_orders`) that appears only in the creation branch; the incremental branch reads `raw.order_events` instead |
| `mart.events_since_cutoff` (dbt only) | incremental, no unique key | an explicit full refresh with a query of its own: the model branches on `flags.FULL_REFRESH`, so the three compile results (creation, incremental, `--full-refresh`) hold three different queries. Dataform has no counterpart: its compile result does not depend on the run flag |

The rows above are the "clean" part: `definitions/{sources,staging,mart,branch_deps}`
and `models/{sources.yml,staging,mart,branch_deps}`.

In dbt, `shipped_events` needs the comment `-- depends_on: {{ ref('valid_orders') }}`:
without it dbt refuses to compile the incremental branch ("unable to infer all
dependencies"). dbt has no such check for `source()`: the manifest of `order_ids_seen`
does not list `raw.order_events` among the dependencies, although the incremental branch
reads it.

### Unsupported nodes and settings

Kept in separate files: `dataform/definitions/unsupported/`, and in dbt
`models/unsupported/`, `seeds/`, `snapshots/`, `tests/`.

| Dataform (`definitions/unsupported/`) | What |
| --- | --- |
| `op_purge_old_events`, `op_customer_snapshot` | operations (without and with `hasOutput`) |
| `assert_revenue_not_negative` | a manual assertion |
| `orders_with_ops` | `pre_operations`, `post_operations`, built-in assertions (`uniqueKey`, `nonNull`) |
| `events_partitioned` | partitioned incremental MERGE with `updatePartitionFilter`, `clusterBy`, `requirePartitionFilter` |
| `events_protected` | `protected: true`, `onSchemaChange: "EXTEND"` |
| `events_incremental_ops` | pre/post operations that differ between creation and incremental run |
| `events_insert_overwrite` | `incrementalStrategy: "INSERT_OVERWRITE"` |
| `events_merge_predicates` | `incrementalPredicates` (the predicate names the target by the alias of the generated MERGE, `DATAFORM_DEST`) |
| `daily_revenue_mv` | a materialized view |
| `disabled_table` | `disabled: true` |
| `js_defined_table` (`.js`) | an action defined with the JavaScript API |
| `jit_event_summary` (`.js`) | a table compiled at run time (`jitCode`, just-in-time compilation): the compile result holds no query for it |

| dbt | What |
| --- | --- |
| `models/unsupported/events_insert_overwrite` | `incremental_strategy: insert_overwrite`, `partition_by` |
| `models/unsupported/events_microbatch` | `incremental_strategy: microbatch` |
| `models/unsupported/events_partitioned` | partitioned MERGE, `unique_key` as a list, `incremental_predicates`, `cluster_by`, `require_partition_filter` |
| `models/unsupported/orders_merge_columns` | `merge_update_columns`, `on_schema_change: append_new_columns`; generic data tests (`unique`, `not_null`) |
| `models/unsupported/orders_with_hooks` | `pre_hook`, `post_hook` |
| `models/unsupported/eph_recent_orders`, `orders_via_ephemeral` | an ephemeral model and its reader |
| `models/unsupported/events_protected` | `full_refresh: false`. **Not unsupported**: since the seventh directive the declaration is read (`fullRefresh: never`) and the model is a supported incremental node, delivered with a warning (`flag_dependence_not_checked` without, `flag_dependence_one_rendering` with the full-refresh compile result). It stays in this directory, and its description in `schema.yml` still says "Unsupported", because changing either would change the committed compile results |
| `models/unsupported/events_always_rebuilt` | `full_refresh: true` |
| `models/unsupported/events_protected_flag_branch` | `full_refresh: false` and a branch on `flags.FULL_REFRESH`: dbt renders the body with the flag even for such a model, so the compiled code under the flag is neither the creation nor the incremental query (seen only when the full-refresh compile result is given) |
| `models/unsupported/orders_flag_table` | a table whose query branches on `flags.FULL_REFRESH` (seen only when the full-refresh compile result is given) |
| `dbt_project.yml` (`on-run-start`, `on-run-end`) | hooks of the whole run: nodes of resource type `operation`, in no model's dependencies |
| `models/unsupported/orders_expression_key` | a `unique_key` that is an SQL expression |
| `models/unsupported/orders_string_key` | a `unique_key` written as a string (`'order_id'`) instead of a list: how NULL keys match then depends on a project flag that no artifact records |
| `models/unsupported/py_order_counts.py` | a Python model |
| `models/unsupported/schema.yml` (`unit_tests`) | unit tests with `overrides: macros: is_incremental` |
| `seeds/country_names.csv` | a seed |
| `snapshots/orders_snapshot.sql` | a snapshot |
| `tests/assert_revenue_not_negative.sql` | a singular data test |

`dbt/macros/generate_schema_name.sql` makes dbt use the configured schema name as it is
(`staging`, `mart`), so that the dataset names match the Dataform project.

## The `flowtract/` directory

Both projects contain `flowtract/` (`flowtract.toml`, `lakefile.toml`, `lean-toolchain`,
`lake-manifest.json`, `Shop/Spec.lean`, `Shop/Proofs.lean`), the recommended place for the
specification and proofs. It is a **placeholder for E3**: a hand-written model of
`mart.valid_orders` with two small propositions. It builds with `lake build`, but it is
not a verification of the compiled SQL. The directory is there so that its presence can be
checked not to change the compiled result (it does not, with the local CLIs of the
versions below; managed Dataform and dbt Cloud were not checked).

## Tool versions

Dataform CLI and Core 3.2.1 (Node.js 24.22.0); dbt-core 1.12.8 with dbt-bigquery 1.12.5
(Python 3.13.15); Lean 4.36.0 for the placeholder. Only these versions were run.

## Regenerating the artifacts

No command below needs or uses a credential. Set, for every command:

    export CLOUDSDK_CONFIG=<an empty directory>
    unset GOOGLE_APPLICATION_CREDENTIALS
    export NO_GCE_CHECK=true METADATA_SERVER_DETECTION=none
    export DBT_SEND_ANONYMOUS_USAGE_STATS=False DO_NOT_TRACK=1 PYTHONUTF8=1

Run from a path that may be published: dbt records the absolute project directory
(`root_path` of seeds in the manifest, `args.project_dir` and `args.log_path` in
`run_results.json`), and Dataform records absolute paths in the stack traces of
compilation errors.

Dataform (the CLI installs `@dataform/core` from npm into a temporary copy of the project
on every compile, so it needs the npm registry or a warm npm cache):

    cd testdata/shop/dataform
    dataform compile --json > ../artifacts/real/dataform/compile.json

dbt, without any connection (manifest only, nothing compiled):

    cd testdata/shop/dbt
    dbt parse --profiles-dir .
    # -> target/manifest.json

dbt, compiled SQL of both branches of the incremental models, against the local stand-in
for the BigQuery metadata API (`tools/bq_stub.py`; it holds no data and runs no SQL):

    STUB="python ../tools/bq_stub.py --port 19050 --datasets raw,staging,mart --schemas ../tools/stub_schemas.json"
    $STUB --state none &                                        # no table exists
    dbt compile --no-populate-cache --profiles-dir profiles-offline
    # -> target/manifest.json, target/run_results.json, target/compiled/  = artifacts/real/dbt/creation
    # stop the stub, remove target/, then:
    $STUB --state all &                                         # every table exists
    dbt compile --no-populate-cache --profiles-dir profiles-offline
    # -> artifacts/real/dbt/incremental
    # the explicit full refresh, with the stub in the same state:
    dbt compile --no-populate-cache --full-refresh --profiles-dir profiles-offline
    # -> artifacts/real/dbt/full-refresh
    # and, for the set a reader has to reject, with the stub in the same state:
    dbt compile --no-populate-cache --empty --profiles-dir profiles-offline
    # -> artifacts/real/dbt/incremental-empty-flag

`profiles-offline/profiles.yml` contains no credential: a placeholder token (dbt-bigquery
cannot build its client object without one) and an API endpoint on 127.0.0.1. Do not run
`dbt compile` with it while the stub is not running: dbt would retry the unreachable
endpoint for minutes.

Overriding the macro `is_incremental` in the project is not the way the stored sets were
made: the compile results are to be made from the unmodified project. A compile result of
a project with such a macro is read by `flowtract read` with the warning
`macro_may_replace_builtin` (the altered case `dbt/is-incremental-override/` in
`artifacts/ALTERED-CASES.md` shows it); that the update follows the standard processing
is then to be confirmed outside Flowtract.

`target/`, `logs/`, `node_modules/`, `dbt_packages/` and `.lake/` are ignored by
`.gitignore`; line endings of the sources are LF on every platform (`.gitattributes`).
