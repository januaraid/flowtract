# A branch that only a full refresh takes (compile against the metadata stub only)

Not run against BigQuery. A copy of the fixture `testdata/shop/dbt` got one extra model
(`models/mart/fr_branch.sql`):

    {{ config(materialized='incremental') }}
    SELECT order_id,
    {% if flags.FULL_REFRESH %} 'full_refresh_flag' {% elif is_incremental() %} 'incremental' {% else %} 'creation' {% endif %} AS branch
    FROM {{ ref('stg_orders') }}

It was compiled with dbt-core 1.12.8 / dbt-bigquery 1.12.5 against `testdata/shop/tools/bq_stub.py`
(the stand-in of E1 that answers metadata lookups only), profile `profiles-offline`:

    dbt compile --no-populate-cache --profiles-dir profiles-offline --select fr_branch [--full-refresh]

| stub state (`--state`) | `--full-refresh` | exit | literal in the compiled SQL |
| --- | --- | --- | --- |
| none (no table exists) | no | 0 | `'creation'` |
| all (every table exists) | no | 0 | `'incremental'` |
| all | yes | 0 | `'full_refresh_flag'` |
| none | yes | 0 | `'full_refresh_flag'` |

So `dbt compile --full-refresh` yields a third SQL text for such a model. Not observed: that a
real `dbt run --full-refresh` sends this SELECT inside its CREATE statement (expected from the
way the materialization uses the compiled code, but not run). `flowtract read` of E1 refuses a
compile result made with the flag.

Later addition: the behaviour was afterwards observed on a real BigQuery, including that
`dbt run --full-refresh` sends the SELECT of `dbt compile --full-refresh` — see
`full-refresh-real/EVIDENCE.md` (a finite number of runs of the same versions, not a proof).
Since then `flowtract read` takes a compile result made with the flag through
`--compiled-full-refresh`; given as one of the other two results it is still refused.
