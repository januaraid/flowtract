# Shop fixture for tables that keep a history in dbt

A small dbt project with one microbatch model and one snapshot, and for each of them a requirement
system with proofs. It is apart from `../dbt` so that the committed compile results of that project
stay as they are. Everything is fictional and nothing was run on BigQuery. The Dataform project has no
counterpart: Dataform has neither kind of table.

    dbt/            the dbt project (offline profile, as in ../dbt)
    flowtract/      the Lean project: schemas, requirements, generated goals and proofs
    ../artifacts/real/history/dbt/   the three compile results of the official CLI (PROVENANCE.md there)

| Final table | Lean | What is shown | Premises |
| --- | --- | --- | --- |
| `mart.events_microbatch` | `ShopHistory/Events` | after a run of any batch, every row of the log is a row of the source, and no event occurs twice | the event number is unique in the source; the log before the run consists of rows the source still has |
| `mart.orders_check` | `ShopHistory/Orders` | after a run, no identifier of a record occurs twice, and an order has at most one record without an end | the order number is unique and dated; the table before the run is such a history; a changed amount has a new `updated_at`; the MD5 values of the records that really occur do not collide |

Not shown: that every event of the source gets into the log. A run reads one batch, and which batches
are run is decided outside.

`flowtract.toml` is the configuration of the first table; `orders_check.toml` is that of the second.
Copy it over `flowtract.toml` in a copy of the project. The command, from `testdata/shop`:

    A=artifacts/real/history/dbt
    flowtract verify --project history/flowtract --framework dbt --dialect googlesql --engine bigquery \
      --compiled $A/creation --compiled-incremental $A/incremental --compiled-full-refresh $A/full-refresh \
      --target flowtract-fixture.mart.events_microbatch
