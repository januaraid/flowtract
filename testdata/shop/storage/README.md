# Shop fixture for what BigQuery keeps of a table

A small Dataform project whose tables read the metadata of BigQuery, a table as it was at an earlier time, and a table whose old partitions
expire. For four of them there is a requirement system with proofs. Everything is fictional and nothing was run on BigQuery.

    dataform/            the Dataform project
    flowtract/           the Lean project: schemas, requirements, generated goals and proofs
    ../artifacts/real/storage/dataform/compile.json   the compile result of the official CLI (PROVENANCE.md there)

| Final table | Lean | What is shown | What the premises say |
| --- | --- | --- | --- |
| `mart.base_tables` | `ShopStorage/Tables` | every row is the name and the creation time of a table that `INFORMATION_SCHEMA.TABLES` lists | the declared columns of the view |
| `mart.orders_yesterday` | `ShopStorage/Yesterday` | the output is the orders of the earlier time, row by row | the declared columns of `raw.orders@past`, which are those of `raw.orders` |
| `mart.recent_order_ids` | `ShopStorage/Recent` | every order of the day of the run, of the 28 days before it (29 days) and of later days up to 2159-12-31 is in the output, although `mart.orders_30d` on the way loses its days after 30 days | the declared columns |
| `mart.order_log` | `ShopStorage/Log` | after every run (creation, update, full refresh) the orders of the day of the run and of the day before are in the log, which reads `mart.orders_30d` | the declared columns |

Not shown: which orders older than that are still there (nobody knows when BigQuery deletes an expired partition), and that an order is in the
log only once (two runs on one day append it twice). The report lists what has to be confirmed outside.

`flowtract.toml` is the configuration of the first table; `yesterday.toml`, `recent.toml` and `log.toml` are those of the others. Copy one over
`flowtract.toml` in a copy of the project. The command, from `testdata/shop`:

    flowtract verify --project storage/flowtract --framework dataform --dialect googlesql --engine bigquery \
      --compiled artifacts/real/storage/dataform/compile.json --target flowtract-fixture.mart.base_tables
