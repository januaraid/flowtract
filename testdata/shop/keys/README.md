# Shop fixture for a declared primary key

`mart.customers` has one row per customer and declares the customer number as its primary key: in Dataform with
`ALTER TABLE … ADD PRIMARY KEY … NOT ENFORCED` after the table is made, in dbt with an enforced contract. BigQuery does not check
such a key, but may rely on it. So the proof of normal execution has to show that the rows satisfy it. `mart.customers_ungrouped`
is the same table made with SQL that forgot the `GROUP BY`.

`mart.last_orders` is an incremental table with the same kind of key: the customer and the number of their last order. It is merged by
its key (`uniqueKey`, `unique_key`), and the key is declared too, in Dataform when the table is made and in dbt in the enforced contract.
All cases are verified: first creation, update and full refresh. That the rows from before the run have each customer once is an assumption
that the specification states (`earlierKeyed` in `ShopKeys/LastOrders.lean`); the report lists it for confirmation outside, and the
requirement `LAST-01` shows that every run leaves the table so. `mart.last_orders_ungrouped` forgot the `GROUP BY`.

Everything is fictional and nothing was run on BigQuery.

    dataform/       the Dataform project
    dbt/            the dbt project (offline profile, as in ../dbt)
    flowtract/      the Lean project: schema, requirements, generated goals and proofs
    ../artifacts/real/keys/   the compiled artifacts of the official CLIs (PROVENANCE.md there)

| Final table | Configuration | Lean | `verify` |
| --- | --- | --- | --- |
| `mart.customers`, Dataform | `flowtract.toml` | `ShopKeys/Dataform` | 0: the key and the requirement are proved, without a premise about the values |
| `mart.customers`, dbt | `dbt.toml` | `ShopKeys/Dbt` | 0 |
| `mart.customers_ungrouped`, Dataform | `dataform_ungrouped.toml` | `ShopKeys/DataformUngrouped` | 1: a customer with two orders breaks the key, a counterexample to normal execution |
| `mart.customers_ungrouped`, dbt | `dbt_ungrouped.toml` | `ShopKeys/DbtUngrouped` | 1 |
| `mart.last_orders`, Dataform | `last_orders.toml` | `ShopKeys/LastDataform` | 0, with the assumption on the earlier rows |
| `mart.last_orders`, dbt | `last_orders_dbt.toml` | `ShopKeys/LastDbt` | 0, with the same assumption |
| `mart.last_orders_ungrouped`, Dataform | `last_orders_ungrouped.toml` | `ShopKeys/LastUngrouped` | 1: two new orders of a new customer break the key in an update |
| `mart.last_orders_ungrouped`, dbt | `last_orders_ungrouped_dbt.toml` | `ShopKeys/LastUngroupedDbt` | 1: already in the temporary table of dbt, which has the key of the contract |

The requirement of the tables without the `GROUP BY` has no evidence and is reported as not proved: it speaks only of runs in which the declared keys hold,
and what has to be repaired is the SQL.

`flowtract.toml` is the configuration the tools read; copy another over it in a copy of the project. The command, from `testdata/shop`:

    flowtract verify --project keys/flowtract --framework dataform --dialect googlesql --engine bigquery \
      --compiled artifacts/real/keys/dataform/compile.json --target flowtract-fixture.mart.customers

For dbt: `--framework dbt --compiled artifacts/real/keys/dbt/creation`, and for the incremental models also
`--compiled-incremental artifacts/real/keys/dbt/incremental --compiled-full-refresh artifacts/real/keys/dbt/full-refresh`. The `Goals.lean` are written by `flowtract instruct --task prove`;
do not edit them.
