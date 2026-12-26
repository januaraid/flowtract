# Shop fixture for an input that two statements read

`mart.customers` and `mart.sales` both read `raw.orders`, and `mart.sales` also reads `mart.customers`. Orders are written
while the pipeline runs, so the two statements may find different orders. The same project as a Dataform and as a dbt
project. Everything is fictional and nothing was run on BigQuery.

    dataform/       the Dataform project
    dbt/            the dbt project (offline profile, as in ../dbt)
    flowtract/      the Lean project: schema and requirements
    ../artifacts/real/readings/   the compiled artifacts of the official CLIs (PROVENANCE.md there)

| Condition | The name it writes | Why |
| --- | --- | --- |
| the order number is not NULL | none | it holds whichever reading is meant |
| the amount is positive | none | it holds whichever reading is meant |
| the amounts add up to those of the valid orders | `raw.orders@mart.sales` | it depends on the reading |
| the old orders of the final table have the number and the amount they have in `raw.orders` | `raw.orders` | under the premise that old orders do not change any more, it holds whichever reading is meant |
| every customer is in `mart.customers` | no proposition yet | false if an order arrives between the two statements; whether `raw.orders` may be assumed unchanged is a question to the business |

The first four are proved without a premise that the whole of `raw.orders` stays unchanged (`ShopReadings/Proofs.lean`), and so is normal execution.
`raw.orders` alone has the content of one of the two readings, and nothing says of which: what is proved of it holds for either. The last condition is
reported as not formalized.

`ShopReadings/Goals.lean` is written by `flowtract instruct --task prove`; do not edit it.
