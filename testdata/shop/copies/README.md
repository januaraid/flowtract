# Shop fixture for `copy_partitions` of dbt

A small dbt project with four incremental models that replace partitions with copy jobs (`insert_overwrite` with
`copy_partitions: true`), one for each kind of partitioning. They are for looking at how `flowtract translate` reads the statements
Flowtract writes in place of the copy jobs. Everything is fictional and nothing was run on BigQuery. There are no requirements and
no proofs here, and nothing is a verification result.

    dbt/            the dbt project (offline profile, as in ../dbt)
    flowtract/      the Lean project: the schema of the one input table
    ../artifacts/real/copies/dbt/   the three compile results of the official CLI (PROVENANCE.md there)

| Model | Column | Partition |
| --- | --- | --- |
| `mart.sales_by_date` | `sold_on`, DATE | day |
| `mart.sales_by_month` | `sold_on`, DATE | month |
| `mart.sales_by_timestamp` | `sold_at`, TIMESTAMP | day |
| `mart.sales_by_datetime` | `sold_local`, DATETIME | day |

The command, from `testdata/shop`:

    A=artifacts/real/copies/dbt
    flowtract translate --project copies/flowtract --framework dbt --dialect googlesql --engine bigquery \
      --compiled $A/creation --compiled-incremental $A/incremental --compiled-full-refresh $A/full-refresh \
      --target flowtract-fixture.mart.sales_by_date
