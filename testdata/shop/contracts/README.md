# Shop fixture for external contracts

Three final tables that call a model of BigQuery ML, once as a Dataform project and once as a dbt
project with the same SQL. Flowtract does not know what a model computes. What a proof may use is
the **contract** the Lean project declares, and nothing else. Everything is fictional; no model
exists and nothing was run on BigQuery. That the contracts here say what the real functions do was
not checked against them; they are examples of the form, written by the implementer.

    dataform/       the Dataform project
    dbt/            the dbt project (offline profile, as in ../dbt)
    flowtract/      the Lean project: schemas and contracts (Contracts/Inputs.lean) and, per final
                    table, requirements, generated goals and proofs
    ../artifacts/real/contracts/   the compiled artifacts of the official CLIs (PROVENANCE.md there)

| Final table | Function | The contract | What `flowtract verify` answers |
| --- | --- | --- | --- |
| `mart.churn_scores` | `ML.PREDICT` | one row per input row, never fails; nothing about the score | 0: every customer is there once, and the run succeeds |
| `mart.review_embeddings` | `ML.GENERATE_EMBEDDING` | one row per input row, no NULL element in the embedding, may fail only when the text is NULL | 0: the SQL replaces a NULL text (`IFNULL`), so no failure is possible |
| `mart.review_replies` | `ML.GENERATE_TEXT` | one row per input row; may fail at any time; nothing about the reply | 1: two confirmed counterexamples, a missing reply and a failing run |

The third result is the right one: neither normal execution nor "every row has a reply" follows from
what is known about the function. Making the contract stronger until a proof passes would hide that.

`flowtract.toml` names one constant for the evidence, so there is one configuration per final table:
`flowtract.toml` (`churn_scores`), `review_embeddings.toml` and `review_replies.toml`. Copy the one
you need over `flowtract.toml` in a copy of the project. The command, from `testdata/shop`:

    flowtract verify --project contracts/flowtract --framework dataform --dialect googlesql --engine bigquery \
      --compiled artifacts/real/contracts/dataform/compile.json --target flowtract-fixture.mart.churn_scores

For dbt: `--framework dbt --compiled artifacts/real/contracts/dbt/creation`.

## One example per form

`flowtract/Contracts/Examples.lean` has one small contract for each form a contract can have, with what the documentation of
the function says and what it leaves open: a function of BigQuery without a meaning in Flowtract (`CONTAINS_SUBSTR`), one
with named arguments (`AI.GENERATE`), a function of the user, an aggregate function (`ST_CENTROID_AGG`), a table function
without a table (`ML.FORECAST`) and one over two (`VECTOR_SEARCH`). No final table of the fixture calls them, and they are not
in the list the project declares (`Contracts.contracts`).
