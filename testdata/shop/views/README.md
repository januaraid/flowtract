# Shop fixture for a logical view as the final table

`mart.customer_coupons` is a logical view over the table `mart.customers`. Its column `coupon_ids` is
`CAST(NULL AS ARRAY<INT64>)`. A table would store an empty array there; a view stores nothing, so another statement that
reads it gets NULL. Everything is fictional and nothing was run on BigQuery.

    dataform/       the Dataform project
    flowtract/      the Lean project: schema, requirement, generated goals, proofs
    ../artifacts/real/views/   the compiled artifact of the official CLI (PROVENANCE.md there)

The requirement says what is true: the array is NULL in every row. The opposite statement ("the array is not NULL") cannot
be proved, and a counterexample with one customer shows it.
