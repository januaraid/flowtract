# Shared SQL corpus for the comparison of GoogleSQL parsers / analyzers

Everything here is fictional: the project id `flowtract-fixture`, the datasets `raw`,
`staging`, `mart` (the names of the fixture project `testdata/shop`) and `lib` (functions),
the tables and the sample rows. No real data.

    schema.json          catalog every tool is given (tables, columns, types, one persistent UDF, sample rows)
    cases/NNN_name.sql   one case per file (UTF-8, LF). A case is one statement, or a short script
                         (CREATE TEMP FUNCTION ...; SELECT ..., and one scripting case)
    cases.json           the list of cases with the expectation written before any tool was run
    tools/               build_corpus.py + corpus_cases.py: regenerate all of the above (deterministic)
    bigquery/            what BigQuery answered (results.json), added by the reference run
                         (positions and the dataset location removed from the messages by
                         tools/sanitize_reference.py)

## schema.json

    { "project": "flowtract-fixture",
      "tables": [ { "dataset", "name", "kind": "table" | "view",
                    "columns": [ { "name", "type", "mode" } ],
                    "partitioning"?: "ingestion_time_day", "pseudo_columns"?: [...],
                    "wildcard_family"?: "events_" } ],
      "functions": [ { "dataset", "name", "language": "SQL", "arguments": [ { "name", "type" } ],
                       "returns", "body" } ],
      "sample_rows": { "<dataset>.<table>": [ [values in column order] ] } }

* `type` is the GoogleSQL type as text (`INT64`, `STRING`, `BOOL`, `FLOAT64`, `NUMERIC`, `DATE`,
  `TIMESTAMP`, `JSON`, `ARRAY<STRING>`, `STRUCT<w INT64, h INT64>`). `mode` is `NULLABLE`,
  `REQUIRED` or `REPEATED` (BigQuery's column modes; an ARRAY column is `REPEATED` and also
  carries `element_type`; a STRUCT column also carries `fields`).
* The full name of a table is `flowtract-fixture.<dataset>.<name>`. There is no default
  dataset: an unqualified table name is not resolvable (case `name_unqualified_table_error`).
* `kind: "view"`: the fixture defines these as views; for name resolution and typing they are
  tables with the listed columns.
* `raw.page_views` is partitioned by ingestion time (pseudo-columns `_PARTITIONTIME`,
  `_PARTITIONDATE`). `raw.events_20260101` / `raw.events_20260102` form a wildcard family
  (`raw.events_*`, pseudo-column `_TABLE_SUFFIX`).
* `sample_rows` exist for the four tables that the cases marked `run_for_values` read. Tables
  without sample rows are empty.

## cases.json

One object per case:

    id, file            "017", "cases/017_null_is_null.sql"
    category            select, where, alias, null, cast, coercion, case, join, aggregate, cte, subquery,
                        window, insert, dml, merge, bigquery, udf, syntax_error, semantic_error,
                        fixture_dataform, fixture_dbt
    tests               what the case is about
    expected            accept | syntax_error | semantic_error   -- the author's expectation from the
                        documentation, written BEFORE running anything; it is not the reference.
                        The reference is bigquery/results.json.
    expected_columns    for accepted queries: [{name, type}] "expected from docs", or null where the
                        author did not predict; a single type may be null for the same reason
    note                remarks, expected values of the cases that are run
    parameters          query parameters the case needs (name, type, value)
    run_for_values      true: the case is also executed on BigQuery (NULL / coercion results)

"accept" means: the analysis (parse + name resolution + typing) succeeds. Some accepted cases
fail when executed (overflow, bad cast); their note says so.

The cases `fx_dataform_*` and `fx_dbt_*` are the compiled SQL of the fixture project as the
artifacts in `testdata/shop/artifacts/real` have it (Dataform: `query` / `incrementalQuery` of
`compile.json`; dbt: the files under `compiled/` of the creation and of the incremental
compile), only surrounding blank lines removed. Two Dataform queries read a script variable
that a pre-operation declares (`watermark`, `cutoff`); alone they are expected to be rejected.

Category `syntax_error` contains one control case that must be accepted (`syntax_hash_comment_ok`).

## Regenerating

    python tools/build_corpus.py <this directory> <path of testdata/shop>
