# Execution-SQL investigation (E1.5) — research material

Prototypes and sanitised evidence of the investigation recorded in
`docs/execution-sql-investigation.md`: which statements Dataform and dbt actually send to
BigQuery, and how they can be obtained before execution.

**This is not product code.** No product crate, no Lean definition and no check script of this
repository refers to this directory. Nothing here is a proof: it is a finite number of observed
runs of exactly the tool versions named in the two `README.md` files.

* `dataform/` — probe project, tools and evidence for Dataform CLI/Core 3.2.1.
* `dbt/` — probe project, tools and evidence for dbt-core 1.12.8 with dbt-bigquery 1.12.5.
  `dbt/evidence/full-refresh-real/` is a later addition (seventh owner directive): incremental
  models whose body depends on the full-refresh request, observed on a real BigQuery; it was
  sanitised by hand in the same way and has its own probe project.

## What was done to the evidence before it was committed

The runs were made in a private development environment. Nothing specific to that environment
is in this directory:

* the project id is the fictional `flowtract-fixture`; the dataset names `probe_source`,
  `probe_dataform`, `probe_dbt`, `probe_test` are fictional replacements; job ids, account
  names, request ids and local paths are placeholders;
* times, processed and billed bytes were removed (`<removed>`, `<time>`);
* the raw job-history records (`jobs-history.json`), the dry-run request logs and the per-case
  copies of the offline build output (`graph-builder.json`, `stub-build-only.json`) were not
  committed; their content is summarised in `executed-statements.md`, `comparison.md` and
  `offline-comparison.md`. The tools still describe and write those files when they are run.

This last step is `tools/sanitize_evidence.py`; the per-framework tools alone do not do it, so
output of a new run must be passed through it (and read) before it is shared.

The evidence files are therefore **not** unmodified tool output. To repeat the runs, use your
own project and datasets: the project id is taken from the environment variable
`FLOWTRACT_BQ_PROJECT`, and the dataset names in the probe projects have to be replaced by
datasets you may write to.
