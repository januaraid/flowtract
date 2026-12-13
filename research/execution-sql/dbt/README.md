# E1.5 investigation, dbt part: which statements does dbt-bigquery really send, and can they be had before execution?

Research material, not product code. Everything here is fictional (invented tables, a handful of rows);
the project id is taken from the environment variable `FLOWTRACT_BQ_PROJECT` and appears in the
evidence as `flowtract-fixture`. A finite number of agreeing runs is never a proof.

Versions used: dbt-core 1.12.8, dbt-bigquery 1.12.5, dbt-adapters 1.25.0, dbt-common 1.39.0,
google-cloud-bigquery 3.47.2, Python 3.13, Windows. Nothing else was run.

## Contents

| Path | What |
| --- | --- |
| `probe/` | probe dbt project (17 models, 1 seed, 1 snapshot, on-run hooks, a project override of `get_merge_sql`, a custom materialization, two models whose SQL text depends on warehouse data / metadata). `profiles-template/profiles.yml` holds no real value. |
| `tools/capture_runner.py` | runs dbt through `dbtRunner(callbacks=...)` and records, in order, every `SQLQuery` event and every BigQuery REST call (method, path, JSON body; never a header). With `--standin` nothing is sent: the google client's request function is answered in-process from a declared state. |
| `tools/standin_core.py`, `tools/bq_standin.py` | the stand-in for the BigQuery REST API (declared state, no data, no SQL executed) and its HTTP front for the unmodified `dbt` CLI (profile field `api_endpoint`). |
| `tools/summarize_capture.py`, `compare_captures.py`, `compare_target_run.py`, `job_history.py` | readable list of a capture; comparison of two captures per node; `target/run` versus what was sent; BigQuery job history of one invocation. |
| `standin-states/*.json` | declared states of the stand-in: `absent`, `present`, `present-shape-added`. The column lists of created tables and all query results in them are written by hand ("invented"). |
| `evidence/real/` | real runs (ordered statements + state-changing API calls + dbt result lines), `table-contents.txt` (table contents after the steps). |
| `evidence/standin/` | the same lists from stand-in runs. |
| `evidence/compare/` | real versus stand-in, per node. |
| `evidence/target-run/` | `target/run` versus what was sent. |
| `evidence/jobs/` | `INFORMATION_SCHEMA.JOBS_BY_USER` of selected invocations (job ids replaced by numbers). |
| `evidence/COMPARISON.md` | the comparison table of the cases. |

## Commands (PowerShell; `<py>` = python of the venv with dbt, `<dbt>` = its dbt executable)

    $env:DBT_SEND_ANONYMOUS_USAGE_STATS = 'False'; $env:DO_NOT_TRACK = '1'
    cd probe

Real warehouse (needs application-default credentials, `FLOWTRACT_BQ_PROJECT`, the datasets
`probe_source` and `probe_dbt`, and a profile `shop` like `profiles-template`, target `dev`):

    # inputs: probe_source.x15dbt_src(k INT64, v STRING, w INT64, d DATE), probe_source.x15dbt_cat(c STRING)
    <py> ../tools/capture_runner.py --out <raw>/r01.jsonl -- run --profiles-dir <profiles> --target-path <out>/target --log-path <out>/logs
    <py> ../tools/summarize_capture.py <raw>/r01.jsonl > r01.txt
    <py> ../tools/compare_target_run.py <raw>/r01.jsonl <out>/target
    <py> ../tools/job_history.py <out>/target/run_results.json --capture <raw>/r01.jsonl

The dbt arguments of every real run are in the first line of each file in `evidence/real/`
(`seed`, `run`, `snapshot`, `run --select ... --vars "{shape: added}"`, `run --full-refresh --vars "{part: month}"`, ...).

Stand-in, in-process (nothing is sent; no credential; `FLOWTRACT_BQ_PROJECT=flowtract-fixture`):

    <py> ../tools/capture_runner.py --out <raw>/sim.jsonl --standin ../standin-states/present.json -- run --target standin --profiles-dir profiles-template --target-path <out>/target-sim --log-path <out>/logs-sim

Stand-in over HTTP with the unmodified CLI:

    <py> ../tools/bq_standin.py --port 19060 --state ../standin-states/present.json --record <raw>/http.jsonl     # other window
    $env:STANDIN_PORT = '19060'
    <dbt> run --target standin --profiles-dir profiles-template --target-path <out>/target-http --log-path <out>/logs-http
    <dbt> --log-format json --log-level debug run ...        # SQLQuery events as JSON lines on stdout

Comparison:

    <py> ../tools/compare_captures.py <raw>/r02.jsonl <raw>/sim.jsonl

## Limits of the prototypes

* `capture_runner.py` uses the documented `dbtRunner(callbacks=...)` for the events, and patches
  `google.cloud.bigquery._http.Connection.api_request` and `Client.load_table_from_file` for the API
  calls: internal interfaces of google-cloud-bigquery 3.47, not a supported extension point.
* The stand-in does not parse or execute SQL. It guesses the statement kind from the first keyword,
  takes the columns of created tables and all result rows from the state file, and reports 0 affected
  rows. Where the state file is wrong, dbt renders statements that a real run would never send
  (`evidence/standin/present-run-tmp-columns-undeclared.txt`).
* The HTTP front implements only what dbt 1.12.8 asked for in these runs (tables/datasets get, list,
  patch, delete; jobs insert/get; getQueryResults; resumable upload of a load job).
