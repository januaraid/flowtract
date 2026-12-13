# E1.5 — Dataform: which statements reach BigQuery, and how to obtain them before execution

Research material of a feasibility investigation. Nothing here is product code, and nothing
here is a proof: it is a finite set of observed runs of one tool version.

Everything is fictional: the project id `flowtract-fixture`, the datasets `probe_source`
(inputs) and `probe_dataform` (outputs), the tables `x15df_*` and their handful of rows.
Evidence obtained from a real BigQuery project was sanitised: the project id was replaced by
`flowtract-fixture`, job ids, service-account addresses and local paths by placeholders. Sanitised
files are therefore **not** unmodified tool output.

## Versions

| | |
| --- | --- |
| @dataform/cli, @dataform/core | 3.2.1 (npm `latest` on 2026-12-13) |
| @google-cloud/bigquery (dependency of the CLI) | 9.7.1 |
| google-auth-library | 11.4.0 |
| Node.js | 24.22.0 |
| Python (tools) | 3.13 |
| BigQuery | a development project, 2026-12-13 |

Managed Dataform (Google Cloud) was not used.

## Contents

| Path | What |
| --- | --- |
| `probe/` | the fictional Dataform project (31 actions, 2 declarations): table, view, materialized view, incremental append / merge / INSERT_OVERWRITE, the four `onSchemaChange` policies, protected, pre/post operations, operations (with output, writing into another action's table, hand-written MERGE, dynamic SQL on `INFORMATION_SCHEMA`, explicit transaction), assertions, a JavaScript action, a just-in-time (JiT) action, a disabled action |
| `tools/trace_http.js` | preload hook: records every HTTP request of the unmodified CLI (never headers) |
| `tools/graph_builder.js` | prototype: the CLI's internal graph builder called with a declared warehouse state — no credentials, no network |
| `tools/bq_stub_df.py` | local stand-in for the BigQuery REST API (`BIGQUERY_EMULATOR_HOST`) |
| `tools/collect_evidence.py` | sanitises raw outputs, compares build-only / dry run / run / sent / job history |
| `tools/offline_cases.py` | reproduces the build-only statements of every case offline (graph builder and stub) |
| `tools/render_statements.py` | renders the job history (parent and child jobs) per case |
| `evidence/cases.json` | the cases and their CLI flags |
| `evidence/commands.txt` | every CLI invocation with its exit code |
| `evidence/comparison.md` | per task: build-only vs dry run vs run vs sent vs job history |
| `evidence/offline-comparison.md` | per case: graph builder and stub vs the real build-only |
| `evidence/statement-kinds.md` | statement types per case (parent and child jobs) |
| `evidence/<case>/` | `build-only.json`, `dry-run.json`, `run.json`, `requests-*.jsonl` (requests the CLI made to the BigQuery API), `jobs-history.json` (not committed), `executed-statements.md`, `graph-builder.json`, `stub-build-only.json`, `stub-requests.jsonl` |
| `evidence/contents/` | table contents after each case |
| `evidence/table-metadata/` | description, labels, schema of some tables (from `bq show`) |
| `evidence/stub/` | runs against the stub only: a full `run` with the output dataset missing, and the effect of selection / naming options |

## Commands

`<cli>` = `node <path>/node_modules/@dataform/cli/bundle.js`; all commands in `probe/`.
`<cred>` = a Dataform credentials file (`{"projectId": ..., "location": "US"}`, application-default
credentials); the real project id is given only on the command line.

Compile (no credentials):

    <cli> compile --json [--vars=shape=add,postfail=0]

Per case, with the flags of `evidence/cases.json` (`<flags>`, plus `--vars=...` where given):

    node -r tools/trace_http.js <cli> run --build-only --json <flags> --credentials <cred> --default-database $FLOWTRACT_BQ_PROJECT --default-location US
    node -r tools/trace_http.js <cli> run --dry-run   --json <flags> ...
    node -r tools/trace_http.js <cli> run             --json <flags> ... --job-labels x15case=<case>

(`X15_TRACE=<file>` names the request log of `trace_http.js`.) Job history, after the runs:

    SELECT job_id, parent_job_id, FORMAT_TIMESTAMP('%FT%H:%M:%E3SZ', creation_time) AS created, ...,
           job_type, statement_type, priority, state, error_result.message AS error,
           TO_JSON_STRING(destination_table) AS destination_table, TO_JSON_STRING(dml_statistics) AS dml_statistics,
           TO_JSON_STRING(labels) AS labels, total_bytes_billed, transaction_id, query
    FROM `region-us`.INFORMATION_SCHEMA.JOBS_BY_USER
    WHERE creation_time > ... AND (job_id LIKE 'dataform-%' OR parent_job_id LIKE 'dataform-%')

Evidence and comparison (the real project id only through the environment):

    python tools/collect_evidence.py --raw <raw dir> --out evidence --jobs <jobs.json> --cases evidence/cases.json
    python tools/render_statements.py --evidence evidence

Offline reproduction — no credentials, nothing leaves the machine:

    # internal graph builder with a declared state
    node tools/graph_builder.js --bundle <path>/@dataform/cli/bundle.js --compiled compile.json --state state.json [--full-refresh] [--actions ...]

    # unmodified CLI against the stub
    python tools/bq_stub_df.py --port 19060 --state state.json --log requests.jsonl [--jobs accept]
    BIGQUERY_EMULATOR_HOST=http://127.0.0.1:19060 METADATA_SERVER_DETECTION=none \
      <cli> run --build-only --json --credentials placeholder-credentials.json     # {"projectId": "flowtract-fixture", "location": "US"}

    # all cases, compared with the recorded real build-only output
    python tools/offline_cases.py --bundle <path>/@dataform/cli/bundle.js --probe probe --evidence evidence --work <scratch dir>

## Data used

Source `probe_source.x15df_src (k INT64, v STRING, w INT64)`:
S1 = (1,a,10),(2,b,20); S2 = (2,B,21),(3,c,30),(NULL,n,1); later (2,x,1),(2,y,2); (7,g,70); (7,g,70),(8,neg,-1).
`probe_source.x15df_ev (id INT64, d DATE, v STRING)`: (1,2026-01-01,a),(2,2026-01-02,b), then
(3,2026-01-02,c),(4,2026-01-03,d),(5,NULL,nulldate). Before case `a_absent`: `x15df_swap_t` and
`x15df_swap_i` existed as views, `x15df_swap_v` as a table. All objects were dropped afterwards.

## Not committed

`jobs-history.json`, `requests-dry-run.jsonl`, `graph-builder.json` and `stub-build-only.json` of
each case are written by the tools but were not committed; dataset names, times and byte counts
in the committed files were replaced or removed (see `../README.md` and
`../tools/sanitize_evidence.py`). `tools/render_statements.py` needs `jobs-history.json` and so
cannot be re-run on the committed evidence; its output `executed-statements.md` is committed.
`tools/offline_cases.py` assumes the fictional dataset names `probe_dataform` / `probe_source`.

## Known artefacts of this material

* Between cases the probe project changed twice: `x15df_jit` got `dependencies: ["x15df_src"]` after
  `a_absent` (without it just-in-time compilation fails), and `x15df_after_assert` was added before
  `j_assert`. During `j_assert` that file began with a byte-order mark (an editing mistake, fixed
  before `k_after`): the one `DIFF` of `offline-comparison.md` is that character.
* `evidence/<case>/jobs-history.json` holds the jobs whose id starts with `dataform-` and their
  child jobs. The query a JiT action runs is submitted through `jobs.query` with another id prefix
  and is visible in `requests-run.jsonl` (`POST .../queries`), not in that file.
