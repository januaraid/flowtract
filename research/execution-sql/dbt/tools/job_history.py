#!/usr/bin/env python3
"""After a run: what does BigQuery's job history say about one dbt invocation?

  python job_history.py <run_results.json of the invocation> [--capture capture.jsonl]

Reads INFORMATION_SCHEMA.JOBS_BY_USER (region-us) for the jobs labelled with the invocation id
(dbt-bigquery sets the job label dbt_invocation_id) and their script child jobs. Needs
application-default credentials and FLOWTRACT_BQ_PROJECT. Output is sanitised: job ids are
replaced by running numbers, the project id by flowtract-fixture.
With --capture: checks that every statement of the capture (SQLQuery events) has a job with
the same query text, and lists the API calls of the capture that have no job.
"""
import json
import os
import re
import sys

from google.cloud import bigquery

SQL = """
WITH top AS (
  SELECT * FROM `region-us`.INFORMATION_SCHEMA.JOBS_BY_USER
  WHERE creation_time > TIMESTAMP_SUB(CURRENT_TIMESTAMP(), INTERVAL 1 DAY)
    AND EXISTS (SELECT 1 FROM UNNEST(labels) l WHERE l.key = 'dbt_invocation_id' AND l.value = @inv)
), kids AS (
  SELECT j.* FROM `region-us`.INFORMATION_SCHEMA.JOBS_BY_USER j
  WHERE creation_time > TIMESTAMP_SUB(CURRENT_TIMESTAMP(), INTERVAL 1 DAY)
    AND parent_job_id IN (SELECT job_id FROM top)
    AND job_id NOT IN (SELECT job_id FROM top)   -- child jobs inherit the labels of the script
)
SELECT job_id, parent_job_id, job_type, statement_type, state, error_result.reason AS err,
       destination_table.dataset_id AS dds, destination_table.table_id AS dtab,
       ARRAY(SELECT key FROM UNNEST(labels)) AS label_keys,
       TO_JSON_STRING(dml_statistics) AS dml, total_bytes_billed, query, creation_time
FROM (SELECT * FROM top UNION ALL SELECT * FROM kids)
ORDER BY creation_time, job_id
"""


def norm(s):
    s = re.sub(r"^\s*/\*.*?\*/\s*", "", s or "", count=1, flags=re.S)
    s = re.sub(r"__dbt_tmp\d+", "__dbt_tmp<N>", s)
    return re.sub(r"\s+", " ", s).strip()


def main():
    project = os.environ["FLOWTRACT_BQ_PROJECT"]
    inv = json.load(open(sys.argv[1], encoding="utf-8"))["metadata"]["invocation_id"]
    client = bigquery.Client(project=project)
    cfg = bigquery.QueryJobConfig(
        maximum_bytes_billed=100 * 1024 * 1024,
        query_parameters=[bigquery.ScalarQueryParameter("inv", "STRING", inv)])
    rows = list(client.query(SQL, job_config=cfg).result())
    num = {r.job_id: i + 1 for i, r in enumerate(rows)}
    print("| # | parent | job_type | statement_type | state | destination | dml_statistics | labels | bytes billed | query (start) |")
    print("| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |")
    texts = []
    for r in rows:
        q = norm(r.query).replace(project, "flowtract-fixture")
        texts.append(q)
        dest = f"{r.dds}.{r.dtab}" if r.dtab else ""
        dest = re.sub(r"^_[0-9a-f]{40}\.anon.*", "(anonymous result table)", dest)
        dest = re.sub(r"__dbt_tmp\d+", "__dbt_tmp<N>", dest)
        print(f"| {num[r.job_id]} | {num.get(r.parent_job_id, '')} | {r.job_type} | {r.statement_type} | "
              f"{r.state}{' ' + r.err if r.err else ''} | {dest} | {r.dml if r.dml != 'null' else ''} | "
              f"{','.join(sorted(r.label_keys))} | {r.total_bytes_billed} | {q[:70].replace('|', '/')} |")
    print(f"\n{len(rows)} jobs ({sum(1 for r in rows if r.parent_job_id)} script child jobs)")
    if "--capture" in sys.argv:
        cap = sys.argv[sys.argv.index("--capture") + 1]
        sent, apis = [], []
        for line in open(cap, encoding="utf-8"):
            r = json.loads(line)
            if r["kind"] == "event" and r["name"] == "SQLQuery":
                sent.append(norm(r["sql"]))
            if r["kind"] == "api" and r["method"] != "GET":
                conf = (r.get("body") or {}).get("configuration", {}) if isinstance(r.get("body"), dict) else {}
                if "query" not in conf:
                    apis.append(r["method"] + " " + re.sub(r"__dbt_tmp\d+", "__dbt_tmp<N>", r["path"]))
        top = [t for t, r in zip(texts, rows) if not r.parent_job_id]
        missing = [s for s in sent if s not in top]
        print(f"statements in the capture: {len(sent)}; top-level jobs in the history: {len(top)}; "
              f"statements of the capture without a job of equal text: {len(missing)}")
        for s in missing:
            print("  no job for:", s[:100])
        print(f"state-changing API calls of the capture that are not query jobs ({len(apis)}) - "
              f"none of them appears in the job history unless it is a load/copy job:")
        for a in apis:
            print("  ", a)


if __name__ == "__main__":
    main()
