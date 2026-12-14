#!/usr/bin/env python3
"""BigQuery side of the E3 comparison: run the statements of cases/cases.json on real BigQuery.

usage: python bq_run.py setup|cases|views|teardown <bigquery-e3 dir> <state file> [<pass name>]

A development-time check. The product never connects to BigQuery; nothing here is product code.
Same pattern as ../../bigquery-e2/tools/bq_compare.py.

Environment (nothing about the real environment is written into the results):
  FLOWTRACT_BQ_PROJECT   project that runs the jobs and holds the objects
  FLOWTRACT_BQ_DATASET   one existing dataset in which the objects are created
  FLOWTRACT_BQ_PREFIX    prefix of every object this script creates (for example e3cmp_)
  FLOWTRACT_BQ_LOCATION  optional, default US
Credentials: application-default credentials, as the environment provides them.

Name mapping (mechanical, both directions):
  flowtract-fixture.ft_e3.<name>   <->   <project>.<dataset>.<prefix><name>

<state file> lists every table and view this script may have created; `teardown` drops exactly those and checks
that no object with the prefix is left. Keep it outside anything that is published.

`cases` writes results/bigquery-<pass name>.json, `views` writes results/bigquery-views.json: fictional names
restored; no job ids, times, byte counts, cost, positions or locations. Job counts and billed bytes go to
stdout only. Every job has maximum_bytes_billed = 100 MiB and does not use the query cache.
"""
import concurrent.futures
import json
import os
import re
import sys
import threading

from google.cloud import bigquery

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "corpus", "tools"))
from sanitize_reference import clean  # noqa: E402

FIX = "flowtract-fixture.ft_e3."
PROJECT = os.environ["FLOWTRACT_BQ_PROJECT"]
DATASET = os.environ["FLOWTRACT_BQ_DATASET"]
PREFIX = os.environ["FLOWTRACT_BQ_PREFIX"]
LOCATION = os.environ.get("FLOWTRACT_BQ_LOCATION", "US")
MAX_BILLED = 100 * 1024 * 1024
WORKERS = 8
_JOB = re.compile(r"\b(bqjob_[A-Za-z0-9_]+|job_[A-Za-z0-9_\-]{10,}|[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12})\b")
_lock = threading.Lock()
STATS = {"executed": 0, "billed": 0, "processed": 0}


def to_real(sql):
    return sql.replace(FIX, "%s.%s.%s" % (PROJECT, DATASET, PREFIX))


def to_fictional(text):
    text = text.replace("%s.%s.%s" % (PROJECT, DATASET, PREFIX), FIX)
    text = text.replace("%s:%s.%s" % (PROJECT, DATASET, PREFIX), FIX)
    text = text.replace(PREFIX, "").replace(PROJECT, "flowtract-fixture").replace(DATASET, "ft_e3")
    return clean(_JOB.sub("<job>", text))


class State:
    def __init__(self, path):
        self.path = path
        self.items = json.load(open(path)) if os.path.exists(path) else []

    def add(self, name):
        with _lock:
            if name not in self.items:
                self.items.append(name)
                with open(self.path, "w") as f:
                    json.dump(self.items, f)


def execute(client, sql, want_rows):
    cfg = bigquery.QueryJobConfig(use_query_cache=False, maximum_bytes_billed=MAX_BILLED)
    try:
        job = client.query(to_real(sql), job_config=cfg, location=LOCATION)
        it = job.result()
        out = {"outcome": "success"}
        if want_rows:
            rows = [list(r.values()) for r in it]
            rows.sort(key=lambda r: json.dumps(r))
            out["rows"] = rows
    except Exception as e:  # the error of the job is the observation
        errs = getattr(e, "errors", None) or [{}]
        out = {"outcome": "failure", "reason": errs[0].get("reason"),
               "message": to_fictional(errs[0].get("message") or str(e))}
        job = getattr(e, "query_job", None)
    with _lock:
        STATS["executed"] += 1
        if job is not None:
            try:
                STATS["billed"] += job.total_bytes_billed or 0
                STATS["processed"] += job.total_bytes_processed or 0
            except Exception:
                pass
    return out


def literal(v, typ):
    if v is None:
        return "CAST(NULL AS %s)" % typ
    if isinstance(v, bool):
        return "TRUE" if v else "FALSE"
    return "CAST(%d AS INT64)" % v if v >= 0 else "(-9223372036854775807 - 1)" if v == -2 ** 63 else "(%d)" % v


def setup(client, doc, state):
    cols = doc["columns"]
    for name, rows in doc["tables"].items():
        state.add(name)
        sel = " UNION ALL ".join("SELECT " + ", ".join("%s AS %s" % (literal(r[c], t), c) for c, t in cols) for r in rows)
        r = execute(client, "CREATE OR REPLACE TABLE `%s%s` AS %s" % (FIX, name, sel), False)
        if r["outcome"] != "success":
            raise SystemExit("setup failed for %s: %s" % (name, r))
        got = execute(client, "SELECT COUNT(*) FROM `%s%s`" % (FIX, name), True)
        assert got["rows"] == [[len(rows)]], (name, got)


def run_cases(client, doc, state):
    def one(c):
        steps = []
        for s in c["steps"]:
            if s.get("creates"):
                state.add(s["creates"])
            steps.append(execute(client, s["sql"], bool(s.get("rows"))))
            if steps[-1]["outcome"] != "success":
                break
        return {"id": c["id"], "steps": steps}
    with concurrent.futures.ThreadPoolExecutor(WORKERS) as ex:
        return list(ex.map(one, doc["cases"]))


def run_views(client, doc, state):
    out = []
    for v in doc["views"]:
        if v["creates"]:
            state.add(v["creates"].split(":")[1])
        r = execute(client, v["sql"], not v["creates"])
        r["id"] = v["id"]
        out.append(r)
    return out


def teardown(client, state):
    for name in state.items:
        client.delete_table("%s.%s.%s%s" % (PROJECT, DATASET, PREFIX, name), not_found_ok=True)
    left = [t.table_id for t in client.list_tables("%s.%s" % (PROJECT, DATASET)) if t.table_id.startswith(PREFIX)]
    print("dropped %d names; objects with the prefix left: %d" % (len(state.items), len(left)))
    if left:
        raise SystemExit("left over: %r" % left)
    os.remove(state.path)


def store(directory, name, out):
    text = json.dumps(out, indent=1, ensure_ascii=False) + "\n"
    for bad in (PROJECT + ".", PROJECT + ":", DATASET, PREFIX, "bqjob_"):
        if bad in text:
            raise SystemExit("result still contains an environment-specific string; nothing written")
    os.makedirs(os.path.join(directory, "results"), exist_ok=True)
    with open(os.path.join(directory, "results", name), "w", encoding="utf-8", newline="\n") as f:
        f.write(text)


def main():
    cmd, directory, state_path = sys.argv[1:4]
    client = bigquery.Client(project=PROJECT, location=LOCATION)
    state = State(state_path)
    doc = json.load(open(os.path.join(directory, "cases", "cases.json"), encoding="utf-8"))
    if cmd == "setup":
        setup(client, doc, state)
    elif cmd == "cases":
        store(directory, "bigquery-%s.json" % sys.argv[4], run_cases(client, doc, state))
    elif cmd == "views":
        store(directory, "bigquery-views.json", run_views(client, doc, state))
    elif cmd == "teardown":
        teardown(client, state)
    else:
        raise SystemExit(__doc__)
    print("jobs executed: %(executed)d, bytes processed: %(processed)d, bytes billed: %(billed)d" % STATS)


if __name__ == "__main__":
    main()
