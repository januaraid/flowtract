#!/usr/bin/env python3
"""BigQuery side of the comparison: what real BigQuery does with the statements of cases/*.json.

usage: python bq_compare.py setup|analyzer|semantics|dml|teardown <bigquery-e2 dir> <state file>

A development-time check. The product never connects to BigQuery; nothing here is product code.
The pattern is the one of ../../corpus/tools/bq_reference.py (same environment variables, same mechanical
renaming of the fictional names, same rules for what is stored).

Environment (nothing about the real environment is written into the results):
  FLOWTRACT_BQ_PROJECT   project that runs the jobs and holds the objects
  FLOWTRACT_BQ_DATASET   one existing dataset in which the tables are created
  FLOWTRACT_BQ_PREFIX    prefix of every table this script creates (for example e2cmp_)
  FLOWTRACT_BQ_LOCATION  optional, default US
Credentials: application-default credentials, as the environment provides them.

Name mapping (mechanical, both directions):
  flowtract-fixture.<ds>.<name>   <->   <project>.<dataset>.<prefix><ds>__<name>

<state file> lists every table this script may have created; `teardown` drops exactly those and checks that
no table with the prefix is left. Keep it outside anything that is published.

The commands write <dir>/results/bigquery/<group>.json with the fictional names restored and without job ids,
times, byte counts, cost, positions or locations. Job counts and billed bytes go to stdout only.

Every job that is not a dry run has maximum_bytes_billed = 100 MiB. Statements without a table are executed
(they process no bytes); statements over tables are executed only where a case asks for the rows.
"""
import concurrent.futures
import datetime
import decimal
import json
import os
import re
import sys
import threading

from google.cloud import bigquery
from google.api_core import exceptions as gexc

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "corpus", "tools"))
from sanitize_reference import clean  # noqa: E402  (removes "at [line:column]" and "in location XX")

FIX = "flowtract-fixture"
DATASETS = ("raw", "e2", "out", "dml")
PROJECT = os.environ["FLOWTRACT_BQ_PROJECT"]
DATASET = os.environ["FLOWTRACT_BQ_DATASET"]
PREFIX = os.environ["FLOWTRACT_BQ_PREFIX"]
LOCATION = os.environ.get("FLOWTRACT_BQ_LOCATION", "US")
MAX_BILLED = 100 * 1024 * 1024
WORKERS = 8

_FWD = re.compile(r"(`?)" + re.escape(FIX) + r"(`?)\.(`?)(" + "|".join(DATASETS) + r")(`?)\.(`?)([A-Za-z0-9_]+)(`?)")
_BACK = re.compile(re.escape(PROJECT) + r"(`?)([.:])(`?)" + re.escape(DATASET) + r"(`?)\.(`?)" + re.escape(PREFIX)
                   + r"(" + "|".join(DATASETS) + r")__")
_JOB = re.compile(r"\b(bqjob_[A-Za-z0-9_]+|job_[A-Za-z0-9_\-]{10,}|[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12})\b")

_lock = threading.Lock()
STATS = {"dry": 0, "executed": 0, "billed": 0}


def to_real(sql):
    def rep(m):
        q1, q2, q3, ds, q4, q5, name, q6 = m.groups()
        return "%s%s%s.%s%s%s.%s%s%s__%s%s" % (q1, PROJECT, q2, q3, DATASET, q4, q5, PREFIX, ds, name, q6)
    return _FWD.sub(rep, sql)


def to_fictional(text):
    if text is None:
        return None
    text = _BACK.sub(lambda m: "%s%s%s%s%s%s.%s" % (FIX, m.group(1), m.group(2), m.group(3), m.group(6), m.group(4), m.group(5)), text)
    text = re.sub(re.escape(PREFIX) + r"(" + "|".join(DATASETS) + r")__", lambda m: m.group(1) + ".", text)
    text = text.replace(PROJECT, FIX).replace(DATASET, "<dataset>")
    text = _JOB.sub("<job>", text)
    return clean(text)


def real_id(full):
    """flowtract-fixture.<ds>.<name> -> the table id inside the dataset."""
    _, ds, name = full.split(".")
    return "%s%s__%s" % (PREFIX, ds, name)


def real_ref(full):
    return "`%s.%s.%s`" % (PROJECT, DATASET, real_id(full))


def type_text(f):
    base = {"INTEGER": "INT64", "FLOAT": "FLOAT64", "BOOLEAN": "BOOL"}.get(f.field_type, f.field_type)
    if base in ("RECORD", "STRUCT"):
        base = "STRUCT<" + ", ".join("%s %s" % (s.name, type_text(s)) for s in f.fields) + ">"
    return "ARRAY<%s>" % base if f.mode == "REPEATED" else base


def schema_json(schema):
    return [{"name": to_fictional(f.name), "type": type_text(f), "mode": f.mode} for f in schema]


def error_json(e):
    errs = getattr(e, "errors", None) or [{}]
    msg = to_fictional(errs[0].get("message") or str(e))
    return {"reason": errs[0].get("reason"), "message": msg}


def cell(v):
    if v is None or isinstance(v, (bool, int, str)):
        return v
    if isinstance(v, float):
        return repr(v)
    if isinstance(v, datetime.datetime):
        if v.tzinfo is not None:
            v = v.astimezone(datetime.timezone.utc).replace(tzinfo=None)
            return v.isoformat(sep=" ", timespec="microseconds") + "+00"
        return v.isoformat(sep=" ", timespec="microseconds")
    if isinstance(v, decimal.Decimal):
        return str(v)
    if isinstance(v, bytes):
        return {"bytes": v.hex()}
    if isinstance(v, (list, tuple)):
        return [cell(x) for x in v]
    if isinstance(v, dict):
        return {k: cell(x) for k, x in v.items()}
    return str(v)


def count(job=None, dry=False):
    with _lock:
        if dry:
            STATS["dry"] += 1
        else:
            STATS["executed"] += 1
            STATS["billed"] += (job.total_bytes_billed or 0) if job is not None else 0


def dry_run(client, sql):
    try:
        job = client.query(sql, job_config=bigquery.QueryJobConfig(dry_run=True, use_query_cache=False))
        count(dry=True)
        return {"verdict": "accept", "statement_type": job.statement_type,
                "schema": schema_json(job.schema) if job.schema else None}
    except gexc.GoogleAPICallError as e:
        count(dry=True)
        return {"verdict": "reject", "error": error_json(e)}


def execute(client, sql, want_rows=True):
    """Runs the statement. Returns (result json, job or None)."""
    job = None
    try:
        job = client.query(sql, job_config=bigquery.QueryJobConfig(use_query_cache=False, maximum_bytes_billed=MAX_BILLED))
        rows = job.result()
        count(job)
        if not want_rows or job.statement_type != "SELECT":
            return {"outcome": "done", "statement_type": job.statement_type}
        cols = list(range(len(rows.schema)))
        data = sorted(([cell(row[k]) for k in cols] for row in rows), key=lambda x: json.dumps(x, sort_keys=True))
        return {"outcome": "rows", "schema": schema_json(rows.schema), "rows": data}
    except gexc.GoogleAPICallError as e:
        count(job)
        return {"outcome": "error", "error": error_json(e)}


def literal(v):
    if v is None:
        return "NULL"
    if isinstance(v, bool):
        return "TRUE" if v else "FALSE"
    if isinstance(v, dict):
        return v["sql"]
    return str(v)


class State:
    def __init__(self, path):
        self.path = path
        self.tables = json.load(open(path))["tables"] if os.path.exists(path) else []

    def add(self, table_id):
        with _lock:
            if table_id not in self.tables:
                self.tables.append(table_id)
                with open(self.path, "w") as f:
                    json.dump({"tables": self.tables}, f)


def create_table(client, state, full, columns, rows):
    """columns: [{name, type, mode}]; rows: lists of cells."""
    state.add(real_id(full))
    cols = ", ".join("%s %s%s" % (c["name"], c["type"], " NOT NULL" if c["mode"] == "REQUIRED" else "") for c in columns)
    ddl = "CREATE OR REPLACE TABLE %s (%s) OPTIONS (expiration_timestamp = TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL 1 DAY))" % (real_ref(full), cols)
    r = execute(client, ddl, want_rows=False)
    assert r["outcome"] == "done", r
    if rows:
        vals = ", ".join("(" + ", ".join(literal(v) for v in row) + ")" for row in rows)
        r = execute(client, "INSERT INTO %s VALUES %s" % (real_ref(full), vals), want_rows=False)
        assert r["outcome"] == "done", r


def table_state(client, full):
    """Schema and rows of a table through the table API (no query job), or None if it does not exist."""
    try:
        t = client.get_table("%s.%s.%s" % (PROJECT, DATASET, real_id(full)))
    except gexc.NotFound:
        return None
    rows = sorted(([cell(v) for v in row.values()] for row in client.list_rows(t)), key=lambda x: json.dumps(x, sort_keys=True))
    return {"schema": schema_json(t.schema), "rows": rows}


def load(directory, name):
    return json.load(open(os.path.join(directory, "cases", name), encoding="utf-8"))


def store(directory, name, out):
    text = json.dumps(out, indent=1, ensure_ascii=False) + "\n"
    assert PROJECT not in text, "real project id left in the results"
    assert DATASET not in text and PREFIX not in text, "real dataset or prefix left in the results"
    os.makedirs(os.path.join(directory, "results", "bigquery"), exist_ok=True)
    with open(os.path.join(directory, "results", "bigquery", name), "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    print("%s: %d cases; dry-run jobs %d, executed jobs %d, bytes billed %d" % (
        name, len(out), STATS["dry"], STATS["executed"], STATS["billed"]))


def parallel(fn, items):
    with concurrent.futures.ThreadPoolExecutor(WORKERS) as pool:
        return list(pool.map(fn, items))


def setup(client, directory, state):
    n = 0
    for name in ("analyzer.json", "semantics.json"):
        for t in load(directory, name)["tables"]:
            create_table(client, state, t["table"], t["columns"], t["rows"])
            n += 1
    print("tables created: %d; executed jobs %d, bytes billed %d" % (n, STATS["executed"], STATS["billed"]))


def run_analyzer(client, directory):
    def one(c):
        sql = to_real(c["sql"])
        r = {"id": c["id"]}
        if c["bigquery"] == "execute":
            r["execution"] = execute(client, sql)
            if r["execution"]["outcome"] == "error":   # rejected before it runs, or failed while running?
                r["dry_run"] = dry_run(client, sql)
        else:
            r["dry_run"] = dry_run(client, sql)
        return r
    store(directory, "analyzer.json", parallel(one, load(directory, "analyzer.json")["cases"]))


def run_semantics(client, directory, state):
    def one(c):
        sql = to_real(c["sql"])
        r = {"id": c["id"], "dry_run": dry_run(client, sql)}
        if c["bigquery"] == "execute" and r["dry_run"]["verdict"] == "accept":
            r["execution"] = execute(client, sql)
        if c.get("ctas"):
            full = "%s.out.%s" % (FIX, c["id"].lower())
            state.add(real_id(full))
            ddl = ("CREATE OR REPLACE TABLE %s OPTIONS (expiration_timestamp = TIMESTAMP_ADD(CURRENT_TIMESTAMP(), "
                   "INTERVAL 1 DAY)) AS %s") % (real_ref(full), sql)
            x = execute(client, ddl, want_rows=False)
            if x["outcome"] == "done":
                x = {"outcome": "created", "table": table_state(client, full)}
            r["create_table_as"] = x
        return r
    store(directory, "semantics.json", parallel(one, load(directory, "semantics.json")["cases"]))


def run_dml(client, directory, state):
    def one(c):
        tgt = "%s.dml.%s_tgt" % (FIX, c["id"].lower())
        src = "%s.dml.%s_src" % (FIX, c["id"].lower())
        as_cols = lambda cols: [{"name": n, "type": t, "mode": m} for n, t, m in cols]
        state.add(real_id(tgt))
        client.delete_table("%s.%s.%s" % (PROJECT, DATASET, real_id(tgt)), not_found_ok=True)
        if c["target"] is not None:
            create_table(client, state, tgt, as_cols(c.get("target_columns", c["columns"])), c["target"])
        create_table(client, state, src, as_cols(c["source_columns"]), c["source"])
        before = table_state(client, tgt)
        st = c["statement"].replace("{T}", real_ref(tgt)).replace("{S}", real_ref(src))
        x = execute(client, st, want_rows=False)
        return {"id": c["id"], "before": before, "statement": x, "after": table_state(client, tgt)}
    store(directory, "dml.json", parallel(one, load(directory, "dml.json")["cases"]))


def teardown(client, state):
    for t in state.tables:
        client.delete_table("%s.%s.%s" % (PROJECT, DATASET, t), not_found_ok=True)
    left = [t.table_id for t in client.list_tables("%s.%s" % (PROJECT, DATASET)) if t.table_id.startswith(PREFIX)]
    print("dropped %d tables; tables with the prefix left: %d" % (len(state.tables), len(left)))
    return 1 if left else 0


def main():
    cmd, directory, state_file = sys.argv[1], sys.argv[2], sys.argv[3]
    client = bigquery.Client(project=PROJECT, location=LOCATION)
    state = State(state_file)
    if cmd == "setup":
        setup(client, directory, state)
    elif cmd == "analyzer":
        run_analyzer(client, directory)
    elif cmd == "semantics":
        run_semantics(client, directory, state)
    elif cmd == "dml":
        run_dml(client, directory, state)
    elif cmd == "teardown":
        sys.exit(teardown(client, state))
    else:
        sys.exit(2)


if __name__ == "__main__":
    main()
