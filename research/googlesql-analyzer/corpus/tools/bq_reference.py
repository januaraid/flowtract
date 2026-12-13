#!/usr/bin/env python3
"""BigQuery as the reference for the corpus: accepted / rejected, error, output schema, a few values.

usage: python bq_reference.py setup|run|teardown <corpus dir> <state file>

Environment (nothing about the real environment is written into the corpus):
  FLOWTRACT_BQ_PROJECT   project that runs the jobs and holds the objects
  FLOWTRACT_BQ_DATASET   one existing dataset in which the objects are created
  FLOWTRACT_BQ_PREFIX    prefix of every object this script creates (for example probe_)
  FLOWTRACT_BQ_LOCATION  optional, default US
Credentials: application-default credentials, as the environment provides them.

Name mapping (mechanical, both directions):
  flowtract-fixture.<ds>.<name>   <->   <project>.<dataset>.<prefix><ds>__<name>
The quoting style of the corpus text is kept (one pair of backticks, a pair per part, or none).
Positions "[line:column]" inside BigQuery's messages refer to the translated text.

<state file> records the objects created by `setup`; `teardown` drops exactly those and checks
that no object with the prefix is left. Keep it outside anything that is published.

`run` writes <corpus dir>/bigquery/results.json with the fictional names restored and without
job ids, times, byte counts or cost. It prints the job counts and billed bytes to stdout only.
"""
import json, os, re, sys

from google.cloud import bigquery
from google.api_core import exceptions as gexc

FIX = "flowtract-fixture"
DATASETS = ("raw", "staging", "mart", "lib")
PROJECT = os.environ["FLOWTRACT_BQ_PROJECT"]
DATASET = os.environ["FLOWTRACT_BQ_DATASET"]
PREFIX = os.environ["FLOWTRACT_BQ_PREFIX"]
LOCATION = os.environ.get("FLOWTRACT_BQ_LOCATION", "US")
MAX_BILLED = 100 * 1024 * 1024

_FWD = re.compile(r"(`?)" + re.escape(FIX) + r"(`?)\.(`?)(" + "|".join(DATASETS) + r")(`?)\.(`?)([A-Za-z0-9_]+\*?)(`?)")


def to_real(sql):
    def rep(m):
        q1, q2, q3, ds, q4, q5, name, q6 = m.groups()
        return "%s%s%s.%s%s%s.%s%s%s__%s%s" % (q1, PROJECT, q2, q3, DATASET, q4, q5, PREFIX, ds, name, q6)
    return _FWD.sub(rep, sql)


_BACK = re.compile(re.escape(PROJECT) + r"(`?)([.:])(`?)" + re.escape(DATASET) + r"(`?)\.(`?)" + re.escape(PREFIX)
                   + r"(" + "|".join(DATASETS) + r")__")
_JOB = re.compile(r"\b(bqjob_[A-Za-z0-9_]+|job_[A-Za-z0-9_\-]{10,}|[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12})\b")


def to_fictional(text):
    if text is None:
        return None
    text = _BACK.sub(lambda m: "%s%s%s%s%s%s.%s" % (FIX, m.group(1), m.group(2), m.group(3), m.group(6), m.group(4), m.group(5)), text)
    text = re.sub(re.escape(PREFIX) + r"(" + "|".join(DATASETS) + r")__", lambda m: m.group(1) + ".", text)
    text = text.replace(PROJECT, FIX).replace(DATASET, "<dataset>")
    text = _JOB.sub("<job>", text)
    return text


def type_text(f):
    base = {"INTEGER": "INT64", "FLOAT": "FLOAT64", "BOOLEAN": "BOOL"}.get(f.field_type, f.field_type)
    if base in ("RECORD", "STRUCT"):
        base = "STRUCT<" + ", ".join("%s %s" % (s.name, type_text(s)) for s in f.fields) + ">"
    return "ARRAY<%s>" % base if f.mode == "REPEATED" else base


def schema_json(schema):
    return [{"name": to_fictional(f.name), "type": type_text(f), "mode": f.mode} for f in schema]


def literal(v, t):
    if v is None:
        return "CAST(NULL AS %s)" % t
    if t == "STRING":
        return "'%s'" % v
    if t in ("TIMESTAMP", "NUMERIC", "DATE"):
        return "%s '%s'" % (t, v)
    if t == "BOOL":
        return "TRUE" if v else "FALSE"
    return str(v)


def real_name(ds, name):
    return "`%s.%s.%s%s__%s`" % (PROJECT, DATASET, PREFIX, ds, name)


def setup(client, corpus, state_file):
    schema = json.load(open(os.path.join(corpus, "schema.json"), encoding="utf-8"))
    created = {"tables": [], "routines": []}
    cfg = bigquery.QueryJobConfig(maximum_bytes_billed=MAX_BILLED)
    for t in schema["tables"]:
        cols = ", ".join("%s %s%s" % (c["name"], c["type"], " NOT NULL" if c["mode"] == "REQUIRED" else "") for c in t["columns"])
        ddl = "CREATE OR REPLACE TABLE %s (%s)" % (real_name(t["dataset"], t["name"]), cols)
        if t.get("partitioning") == "ingestion_time_day":
            ddl += " PARTITION BY _PARTITIONDATE"
        ddl += " OPTIONS (expiration_timestamp = TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL 1 DAY))"
        client.query(ddl, job_config=cfg).result()
        created["tables"].append("%s%s__%s" % (PREFIX, t["dataset"], t["name"]))
        json.dump(created, open(state_file, "w"))
        rows = schema["sample_rows"].get("%s.%s" % (t["dataset"], t["name"]))
        if rows:
            vals = ", ".join("(" + ", ".join(literal(v, c["type"]) for v, c in zip(r, t["columns"])) + ")" for r in rows)
            client.query("INSERT INTO %s VALUES %s" % (real_name(t["dataset"], t["name"]), vals), job_config=cfg).result()
    for fn in schema["functions"]:
        args = ", ".join("%s %s" % (a["name"], a["type"]) for a in fn["arguments"])
        client.query("CREATE OR REPLACE FUNCTION %s(%s) RETURNS %s AS (%s)" % (
            real_name(fn["dataset"], fn["name"]), args, fn["returns"], fn["body"]), job_config=cfg).result()
        created["routines"].append("%s%s__%s" % (PREFIX, fn["dataset"], fn["name"]))
        json.dump(created, open(state_file, "w"))
    print("created", len(created["tables"]), "tables,", len(created["routines"]), "routines")


def teardown(client, state_file):
    created = json.load(open(state_file))
    for t in created["tables"]:
        client.delete_table("%s.%s.%s" % (PROJECT, DATASET, t), not_found_ok=True)
    for r in created["routines"]:
        client.delete_routine("%s.%s.%s" % (PROJECT, DATASET, r), not_found_ok=True)
    left = [t.table_id for t in client.list_tables("%s.%s" % (PROJECT, DATASET)) if t.table_id.startswith(PREFIX)]
    left += [r.routine_id for r in client.list_routines("%s.%s" % (PROJECT, DATASET)) if r.routine_id.startswith(PREFIX)]
    print("dropped", len(created["tables"]), "tables,", len(created["routines"]), "routines; objects with the prefix left:", len(left))
    return 1 if left else 0


def error_json(e):
    errs = getattr(e, "errors", None) or [{}]
    msg = errs[0].get("message") or str(e)
    msg = to_fictional(msg)
    kind = "syntax" if msg.startswith("Syntax error") else "semantic"
    return {"reason": errs[0].get("reason"), "kind": kind, "message": msg}


def params_of(case):
    return [bigquery.ScalarQueryParameter(p["name"], p["type"], p["value"]) for p in case.get("parameters", [])]


def cell(v):
    if v is None or isinstance(v, (bool, int, str)):
        return v
    if isinstance(v, float):
        return repr(v)
    if isinstance(v, (list, tuple)):
        return [cell(x) for x in v]
    if isinstance(v, dict):
        return {k: cell(x) for k, x in v.items()}
    return str(v)


def run(client, corpus):
    cases = json.load(open(os.path.join(corpus, "cases.json"), encoding="utf-8"))
    out, n_dry, n_real, billed = [], 0, 0, 0
    for c in cases:
        sql = to_real(open(os.path.join(corpus, c["file"]), encoding="utf-8").read())
        r = {"id": c["id"], "file": c["file"]}
        try:
            job = client.query(sql, job_config=bigquery.QueryJobConfig(dry_run=True, use_query_cache=False, query_parameters=params_of(c)))
            n_dry += 1
            r["dry_run"] = {"verdict": "accept", "statement_type": job.statement_type,
                            "schema": schema_json(job.schema) if job.schema else None}
        except gexc.GoogleAPICallError as e:
            n_dry += 1
            r["dry_run"] = {"verdict": "reject", "error": error_json(e)}
        if c.get("run_for_values") and r["dry_run"]["verdict"] == "accept":
            try:
                job = client.query(sql, job_config=bigquery.QueryJobConfig(use_query_cache=False, maximum_bytes_billed=MAX_BILLED, query_parameters=params_of(c)))
                n_real += 1
                try:
                    rows = job.result()
                    cols = [f.name for f in rows.schema]
                    data = sorted(([cell(row[k]) for k in cols] for row in rows), key=lambda x: json.dumps(x, sort_keys=True))
                    r["execution"] = {"outcome": "rows", "schema": schema_json(rows.schema), "rows": data}
                finally:
                    billed += job.total_bytes_billed or 0
            except gexc.GoogleAPICallError as e:
                r["execution"] = {"outcome": "error", "error": error_json(e)}
        out.append(r)
    text = json.dumps(out, indent=1, ensure_ascii=False) + "\n"
    assert PROJECT not in text, "real project id left in the results"
    os.makedirs(os.path.join(corpus, "bigquery"), exist_ok=True)
    with open(os.path.join(corpus, "bigquery", "results.json"), "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    acc = sum(1 for r in out if r["dry_run"]["verdict"] == "accept")
    print("cases", len(out), "accepted", acc, "rejected", len(out) - acc)
    print("dry-run jobs", n_dry, "executed jobs", n_real, "bytes billed", billed)


def main():
    cmd, corpus, state_file = sys.argv[1], sys.argv[2], sys.argv[3]
    client = bigquery.Client(project=PROJECT, location=LOCATION)
    if cmd == "setup":
        setup(client, corpus, state_file)
    elif cmd == "run":
        run(client, corpus)
    elif cmd == "teardown":
        sys.exit(teardown(client, state_file))
    else:
        sys.exit(2)


if __name__ == "__main__":
    main()
