#!/usr/bin/env python3
"""Run cases/required.json on a development BigQuery environment; write results/bigquery.json.

usage: python run.py <output file>

A development-time check; the product never connects to BigQuery. The environment is named by
FLOWTRACT_BQ_PROJECT and FLOWTRACT_BQ_DATASET only, and nothing of it is written: no names, job
ids, times, volume or cost. Every job has a limit of billed bytes and uses no cache.
"""
import json, os, re, sys
from google.cloud import bigquery

HERE = os.path.dirname(os.path.abspath(__file__))
P, D = os.environ["FLOWTRACT_BQ_PROJECT"], os.environ["FLOWTRACT_BQ_DATASET"]
client = bigquery.Client(project=P, location=os.environ.get("FLOWTRACT_BQ_LOCATION", "US"))
cfg = lambda: bigquery.QueryJobConfig(maximum_bytes_billed=100 * 1024 * 1024, use_query_cache=False)


def run(sql):
    try:
        rows = client.query(sql.replace("{dataset}", P + "." + D), job_config=cfg()).result()
        return "success", [list(r.values()) for r in rows]
    except Exception as e:  # the message is reduced to its class of words, without names
        m = getattr(e, "errors", None) or [{}]
        text = m[0].get("message") or type(e).__name__
        for real, fake in ((P + ":" + D, "{dataset}"), (P + "." + D, "{dataset}"), (P, "<project>"), (D, "<dataset>")):
            text = text.replace(real, fake)
        text = re.sub(r"\b(job_|bqjob_)[\w-]+|[0-9a-f]{8}-[0-9a-f-]{27}", "<job>", text)
        return "error", text.split("\n")[0][:300]


cases = json.load(open(os.path.join(HERE, "cases", "required.json"), encoding="utf-8"))
out, bad = [], 0
try:
    for s in cases["steps"]:
        kind, got = run(s["sql"])
        ok = s["expect"] == "observe" or (kind == s["expect"] and ("rows" not in s or s["rows"] == got))
        bad += not ok
        rec = {"id": s["id"], "expect": s["expect"], "observed": kind}
        if kind == "error": rec["message"] = got
        elif got: rec["rows"] = got
        rec["asExpected"] = "not stated" if s["expect"] == "observe" else ok
        out.append(rec)
        print(s["id"], kind, "" if ok else "DIFFERS", got if kind == "error" or not ok else "")
finally:
    for s in cases["cleanup"]: print("cleanup", run(s))
with open(sys.argv[1], "w", encoding="utf-8", newline="\n") as f:
    f.write("[\n" + ",\n".join(json.dumps(r, ensure_ascii=False) for r in out) + "\n]\n")
print(len(out), "statements,", bad, "not as expected")
