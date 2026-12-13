#!/usr/bin/env python3
"""Turn a capture.jsonl of capture_runner.py into a readable, ordered list:
statements (SQLQuery events) and state-changing API calls, with the node they belong to.

  python summarize_capture.py capture.jsonl [--all-api] [--keep-comment] > case.txt

Temp-table suffixes (__dbt_tmp<digits>) are replaced by __dbt_tmp<N>.
"""
import json
import re
import sys


def main():
    path = sys.argv[1]
    all_api = "--all-api" in sys.argv
    keep = "--keep-comment" in sys.argv
    n_sql = n_api = 0
    last_node = None
    for line in open(path, encoding="utf-8"):
        r = json.loads(line)
        k = r["kind"]
        if k == "event" and r["name"] == "SQLQuery":
            n_sql += 1
            sql = r["sql"] if keep else re.sub(r"^\s*/\*.*?\*/\s*", "", r["sql"], count=1, flags=re.S)
            sql = re.sub(r"__dbt_tmp\d+", "__dbt_tmp<N>", sql)
            sql = "\n".join(l.rstrip() for l in sql.strip().splitlines() if l.strip())
            node = r.get("node") or f"(no node; connection {r.get('conn')})"
            print(f"--- [{r['seq']}] SQL  node={node}\n{sql}\n")
        elif k == "api":
            change = r["method"] not in ("GET",)
            is_job = r["path"].endswith("/jobs") and r["method"] == "POST"
            if is_job:
                conf = (r.get("body") or {}).get("configuration", {})
                if "query" in conf and not all_api:
                    continue        # the same statement as the SQLQuery event before it
            if change or all_api:
                n_api += 1
                body = r.get("body")
                if is_job and body:
                    body = {k2: v for k2, v in body.get("configuration", {}).items()}
                    if "query" in body:
                        body = {"query": "(statement above)", **{k2: v for k2, v in body["query"].items() if k2 != "query"}}
                txt = json.dumps(body, ensure_ascii=False, sort_keys=True) if body else ""
                txt = re.sub(r"__dbt_tmp\d+", "__dbt_tmp<N>", txt)
                path2 = re.sub(r"__dbt_tmp\d+", "__dbt_tmp<N>", r["path"])
                print(f"--- [{r['seq']}] API  {r['method']} {path2}  -> {r.get('status')}\n{txt}\n")
        elif k == "event" and r["name"] in ("RunResultError", "LogModelResult", "LogHookEndLine",
                                            "LogSeedResult", "LogSnapshotResult", "SkippingDetails",
                                            "CatchableExceptionOnRun", "MainEncounteredError"):
            msg = re.sub(r"\x1b\[[0-9;]*m", "", r.get("msg", ""))
            msg = re.sub(r"[A-Za-z]:\\[^\s\"']*?\\target[\w-]*\\", r"<target-path>\\", msg)  # absolute target path
            msg = re.sub(r"\[?[0-9.]+s\]", "<time>]", msg)
            msg = re.sub(r"\(\d+(\.\d+)? rows, [^)]*\)", "(<stats>)", msg)
            print(f"--- [{r['seq']}] RESULT {msg}\n")
        elif k == "end":
            print(f"=== exit {r['exit']}; {n_sql} statements, {n_api} API calls listed"
                  + (f"; exception {r['exception']}" if r.get("exception") else ""))


if __name__ == "__main__":
    main()
