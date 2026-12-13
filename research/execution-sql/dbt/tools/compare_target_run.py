#!/usr/bin/env python3
"""What does target/run contain, compared with what was sent?

  python compare_target_run.py capture.jsonl <target dir of the same invocation>

For every node of the capture: the statements sent (SQLQuery events) and state-changing API
calls, and which of them is the text of the node's file under target/run (whitespace ignored).
"""
import json
import os
import re
import sys


def norm(s):
    s = re.sub(r"^\s*/\*.*?\*/\s*", "", s, count=1, flags=re.S)
    if os.environ.get("FLOWTRACT_BQ_PROJECT"):      # the capture is already sanitised
        s = s.replace(os.environ["FLOWTRACT_BQ_PROJECT"], "flowtract-fixture")
    return re.sub(r"\s+", " ", s).strip()


def main():
    cap, target = sys.argv[1], sys.argv[2]
    files = {}
    for root, _, names in os.walk(os.path.join(target, "run")):
        for n in names:
            files[os.path.splitext(n)[0]] = norm(open(os.path.join(root, n), encoding="utf-8").read())
    nodes, cur = {}, None
    for line in open(cap, encoding="utf-8"):
        r = json.loads(line)
        if r["kind"] == "event" and r["name"] == "NodeStart":
            cur = r.get("node")
        if r["kind"] == "event" and r["name"] == "SQLQuery":
            nodes.setdefault(r.get("node") or "(run level)", []).append(("SQL", norm(r["sql"])))
        if r["kind"] == "api" and r["method"] != "GET":
            conf = (r.get("body") or {}).get("configuration", {}) if isinstance(r.get("body"), dict) else {}
            if "query" not in conf:
                nodes.setdefault(cur or "(run level)", []).append(("API", r["method"] + " " + r["path"]))
    print("| node | statements sent | API calls (state-changing) | file in target/run | file text equals statement no. | sent but not in target/run |")
    print("| --- | --- | --- | --- | --- | --- |")
    for node, items in nodes.items():
        name = node.split(".")[-1]
        sqls = [s for k, s in items if k == "SQL"]
        apis = [s for k, s in items if k == "API"]
        f = files.get(name)
        hit = [str(i + 1) for i, s in enumerate(sqls) if f is not None and s == f]
        missing = len(sqls) - len(hit)
        print(f"| {node} | {len(sqls)} | {len(apis)} | {'yes' if f is not None else 'NO'} | "
              f"{', '.join(hit) or ('-' if f is None else 'none (text differs)')} | {missing} statements, {len(apis)} API calls |")
    extra = sorted(set(files) - {n.split('.')[-1] for n in nodes})
    if extra:
        print("\nfiles in target/run without any statement sent for the node:", ", ".join(extra))


if __name__ == "__main__":
    main()
