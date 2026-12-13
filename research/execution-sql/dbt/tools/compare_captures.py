#!/usr/bin/env python3
"""Compare two captures of capture_runner.py (e.g. a real run and a stand-in run) per node.

  python compare_captures.py real.jsonl standin.jsonl

Compared: the ordered list of statements (SQLQuery events) and of state-changing API calls.
Ignored (reported as such): the query comment in front of each statement (it names the dbt
target), whitespace, the digits of temp-table names (__dbt_tmp<digits>).
A finite number of agreeing runs is not a proof of agreement in general.
"""
import json
import re
import sys
from collections import OrderedDict


def norm(sql):
    sql = re.sub(r"^\s*/\*.*?\*/\s*", "", sql, count=1, flags=re.S)
    sql = re.sub(r"__dbt_tmp\d+", "__dbt_tmp<N>", sql)
    return re.sub(r"\s+", " ", sql).strip()


def load(path):
    nodes = OrderedDict()
    current = "(run level)"
    for line in open(path, encoding="utf-8"):
        r = json.loads(line)
        if r["kind"] == "event" and r["name"] == "SQLQuery":
            current = r.get("node") or "(run level)"
            nodes.setdefault(current, []).append(("SQL", norm(r["sql"])))
        elif r["kind"] == "event" and r["name"] in ("NodeStart", "NodeFinished") and r.get("node"):
            current = r["node"] if r["name"] == "NodeStart" else "(run level)"
        elif r["kind"] == "api" and r["method"] != "GET":
            body = r.get("body") or {}
            conf = body.get("configuration", {}) if isinstance(body, dict) else {}
            if "query" in conf:
                continue
            if conf:
                body = conf
            text = re.sub(r"__dbt_tmp\d+", "__dbt_tmp<N>", json.dumps(body, sort_keys=True))
            p = re.sub(r"__dbt_tmp\d+", "__dbt_tmp<N>", r["path"])
            nodes.setdefault(current, []).append(("API", f"{r['method']} {p} {text}"))
    return nodes


def main():
    a, b = load(sys.argv[1]), load(sys.argv[2])
    same = diff = 0
    print(f"| node | items A | items B | result |\n| --- | --- | --- | --- |")
    details = []
    for node in list(a) + [n for n in b if n not in a]:
        la, lb = a.get(node, []), b.get(node, [])
        if la == lb:
            same += 1
            res = "identical"
        else:
            diff += 1
            i = next((i for i, (x, y) in enumerate(zip(la, lb)) if x != y), min(len(la), len(lb)))
            res = f"DIFFERENT from item {i + 1}"
            details.append((node, i, la[i] if i < len(la) else None, lb[i] if i < len(lb) else None))
        print(f"| {node} | {len(la)} | {len(lb)} | {res} |")
    print(f"\n{same} nodes identical, {diff} different (after ignoring query comment, whitespace, temp-table digits)\n")
    for node, i, x, y in details:
        print(f"## {node}, item {i + 1}\nA: {x}\nB: {y}\n")
    return 1 if diff else 0


if __name__ == "__main__":
    sys.exit(main())
