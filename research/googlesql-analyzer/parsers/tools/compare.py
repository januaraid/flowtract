#!/usr/bin/env python3
"""Compares the verdicts of the candidate parsers with BigQuery's on the corpus.

usage: python compare.py <corpus dir> <raw results dir> <output dir>

Reads  <corpus>/cases.json, <corpus>/bigquery/results.json and the raw outputs of the probes
       (sqlparser.json, sqlglot.json, sqlfluff.json, datafusion.json, inbq.json, polyglot.json).
Writes <output>/comparison.json and <output>/comparison.md.

The reference verdict is BigQuery's dry run: accept, or reject with kind syntax / semantic.
A finite number of agreeing cases says nothing about the cases that are not in the corpus.
"""
import json, os, re, sys


def load(p):
    return json.load(open(p, encoding="utf-8"))


def by_id(rows):
    return {r["id"]: r for r in rows}


def v(d, *keys):
    for k in keys:
        if d is None:
            return None
        d = d.get(k)
    return d


def chain(*verdicts):
    """accept only if every stage accepted; None if the first stage is missing."""
    if verdicts[0] is None:
        return None
    for x in verdicts:
        if x is None:
            return "reject"  # a later stage did not run because an earlier one rejected
        if x != "accept":
            return "reject"
    return "accept"


ARROW = [(r"^Int64$", "INT64"), (r"^Utf8(View)?$", "STRING"), (r"^Boolean$", "BOOL"), (r"^Float64$", "FLOAT64"),
         (r"^Decimal128\(38, 9\)$", "NUMERIC"), (r"^Date32$", "DATE"), (r"^Timestamp\((µs|Microsecond), .*UTC.*\)$", "TIMESTAMP")]


def arrow_to_gsql(t):
    for pat, g in ARROW:
        if re.match(pat, t):
            return g
    return "arrow:" + t


def main():
    corpus, raw, outd = sys.argv[1], sys.argv[2], sys.argv[3]
    cases = load(os.path.join(corpus, "cases.json"))
    bq = by_id(load(os.path.join(corpus, "bigquery", "results.json")))
    sp = by_id(load(os.path.join(raw, "sqlparser.json")))
    sg = by_id(load(os.path.join(raw, "sqlglot.json")))
    sf = by_id(load(os.path.join(raw, "sqlfluff.json")))
    df = by_id(load(os.path.join(raw, "datafusion.json")))
    ib = by_id(load(os.path.join(raw, "inbq.json")))
    pg = by_id(load(os.path.join(raw, "polyglot.json")))

    stages = [
        ("sqlparser-rs parse", lambda i: sp[i]["verdict"]),
        ("SQLFluff parse", lambda i: sf[i]["verdict"]),
        ("SQLGlot parse", lambda i: v(sg[i], "parse", "verdict")),
        ("SQLGlot parse+qualify+annotate", lambda i: chain(v(sg[i], "parse", "verdict"), v(sg[i], "qualify", "verdict"), v(sg[i], "annotate", "verdict"))),
        ("DataFusion parse+plan", lambda i: chain(v(df[i], "parse", "verdict"), v(df[i], "plan", "verdict"))),
        ("inbq parse", lambda i: v(ib[i], "parse", "verdict")),
        ("inbq parse+lineage", lambda i: chain(v(ib[i], "parse", "verdict"), v(ib[i], "lineage", "verdict"))),
        ("polyglot-sql parse", lambda i: v(pg[i], "parse", "verdict")),
        ("polyglot-sql validate (schema, types)", lambda i: v(pg[i], "validate", "verdict")),
        ("polyglot-sql validate, paths re-quoted", lambda i: v(pg[i], "validate_requoted", "verdict")),
    ]

    rows = []
    for c in cases:
        i = c["id"]
        d = bq[i]["dry_run"]
        ref = "accept" if d["verdict"] == "accept" else d["error"]["kind"]
        r = {"id": i, "name": os.path.basename(c["file"])[4:-4], "category": c["category"], "expected": c["expected"],
             "bigquery": ref, "bigquery_message": None if ref == "accept" else d["error"]["message"].split("\n")[0][:160]}
        for name, f in stages:
            x = f(i)
            r[name] = "accept" if x == "accept" else "reject"
        rows.append(r)

    summary = {}
    for name, _ in stages:
        s = {"both_accept": [], "false_accept_syntax": [], "false_accept_semantic": [], "false_reject": [], "both_reject": []}
        for r in rows:
            a, b = r[name] == "accept", r["bigquery"]
            if a and b == "accept": s["both_accept"].append(r["id"])
            elif a and b == "syntax": s["false_accept_syntax"].append(r["id"])
            elif a: s["false_accept_semantic"].append(r["id"])
            elif b == "accept": s["false_reject"].append(r["id"])
            else: s["both_reject"].append(r["id"])
        summary[name] = s

    # output columns: SQLGlot and DataFusion against BigQuery's dry-run schema (BigQuery-accepted queries only)
    types = {"SQLGlot": {"cases": 0, "columns": 0, "name_and_type_equal": 0, "type_unknown": 0, "type_differs": [], "name_differs": [], "column_count_differs": [], "not_derived": []},
             "DataFusion": {"cases": 0, "columns": 0, "name_and_type_equal": 0, "type_unknown": 0, "type_differs": [], "name_differs": [], "column_count_differs": [], "not_derived": []}}
    for c in cases:
        i = c["id"]
        d = bq[i]["dry_run"]
        if d["verdict"] != "accept" or d.get("statement_type") != "SELECT" or not d.get("schema"):
            continue
        ref = [(f["name"], f["type"]) for f in d["schema"]]
        cand = {"SQLGlot": None, "DataFusion": None}
        oc = v(sg[i], "annotate", "output_columns")
        if oc is not None:
            cand["SQLGlot"] = [(o["name"], None if o["unknown"] else o["type"]) for o in oc]
        oc = v(df[i], "plan", "output_columns")
        if v(df[i], "plan", "verdict") == "accept" and oc is not None:
            cand["DataFusion"] = [(o["name"], arrow_to_gsql(o["arrow_type"])) for o in oc]
        for k, cols in cand.items():
            t = types[k]
            t["cases"] += 1
            if cols is None:
                t["not_derived"].append(i); continue
            if len(cols) != len(ref):
                t["column_count_differs"].append({"id": i, "bigquery": len(ref), "candidate": len(cols)}); continue
            for (rn, rt), (cn, ct) in zip(ref, cols):
                t["columns"] += 1
                if ct is None:
                    t["type_unknown"] += 1
                    t.setdefault("type_unknown_columns", []).append({"id": i, "column": rn, "bigquery": rt})
                elif ct != rt:
                    t["type_differs"].append({"id": i, "column": rn, "bigquery": rt, "candidate": ct})
                if cn != rn:
                    t["name_differs"].append({"id": i, "bigquery": rn, "candidate": cn})
                if cn == rn and ct == rt:
                    t["name_and_type_equal"] += 1

    os.makedirs(outd, exist_ok=True)
    with open(os.path.join(outd, "comparison.json"), "w", encoding="utf-8", newline="\n") as f:
        json.dump({"cases": rows, "summary": summary, "output_columns": types}, f, indent=1, ensure_ascii=False); f.write("\n")

    name_of = {r["id"]: r["name"] for r in rows}
    L = []
    nacc = sum(1 for r in rows if r["bigquery"] == "accept")
    nsyn = sum(1 for r in rows if r["bigquery"] == "syntax")
    L.append("# Candidate parsers against BigQuery on the corpus\n")
    L.append("Generated by `compare.py`. %d cases; BigQuery (dry run) accepts %d, rejects %d with a syntax error and %d with another (semantic / catalog / engine) error.\n" % (
        len(rows), nacc, nsyn, len(rows) - nacc - nsyn))
    L.append("A finite number of agreeing cases is not a proof of agreement outside the corpus.\n")
    L.append("## Summary\n")
    L.append("| candidate and stage | accepts what BigQuery accepts | FALSE ACCEPT (BigQuery: syntax error) | FALSE ACCEPT (BigQuery: other error) | false reject (BigQuery accepts) | both reject |")
    L.append("|---|---|---|---|---|---|")
    for name, _ in stages:
        s = summary[name]
        L.append("| %s | %d | %d | %d | %d | %d |" % (name, len(s["both_accept"]), len(s["false_accept_syntax"]), len(s["false_accept_semantic"]), len(s["false_reject"]), len(s["both_reject"])))
    L.append("")
    for name, _ in stages:
        s = summary[name]
        L.append("### %s\n" % name)
        for key, title in (("false_accept_syntax", "Accepted although BigQuery reports a syntax error"), ("false_accept_semantic", "Accepted although BigQuery reports another error"), ("false_reject", "Rejected although BigQuery accepts")):
            L.append("%s (%d): %s\n" % (title, len(s[key]), ", ".join("%s %s" % (i, name_of[i]) for i in s[key]) or "none"))
    L.append("## Output columns of BigQuery-accepted SELECT statements\n")
    for k, t in types.items():
        L.append("### %s\n" % k)
        L.append("%d statements; columns not derived for %d (%s); column count differs for %d; of %d compared columns: name and type equal %d, type unknown %d, type differs %d, name differs %d.\n" % (
            t["cases"], len(t["not_derived"]), ", ".join(t["not_derived"]) or "-", len(t["column_count_differs"]), t["columns"], t["name_and_type_equal"], t["type_unknown"], len(t["type_differs"]), len(t["name_differs"])))
        if t["column_count_differs"]:
            L.append("Column count differs: " + "; ".join("%s (BigQuery %d, candidate %d)" % (x["id"], x["bigquery"], x["candidate"]) for x in t["column_count_differs"]) + "\n")
        if t["type_differs"]:
            L.append("Type differs: " + "; ".join("%s.%s BigQuery %s, candidate %s" % (x["id"], x["column"], x["bigquery"], x["candidate"]) for x in t["type_differs"]) + "\n")
        if t.get("type_unknown_columns"):
            L.append("Type unknown: " + "; ".join("%s.%s (BigQuery %s)" % (x["id"], x["column"], x["bigquery"]) for x in t["type_unknown_columns"]) + "\n")
        if t["name_differs"]:
            L.append("Name differs: " + "; ".join("%s BigQuery `%s`, candidate `%s`" % (x["id"], x["bigquery"], x["candidate"]) for x in t["name_differs"]) + "\n")
    L.append("## Per case\n")
    L.append("BigQuery: A accept, S syntax error, E other error. Candidates: A accept, R reject. Columns: " + "; ".join("%d = %s" % (n + 1, name) for n, (name, _) in enumerate(stages)) + ".\n")
    L.append("| id | case | expected | BigQuery | " + " | ".join(str(n + 1) for n in range(len(stages))) + " |")
    L.append("|---|---|---|---|" + "---|" * len(stages))
    code = {"accept": "A", "syntax": "S", "semantic": "E"}
    for r in rows:
        cells = []
        for name, _ in stages:
            a = r[name] == "accept"
            mark = "A" if a else "R"
            if a != (r["bigquery"] == "accept"):
                mark = "**%s**" % mark
            cells.append(mark)
        L.append("| %s | %s | %s | %s | %s |" % (r["id"], r["name"], {"accept": "A", "syntax_error": "S", "semantic_error": "E"}[r["expected"]], code[r["bigquery"]], " | ".join(cells)))
    with open(os.path.join(outd, "comparison.md"), "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(L) + "\n")
    for name, _ in stages:
        s = summary[name]
        print("%-40s ok-accept %3d  FA-syntax %2d  FA-other %2d  false-reject %2d  both-reject %2d" % (name, len(s["both_accept"]), len(s["false_accept_syntax"]), len(s["false_accept_semantic"]), len(s["false_reject"]), len(s["both_reject"])))


if __name__ == "__main__":
    main()
