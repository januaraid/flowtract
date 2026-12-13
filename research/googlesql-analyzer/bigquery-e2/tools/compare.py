#!/usr/bin/env python3
"""Puts the three sides next to each other and classifies every case.

usage: python compare.py <bigquery-e2 dir>

Reads   cases/*.json
        results/bigquery/*.json        (tools/bq_compare.py: what BigQuery did)
        results/module-analyzer.json   (tools/module_values.py: what the analyzer module answered, group A)
        results/lean-semantics.json    (lean/Expected.lean expected: read, convert, evaluation; groups B, N, C, E)
        results/lean-dml.json          (lean/Expected.lean dml: group D)
Writes  results/comparison.json (one entry per case) and results/comparison.md (counts and tables).

Classes. `agree`: the two sides say the same, as far as they can be compared. `differ`: they do not.
`not comparable`: one side has nothing to compare (the product refuses the statement; or a premise is not
met). A finite number of agreeing cases is not a proof of anything.
"""
import collections
import decimal
import json
import os
import sys


def load(directory, *parts):
    return json.load(open(os.path.join(directory, *parts), encoding="utf-8"))


def by_id(xs):
    return {x["id"]: x for x in xs}


def bag(rows):
    return sorted(json.dumps(r, sort_keys=True) for r in rows)


def norm(v):
    """A value in a form in which the module's literal and BigQuery's cell are equal iff the values are."""
    if isinstance(v, list):
        return [norm(x) for x in v]
    if isinstance(v, dict):
        return [norm(x) for x in v.values()]   # a STRUCT: BigQuery names the fields, the module lists them
    if isinstance(v, str):
        try:
            d = decimal.Decimal(v)
            return "num:%s" % (d.normalize() if d.is_finite() else d)
        except decimal.InvalidOperation:
            return v
    return v


def same_type(module, bq):
    return module == bq or (bq == "RANGE" and module.startswith("RANGE<"))


# ------------------------------------------------------------------------------------------------ group A

def bq_view(b):
    """(accepted at analysis, ran, value row or None, schema or None, error text or None)."""
    e, d = b.get("execution"), b.get("dry_run")
    if e is not None and e["outcome"] == "rows":
        return True, True, e["rows"], e["schema"], None
    if e is not None and e["outcome"] == "done":
        return True, True, None, None, None
    if e is not None:   # error while executing; the dry run says whether it was rejected before running
        if d["verdict"] == "accept":
            return True, False, None, d["schema"], e["error"]["message"]
        return False, False, None, None, d["error"]["message"]
    if d["verdict"] == "accept":
        return True, None, None, d["schema"], None
    return False, None, None, None, d["error"]["message"]


def classify_a(c, m, b, bq_cast_value):
    accepted, ran, rows, schema, err = bq_view(b)
    r = {"id": c["id"], "group": c["group"], "sql": c["sql"]}
    r["module"] = m["status"] if m["status"] != "accepted" else "accepted"
    if m["status"] != "accepted":
        r["module_message"] = m.get("message")
    r["bigquery"] = ("value" if rows is not None else "accepted, fails at run time" if (accepted and ran is False)
                     else "accepted" if accepted else "rejected")
    if err:
        r["bigquery_message"] = err
    if m["status"] not in ("accepted", "rejected"):
        r["class"], r["detail"] = "differ", "the module did not answer (%s)" % m["status"]
        return r
    if m["status"] == "rejected":
        if not accepted:
            r["class"], r["detail"] = "agree", "both reject"
        elif ran is False:
            r["class"], r["detail"] = "agree", "module rejects; BigQuery accepts the statement and fails when it runs"
        else:
            r["class"], r["detail"] = "differ", "module rejects, BigQuery accepts"
            if rows is not None:
                r["bigquery_value"] = rows[0]
        return r
    outs = m.get("outputs")
    folded = outs is not None and all(o["kind"] == "literal" for o in outs)
    if outs is not None:
        r["module_types"] = [x["type"] for x in m["columns"]]
        if folded:
            r["module_value"] = [o["value"] for o in outs]
    if not accepted:
        r["class"], r["detail"] = "differ", "module accepts, BigQuery rejects before running"
        return r
    if ran is False:
        if folded:
            r["class"], r["detail"] = "differ", "module folds to a value, BigQuery fails at run time"
        else:
            r["class"], r["detail"] = "agree", "accepted by both; the module leaves the expression unfolded, BigQuery fails when it runs"
        return r
    if schema is not None and outs is not None:
        r["bigquery_types"] = [f["type"] for f in schema]
        if len(schema) != len(m["columns"]) or not all(same_type(x["type"], f["type"]) for x, f in zip(m["columns"], schema)):
            r["class"], r["detail"] = "differ", "output types differ"
            return r
    if rows is not None and c.get("compare_value"):
        r["bigquery_value"] = rows[0]
        if folded:
            if norm(r["module_value"]) == norm(rows[0]):
                r["class"], r["detail"] = "agree", "same type, same value"
            else:
                r["class"], r["detail"] = "differ", "values differ"
        else:
            r["class"], r["detail"] = "agree", "same type; the module does not fold this expression, no value to compare"
        return r
    if c.get("shape") == "cmp" and bq_cast_value is not None:
        # the STRING literal coerced to TIMESTAMP inside the comparison, against BigQuery's value of the CAST
        lit = [x["value"] for x in m["literals"] if x["type"] == "TIMESTAMP"]
        r["module_value"], r["bigquery_value"] = lit, bq_cast_value
        if len(lit) == 1 and norm(lit) == norm(bq_cast_value):
            r["class"], r["detail"] = "agree", "accepted by both; the coerced literal equals BigQuery's value of the CAST of the same text"
        else:
            r["class"], r["detail"] = "differ", "the coerced literal differs from BigQuery's value of the CAST of the same text"
        return r
    r["class"], r["detail"] = "agree", "accepted by both, same output types (verdict and types only)"
    return r


def group_a(directory):
    cases = load(directory, "cases", "analyzer.json")["cases"]
    mod, bq = by_id(load(directory, "results", "module-analyzer.json")), by_id(load(directory, "results", "bigquery", "analyzer.json"))
    cast_value = {}
    for c in cases:
        if c.get("shape") == "cast":
            rows = (bq[c["id"]].get("execution") or {}).get("rows")
            if rows:
                cast_value[c["what"]] = rows[0]
    return [classify_a(c, mod[c["id"]], bq[c["id"]], cast_value.get(c["what"])) for c in cases]


# -------------------------------------------------------------------------------------- groups B, N, C, E

def product_view(l):
    if l["analyzer"] != "accepted":
        return "refused", "analyzer: " + l["analyzer_message"]
    if l["product"] != "accepted":
        return "refused", "%s: %s" % (l["stage"], l["reason"])
    return "accepted", None


def bq_outcome(b):
    d, e = b["dry_run"], b.get("execution")
    if d["verdict"] != "accept":
        return "rejected", d["error"]["message"]
    if e is None:
        return "accepted", None
    if e["outcome"] == "rows":
        return "rows", e["rows"]
    return "error", e["error"]["message"]


def classify_sem(c, l, b):
    r = {"id": c["id"], "group": c["group"], "what": c["what"], "sql": c["sql"]}
    prod, reason = product_view(l)
    out, payload = bq_outcome(b)
    r["product"] = prod
    if reason:
        r["product_reason"] = reason
    r["bigquery"] = out
    if out in ("rejected", "error"):
        r["bigquery_message"] = payload
    if out == "rows":
        r["bigquery_rows"] = payload
    if prod == "refused":
        r["class"] = "not comparable"
        r["detail"] = ("the product refuses; BigQuery rejects the statement too" if out == "rejected"
                       else "the product refuses a statement BigQuery accepts (a limitation of the product)")
        return r
    ev = l["evaluation"]
    r["model"] = {"can_succeed": ev["can_succeed"], "can_fail": ev["can_fail"], "rows": ev["rows"],
                  "exact_fragment": ev["exact_fragment"]}
    if ev.get("no_formal_meaning") or (ev["exact_fragment"] and not ev.get("exact_agrees")):
        r["class"], r["detail"] = "not comparable", "the driver could not enumerate the permitted outcomes"
        return r
    schema = (b.get("execution") or {}).get("schema") or b["dry_run"].get("schema")
    names_types = [(x["name"], x["type"]) for x in l["columns"]]
    if schema is not None and names_types != [(f["name"], f["type"]) for f in schema]:
        r["class"], r["detail"] = "differ", "output column names or types differ"
        r["bigquery_schema"] = schema
        return r
    if out == "accepted":
        r["class"], r["detail"] = "agree", "accepted by both, same output names and types (not executed)"
    elif out == "rows":
        if not ev["can_succeed"]:
            r["class"], r["detail"] = "differ", "BigQuery succeeds; the model permits failure only"
        elif bag(payload) != bag(ev["rows"]):
            r["class"], r["detail"] = "differ", "BigQuery's rows are not the rows of the model"
        elif ev["can_fail"]:
            r["class"], r["detail"] = "agree", "BigQuery succeeds with the rows of the model; the model permits success and failure"
        else:
            r["class"], r["detail"] = "agree", "same bag of rows; the model permits success only"
    else:
        if not ev["can_fail"]:
            r["class"], r["detail"] = "differ", "BigQuery fails; the model permits success only"
        elif ev["can_succeed"]:
            r["class"], r["detail"] = "agree", "BigQuery fails; the model permits success and failure"
        else:
            r["class"], r["detail"] = "agree", "both fail; the model permits failure only"
    if c.get("ctas"):
        t = b["create_table_as"]
        if t["outcome"] != "created":
            r["class"], r["detail"] = "differ", "the product derives a schema, BigQuery rejects CREATE TABLE AS: " + t["error"]["message"]
        else:
            got = [(f["name"], f["type"], f["mode"]) for f in t["table"]["schema"]]
            want = [(n, ty, "NULLABLE") for n, ty in names_types]
            r["created_table"] = got
            if got != want:
                r["class"], r["detail"] = "differ", "the created table has other columns than the derived schema (all NULLABLE assumed)"
            elif r["class"] == "agree":
                r["detail"] += "; created table: same names, order and types, every column NULLABLE"
    return r


def refused_ctas(c, r, b):
    """What BigQuery does with CREATE TABLE AS for a statement the product refuses."""
    t = b.get("create_table_as")
    if t is None or r["class"] != "not comparable":
        return
    if t["outcome"] == "created":
        r["created_table"] = [(f["name"], f["type"], f["mode"]) for f in t["table"]["schema"]]
        r["detail"] = "the product refuses; BigQuery creates the table (a limitation of the product)"
    else:
        r["bigquery_ctas_message"] = t["error"]["message"]
        r["detail"] = "the product refuses; BigQuery runs the query but rejects CREATE TABLE AS"


def group_sem(directory):
    cases = load(directory, "cases", "semantics.json")["cases"]
    lean, bq = by_id(load(directory, "results", "lean-semantics.json")), by_id(load(directory, "results", "bigquery", "semantics.json"))
    out = []
    for c in cases:
        r = classify_sem(c, lean[c["id"]], bq[c["id"]])
        refused_ctas(c, r, bq[c["id"]])
        out.append(r)
    # group C: the same statement over two tables that differ only in the columns of unsupported types
    pairs = collections.defaultdict(dict)
    for r, c in zip(out, cases):
        if c["group"] == "C:unused":
            pairs[c["pair"]][c["id"][2]] = r
    for p in pairs.values():
        a, b = p["a"], p["b"]
        if "bigquery_rows" in a and "bigquery_rows" in b:
            same = bag(a["bigquery_rows"]) == bag(b["bigquery_rows"])
            for x in (a, b):
                x["same_result_whatever_the_unused_columns_hold"] = same
                if x["product"] == "accepted" and not same and x["class"] == "agree":
                    x["class"], x["detail"] = "differ", "BigQuery's result depends on the columns the value model leaves out"
    return out


# ------------------------------------------------------------------------------------------------ group D

def classify_dml(c, l, b):
    r = {"id": c["id"], "group": "P:premise" if c["id"].startswith("P_") else "D:dml", "what": c["what"],
         "statement": c["statement"], "model": l["outcome"], "expect": c["expect"]}
    if "premise" in c:
        r["premise"] = c["premise"]
    st = b["statement"]
    before = b["before"]["rows"] if b["before"] else None
    after = b["after"]["rows"] if b["after"] else None
    if st["outcome"] == "error":
        r["bigquery"] = "error"
        r["bigquery_reason"], r["bigquery_message"] = st["error"]["reason"], st["error"]["message"]
        r["target_unchanged"] = before == after
        same = l["outcome"] == "failure" and before == after
    else:
        r["bigquery"] = "done"
        r["bigquery_rows"] = after
        same = l["outcome"] == "success" and bag(l["rows"]) == bag(after)
    if l["outcome"] == "success":
        r["model_rows"] = l["rows"]
    if c["expect"] == "not comparable":
        r["class"], r["detail"] = "not comparable", "outside the width premise of the model"
    elif same:
        r["class"], r["detail"] = "agree", ("both fail, the target is unchanged" if l["outcome"] == "failure" else "same bag of rows in the target")
    else:
        r["class"] = "differ"
        r["detail"] = ("differs, as the stated premise says" if c["expect"] == "differ" else "DIFFERS, and no stated premise covers it")
    if same and c["expect"] == "differ":
        r["detail"] += " (the premise expected a difference)"
    return r


def group_dml(directory):
    cases = load(directory, "cases", "dml.json")["cases"]
    lean, bq = by_id(load(directory, "results", "lean-dml.json")), by_id(load(directory, "results", "bigquery", "dml.json"))
    return [classify_dml(c, lean[c["id"]], bq[c["id"]]) for c in cases]


# ------------------------------------------------------------------------------------------------- output

def cell(x, limit=160):
    s = x if isinstance(x, str) else json.dumps(x, ensure_ascii=False)
    s = s.replace("|", "\\|").replace("\n", " ")
    return s if len(s) <= limit else s[:limit - 1] + "…"


def table(header, rows):
    out = ["| " + " | ".join(header) + " |", "|" + "---|" * len(header)]
    out += ["| " + " | ".join(cell(x) for x in row) + " |" for row in rows]
    return "\n".join(out) + "\n"


def top_group(g):
    return g.split(":")[0]


def main(directory):
    a, s, d = group_a(directory), group_sem(directory), group_dml(directory)
    everything = a + s + d
    with open(os.path.join(directory, "results", "comparison.json"), "w", encoding="utf-8", newline="\n") as f:
        json.dump(everything, f, indent=1, ensure_ascii=False)
        f.write("\n")
    md = ["# Comparison with BigQuery: results\n",
          "Generated by `tools/compare.py` from `results/`. Fictional names. A finite list of cases: agreement "
          "on them is not a proof.\n",
          "## Counts\n"]
    counts = collections.OrderedDict()
    for r in everything:
        k = r["group"]
        counts.setdefault(k, collections.Counter())[r["class"]] += 1
    md.append(table(["group", "cases", "agree", "differ", "not comparable"],
                    [[k, sum(v.values()), v["agree"], v["differ"], v["not comparable"]] for k, v in counts.items()]))
    tot = collections.Counter(r["class"] for r in everything)
    md.append("Total: %d cases; agree %d, differ %d, not comparable %d.\n" % (len(everything), tot["agree"], tot["differ"], tot["not comparable"]))

    md.append("## Group A (analyzer module against BigQuery): what the classes consist of\n")
    det = collections.Counter((r["class"], r["detail"]) for r in a)
    md.append(table(["class", "detail", "cases"], [[k[0], k[1], v] for k, v in sorted(det.items())]))
    md.append("### Group A: every case that differs\n")
    md.append(table(["case", "statement", "module", "BigQuery", "detail"],
                    [[r["id"], "`%s`" % r["sql"],
                      r.get("module_message") or r.get("module_value", r["module"]),
                      r.get("bigquery_message") or r.get("bigquery_value", r["bigquery"]), r["detail"]]
                     for r in a if r["class"] == "differ"]))
    md.append("### Group A: statements the module rejects or leaves unfolded and that fail in BigQuery only when they run\n")
    md.append(table(["case", "statement", "module", "BigQuery"],
                    [[r["id"], "`%s`" % r["sql"], r.get("module_message") or "accepted, not folded", r.get("bigquery_message")]
                     for r in a if r["class"] == "agree" and r["bigquery"] == "accepted, fails at run time"]))

    md.append("## Groups B, N, C, E (formal semantics and translation against BigQuery)\n")
    det = collections.Counter((r["group"], r["class"], r["detail"].split(":")[0]) for r in s)
    md.append(table(["group", "class", "detail", "cases"], [[k[0], k[1], k[2], v] for k, v in sorted(det.items())]))
    md.append("### Every case of these groups that differs\n")
    md.append(table(["case", "what", "statement", "model", "BigQuery", "detail"],
                    [[r["id"], r["what"], "`%s`" % r["sql"], r.get("model"),
                      r.get("bigquery_message") or r.get("bigquery_rows", r["bigquery"]), r["detail"]]
                     for r in s if r["class"] == "differ"]))
    md.append("### Group B: run-time errors (what the model permits and what BigQuery did)\n")
    md.append(table(["case", "what", "statement", "model permits", "BigQuery", "class"],
                    [[r["id"], r["what"], "`%s`" % r["sql"],
                      "refused by the product" if r["product"] == "refused" else
                      " and ".join(x for x, ok in (("success", r["model"]["can_succeed"]), ("failure", r["model"]["can_fail"])) if ok),
                      r.get("bigquery_message") or ("success, %d rows" % len(r["bigquery_rows"])), r["class"]]
                     for r in s if r["group"] in ("B:error", "B:empty")]))
    md.append("### Group N: output columns of CREATE TABLE AS SELECT\n")
    md.append(table(["case", "what", "statement", "product", "table BigQuery created, or its message"],
                    [[r["id"], r["what"], "`%s`" % r["sql"], r["product"] + (": " + r["product_reason"] if r.get("product_reason") else ""),
                      r.get("created_table") or r.get("bigquery_ctas_message") or r["detail"]]
                     for r in s if r["group"] == "N:ctas"], ))
    md.append("### Group C: unused columns of unsupported types (tables orders_a and orders_b differ only in those columns)\n")
    md.append(table(["case", "what", "statement", "product", "BigQuery", "same result on both tables", "class"],
                    [[r["id"], r["what"], "`%s`" % r["sql"], r["product"] + (": " + r["product_reason"] if r.get("product_reason") else ""),
                      r.get("bigquery_message") or r.get("bigquery_rows", r["bigquery"]),
                      r.get("same_result_whatever_the_unused_columns_hold", "not executed"), r["class"]]
                     for r in s if r["group"] == "C:unused"]))
    md.append("### Group E: statements outside the supported range (BigQuery: dry run)\n")
    md.append(table(["case", "what", "statement", "product", "BigQuery"],
                    [[r["id"], r["what"], "`%s`" % r["sql"], r["product"] + (": " + r["product_reason"] if r.get("product_reason") else ""),
                      r.get("bigquery_message") or r["bigquery"]] for r in s if r["group"] == "E:range"]))
    md.append("### Statements of group B the product refuses\n")
    md.append(table(["case", "statement", "reason"], [[r["id"], "`%s`" % r["sql"], r.get("product_reason")]
                                                       for r in s if r["group"].startswith("B:") and r["product"] == "refused"]))

    md.append("## Group D (statements that write a table) and the premises of the DML semantics\n")
    md.append(table(["case", "what", "statement", "model", "BigQuery", "class", "detail"],
                    [[r["id"], r["what"], "`%s`" % r["statement"],
                      r.get("model_rows", r["model"]),
                      ("%s: %s" % (r["bigquery_reason"], r["bigquery_message"])) if r["bigquery"] == "error" else r["bigquery_rows"],
                      r["class"], r["detail"] + (" — premise " + r["premise"] if r.get("premise") else "")] for r in d]))
    with open(os.path.join(directory, "results", "comparison.md"), "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(md))
    for k, v in counts.items():
        print("%-14s cases %4d  agree %4d  differ %3d  not comparable %3d" % (k, sum(v.values()), v["agree"], v["differ"], v["not comparable"]))
    print("total %d: %s" % (len(everything), dict(tot)))


if __name__ == "__main__":
    main(sys.argv[1])
