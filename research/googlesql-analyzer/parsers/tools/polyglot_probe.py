#!/usr/bin/env python3
"""polyglot-sql (Rust library in the style of SQLGlot; here through its prebuilt Python wheel) on the
corpus: parse with the BigQuery dialect, then validate_with_schema with type checks switched on,
and the output columns it derives with the schema.

polyglot-sql 0.14.6 does not resolve a path written inside one pair of backticks
(`project.dataset.table`, the form Dataform writes) against the schema; it reports "Unknown table".
The probe therefore validates twice: the corpus text as it is ("validate"), and a copy in which
such paths are re-quoted part by part ("validate_requoted"). The second input is not the corpus text.

usage: python polyglot_probe.py <corpus dir> <output file>
"""
import json, os, re, sys
import polyglot_sql as p

DIALECT = "bigquery"


def first(s):
    return str(s).split("\n")[0][:300]


_PATH = re.compile(r"`([A-Za-z0-9_\-]+)\.([A-Za-z0-9_]+)\.([A-Za-z0-9_*]+)`")


def requote(sql):
    return _PATH.sub(lambda m: "`%s`.`%s`.`%s`" % m.groups(), sql)


def validate(sql, schema):
    try:
        v = p.validate_with_schema(sql, schema, dialect=DIALECT, check_types=True, semantic=True, strict=True)
        return {"verdict": "accept" if v.valid else "reject",
                "diagnostics": [{"code": e.code, "severity": str(e.severity), "message": first(e.message)} for e in v.errors]}
    except BaseException as e:
        return {"verdict": "crash", "error": "%s: %s" % (type(e).__name__, first(e))}


def main():
    corpus, outp = sys.argv[1], sys.argv[2]
    s = json.load(open(os.path.join(corpus, "schema.json"), encoding="utf-8"))
    schema = {"strict": True, "tables": [
        {"name": t["name"], "schema": t["dataset"],
         "columns": [{"name": c["name"], "type": c["type"], "nullable": c["mode"] != "REQUIRED"} for c in t["columns"]]}
        for t in s["tables"]]}
    cases = json.load(open(os.path.join(corpus, "cases.json"), encoding="utf-8"))
    out = []
    for c in cases:
        sql = open(os.path.join(corpus, c["file"]), encoding="utf-8").read()
        r = {"id": c["id"], "file": c["file"]}
        try:
            stmts = p.parse(sql, dialect=DIALECT)
            r["parse"] = {"verdict": "accept", "statements": len(stmts)}
        except BaseException as e:
            r["parse"] = {"verdict": "reject", "error": "%s: %s" % (type(e).__name__, first(e))}
        r["validate"] = validate(sql, schema)
        r["validate_requoted"] = validate(requote(sql), schema)
        try:
            oc = p.output_columns_with_schema(requote(sql), schema, dialect=DIALECT)
            r["output_columns"] = json.loads(json.dumps(oc, default=lambda o: {k: getattr(o, k) for k in dir(o) if not k.startswith("_") and not callable(getattr(o, k))}))
        except BaseException as e:
            r["output_columns_error"] = "%s: %s" % (type(e).__name__, first(e))
        out.append(r)
    with open(outp, "w", encoding="utf-8", newline="\n") as f:
        json.dump(out, f, indent=1, ensure_ascii=False); f.write("\n")
    n = lambda k, v: sum(1 for r in out if r.get(k, {}).get("verdict") == v)
    print("polyglot-sql 0.14.6: %d cases; parse accept %d reject %d; validate accept %d reject %d; validate (re-quoted) accept %d reject %d" % (
        len(out), n("parse", "accept"), n("parse", "reject"), n("validate", "accept"), n("validate", "reject"),
        n("validate_requoted", "accept"), n("validate_requoted", "reject")))


if __name__ == "__main__":
    main()
