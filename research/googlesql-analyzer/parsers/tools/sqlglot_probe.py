#!/usr/bin/env python3
"""Runs every case of the corpus through SQLGlot (dialect bigquery) and records, stage by stage,
what SQLGlot does: parse, qualify (name and scope resolution with the schema), annotate_types
(type inference), and the output columns it derives.

usage: python sqlglot_probe.py <corpus dir> <output file>
"""
import json, os, sys, warnings

import sqlglot
from sqlglot import exp
from sqlglot.errors import SqlglotError
from sqlglot.optimizer.annotate_types import annotate_types
from sqlglot.optimizer.qualify import qualify

warnings.simplefilter("ignore")
DIALECT = "bigquery"


def load_schema(corpus):
    s = json.load(open(os.path.join(corpus, "schema.json"), encoding="utf-8"))
    out = {}
    for t in s["tables"]:
        cols = {c["name"]: c["type"] for c in t["columns"]}
        for p in t.get("pseudo_columns", []):
            cols[p["name"]] = p["type"]
        out.setdefault(s["project"], {}).setdefault(t["dataset"], {})[t["name"]] = cols
    return out


def type_text(t):
    if t is None:
        return None
    return t.sql(dialect=DIALECT)


def is_unknown(t):
    return t is None or t.this == exp.DataType.Type.UNKNOWN or any(
        isinstance(x, exp.DataType) and x.this == exp.DataType.Type.UNKNOWN for x in t.find_all(exp.DataType))


def output_columns(e):
    q = e
    if isinstance(e, (exp.Insert, exp.Merge, exp.Update, exp.Delete, exp.Create, exp.Command)):
        return None
    if not isinstance(q, exp.Query):
        return None
    cols = []
    for s in q.selects:
        cols.append({"name": s.alias_or_name, "type": type_text(s.type), "unknown": is_unknown(s.type)})
    return cols


def probe(sql, schema):
    r = {}
    try:
        stmts = [s for s in sqlglot.parse(sql, read=DIALECT) if s is not None]
    except SqlglotError as e:
        r["parse"] = {"verdict": "reject", "error": str(e).split("\n")[0][:300]}
        return r
    except Exception as e:  # a crash of the parser is recorded, not hidden
        r["parse"] = {"verdict": "crash", "error": "%s: %s" % (type(e).__name__, str(e)[:300])}
        return r
    r["parse"] = {"verdict": "accept", "statements": [type(s).__name__ for s in stmts],
                  "fallback_command": any(isinstance(s, exp.Command) for s in stmts),
                  "regenerated": [s.sql(dialect=DIALECT) for s in stmts]}
    last = stmts[-1] if stmts else None
    if last is None:
        return r
    try:
        q = qualify(last.copy(), schema=schema, dialect=DIALECT, validate_qualify_columns=True)
        r["qualify"] = {"verdict": "accept"}
    except SqlglotError as e:
        r["qualify"] = {"verdict": "reject", "error": str(e).split("\n")[0][:300]}
        return r
    except Exception as e:
        r["qualify"] = {"verdict": "crash", "error": "%s: %s" % (type(e).__name__, str(e)[:300])}
        return r
    try:
        a = annotate_types(q, schema=schema, dialect=DIALECT)
        cols = output_columns(a)
        r["annotate"] = {"verdict": "accept", "output_columns": cols,
                         "any_unknown": None if cols is None else any(c["unknown"] for c in cols)}
    except SqlglotError as e:
        r["annotate"] = {"verdict": "reject", "error": str(e).split("\n")[0][:300]}
    except Exception as e:
        r["annotate"] = {"verdict": "crash", "error": "%s: %s" % (type(e).__name__, str(e)[:300])}
    return r


def main():
    corpus, outp = sys.argv[1], sys.argv[2]
    schema = load_schema(corpus)
    cases = json.load(open(os.path.join(corpus, "cases.json"), encoding="utf-8"))
    out = []
    for c in cases:
        sql = open(os.path.join(corpus, c["file"]), encoding="utf-8").read()
        r = {"id": c["id"], "file": c["file"]}
        r.update(probe(sql, schema))
        out.append(r)
    with open(outp, "w", encoding="utf-8", newline="\n") as f:
        json.dump(out, f, indent=1, ensure_ascii=False); f.write("\n")
    n = lambda k, v: sum(1 for r in out if r.get(k, {}).get("verdict") == v)
    print("sqlglot %s: %d cases; parse accept %d reject %d crash %d; qualify accept %d reject %d crash %d; annotate accept %d" % (
        sqlglot.__version__, len(out), n("parse", "accept"), n("parse", "reject"), n("parse", "crash"),
        n("qualify", "accept"), n("qualify", "reject"), n("qualify", "crash"), n("annotate", "accept")))


if __name__ == "__main__":
    main()
