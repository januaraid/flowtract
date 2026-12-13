#!/usr/bin/env python3
"""Parses every case of the corpus with SQLFluff (dialect bigquery). SQLFluff is a linter: it has
a lexer and a parser (concrete syntax tree), and no name resolution or typing.

usage: python sqlfluff_probe.py <corpus dir> <output file>
"""
import json, os, sys
import sqlfluff


def main():
    corpus, outp = sys.argv[1], sys.argv[2]
    cases = json.load(open(os.path.join(corpus, "cases.json"), encoding="utf-8"))
    out = []
    for c in cases:
        sql = open(os.path.join(corpus, c["file"]), encoding="utf-8").read()
        r = {"id": c["id"], "file": c["file"]}
        try:
            sqlfluff.parse(sql, dialect="bigquery")
            r["verdict"] = "accept"
        except sqlfluff.api.APIParsingError as e:
            r["verdict"] = "reject"
            r["error"] = str(e).strip().split("\n")[-1][:300]
        except Exception as e:
            r["verdict"] = "crash"
            r["error"] = "%s: %s" % (type(e).__name__, str(e)[:300])
        out.append(r)
    with open(outp, "w", encoding="utf-8", newline="\n") as f:
        json.dump(out, f, indent=1, ensure_ascii=False); f.write("\n")
    n = lambda v: sum(1 for r in out if r["verdict"] == v)
    print("sqlfluff %s: %d cases; accept %d reject %d crash %d" % (sqlfluff.__version__, len(out), n("accept"), n("reject"), n("crash")))


if __name__ == "__main__":
    main()
