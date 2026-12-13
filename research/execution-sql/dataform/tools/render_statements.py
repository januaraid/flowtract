#!/usr/bin/env python3
"""Render, from the sanitised evidence, what BigQuery received and executed (E1.5 research aid).

For every case directory of --evidence (written by collect_evidence.py) it writes
executed-statements.md: per task the text of the submitted job (as recorded in the job history)
and, for a multi-statement script, the child jobs BigQuery ran for it, in order, with statement
type, DML row counts, transaction id marker and error. It also writes statement-kinds.md: the
statement types per case (parent jobs and child jobs).

usage: python render_statements.py --evidence <evidence dir>
"""
import argparse
import collections
import json
import os
import sys


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--evidence", required=True)
    a = p.parse_args()
    cases = json.load(open(os.path.join(a.evidence, "cases.json"), encoding="utf-8"))
    kinds = ["# Statement types in the job history, per case", "",
             "| case | submitted jobs (type x count) | child jobs of scripts (type x count) |", "| --- | --- | --- |"]
    total_p, total_c = collections.Counter(), collections.Counter()
    for case in cases:
        d = os.path.join(a.evidence, case["name"])
        hist = json.load(open(os.path.join(d, "jobs-history.json"), encoding="utf-8"))
        out = ["# %s - %s" % (case["name"], case["note"]), "",
               "Flags: `%s`%s" % (" ".join(case["flags"]), (" `--vars=%s`" % case["vars"]) if case["vars"] else ""), ""]
        cp, cc = collections.Counter(), collections.Counter()
        for t in hist["tasks"]:
            par = t["parent"]
            cp[par["statement_type"]] += 1
            out += ["## %s, task %d: job of type %s, state %s%s" % (
                t["action"], t["task"], par["statement_type"], par["state"],
                (", error: " + par["error"]) if par.get("error") else ""),
                "", "labels: `%s`; priority %s; dml: `%s`" % (par["labels"], par["priority"], par["dml_statistics"]),
                "", "```sql", (par["query"] or "").strip("\n"), "```", ""]
            if t["children"]:
                out.append("Child jobs (what the script executed, in order of creation):")
                out.append("")
            for i, c in enumerate(t["children"], 1):
                cc[c["statement_type"]] += 1
                out += ["%d. `%s`%s%s%s" % (
                    i, c["statement_type"],
                    ("; dml `%s`" % c["dml_statistics"]) if c["dml_statistics"] not in (None, "null") else "",
                    "; in a transaction" if c.get("transaction_id") else "",
                    ("; ERROR: " + c["error"]) if c.get("error") else ""),
                    "", "   ```sql"] + ["   " + l for l in (c["query"] or "").strip("\n").split("\n")] + ["   ```"]
            out.append("")
        if hist.get("other_jobs_with_the_label_of_the_case"):
            out += ["## Other jobs carrying the label of the case (not a task of an action)", ""]
            for j in hist["other_jobs_with_the_label_of_the_case"]:
                cp["(jit) " + str(j["statement_type"])] += 1
                out += ["`%s`, state %s" % (j["statement_type"], j["state"]), "", "```sql", (j["query"] or "").strip("\n"), "```", ""]
        with open(os.path.join(d, "executed-statements.md"), "w", encoding="utf-8", newline="\n") as f:
            f.write("\n".join(out) + "\n")
        fmt = lambda c: ", ".join("%s x%d" % kv for kv in sorted(c.items(), key=lambda kv: str(kv[0]))) or "-"
        kinds.append("| %s | %s | %s |" % (case["name"], fmt(cp), fmt(cc)))
        total_p.update(cp)
        total_c.update(cc)
    kinds.append("| **all** | %s | %s |" % (fmt(total_p), fmt(total_c)))
    with open(os.path.join(a.evidence, "statement-kinds.md"), "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(kinds) + "\n")
    print("\n".join(kinds))
    return 0


if __name__ == "__main__":
    sys.exit(main())
