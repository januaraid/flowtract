"""Official analyzer (three WebAssembly-based runs) and the candidate parsers against BigQuery,
on the same 239 corpus cases.

usage: python compare_all.py <research/googlesql-analyzer directory> <output directory>

Reads   corpus/cases.json, corpus/bigquery/results.json,
        official-wasm/results/results.{goccy,redivis,rust-wasmtime}.json,
        parsers/results/comparison.json
Writes  official-vs-bigquery.md, all-candidates.md, comparison.json

The reference is BigQuery's dry run of each case. A finite number of agreeing cases is not a
proof of agreement; nothing here says anything about SQL outside the corpus.

The column "cause" comes from the table CAUSES below. It is a note written by a person from the
findings of the investigation (docs/googlesql-analyzer-investigation.md), not something this
script derives. A difference without an entry is printed as "not explained".
"""
import json
import os
import sys

OFFICIAL = [
    ("official analyzer, goccy WASM build (upstream commit of 2026-01-30), Go host",
     "official-wasm/results/results.goccy.json", "goccy"),
    ("official analyzer, redivis WASM build (upstream 2026.10.3), Node host",
     "official-wasm/results/results.redivis.json", "redivis"),
    ("official analyzer, goccy WASM build through Rust crate googlesql 0.5.0 (wasmtime)",
     "official-wasm/results/results.rust-wasmtime.json", "rust-wasmtime"),
]

# case id -> (kind, one-line cause). kind: analyzer | catalog | probe | bigquery | settings
CAUSES = {
    "050": ("agree-note", ""),
    "062": ("agree-note", ""),
    "092": ("bigquery", "engine limit of BigQuery (correlated ARRAY subquery with ORDER BY cannot be "
            "de-correlated); not a rule of name resolution or typing, so the analyzer accepts"),
    "141": ("bigquery", "the dry run does not check that a query parameter was supplied; BigQuery "
            "fails only on execution. The analyzer rejects the undeclared parameter"),
    "150": ("settings", "untested explanation: procedural scripting (DECLARE / BEGIN ... END) is not a "
            "statement for the analyzer. The Go probe used the statement entry; the Node probe called "
            "the module's script entry, which is a loop over ;-separated statements, and the case was "
            "still rejected. No entry point for procedural scripts was tried"),
    "152": ("probe", "untested explanation: CREATE TABLE ... PARTITION BY _PARTITIONDATE needs "
            "AnalyzerOptions.ddl_pseudo_columns; the probes did not set it, and it was never set "
            "to check that this is the cause"),
    "161": ("probe", "temp function with ANY TYPE needs a templated function; the Go probe registers "
            "plain signatures only"),
    "170": ("settings", "`x::STRING` is new syntax accepted under 'maximum released features' in "
            "upstream 2026.10.3; BigQuery's feature set is not published and rejects it"),
}
# output-column differences: case id -> one-line cause
COLUMN_CAUSES = {
    "012": "generated name of an anonymous column: `$col1` in the Resolved AST, `f0_` in BigQuery "
           "(the name is given by the engine, not by the analyzer)",
    "014": "two output columns with the same name: BigQuery's result schema renames the second one "
           "(`order_id_1`), the Resolved AST keeps both names (estimate: renaming is done by the "
           "engine; no source was read for it)",
}
RUST_PROBE = {
    "136": "pseudo-column _PARTITIONTIME: the crate API used by the probe has no way to add it to the table",
    "138": "wildcard table / _TABLE_SUFFIX: not emulated in the Rust probe's catalog",
    "155": "UDF registration is not available through the crate API used by the probe",
    "158": "multi-statement input (CREATE TEMP FUNCTION; SELECT) is not split by the Rust probe",
    "159": "multi-statement input is not split by the Rust probe",
    "160": "multi-statement input is not split by the Rust probe",
    "161": "multi-statement input is not split by the Rust probe",
    "141": "the Rust probe accepts undeclared parameters (allow_undeclared_parameters); "
           "this happens to equal BigQuery's dry run",
}


def load_json(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def bq_class(entry):
    d = entry["dry_run"]
    if d["verdict"] == "accept":
        return "accept"
    return "syntax" if d["error"]["kind"] == "syntax" else "other"


def analyzer_case(c):
    """-> (verdict, error class or None, error text, final output columns or None)"""
    cols = c.get("output_columns")
    for s in c.get("statements", []):
        if s.get("output_columns") is not None:
            cols = s["output_columns"]
    err = (c.get("error") or "").strip()
    if err.startswith("googlesql error: "):
        err = err[len("googlesql error: "):]
    if c["verdict"] == "accepted":
        return "accept", None, "", cols
    return "reject", ("syntax" if err.startswith("Syntax error") else "other"), err, None


def one_line(text, limit=150):
    t = " ".join((text or "").split())
    return t if len(t) <= limit else t[: limit - 1] + "…"


def tally(verdicts, bq):
    """verdicts: id -> 'accept' | 'reject'.  -> dict of id lists"""
    out = {"both_accept": [], "false_accept_syntax": [], "false_accept_other": [],
           "false_reject": [], "both_reject": []}
    for cid in sorted(bq):
        b, v = bq[cid], verdicts[cid]
        if b == "accept":
            out["both_accept" if v == "accept" else "false_reject"].append(cid)
        elif v == "accept":
            out["false_accept_syntax" if b == "syntax" else "false_accept_other"].append(cid)
        else:
            out["both_reject"].append(cid)
    return out


def main():
    root, outdir = sys.argv[1], sys.argv[2]
    os.makedirs(outdir, exist_ok=True)
    cases = {c["id"]: c for c in load_json(os.path.join(root, "corpus/cases.json"))}
    name_of = {cid: os.path.basename(c["file"])[4:-4] for cid, c in cases.items()}
    bqres = {e["id"]: e for e in load_json(os.path.join(root, "corpus/bigquery/results.json"))}
    bq = {cid: bq_class(e) for cid, e in bqres.items()}
    n_acc = sum(1 for v in bq.values() if v == "accept")
    n_syn = sum(1 for v in bq.values() if v == "syntax")
    n_oth = sum(1 for v in bq.values() if v == "other")

    official = {}
    for label, path, key in OFFICIAL:
        data = load_json(os.path.join(root, path))
        per = {}
        for c in data["cases"]:
            per[c["case"][:3]] = analyzer_case(c)
        assert set(per) == set(bq), key
        official[key] = {"label": label, "cases": per}

    parsers = load_json(os.path.join(root, "parsers/results/comparison.json"))
    parser_stages = [k for k in parsers["cases"][0]
                     if k not in ("id", "name", "category", "expected", "bigquery", "bigquery_message")]
    for row in parsers["cases"]:
        assert {"accept": "accept"}.get(row["bigquery"], "reject") == \
            ("accept" if bq[row["id"]] == "accept" else "reject"), row["id"]

    result = {"corpus_cases": len(bq), "bigquery": {"accept": n_acc, "syntax_error": n_syn, "other_error": n_oth},
              "candidates": {}, "official": {}}
    rows = []
    for key, o in official.items():
        t = tally({cid: v[0] for cid, v in o["cases"].items()}, bq)
        result["candidates"][o["label"]] = t
        rows.append((o["label"], t))
    for stage in parser_stages:
        t = tally({r["id"]: r[stage] for r in parsers["cases"]}, bq)
        result["candidates"][stage] = t
        rows.append((stage, t))

    head = ("| candidate and stage | verdict equals BigQuery (of %d) | accepts what BigQuery accepts (of %d) | "
            "FALSE ACCEPT, BigQuery: syntax error (of %d) | FALSE ACCEPT, BigQuery: other error (of %d) | "
            "false reject (BigQuery accepts) | both reject |\n|---|---|---|---|---|---|---|\n"
            % (len(bq), n_acc, n_syn, n_oth))
    table = head
    for label, t in rows:
        table += "| %s | %d | %d | %d | %d | %d | %d |\n" % (
            label, len(t["both_accept"]) + len(t["both_reject"]), len(t["both_accept"]),
            len(t["false_accept_syntax"]), len(t["false_accept_other"]),
            len(t["false_reject"]), len(t["both_reject"]))

    note = ("A finite number of agreeing cases is not a proof of agreement; the numbers say nothing "
            "about SQL outside the corpus.\n")

    # ---------------- all-candidates.md
    a = ["# All candidates against BigQuery on the same corpus", "",
         "Generated by `compare_all.py`. %d cases; BigQuery (dry run) accepts %d, rejects %d with a "
         "message starting `Syntax error:` and %d with another message." % (len(bq), n_acc, n_syn, n_oth), "",
         note,
         "The three official-analyzer rows use the official C++ analyzer compiled to WebAssembly by third "
         "parties, with product mode EXTERNAL, the \"maximum released\" feature set and a catalog built "
         "from `corpus/schema.json` (pseudo-columns and the wildcard table emulated by the probe). They "
         "resolve names and types. The parser rows without a second stage build a syntax tree only, so "
         "the column \"other error\" is expected to be high for them by construction.", "",
         table, "",
         "## Cases where BigQuery reports a syntax error and a candidate accepts", "",
         "| case | " + " | ".join(k for k, _ in rows) + " |",
         "|---|" + "---|" * len(rows)]
    syn_ids = sorted(cid for cid, v in bq.items() if v == "syntax")
    for cid in syn_ids:
        cells = ["ACCEPT" if cid in t["false_accept_syntax"] else "reject" for _, t in rows]
        if "ACCEPT" in cells:
            a.append("| %s %s | %s |" % (cid, name_of[cid], " | ".join(cells)))
    a += ["", "## False rejects (BigQuery accepts, the candidate rejects)", ""]
    for label, t in rows:
        a.append("- **%s** (%d): %s" % (label, len(t["false_reject"]),
                                        ", ".join(t["false_reject"]) or "none"))
    a += ["", "## False accepts, BigQuery: other error", ""]
    for label, t in rows:
        a.append("- **%s** (%d): %s" % (label, len(t["false_accept_other"]),
                                        ", ".join(t["false_accept_other"]) or "none"))
    with open(os.path.join(outdir, "all-candidates.md"), "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(a) + "\n")

    # ---------------- official-vs-bigquery.md
    o = ["# Official GoogleSQL analyzer (WebAssembly builds) against BigQuery", "",
         "Generated by `compare_all.py`. %d cases; BigQuery (dry run) accepts %d, rejects %d with a "
         "message starting `Syntax error:` and %d with another message." % (len(bq), n_acc, n_syn, n_oth), "",
         note,
         "None of the three runs is the official native binary: they are third-party WebAssembly builds "
         "of the official source. The column \"cause\" is a note written from the findings of the "
         "investigation, not derived by the script; a cause marked \"untested explanation\" was not "
         "checked by changing the setting it names. The agreement count of the Rust row includes case "
         "141, which that probe accepts only because it allows undeclared parameters. Positions and "
         "the dataset location were removed from BigQuery's messages (corpus/tools/sanitize_reference.py).", "",
         head + "".join("| %s | %d | %d | %d | %d | %d | %d |\n" % (
             label, len(t["both_accept"]) + len(t["both_reject"]), len(t["both_accept"]),
             len(t["false_accept_syntax"]), len(t["false_accept_other"]), len(t["false_reject"]),
             len(t["both_reject"])) for label, t in rows[:len(OFFICIAL)])]

    for key, od in official.items():
        per = od["cases"]
        t = result["candidates"][od["label"]]
        o += ["", "## " + od["label"], ""]
        diffs = []
        for cid in t["false_accept_syntax"] + t["false_accept_other"]:
            diffs.append((cid, "FALSE ACCEPT", "BigQuery (%s): %s" % (
                "syntax error" if bq[cid] == "syntax" else "other error",
                one_line(bqres[cid]["dry_run"]["error"]["message"]))))
        for cid in t["false_reject"]:
            diffs.append((cid, "false reject", "analyzer: " + one_line(per[cid][2])))
        o += ["### Verdict differences (%d)" % len(diffs), "",
              "| case | kind | message of the side that rejects | cause |", "|---|---|---|---|"]
        vd = []
        for cid, kind, msg in sorted(diffs):
            cause = None
            if key == "rust-wasmtime" and cid in RUST_PROBE:
                cause = "limit of the probe: " + RUST_PROBE[cid]
            elif cid in CAUSES and CAUSES[cid][0] != "agree-note":
                cause = CAUSES[cid][1]
            if key == "goccy" and cid == "170":
                cause = None
            o.append("| %s %s | %s | %s | %s |" % (cid, name_of[cid], kind, msg.replace("|", "\\|"),
                                                  cause or "not explained"))
            vd.append({"id": cid, "kind": kind, "message": msg, "cause": cause})

        # error class among common rejections
        both = t["both_reject"]
        cls_diff = [cid for cid in both if per[cid][1] != bq[cid]]
        o += ["", "### Error class among the %d cases both reject" % len(both), "",
              "Same class (syntax error / other error) in %d, different in %d." % (
                  len(both) - len(cls_diff), len(cls_diff)), ""]
        if cls_diff:
            o += ["| case | BigQuery | analyzer |", "|---|---|---|"]
            for cid in cls_diff:
                o.append("| %s %s | %s: %s | %s: %s |" % (
                    cid, name_of[cid], bq[cid],
                    one_line(bqres[cid]["dry_run"]["error"]["message"], 110).replace("|", "\\|"),
                    per[cid][1], one_line(per[cid][2], 110).replace("|", "\\|")))

        # output columns of commonly accepted queries
        compared = cols_total = cols_equal = 0
        coldiffs, skipped = [], []
        for cid in t["both_accept"]:
            d = bqres[cid]["dry_run"]
            if d.get("statement_type") != "SELECT":
                continue
            acols = per[cid][3]
            if acols is None:
                skipped.append(cid)
                continue
            compared += 1
            bcols = d["schema"] or []
            if len(bcols) != len(acols):
                coldiffs.append({"id": cid, "what": "column count", "bigquery": len(bcols), "analyzer": len(acols)})
                continue
            for i, (x, y) in enumerate(zip(bcols, acols)):
                cols_total += 1
                if x["name"] == y["name"] and x["type"] == y["type"]:
                    cols_equal += 1
                else:
                    coldiffs.append({"id": cid, "what": "name" if x["type"] == y["type"] else
                                     ("type" if x["name"] == y["name"] else "name and type"),
                                     "position": i + 1,
                                     "bigquery": "%s %s" % (x["name"], x["type"]),
                                     "analyzer": "%s %s" % (y["name"], y["type"])})
        o += ["", "### Output columns of the queries both accept", "",
              "Compared: %d SELECT cases (BigQuery statement type SELECT, analyzer result with output "
              "columns), %d columns; name and type equal in %d, different in %d." % (
                  compared, cols_total, cols_equal, cols_total - cols_equal)]
        if skipped:
            o.append("")
            o.append("Not compared (the run recorded no output columns for the final statement): " + ", ".join(skipped))
        o.append("")
        o.append("DML and DDL cases are not compared: BigQuery's dry run returns the schema of the "
                 "target table for them, the analyzer returns no output columns.")
        if coldiffs:
            o += ["", "| case | column | difference | BigQuery | analyzer | cause |", "|---|---|---|---|---|---|"]
            for d in coldiffs:
                cause = COLUMN_CAUSES.get(d["id"], "not explained")
                o.append("| %s %s | %s | %s | `%s` | `%s` | %s |" % (
                    d["id"], name_of[d["id"]], d.get("position", ""), d["what"], d["bigquery"], d["analyzer"], cause))
                d["cause"] = cause
        result["official"][key] = {
            "label": od["label"], "verdict_differences": vd,
            "error_class_differs": cls_diff,
            "output_columns": {"cases": compared, "columns": cols_total, "equal": cols_equal,
                               "differences": coldiffs, "not_compared": skipped}}

    # BigQuery against the expectation written beforehand, and what the analyzer runs say
    def acls(k, cid):
        v = official[k]["cases"][cid]
        return "accept" if v[0] == "accept" else v[1] + " error"
    o += ["", "## Cases where BigQuery differs from the expectation written beforehand", "",
          "The expectation in `cases.json` was written from the documentation before any tool was run. "
          "\"other error\" is any rejection whose message does not start with `Syntax error`.", "",
          "| case | expectation | BigQuery | goccy | redivis |", "|---|---|---|---|---|"]
    exp_map = {"accept": "accept", "syntax_error": "syntax", "semantic_error": "other"}
    unexpected = []
    for cid in sorted(bq):
        if exp_map[cases[cid]["expected"]] != bq[cid]:
            unexpected.append(cid)
            b = "accept" if bq[cid] == "accept" else bq[cid] + " error"
            o.append("| %s %s | %s | %s | %s | %s |" % (
                cid, name_of[cid], cases[cid]["expected"], b, acls("goccy", cid), acls("redivis", cid)))
    result["bigquery_differs_from_expectation"] = unexpected

    # per-case table
    o += ["", "## Per case", "", "| case | BigQuery | goccy | redivis | rust-wasmtime |", "|---|---|---|---|---|"]
    for cid in sorted(bq):
        def cell(k):
            v = official[k]["cases"][cid]
            return "accept" if v[0] == "accept" else "reject (%s)" % v[1]
        b = "accept" if bq[cid] == "accept" else "reject (%s)" % bq[cid]
        o.append("| %s %s | %s | %s | %s | %s |" % (cid, name_of[cid], b, cell("goccy"), cell("redivis"), cell("rust-wasmtime")))
    with open(os.path.join(outdir, "official-vs-bigquery.md"), "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(o) + "\n")
    with open(os.path.join(outdir, "comparison.json"), "w", encoding="utf-8", newline="\n") as f:
        json.dump(result, f, ensure_ascii=False, indent=1)
        f.write("\n")
    print(table)
    for key in official:
        r = result["official"][key]
        print(key, "verdict differences", len(r["verdict_differences"]), "class differs", len(r["error_class_differs"]),
              "columns", r["output_columns"]["columns"], "equal", r["output_columns"]["equal"],
              "cases", r["output_columns"]["cases"])


if __name__ == "__main__":
    main()
