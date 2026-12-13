#!/usr/bin/env python3
"""Official native binaries against the WebAssembly builds, against each other and against BigQuery.

usage: compare_native.py <research/googlesql-analyzer dir> <redivis out dir> <goccy out dir> <output dir>
  <redivis out dir>  output of redivis_dump.mjs / redivis_requests.mjs on the corpus (results.json, ast/*.resolved.json)
  <goccy out dir>    output of gsqldump on the corpus (results.json, ast/*.ast.txt)   -- both are NOT committed
Reads official-native/results/*.json, corpus/cases.json, corpus/bigquery/results.json.
Writes native-vs-wasm.md, native-vs-native.md, native-vs-bigquery.md, comparison.json.

The causes are notes written by a person. A finite number of agreeing cases is not a proof.
"""
import json, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from astcmp import tree_from_text, tree_from_proto_json, canon, all_tokens
from collections import Counter

TOOL_CAUSES = {  # differences that come from the pre-built tool (execute_query), not from the analyzer
    "name_path": "the tool registers a table only under ONE name (`CREATE TABLE` with a multi-part path fails: "
                 "\"Table names with sub-catalogs are not supported\"); the case refers to the table as a path "
                 "(`p`.d.t, `p`.`d`.`t` or p.d.t). The WebAssembly probes register every name form in nested catalogs",
    "pseudo": "pseudo-columns (_PARTITIONTIME, _TABLE_SUFFIX) cannot be declared through `CREATE TABLE` of the tool; "
              "the WebAssembly probes add them to the catalog",
    "tool_apply": "the analyzer accepted the statement; the error comes from the tool's own handling of the "
                  "statement after analysis (UNIMPLEMENTED ... not accessed)",
    "udf_catalog": "the persistent UDF is registered by `CREATE FUNCTION` in the tool (function group "
                   "`Lazy_resolution_function`, named argument) and through `custom_function` of the catalog proto in "
                   "the WebAssembly probe (group `flowtract_udf`, unnamed argument): a difference of the catalogs",
}


ERR_CAUSE = {
    "156": "same message; the name of the function is printed with the function group of each catalog "
           "(`Lazy_resolution_function:` / `FLOWTRACT_UDF:`), see the cause of case 155",
    "181": "same message; the suggestion \"Did you mean ...\" lists names of the catalog, and the catalogs differ "
           "(nested catalogs with every name form in the WebAssembly probe)",
}


BRIDGE_CAUSE = {
    "p02": "TIMESTAMP literal with a named time zone (`Asia/Tokyo`): the native build folds it (2025-12-31 15:00:00+00), the module "
           "rejects it (\"Invalid TIMESTAMP literal\"): it has no time zone database. The module rejects more; it does not produce another value",
    "p04": "as p02 (`America/New_York`)",
    "p08": "`CAST('2026-01-01 00:00:00 Asia/Tokyo' AS TIMESTAMP)`: the native build folds the cast into a TIMESTAMP literal, the module "
           "cannot evaluate it without a time zone database and leaves `Cast(STRING -> TIMESTAMP)` over the STRING literal. Both trees "
           "denote the same expression; the shape differs (a converter sees a cast instead of a literal)",
    "p83": "MEANING DIFFERS WITHOUT A DIAGNOSTIC. `SAFE_CAST('2026-01-01 00:00:00 Asia/Tokyo' AS TIMESTAMP)`: the native build folds it "
           "to the TIMESTAMP literal 2025-12-31 15:00:00+00; the module, which has no time zone database, cannot convert the string, and "
           "SAFE_CAST turns that failure into the literal NULL of type TIMESTAMP. Both accept; the trees denote different values. "
           "(The goccy module, which reads a tz database from the host, folds to the same value as the native build.)",
    "p86": "a STRING literal with a named time zone coerced to TIMESTAMP (comparison): folded by the native build, rejected by the module "
           "(\"Could not cast literal ... to type TIMESTAMP\"). The module rejects more",
    "p88": "as p86 (function argument)",
    "p90": "as p86 (IN list)",
    "p91": "as p02 (`Etc/UTC`, `GMT`: the module knows `UTC` and fixed offsets such as `UTC+9` only)",
    "p94": "as p02 (`America/Los_Angeles`)",
    "p96": "RANGE<TIMESTAMP> literal with a named time zone: rejected by the module (\"Invalid time zone: Asia/Tokyo\"). The module rejects more",
}


def load(p):
    with open(p, encoding="utf-8") as f:
        return json.load(f)


def norm_err(e):
    e = (e or "").strip()
    e = re.sub(r"^(INVALID_ARGUMENT|OUT_OF_RANGE|UNIMPLEMENTED|INTERNAL|NOT_FOUND): ", "", e)
    e = re.sub(r" \[at \d+:\d+\]$", "", e)
    return e.replace("Lazy_resolution_function:", "")


def norm_type(t):
    return t.replace("DOUBLE", "FLOAT64") if t else t


def last_ast(c):
    st = [s for s in c.get("statements", []) if s["verdict"] == "accepted" and "ast" in s]
    return st[-1]["ast"] if st else None


def cause_of_verdict_diff(n, w):
    e = n.get("error") or ""
    if "Table not found" in e:
        return "name_path"
    if "_PARTITIONTIME" in e or "_TABLE_SUFFIX" in e or "_PARTITIONDATE" in e:
        return "pseudo"
    if e.startswith("UNIMPLEMENTED"):
        return "tool_apply"
    return None


def one_line(t, n=170):
    t = " ".join((t or "").split()).replace("|", "\\|")
    return t if len(t) <= n else t[:n - 1] + "…"


def main():
    root, redivis_dir, goccy_dir, outdir = sys.argv[1:]
    os.makedirs(outdir, exist_ok=True)
    res = lambda n: {c["case"]: c for c in load(os.path.join(root, "official-native/results", n))["cases"]}
    n10, n12 = res("results.native-2026.10.3.json"), res("results.native-2026.12.2.json")
    r10, r12 = res("results.native-2026.10.3.rewritten-paths.json"), res("results.native-2026.12.2.rewritten-paths.json")
    red = {c["case"]: c for c in load(os.path.join(redivis_dir, "results.json"))["cases"]}
    goc = {c["case"]: c for c in load(os.path.join(goccy_dir, "results.json"))["cases"]}
    names = sorted(n10)
    summary = {}

    # ---------------------------------------------------------------- native 2026.10.3 vs redivis (same upstream)
    L = ["# Official native binary against the WebAssembly builds\n",
         "Generated by `scripts/compare_native.py`. 239 corpus cases. native = official pre-built `execute_query` "
         "(Linux x86_64) of release 2026.10.3; redivis = redivis/googlesql-wasm v0.3.0 (built from the same release, "
         "3 patches); goccy = goccy/googlesql-wasm v0.4.0 (upstream commit of 2026-01-30).\n",
         "A finite number of agreeing cases is not a proof of agreement. The causes are notes written by a person.\n"]
    for label, nat in (("corpus text as it is", n10), ("table paths rewritten to the one-name form (`--rewrite-paths`)", r10)):
        diffs = [k for k in names if nat[k]["verdict"] != red[k]["verdict"]]
        both_acc = [k for k in names if nat[k]["verdict"] == "accepted" and red[k]["verdict"] == "accepted"]
        both_rej = [k for k in names if nat[k]["verdict"] == "rejected" and red[k]["verdict"] == "rejected"]
        L.append("\n## Verdicts, native 2026.10.3 against redivis — %s\n" % label)
        L.append("native accepts %d, rejects %d; redivis accepts %d, rejects %d. Same verdict in %d of %d; both accept %d; both reject %d.\n"
                 % (sum(1 for k in names if nat[k]["verdict"] == "accepted"), sum(1 for k in names if nat[k]["verdict"] != "accepted"),
                    sum(1 for k in names if red[k]["verdict"] == "accepted"), sum(1 for k in names if red[k]["verdict"] != "accepted"),
                    len(names) - len(diffs), len(names), len(both_acc), len(both_rej)))
        cc = Counter()
        if diffs:
            L.append("| case | native | redivis | cause |\n|---|---|---|---|")
            for k in diffs:
                cz = cause_of_verdict_diff(nat[k], red[k])
                cc[cz or "not explained"] += 1
                L.append("| %s | %s %s | %s %s | %s |" % (k, nat[k]["verdict"], one_line(nat[k].get("error"), 90), red[k]["verdict"],
                                                       one_line(red[k].get("error"), 90), TOOL_CAUSES.get(cz, "NOT EXPLAINED")))
            L.append("\nBy cause: " + ", ".join("%s %d" % kv for kv in sorted(cc.items())) + ".\n")
        errd = [k for k in both_rej if norm_err(nat[k].get("error")) != norm_err(red[k].get("error"))]
        L.append("Error text among the %d cases both reject (status prefix and `[at l:c]` removed): equal in %d, different in %d.\n"
                 % (len(both_rej), len(both_rej) - len(errd), len(errd)))
        if errd:
            L.append("| case | native | redivis | cause |\n|---|---|---|---|")
            for k in errd:
                L.append("| %s | %s | %s | %s |" % (k, one_line(nat[k].get("error")), one_line(red[k].get("error")), ERR_CAUSE.get(k[:3], "NOT EXPLAINED")))
        summary["native10_vs_redivis/" + label[:6]] = {"same_verdict": len(names) - len(diffs), "both_accept": len(both_acc),
                                                        "both_reject": len(both_rej), "verdict_diff_causes": dict(cc), "error_text_diff": errd}

    # AST: native (rewritten paths) vs redivis proto
    L.append("\n## Resolved AST, native 2026.10.3 (debug text) against redivis (proto), cases both accept\n")
    L.append("The two forms are brought to one canonical form by `scripts/astcmp.py` (node kinds and nesting; for literals type "
             "and — for INT64, BOOL, STRING, NULL — value; column references with column id; functions with signature; casts; table scans; "
             "parameters). Other scalar fields are NOT compared; TIMESTAMP/DATE literal VALUES are not compared here (the pre-built "
             "tool folds them in America/Los_Angeles, the WebAssembly probe in UTC; see probes.md and bridge-native-vs-wasm.md).\n")
    same, rows, colrows = 0, [], []
    compared = 0
    for k in names:
        p = os.path.join(redivis_dir, "ast", k + ".resolved.json")
        a = last_ast(r10[k])
        if r10[k]["verdict"] != "accepted" or red[k]["verdict"] != "accepted" or a is None or not os.path.exists(p):
            continue
        compared += 1
        ta, tb = tree_from_text(a), tree_from_proto_json(load(p))
        if [canon(x) for x in ta] == [canon(x) for x in tb]:
            same += 1
        else:
            ca, cb = Counter(sum((all_tokens(x) for x in ta), [])), Counter(sum((all_tokens(x) for x in tb), []))
            rows.append((k, sorted((ca - cb).elements()), sorted((cb - ca).elements())))
        nc = [(c["name"], norm_type(c["type"])) for c in r10[k].get("output_columns", [])]
        wc = [(c["name"], norm_type(c["type"])) for c in red[k].get("output_columns", [])]
        if nc and wc and nc != wc:  # only where both probes report output columns (queries)
            colrows.append((k, nc, wc))
    L.append("Compared %d cases: canonical form equal in %d, different in %d. Output columns (name, type; DOUBLE = FLOAT64): different in %d.\n"
             % (compared, same, len(rows), len(colrows)))
    AST_CAUSE = {"155": TOOL_CAUSES["udf_catalog"],
                 "134": "AnalyzerOptions.preserve_column_aliases: true by default in C++ (the tool), false when the options come from an "
                        "AnalyzerOptionsProto that does not set it (the WebAssembly probe). With false the internal column of "
                        "`AGGREGATE SUM(..) AS total` is named `$agg1` instead of `total` (same column id, same output column). An option "
                        "of the probe, not a difference of the builds: bridge_native, given the request bytes of the probe, answers with "
                        "the same bytes as the module"}
    if rows:
        L.append("| case | only in native | only in redivis | cause |\n|---|---|---|---|")
        for k, a, b in rows:
            L.append("| %s | %s | %s | %s |" % (k, one_line("; ".join(a), 200), one_line("; ".join(b), 200), AST_CAUSE.get(k[:3], "NOT EXPLAINED")))
    for k, a, b in colrows:
        L.append("\ncolumns differ: %s native %s redivis %s" % (k, a, b))
    summary["ast_native10_vs_redivis"] = {"compared": compared, "equal": same, "different": [r[0] for r in rows], "column_diff": [r[0] for r in colrows]}

    # same request bytes to the native build of the unpatched source and to the module
    L.append("\n## Same request bytes: bridge_native (unpatched official source, native x86_64) against the WebAssembly module of the same release\n")
    L.append("`scripts/redivis_requests.mjs` writes every AnalyzeRequest it sends to the module; `bridge_native` "
             "(`scripts/build_bridge_native.sh`) is given the same bytes. Answers are compared byte by byte "
             "(`scripts/compare_bridge.py`): the serialized AnalyzeResponse (Resolved AST proto) or the error text. "
             "Catalog, options, default time zone (UTC) and feature list are therefore identical on both sides.\n")
    L.append("| builds, request set | requests | both answer with a proto: identical bytes | different bytes | both answer with an error: identical text | different text | one accepts, the other rejects |\n|---|---|---|---|---|---|---|")
    notes, diffsets = [], {}
    N10, N12 = "2026.10.3: bridge_native / redivis v0.3.0 module", "2026.12.2: bridge_native / module built here with the redivis recipe"
    sets = []
    for n in ("corpus", "probes", "probes-tz"):
        sets.append((n, "bridge-native-vs-redivis.%s.json" % n, N10 + " under Node"))
        sets.append((n, "wasmtime-redivis.%s.json" % n, N10 + " under wasmtime (default stack limit)"))
    sets.append(("probes", "wasmtime-redivis.probes.stack1024.json", N10 + " under wasmtime (max_wasm_stack 1024 KiB)"))
    for n in ("corpus", "probes", "probes-tz"):
        sets.append((n, "bridge-native-vs-own-wasm-2026.12.2.%s.json" % n, N12 + " under Node"))
        sets.append((n, "wasmtime-own-wasm-2026.12.2.%s.json" % n, N12 + " under wasmtime (default stack limit)"))
    sets.append(("probes", "wasmtime-own-wasm-2026.12.2.probes.stack1024.json", N12 + " under wasmtime (max_wasm_stack 1024 KiB)"))
    for n in ("corpus", "probes", "probes-tz"):
        sets.append((n, "bridge-native-vs-own-wasm-2026.12.2.%s.fold-off.json" % n, "2026.12.2, BOTH built with literal folding off (FT_NO_FOLD=1), module under Node"))
    for z in ("Asia-Tokyo", "America-Los_Angeles"):
        sets.append(("probes-tz", "bridge-native-vs-own-wasm-2026.12.2.probes-tz.default-%s.json" % z, N12 + " under Node, default time zone of the request " + z.replace("-", "/", 1)))
    for n, f, who in sets:
        p = os.path.join(root, "official-native/results", f)
        if os.path.exists(p):
            d = load(p); t = d["summary"]
            L.append("| %s, %s | %d | %d | %d | %d | %d | %d |" % (who, n, t["requests"], t["both_proto_identical"], t["both_proto_different"], t["both_error_identical"], t["both_error_different"], t["verdict_different"]))
            summary[f[:-5]] = t
            for r in d["differences"] if f == "bridge-native-vs-redivis.probes.json" else []:
                notes.append("\n* %s: %s" % (r["case"], BRIDGE_CAUSE.get(r["case"].split("_")[0], "NOT EXPLAINED")))
            diffsets[f] = [(r["case"], r.get("a"), r.get("b"), r.get("a_sha256"), r.get("b_sha256"), r.get("b_error")) for r in d["differences"]]
    L += notes
    same = diffsets.get("bridge-native-vs-redivis.probes.json") == diffsets.get("bridge-native-vs-own-wasm-2026.12.2.probes.json")
    L.append("\nThe differing probe cases of the 2026.12.2 rows compared with those of the 2026.10.3 rows (case, kind, hashes, error text): %s "
             % ("IDENTICAL" if same else "NOT IDENTICAL") +
             "(`results/bridge-native-vs-own-wasm-2026.12.2.probes.json`). The requests of the 2026.12.2 rows are the same bytes "
             "as those of the 2026.10.3 rows (feature list of 2026.10.3, 261 features).")
    L.append("\nReading the table: `probes-tz` are the cases of `comparison/probes-tz.md` (all differences there have the cause "
             "named above, the missing time zone database). Under wasmtime with its default stack limit one probe (p145, a sum of "
             "400 terms) ends in the trap `call stack exhausted`; it is counted as \"one accepts, the other rejects\". "
             "With a named default time zone in the request the module answers every request with `Invalid time zone: <name>`. "
             "Per request, the sha256 of the request and of both answers are in `results/<file>.hashes.tsv`; the answers under "
             "Node and under wasmtime are compared in `results/wasmtime-*.node.json`.")
    L.append("")
    # native text vs goccy text (older upstream)
    L.append("\n## Resolved AST debug text, native against goccy (upstream 2026-01-30)\n")
    for lab, nat in (("2026.10.3", r10), ("2026.12.2", r12)):
        cmpn = eq = 0; d = []
        for k in names:
            g = goc[k]
            gs = [s for s in g.get("statements", []) if s.get("ast_file")]
            a = last_ast(nat[k])
            if a is None or not gs or nat[k]["verdict"] != "accepted" or g["verdict"] != "accepted":
                continue
            cmpn += 1
            gt = open(os.path.join(goccy_dir, "ast", gs[-1]["ast_file"]), encoding="utf-8").read().strip()
            if gt == a.strip():
                eq += 1
            else:
                d.append(k)
        L.append("native %s: %d cases both accept with a debug text; text byte-identical in %d, different in %d (%s).\n"
                 % (lab, cmpn, eq, len(d), ", ".join(x[:3] for x in d) or "-"))
        summary["text_native%s_vs_goccy" % lab] = {"compared": cmpn, "identical": eq, "different": d}
    open(os.path.join(outdir, "native-vs-wasm.md"), "w", encoding="utf-8", newline="\n").write("\n".join(L) + "\n")

    # ---------------------------------------------------------------- native vs native
    L = ["# Official native binaries: release 2026.10.3 against release 2026.12.2\n",
         "Generated by `scripts/compare_native.py`. Same cases (239 corpus, 148 probes), same flags, same catalog prelude.\n"]
    pr = lambda rel, suf: res("probes.native-%s%s.json" % (rel, suf))
    for label, a, b in (("corpus text as it is", n10, n12), ("table paths rewritten", r10, r12),
                        ("probe cases (official-native/probes), default time zone of the tool", pr("2026.10.3", ""), pr("2026.12.2", "")),
                        ("probe cases, script mode with time zone UTC", pr("2026.10.3", ".utc-script"), pr("2026.12.2", ".utc-script"))):
        all_names, names = names, sorted(a)
        vd = [k for k in names if a[k]["verdict"] != b[k]["verdict"]]
        ed = [k for k in names if a[k]["verdict"] == b[k]["verdict"] and (a[k].get("error") or "") != (b[k].get("error") or "")]
        ad = [k for k in names if a[k]["verdict"] == "accepted" and b[k]["verdict"] == "accepted" and
              [s.get("ast") for s in a[k]["statements"]] != [s.get("ast") for s in b[k]["statements"]]]
        acc = sum(1 for k in names if a[k]["verdict"] == "accepted" and b[k]["verdict"] == "accepted")
        L.append("\n## %s\n\nVerdict different: %d. Error text different (same verdict): %d. Resolved AST debug text different among the %d cases both accept: %d.\n"
                 % (label, len(vd), len(ed), acc, len(ad)))
        for k in vd + ed + ad:
            L.append("* %s: 2026.10.3 %s %s / 2026.12.2 %s %s" % (k, a[k]["verdict"], one_line(a[k].get("error")), b[k]["verdict"], one_line(b[k].get("error"))))
        summary["native10_vs_native12/" + label[:24]] = {"cases": len(names), "verdict_diff": vd, "error_text_diff": ed, "ast_text_diff": ad, "both_accept": acc}
        names = all_names
    # what the comparison above does NOT look at: every other stored field, compared here mechanically
    L.append("\n## Stored fields outside the comparison\n")
    L.append("Compared above: `verdict`, `error` (the `ERROR:` text on stdout) and the Resolved AST debug text. NOT compared: "
             "`stderr` (log lines of the tool). Stored fields of the corpus results (text as it is) that differ between the releases:\n")
    other = [(k, f) for k in sorted(n10) for f in sorted(set(n10[k]) | set(n12[k])) if n10[k].get(f) != n12[k].get(f)]
    for k, f in other:
        x, y = str(n10[k].get(f)), str(n12[k].get(f))
        L.append("* %s, field `%s`: 2026.10.3 `%s` / 2026.12.2 `%s`" % (k, f, one_line(x)[:110], one_line(y)[:110]))
    if not other:
        L.append("* none")
    L.append("\nCase 151 is the one the tool refuses after analysis (tool limit 7 in the README): its stderr names the line of "
             "`resolved_ast.cc` that reports the refusal, and that upstream source line number differs between the releases.")
    open(os.path.join(outdir, "native-vs-native.md"), "w", encoding="utf-8", newline="\n").write("\n".join(L) + "\n")

    # ---------------------------------------------------------------- native vs BigQuery
    cases = {c["id"]: c for c in load(os.path.join(root, "corpus/cases.json"))}
    bqres = {e["id"]: e for e in load(os.path.join(root, "corpus/bigquery/results.json"))}

    def bq_class(e):
        d = e["dry_run"]
        return "accept" if d["verdict"] == "accept" else ("syntax" if d["error"]["kind"] == "syntax" else "other")
    bq = {i: bq_class(e) for i, e in bqres.items()}
    L = ["# Official native binaries against BigQuery\n",
         "Generated by `scripts/compare_native.py`; the columns are those of `comparison/official-vs-bigquery.md`. "
         "239 cases; BigQuery (dry run) accepts %d, rejects %d with a message starting `Syntax error:` and %d with another message.\n"
         % (sum(v == "accept" for v in bq.values()), sum(v == "syntax" for v in bq.values()), sum(v == "other" for v in bq.values())),
         "The rows of the pre-built tool are NOT comparable one to one with the WebAssembly rows of the other table: the tool cannot "
         "register multi-part table names or pseudo-columns (see native-vs-wasm.md). A finite number of agreeing cases is not a proof.\n",
         "| candidate | verdict equals BigQuery (of 239) | accepts what BigQuery accepts | FALSE ACCEPT, BigQuery: syntax error | FALSE ACCEPT, BigQuery: other error | false reject (BigQuery accepts) | both reject |",
         "|---|---|---|---|---|---|---|"]
    detail = []
    for label, nat in (("native 2026.10.3, corpus text as it is", n10), ("native 2026.12.2, corpus text as it is", n12),
                       ("native 2026.10.3, table paths rewritten", r10), ("native 2026.12.2, table paths rewritten", r12),
                       ("(for reference) redivis WASM 2026.10.3, this run", red)):
        t = Counter(); fl = []
        for k in names:
            b, v = bq[k[:3]], ("accept" if nat[k]["verdict"] == "accepted" else "reject")
            if b == "accept":
                t["both_accept" if v == "accept" else "false_reject"] += 1
            elif v == "accept":
                t["fa_syntax" if b == "syntax" else "fa_other"] += 1
            else:
                t["both_reject"] += 1
            if (b == "accept") != (v == "accept"):
                fl.append((k, "false reject" if b == "accept" else "FALSE ACCEPT", nat[k].get("error") or bqres[k[:3]]["dry_run"].get("error", {}).get("message", "")))
        L.append("| %s | %d | %d | %d | %d | %d | %d |" % (label, t["both_accept"] + t["both_reject"], t["both_accept"], t["fa_syntax"], t["fa_other"], t["false_reject"], t["both_reject"]))
        detail.append((label, fl))
        summary["bq/" + label] = dict(t)
    for label, fl in detail:
        L.append("\n## %s — verdict differences (%d)\n\n| case | kind | message of the side that rejects |\n|---|---|---|" % (label, len(fl)))
        for k, kind, msg in fl:
            L.append("| %s | %s | %s |" % (k, kind, one_line(msg, 200)))
    # output columns against BigQuery (SELECT cases)
    L.append("\n## Output columns of the SELECT cases both accept (native 2026.10.3, table paths rewritten)\n")
    ncmp = ncol = nd = 0; rows = []
    for k in names:
        e = bqres[k[:3]]["dry_run"]
        if e["verdict"] != "accept" or e.get("statement_type") != "SELECT" or r10[k]["verdict"] != "accepted" or not r10[k].get("output_columns"):
            continue
        ncmp += 1
        bc = [(c["name"], ("ARRAY<%s>" % c["type"]) if c.get("mode") == "REPEATED" and not c["type"].startswith("ARRAY") else c["type"]) for c in e.get("schema", [])]
        nc = [(c["name"], norm_type(c["type"])) for c in r10[k]["output_columns"]]
        for i in range(max(len(bc), len(nc))):
            ncol += 1
            x = bc[i] if i < len(bc) else None; y = nc[i] if i < len(nc) else None
            if x != y and not (x and y and x[0] == y[0] and re.sub(r"\s+", "", str(x[1])).upper().startswith(("STRUCT", "RECORD", "ARRAY<STRUCT", "ARRAY<RECORD")) ):
                nd += 1; rows.append((k, i + 1, x, y))
    L.append("Compared %d cases, %d columns; name and type different in %d (STRUCT columns compared by name only).\n" % (ncmp, ncol, nd))
    for k, i, x, y in rows:
        L.append("* %s column %d: BigQuery %s, native %s" % (k, i, x, y))
    summary["bq_columns"] = {"cases": ncmp, "columns": ncol, "different": [(r[0], r[1]) for r in rows]}
    open(os.path.join(outdir, "native-vs-bigquery.md"), "w", encoding="utf-8", newline="\n").write("\n".join(L) + "\n")
    json.dump(summary, open(os.path.join(outdir, "comparison.json"), "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1, sort_keys=True)
    print(json.dumps(summary, ensure_ascii=False)[:3000])


main()
