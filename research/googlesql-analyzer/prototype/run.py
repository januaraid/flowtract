#!/usr/bin/env python3
"""Driver of the prototype (research code, not product code).

Runs the eight steps end to end and writes reports:

    1  SQL from the output of `flowtract-dev read ... --format json`      (fixture)
       or from a directory of cases / a file of similar statements        (corpus, similar)
    2  the catalog handed to the analyzer (see README: where the schema comes from)
    3-4  gsql-handover: official analyzer (WebAssembly build) -> Resolved AST, official proto -> JSON
    5  one hand-over document per statement, passed to
    6-8  gsql-convert: Lean executable; parses, converts into Flowtract.Sql.Query or rejects

Every tool and every input is named on the command line; nothing is searched for and
nothing is written outside --work. Standard library only.

    python run.py corpus  --corpus <dir> ...common options...
    python run.py similar ...common options...
    python run.py fixture --flowtract-dev <exe> --reader <exe> --shop <testdata/shop> ...common options...
    python run.py terms   ...common options...   (elaborates the rendered terms of the earlier runs with Lean)
    python run.py mutate  --handover <a hand-over document> ...common options...   (alters every field in turn)

common options: --helper <gsql-handover> --converter <gsql-convert> --module <googlesql.wasm>
                --schemas <dir of the analyzer's .proto files> --work <output dir> [--module-cache <file>]
"""
import argparse
import hashlib
import json
import pathlib
import statistics
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
DETERMINISTIC = ("*.handover.json", "*.response.pb", "analysis.json", "*.converted.json")


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def run(cmd, **kw):
    t0 = time.perf_counter()
    p = subprocess.run([str(c) for c in cmd], capture_output=True, **kw)
    return p, (time.perf_counter() - t0) * 1000


def analyse_and_convert(a, name, statements, catalog_path, twice=True):
    """Steps 2-8 for a list of {id, sql[, parameters]}. Returns one record per statement."""
    work = pathlib.Path(a.work) / name
    work.mkdir(parents=True, exist_ok=True)
    stm = work / "statements.json"
    stm.write_text(json.dumps({"statements": statements}, ensure_ascii=False, indent=1) + "\n", encoding="utf-8", newline="\n")
    runs = []
    for n in (1, 2) if twice else (1,):
        out = work / f"run{n}"
        out.mkdir(exist_ok=True)
        for old in out.iterdir():
            old.unlink()
        cmd = [a.helper, "--module", a.module, "--schemas", a.schemas, "--catalog", catalog_path,
               "--statements", stm, "--out", out]
        if a.module_cache:
            cmd += ["--module-cache", a.module_cache]
        p, helper_ms = run(cmd)
        if p.returncode != 0:
            sys.exit(f"gsql-handover failed ({p.returncode}): {p.stderr.decode(errors='replace')[:2000]}")
        files = sorted(out.glob("*.handover.json"))
        lst = out / "handover.list"
        lst.write_text("".join(f"{f}\n" for f in files), encoding="utf-8", newline="\n")
        p, conv_ms = run([a.converter, out, "@" + str(lst)])
        if p.returncode != 0:
            sys.exit(f"gsql-convert failed ({p.returncode}): {p.stderr.decode(errors='replace')[:2000]}")
        lst.unlink()
        runs.append({"out": out, "helper_ms": helper_ms, "converter_ms": conv_ms,
                     "converter_times": json.loads(p.stdout.decode())})
    out = runs[0]["out"]
    timing = json.loads((out / "timing.json").read_text(encoding="utf-8"))
    analyze_ms = {c["id"]: c for c in timing["cases"]}
    conv_us = {c["id"]: c for c in runs[0]["converter_times"]}
    records = []
    for s in statements:
        h = json.loads((out / f"{s['id']}.handover.json").read_text(encoding="utf-8"))
        c = json.loads((out / f"{s['id']}.converted.json").read_text(encoding="utf-8"))
        r = {"id": s["id"], "sql": s["sql"], "analyzer": h["verdict"], "converter": c["converter"]}
        if h["verdict"] == "rejected":
            r["analyzer_error"] = h["error"]
        else:
            r["ast_sha256"] = sha(json.dumps(h["resolved"], sort_keys=True, separators=(",", ":")).encode())
            r["node_kind"] = next(iter(h["resolved"]))
            r["handover_bytes"] = (out / f"{s['id']}.handover.json").stat().st_size
            r["response_bytes"] = (out / f"{s['id']}.response.pb").stat().st_size
        for k in ("reason", "term", "source", "output_columns"):
            if k in c:
                r[k] = c[k]
        t = analyze_ms.get(s["id"], {})
        r["ms"] = {"encode": t.get("encode_ms"), "analyze": t.get("analyze_ms"), "to_json": t.get("to_json_ms"),
                   "lean_parse": conv_us[s["id"]]["parse_us"] / 1000, "lean_convert": conv_us[s["id"]]["convert_us"] / 1000}
        records.append(r)
    summary = {"statements": len(statements), "helper_process_ms": [round(x["helper_ms"]) for x in runs],
               "converter_process_ms": [round(x["converter_ms"]) for x in runs],
               "module_load_ms": timing.get("module_load_ms"), "init_ms": timing.get("init_ms")}
    if twice:
        a_files = {f.name: sha(f.read_bytes()) for pat in DETERMINISTIC for f in runs[0]["out"].glob(pat)}
        b_files = {f.name: sha(f.read_bytes()) for pat in DETERMINISTIC for f in runs[1]["out"].glob(pat)}
        summary["determinism"] = {"files_compared": len(a_files), "identical": a_files == b_files}
    return records, summary


def reason_class(r):
    if r["analyzer"] == "rejected":
        return "analyzer rejected"
    if r["converter"] == "rejected":
        return "converter rejected: " + r["reason"]["class"]
    return r["converter"]


def stats(records, summary):
    classes = {}
    for r in records:
        classes[reason_class(r)] = classes.get(reason_class(r), 0) + 1
    acc = [r for r in records if r["analyzer"] == "accepted"]
    def dist(xs):
        xs = sorted(x for x in xs if x is not None)
        return None if not xs else {"median": round(statistics.median(xs), 3), "p95": round(xs[int(len(xs) * 0.95) - 1], 3), "max": round(xs[-1], 3)}
    return {**summary, "by_class": dict(sorted(classes.items())),
            "handover_bytes": dist([r["handover_bytes"] for r in acc]),
            "response_pb_bytes": dist([r["response_bytes"] for r in acc]),
            "ms_per_statement": {k: dist([r["ms"][k] for r in (acc if k != "analyze" and k != "encode" else records)])
                                 for k in ("encode", "analyze", "to_json", "lean_parse", "lean_convert")}}


def md_escape(s):
    return str(s).replace("|", "\\|").replace("\n", " ")


def verdict_cell(r):
    if r["analyzer"] == "rejected":
        return "rejected", "—"
    if r["converter"] == "rejected":
        x = r["reason"]
        return "accepted", f"rejected · {x['class']} · `{x['at'].split('.', 1)[-1] if len(x['at']) < 90 else '…' + x['at'][-80:]}` · {x['detail'][:140]}"
    gap = "" if r["converter"] == "converted" else " (query only: " + r["source"]["schema_gap"][:60] + "…)"
    return "accepted", f"**{r['converter']}**{gap}"


def write_table(path, title, intro, records, st):
    lines = [f"# {title}", "", intro, "", "```json", json.dumps(st, indent=1), "```", "",
             "| statement | analyzer | converter |", "| --- | --- | --- |"]
    for r in records:
        a_, c_ = verdict_cell(r)
        lines.append(f"| {r['id']} | {a_} | {md_escape(c_)} |")
    lines += ["", "## Model terms of the converted statements", ""]
    for r in records:
        if "term" in r:
            lines += [f"`{r['id']}` — output columns " + ", ".join(f"{c['name']} {c['type']}" for c in r["output_columns"]), "",
                      "```lean", r["term"], "```", ""]
    pathlib.Path(path).write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")


def cmd_corpus(a):
    corpus = pathlib.Path(a.corpus)
    params = {pathlib.Path(c["file"]).stem: c.get("parameters") or [] for c in json.loads((corpus / "cases.json").read_text(encoding="utf-8"))}
    statements = [{"id": f.stem, "sql": f.read_text(encoding="utf-8"),
                   "parameters": [{"name": p["name"], "type": p["type"]} for p in params.get(f.stem, [])]}
                  for f in sorted((corpus / "cases").glob("*.sql"))]
    records, summary = analyse_and_convert(a, "corpus", statements, corpus / "schema.json")
    st = stats(records, summary)
    out = pathlib.Path(a.work)
    (out / "corpus.results.json").write_text(json.dumps({"summary": st, "cases": [{k: v for k, v in r.items() if k != "sql"} for r in records]}, indent=1, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    write_table(out / "corpus.results.md", "Corpus: analyzer verdict and converter verdict per case",
                "One row per case of the shared corpus (the case files are not part of this directory). "
                "A finite corpus is not a proof of anything.", records, st)
    print(json.dumps(st, indent=1))


def cmd_similar(a):
    spec = json.loads((HERE / "experiments" / "similar.json").read_text(encoding="utf-8"))
    statements = [{"id": f"{g['id']}__{s['id']}", "sql": s["sql"]} for g in spec["groups"] for s in g["statements"]]
    records, summary = analyse_and_convert(a, "similar", statements, HERE / "experiments" / "catalog.json")
    by_id = {r["id"]: r for r in records}
    lines = ["# Similar statements: what the analyzer merges, what the converter merges", "",
             "Per group: the statements, the analyzer's verdict, a label of the Resolved AST (equal labels = the analyzer "
             "returned byte-identical ASTs, so the difference is lost **before** the converter), the converter's verdict, and a "
             "label of the model term (equal labels = same `Query` term).", ""]
    merged_by_analyzer, merged_by_converter = [], []
    for g in spec["groups"]:
        lines += [f"## {g['id']} — {g['about']}", "", "| | SQL | analyzer | AST | converter | term |", "| --- | --- | --- | --- | --- | --- |"]
        ast_label, term_label = {}, {}
        rows = []
        for s in g["statements"]:
            r = by_id[f"{g['id']}__{s['id']}"]
            al = ast_label.setdefault(r.get("ast_sha256"), f"A{len(ast_label) + 1}") if r["analyzer"] == "accepted" else "—"
            tl = term_label.setdefault((r["term"], json.dumps(r["output_columns"])), f"T{len(term_label) + 1}") if "term" in r else "—"
            a_, c_ = verdict_cell(r)
            if r["analyzer"] == "rejected":
                a_ = "rejected: " + r["analyzer_error"][:90]
            rows.append((s["id"], r, al, tl))
            lines.append(f"| {s['id']} | `{md_escape(s['sql'])}` | {md_escape(a_)} | {al} | {md_escape(c_)} | {tl} |")
        lines.append("")
        for label, r in {tl: r for _, r, _, tl in rows if tl != "—"}.items():
            lines += [f"{label}: `{r['term']}` — output " + ", ".join(f"{c['name']} {c['type']}" for c in r["output_columns"]), ""]
        for i, (ia, ra, ala, tla) in enumerate(rows):
            for ib, rb, alb, tlb in rows[i + 1:]:
                if ala != "—" and ala == alb:
                    merged_by_analyzer.append(f"{g['id']}: {ia} = {ib}")
                elif tla != "—" and tla == tlb:
                    merged_by_converter.append(f"{g['id']}: {ia} = {ib}  (different ASTs, same term)")
        # Same Query term but different output names: not a collision of the result, shown apart.
        terms_only = {}
        for sid, r, _, _ in rows:
            if "term" in r:
                terms_only.setdefault(r["term"], set()).add(json.dumps(r["output_columns"]))
        if any(len(v) > 1 for v in terms_only.values()):
            lines += ["Note: statements of this group share a `Query` term and differ only in the output column names "
                      "(the query term of the model has no names; the conversion result carries them).", ""]
    lines += ["## Pairs the analyzer maps to the same Resolved AST", ""] + [f"* {x}" for x in merged_by_analyzer]
    lines += ["", "## Pairs with different ASTs that the converter maps to the same result", ""] + ([f"* {x}" for x in merged_by_converter] or ["* none"])
    st = stats(records, summary)
    lines += ["", "```json", json.dumps(st, indent=1), "```", ""]
    out = pathlib.Path(a.work)
    (out / "similar.results.md").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    (out / "similar.results.json").write_text(json.dumps({"summary": st, "merged_by_analyzer": merged_by_analyzer,
        "merged_by_converter": merged_by_converter, "cases": records}, indent=1, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({"by_class": st["by_class"], "merged_by_analyzer": merged_by_analyzer, "merged_by_converter": merged_by_converter}, indent=1))


TYPE_NAMES = {"TYPE_INT64": "INT64", "TYPE_BOOL": "BOOL", "TYPE_STRING": "STRING", "TYPE_TIMESTAMP": "TIMESTAMP",
              "TYPE_DATE": "DATE", "TYPE_DOUBLE": "FLOAT64", "TYPE_NUMERIC": "NUMERIC", "TYPE_BYTES": "BYTES"}


def output_schema(handover):
    """The output columns of an analysed query, as a catalog entry needs them; None if a type is not a simple one."""
    stmt = handover["resolved"].get("resolvedQueryStmtNode")
    if stmt is None:
        return None
    cols = []
    for c in stmt.get("outputColumnList", []):
        t = c["column"]["type"]
        if set(t) != {"typeKind"} or t["typeKind"] not in TYPE_NAMES:
            return None
        cols.append({"name": c["name"], "type": TYPE_NAMES[t["typeKind"]], "mode": "NULLABLE"})
    return cols


def cmd_fixture(a):
    shop = pathlib.Path(a.shop)
    real = shop / "artifacts" / "real"
    read_options = {
        "dataform": ["--compiled", real / "dataform" / "compile.json"],
        "dbt": ["--compiled", real / "dbt" / "creation", "--compiled-incremental", real / "dbt" / "incremental",
                "--compiled-full-refresh", real / "dbt" / "full-refresh"],
    }
    sources = json.loads((HERE / "fixture" / "sources.schema.json").read_text(encoding="utf-8"))
    out = pathlib.Path(a.work)
    lines = ["# Fixture `testdata/shop`: from the output of `flowtract read` to the model term", "",
             "Per framework and target: the nodes of the dependency closure in dependency order. The catalog of a node is the "
             "hand-written schema of the external sources plus the output columns the analyzer derived for the nodes before it.", ""]
    all_records = []
    for framework, options in read_options.items():
        for target in a.target:
            p, read_ms = run([a.flowtract_dev, "read", "--reader", a.reader, "--framework", framework, "--dialect", "googlesql",
                              "--engine", "bigquery", *options, "--target", target, "--format", "json"])
            answer = json.loads(p.stdout.decode("utf-8"))
            report = answer["report"]
            lines += [f"## {framework} · {target}", "",
                      f"`flowtract-dev read --framework {framework} … --target {target} --format json`: exit {p.returncode}, "
                      f"outcome `{answer['outcome']}`, {len(p.stdout)} bytes, {round(read_ms)} ms. "
                      f"Closure: {', '.join(report['target']['closure'])}. External sources read: {', '.join(report['target']['sources'])}.", ""]
            nodes = {n["name"]: n for n in report["nodes"]}
            order = [n for n in report["order"] if n in report["target"]["closure"]]
            order += [n for n in report["target"]["closure"] if n not in order]
            catalog = {"project": sources["project"], "tables": list(sources["tables"]), "functions": []}
            lines += ["| node | query | columns in the output of `read` | analyzer | converter | derived output columns |", "| --- | --- | --- | --- | --- | --- |"]
            terms = []
            for name in order:
                node = nodes[name]
                queries = [("create", node["createSql"])]
                if node.get("incremental"):
                    queries.append(("incremental", node["incremental"]["query"]))
                for which, sql in queries:
                    sid = f"{framework}__{name.split('.', 1)[1]}__{which}"
                    cat_path = out / "fixture" / f"{sid}.catalog.json"
                    cat_path.parent.mkdir(parents=True, exist_ok=True)
                    cat_path.write_text(json.dumps(catalog, indent=1) + "\n", encoding="utf-8", newline="\n")
                    records, _ = analyse_and_convert(a, f"fixture/{sid}", [{"id": sid, "sql": sql}], cat_path, twice=False)
                    r = records[0]
                    all_records.append(r)
                    derived = None
                    if r["analyzer"] == "accepted":
                        h = json.loads((out / "fixture" / sid / "run1" / f"{sid}.handover.json").read_text(encoding="utf-8"))
                        derived = output_schema(h)
                    declared = node.get("columns")
                    declared_txt = "none" if not declared else ", ".join(f"{c['name']} {c['type'] or '?'}" for c in declared)
                    a_, c_ = verdict_cell(r)
                    lines.append(f"| {name} | {which} | {declared_txt} | {a_}{'' if a_ == 'accepted' else ': ' + md_escape(r['analyzer_error'][:80])} | {md_escape(c_)} | "
                                 f"{'—' if derived is None else ', '.join(c['name'] + ' ' + c['type'] for c in derived)} |")
                    if "term" in r:
                        terms.append(r)
                    if which == "create" and derived is not None:
                        _, dataset, table = name.split(".")
                        catalog["tables"].append({"dataset": dataset, "name": table, "kind": "table", "columns": derived})
            lines.append("")
            for r in terms:
                lines += [f"`{r['id']}`", "", "```lean", r["term"], "```", "",
                          "Source table as the analyzer was given it: " + ", ".join(f"{c['position']} {c['name']} {c['type']}" for c in r["source"]["columns"]) + ".",
                          ("The schema is expressible in the model." if r["source"]["schema_expressible"] else "**Not expressible in the model:** " + r["source"]["schema_gap"]), ""]
    same = {}
    for r in all_records:
        if "term" in r:
            same.setdefault(r["id"].split("__", 1)[1], set()).add(r["term"])
    lines += ["## Dataform against dbt", ""] + [f"* `{k}`: {'the same term from both frameworks' if len(v) == 1 else 'DIFFERENT terms'}" for k, v in sorted(same.items())] + [""]
    (out / "fixture.results.md").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    (out / "fixture.results.json").write_text(json.dumps(all_records, indent=1, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    print("\n".join(f"{r['id']}: {reason_class(r)}" for r in all_records))


def cmd_terms(a):
    """Elaborates every distinct rendered term against the formal specification (`lake env lean`)."""
    out = pathlib.Path(a.work)
    terms = []
    for f in ("corpus.results.json", "similar.results.json", "fixture.results.json"):
        if (out / f).exists():
            d = json.loads((out / f).read_text(encoding="utf-8"))
            for r in d if isinstance(d, list) else d["cases"]:
                if "term" in r and r["term"] not in terms:
                    terms.append(r["term"])
    lines = ["import Flowtract.Sql.CoreFns", "import Flowtract.Sql.Lowering", "open Flowtract.Sql", ""]
    for i, t in enumerate(terms):
        lines += [f"def t{i} : Query := {t}", f"#eval decide t{i}.OrderFree && (lowerQ Registry.core t{i}).isSome"]
    src = out / "Terms.lean"
    src.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    p, ms = run(["lake", "env", "lean", src], cwd=HERE / "lean")
    answers = p.stdout.decode().split()
    print(json.dumps({"distinct_terms": len(terms), "lean_exit": p.returncode, "ms": round(ms),
                      "all_lower": answers == ["true"] * len(terms), "stderr": p.stderr.decode(errors="replace")[:500]}, indent=1))


def cmd_mutate(a):
    """Mechanical test of "every field is accounted for" on one hand-over document (--handover).

    Three families of altered documents are given to the converter:
      added    one unknown member is added to one JSON object of the Resolved AST
      changed  one scalar value is changed (bool flipped, string extended, number increased)
      removed  one member is removed (what an absent, default-valued proto field looks like)
    For each, the result is compared with the result of the unaltered document."""
    out = pathlib.Path(a.work) / "mutate"
    out.mkdir(parents=True, exist_ok=True)
    for old in out.iterdir():
        old.unlink()
    base = json.loads(pathlib.Path(a.handover).read_text(encoding="utf-8"))
    base_id = base["statement"]["id"]

    def walk(node, path=()):
        yield path, node
        if isinstance(node, dict):
            for k, v in node.items():
                yield from walk(v, path + (k,))
        elif isinstance(node, list):
            for i, v in enumerate(node):
                yield from walk(v, path + (i,))

    def altered(path, f):
        doc = json.loads(json.dumps(base))
        parent, node = None, doc["resolved"]
        for k in path:
            parent, node = node, node[k]
        f(parent, path[-1] if path else None, node)
        return doc

    cases = [("base", (), base)]
    for path, node in walk(base["resolved"]):
        if isinstance(node, dict):
            cases.append(("added", path, altered(path, lambda p, k, n: n.__setitem__("fieldAddedUpstream", True))))
        if path and isinstance(path[-1], str):
            cases.append(("removed", path, altered(path, lambda p, k, n: p.__delitem__(k))))
        if isinstance(node, bool):
            cases.append(("changed", path, altered(path, lambda p, k, n: p.__setitem__(k, not n))))
        elif isinstance(node, int):
            cases.append(("changed", path, altered(path, lambda p, k, n: p.__setitem__(k, n + 1))))
        elif isinstance(node, str):
            cases.append(("changed", path, altered(path, lambda p, k, n: p.__setitem__(k, str(int(n) + 1) if n.lstrip("-").isdigit() else n + "_X"))))
    files = []
    for i, (_, _, doc) in enumerate(cases):
        doc["statement"]["id"] = f"m{i:05d}"
        f = out / f"m{i:05d}.handover.json"
        f.write_text(json.dumps(doc, separators=(",", ":")) + "\n", encoding="utf-8", newline="\n")
        files.append(f)
    lst = out / "handover.list"
    lst.write_text("".join(f"{f}\n" for f in files), encoding="utf-8", newline="\n")
    p, _ = run([a.converter, out, "@" + str(lst)])
    if p.returncode != 0:
        sys.exit(f"gsql-convert failed ({p.returncode}): {p.stderr.decode(errors='replace')[:2000]}")

    def result(i):
        c = json.loads((out / f"m{i:05d}.converted.json").read_text(encoding="utf-8"))
        return None if c["converter"] == "rejected" else {k: c[k] for k in ("converter", "term", "source", "output_columns")}

    base_result = result(0)
    summary, same = {}, {}
    for i, (kind, path, _) in enumerate(cases[1:], start=1):
        r = result(i)
        verdict = "rejected" if r is None else "same result" if r == base_result else "different result"
        summary.setdefault(kind, {}).setdefault(verdict, 0)
        summary[kind][verdict] += 1
        if verdict == "same result" or (verdict == "different result" and kind == "removed"):
            same.setdefault(f"{kind}: {verdict}", {}).setdefault(path[-1], 0)
            same[f"{kind}: {verdict}"][path[-1]] += 1
    report = {"document": base_id, "base_converter_verdict": base_result and base_result["converter"],
              "altered_documents": len(cases) - 1, "outcomes": summary, "fields_by_outcome": same}
    (pathlib.Path(a.work) / "mutate.results.json").write_text(json.dumps(report, indent=1) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(report, indent=1))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", choices=["corpus", "similar", "fixture", "terms", "mutate"])
    for opt in ("helper", "converter", "module", "schemas", "work"):
        ap.add_argument("--" + opt, required=True)
    ap.add_argument("--module-cache")
    ap.add_argument("--corpus")
    ap.add_argument("--flowtract-dev")
    ap.add_argument("--reader")
    ap.add_argument("--shop")
    ap.add_argument("--target", action="append")
    ap.add_argument("--handover")
    a = ap.parse_args()
    pathlib.Path(a.work).mkdir(parents=True, exist_ok=True)
    if a.command == "fixture":
        a.target = a.target or ["flowtract-fixture.mart.valid_orders", "flowtract-fixture.mart.customer_revenue"]
    {"corpus": cmd_corpus, "similar": cmd_similar, "fixture": cmd_fixture, "terms": cmd_terms, "mutate": cmd_mutate}[a.command](a)


if __name__ == "__main__":
    main()
