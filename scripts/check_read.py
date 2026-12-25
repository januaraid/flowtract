#!/usr/bin/env python3
"""End-to-end check of `flowtract read` on the shop fixture (trust boundary, not a proof).

    python scripts/check_read.py <flowtract executable> <flowtract-read executable> <testdata/shop dir>

The first argument is the product executable `flowtract` (it is copied, together with the
reader, into a temporary directory, so that the reader is beside it) or the development
executable `flowtract-dev` (then `read --reader <reader>` is used). If `flowtract-dev` is
beside the executable given, the size of the input document is measured with it.

What the reading means is decided by the definitions of the formal specification, which
the reader runs; this script does not repeat them. It checks what no proof covers: that
the bytes of the artifact files arrive in the report unchanged (the files are read here
independently, with Python's json and hashlib), that the order of the members of an
object arrives unchanged (the nodes of a dbt manifest and the declared columns of its
models, compared with the order of the file as Python's json keeps it), that the fields
of the answer the specification defines arrive in the printed output (`message`,
`verification`, `warnings`, `outsidePremises` are present and of the right JSON type —
not what they say), that the exit code is the one the answer and the list of cases
state, that nothing of this machine's paths appears in an answer, and that two runs give
the same output. It does not assert which warning a case gets, the wording of a message
or which node is supported: those are definitions of the specification, and asserting
them here would repeat them. The exit codes of the list of cases and of the few target
readings below are the one exception: they are the expectations written in
artifacts/ALTERED-CASES.md and testdata/shop/README.md, compared with what the
executables return, to see that the executable boundary delivers the judgement of the
reader. A case is kept for that and as a representative example of a reading rule on an
artifact of the real shape, not to test the logic of the judgement again: a case that
would differ from a listed one only in which instance of the same theorem of the
specification it is, is not listed (testdata/shop/tools/make_altered.py names the ones
that were removed, with the theorems). Standard library only. (The environment variable
CHECK_READ_CASES names another list of cases than artifacts/ALTERED-CASES.md: the means to
see this script fail on a wrong expectation.) Nothing is written outside
a temporary directory; the altered cases are generated into it.
"""
import hashlib
import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_sections as sections  # noqa: E402

FAILURES = []
CHECKS = 0
AXES = ["--dialect", "googlesql", "--engine", "bigquery"]
P = "flowtract-fixture."


def check(ok, what):
    global CHECKS
    CHECKS += 1
    if not ok:
        FAILURES.append(what)
        print("  FAILED:", what)
    return ok


class Runner:
    def __init__(self, product, reader, tmp):
        product, reader = Path(product).resolve(), Path(reader).resolve()
        self.reader = reader
        if product.stem == "flowtract-dev":
            self.dev = product
            self.base = [str(product), "read", "--reader", str(reader)]
            self.how = "flowtract-dev read --reader"
        else:
            beside = Path(tmp) / "bin"
            beside.mkdir()
            exe = beside / product.name
            shutil.copy2(product, exe)
            shutil.copy2(reader, beside / ("flowtract-read" + product.suffix))
            self.base = [str(exe), "read"]
            self.how = "flowtract read (copies of the product and the reader in a temporary directory)"
            dev = product.with_name("flowtract-dev" + product.suffix)
            self.dev = dev if dev.is_file() else None
        self.outputs = []

    def run(self, *args):
        start = time.perf_counter()
        p = subprocess.run(self.base + [str(a) for a in args], capture_output=True)
        seconds = time.perf_counter() - start
        self.outputs.append(p.stdout + p.stderr)
        return p.returncode, p.stdout, seconds

    def answer(self, *args):
        """Exit code and the answer document of a run with --format json."""
        code, out, _ = self.run(*args, "--format", "json")
        try:
            doc = json.loads(out.decode("utf-8"))
        except ValueError:
            doc = None
        return code, doc

    def input_bytes(self, *args):
        if self.dev is None:
            return None
        p = subprocess.run([str(self.dev), "read-input"] + [str(a) for a in args], capture_output=True)
        return len(p.stdout) if p.returncode == 0 else None


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def once(report, name_key="name"):
    names = [n[name_key] for n in report["nodes"]]
    return {x for x in names if names.count(x) == 1}


def delivered(label, code, doc):
    ok = check(code == 0 and doc is not None and doc.get("exit") == 0 and doc.get("outcome") == "delivered"
               and isinstance(doc.get("report"), dict), f"{label}: delivered with exit code 0 (got {code})")
    return doc["report"] if ok else None


def check_files(label, report, roots):
    """sha256 and length of every artifact file named in the report, against the disk."""
    seen = 0
    for art in report["artifacts"]:
        root = roots[art["option"]]
        for f in art["files"]:
            path = root if art["kind"] == "file" else root / f["name"]
            check(f["sha256"] == sha(path) and f["bytes"] == path.stat().st_size, f"{label}: sha256 and length of {art['option']} {f['name']}")
            seen += 1
        for t in art.get("texts", []):
            path = root / t["path"]
            check(t["sha256"] == sha(path) and t["bytes"] == path.stat().st_size, f"{label}: sha256 and length of {art['option']} {t['path']}")
            seen += 1
    check(sorted(a["option"] for a in report["artifacts"]) == sorted(roots), f"{label}: the report names the artifacts given")
    return seen


def check_dataform(r, real):
    print("real Dataform artifact")
    path = real / "dataform" / "compile.json"
    code, doc = r.answer("--framework", "dataform", *AXES, "--compiled", path)
    report = delivered("dataform", code, doc)
    if report is None:
        return
    graph = json.loads(path.read_text(encoding="utf-8"))
    name = lambda t: f"{t['database']}.{t['schema']}.{t['name']}"
    nodes = {n["name"]: n for n in report["nodes"]}
    unique = once(report)
    actions = graph.get("tables", []) + graph.get("operations", []) + graph.get("assertions", [])
    # a disabled table is written by no run: it is an external input, like a declaration
    resting = [t for t in graph["tables"] if t.get("disabled") and t["type"] in ("table", "incremental")]
    check(len(resting) >= 1, "dataform: the fixture has a disabled table")
    actions = [a for a in actions if a not in resting]
    for a in actions:
        check(name(a["target"]) in unique, f"dataform: {name(a['target'])} is in the report exactly once")
    check(len(report["nodes"]) == len(actions), "dataform: the report has no node that the artifact does not have")
    check(sorted(report["sources"]) == sorted(name(d["target"]) for d in graph.get("declarations", []) + resting),
          "dataform: sources are the declarations and the disabled tables")
    incremental = 0
    for t in graph["tables"]:
        n = nodes.get(name(t["target"]))
        if n is None:
            continue
        if "query" not in t:
            # a table compiled at run time: the artifact has no SQL, and the report invents none; it identifies the program
            check("jitCode" in t and n["createSql"] is None and n["externalSha256"],
                  f"dataform: {n['name']} has no query in the artifact and none in the report, which identifies the program")
            continue
        check(n["createSql"] == t["query"], f"dataform: createSql of {n['name']} is the artifact's query")
        check(n["createSqlSha256"] == hashlib.sha256(t["query"].encode("utf-8")).hexdigest(), f"dataform: createSqlSha256 of {n['name']}")
        check(sorted(n["declaredDeps"]) == sorted(name(d) for d in t.get("dependencyTargets", [])), f"dataform: declared dependencies of {n['name']}")
        # the SQL around the query arrives as the file wrote it, in its order, for the run it belongs to
        for state, before, after in (("create", "preOps", "postOps"), ("incremental", "incrementalPreOps", "incrementalPostOps")):
            if "incrementalQuery" not in t and state == "incremental":
                before, after = "preOps", "postOps"
            texts = [p["text"] for job in n["runs"][state] for p in job if p["piece"] == "sql"]
            check(texts == t.get(before, []) + t.get(after, []), f"dataform: the SQL around the query of {n['name']} ({state}) is the artifact's")
        if "incrementalQuery" in t:
            incremental += 1
            inc = n["incremental"] or {}
            check(inc.get("query") == t["incrementalQuery"], f"dataform: incremental query of {n['name']} is the artifact's incrementalQuery")
            key = t.get("uniqueKey")
            written = inc.get("declaredKey")
            check((written == "" and not key) or (written and json.loads(written) == key), f"dataform: unique key of {n['name']} as written")
        else:
            check(n["incremental"] is None, f"dataform: {n['name']} has no incremental part")
    files = check_files("dataform", report, {"compiled": path})
    print(f"  {len(actions)} actions, {len(graph['tables'])} tables ({incremental} incremental), {files} artifact file(s) compared")


def dbt_sets(real):
    """The options that name the three real dbt compile results."""
    return ["--compiled", real / "dbt" / "creation", "--compiled-incremental", real / "dbt" / "incremental",
            "--compiled-full-refresh", real / "dbt" / "full-refresh"]


def well_formed_extras(label, doc):
    """The fields of a delivered answer that the specification defines arrive in the
    printed output with their JSON types. What they say is not checked here."""
    report = (doc or {}).get("report") or {}
    ws = report.get("warnings")
    check(isinstance((doc or {}).get("message"), str) and len(doc["message"]) > 0
          and isinstance(report.get("verification"), str)
          and isinstance(ws, list) and all(isinstance(w, dict) and all(isinstance(w.get(k), str) for k in ("code", "subject", "confirm")) for w in ws)
          and isinstance(report.get("outsidePremises"), list) and all(isinstance(x, str) for x in report["outsidePremises"]),
          f"{label}: message, verification, warnings and outsidePremises arrive in the answer")


def check_dbt(r, real):
    print("real dbt compile results (creation, incremental, full refresh)")
    creation, incremental, refresh = real / "dbt" / "creation", real / "dbt" / "incremental", real / "dbt" / "full-refresh"
    code, doc = r.answer("--framework", "dbt", *AXES, *dbt_sets(real))
    report = delivered("dbt", code, doc)
    if report is None:
        return
    mc = json.loads((creation / "manifest.json").read_text(encoding="utf-8"))
    mi = json.loads((incremental / "manifest.json").read_text(encoding="utf-8"))
    mf = json.loads((refresh / "manifest.json").read_text(encoding="utf-8"))
    with_refresh = 0
    by_id = {n["id"]: n for n in report["nodes"]}
    unique = once(report, "id")
    # a seed has no SQL: it is an external input, like a source
    seeds = {k: f"{s['database']}.{s['schema']}.{s['alias']}" for k, s in mc["nodes"].items() if s["resource_type"] == "seed"}
    sources = {k: f"{s['database']}.{s['schema']}.{s['identifier']}" for k, s in mc["sources"].items()} | seeds
    check(sorted(report["sources"]) == sorted(sources.values()), "dbt: sources are the sources and the seeds of the manifest")
    with_incremental = 0
    for uid, m in mc["nodes"].items():
        if uid in seeds:
            check(uid not in by_id, f"dbt: the seed {uid} is no node of the report")
            continue
        if not check(uid in unique, f"dbt: {uid} is in the report exactly once"):
            continue
        n = by_id[uid]
        # the first build of a snapshot puts the query into one that adds dbt's columns (written by the reading, as dbt sends it)
        code = m.get("compiled_code")
        if m.get("language") == "python":
            # the table is made by a program: its code is no query of the table; the report identifies it
            check(n["createSql"] is None and n["externalSha256"], f"dbt: {uid} is made by a program; the report has no query, and identifies the program")
            code = None
        same = code in n["createSql"] if m["resource_type"] == "snapshot" else n["createSql"] == code
        check(same, f"dbt: createSql of {uid} is (for a snapshot: contains) compiled_code of the creation manifest")
        # the naming rule: a node is named as the report names it, a source database.schema.identifier
        # (an ephemeral model has no table: what it reads is read by the model that uses it)
        def names(ids):
            for d in ids:
                e = mc["nodes"].get(d, {})
                if e.get("config", {}).get("materialized") == "ephemeral":
                    yield from names(e["depends_on"].get("nodes", []))
                else:
                    yield sources[d] if d in sources else by_id[d]["name"] if d in by_id else d
        deps = list(dict.fromkeys(names(m["depends_on"].get("nodes", []))))
        # depends_on of an incremental model lacks a source that only one rendering of its SQL reads (observed: a source inside
        # is_incremental()). The reading adds it, so that no branch loses a dependency; it has to stand in one of the compiled codes.
        codes = [c for x in (mc, mi, mf) if (c := x["nodes"].get(uid, {}).get("compiled_code"))]
        read_only_there = {sources[k] for k, s in mc["sources"].items() if any(s["relation_name"] in c for c in codes)} if n["incremental"] is not None else set()
        got = set(n["declaredDeps"])
        check(len(got) == len(n["declaredDeps"]) and set(deps) <= got <= set(deps) | read_only_there, f"dbt: declared dependencies of {uid}")
        # member order: the declared columns arrive in the order of the file
        check([c["name"] for c in n["columns"]] == list(m.get("columns", {})), f"dbt: declared columns of {uid} in the order of the manifest")
        if n["incremental"] is not None:
            with_incremental += 1
            inc = n["incremental"]
            check(inc["query"] == mi["nodes"][uid].get("compiled_code"), f"dbt: incremental query of {uid} is compiled_code of the incremental manifest")
            if inc.get("refresh") is not None:
                with_refresh += 1
                code_f = mf["nodes"][uid].get("compiled_code")
                check(inc["refresh"]["query"] == code_f and inc["refresh"]["querySha256"] == hashlib.sha256(code_f.encode("utf-8")).hexdigest(),
                      f"dbt: full-refresh query of {uid} is compiled_code of the full-refresh manifest")
            key = m["config"].get("unique_key")
            written = inc["declaredKey"]
            check((written == "" and key is None) or (written != "" and json.loads(written) == key), f"dbt: unique key of {uid} as written")
    hooks = [uid for uid, m in mc["nodes"].items() if m["resource_type"] == "operation"]
    check(len(hooks) >= 2 and all(h in by_id for h in hooks), "dbt: the on-run hooks of the real artifact arrive as nodes of the report")
    # member order: the nodes of the manifest arrive in the order of the file
    ids = [n["id"] for n in report["nodes"]]
    check([i for i in ids if i in mc["nodes"]] == [i for i in mc["nodes"] if i not in seeds], "dbt: the nodes arrive in the order of the manifest")
    check(any(len(m.get("columns", {})) >= 2 and list(m["columns"]) != sorted(m["columns"]) for m in mc["nodes"].values()),
          "dbt: the fixture has a model whose declared columns are not in alphabetical order (the order check can fail)")
    well_formed_extras("dbt", doc)
    files = check_files("dbt", report, {"compiled": creation, "compiled-incremental": incremental, "compiled-full-refresh": refresh})
    print(f"  {len(mc['nodes'])} nodes of the manifest ({with_incremental} with an incremental part, {with_refresh} with a full-refresh query, "
          f"{len(hooks)} on-run hooks), {files} artifact files compared")


def check_targets(r, real):
    print("--target")
    sets = {
        "dataform": ["--framework", "dataform", *AXES, "--compiled", real / "dataform" / "compile.json"],
        "dbt": ["--framework", "dbt", *AXES, *dbt_sets(real)],
    }
    for fw, base in sets.items():
        def target(name):
            return r.answer(*base, "--target", name)

        code, doc = target(P + "mart.valid_orders")
        t = (doc or {}).get("report", {}).get("target") if code == 0 else None
        check(t is not None and t["name"] == P + "mart.valid_orders" and t["closure"] == [P + "mart.valid_orders"]
              and t["sources"] == [P + "raw.orders"] and t["unsupported"] == [], f"{fw}: target mart.valid_orders is delivered with itself as closure (got {code})")
        code, doc = target(P + "mart.customer_revenue")
        t = (doc or {}).get("report", {}).get("target") if code == 0 else None
        check(t is not None and {P + "mart.customer_revenue", P + "mart.valid_orders", P + "staging.stg_customers"} == set(t["closure"]),
              f"{fw}: target mart.customer_revenue (a table over another final table) is delivered with its closure (got {code})")
        for name, kind in [("staging.order_events_log", "append"), ("mart.orders_current", "mergeByKey"), ("mart.events_insert_overwrite", "byStatement")]:
            code, doc = target(P + name)
            node = [n for n in (doc or {}).get("report", {}).get("nodes", []) if n["name"] == P + name] if code == 0 else []
            check(len(node) == 1 and node[0]["incremental"] and node[0]["incremental"]["method"]["kind"] == kind,
                  f"{fw}: incremental target {name} is delivered as {kind} (got {code})")
        code, doc = target(P + {"dataform": "assertions.assert_revenue_not_negative", "dbt": "mart.orders_flag_table"}[fw])
        check(code == 4 and doc and doc["outcome"] == "unsupported", f"{fw}: a target with a setting outside the supported range is unsupported (got {code})")
        code, doc = target(P + "mart.no_such_table")
        check(code == 3, f"{fw}: an unknown target is unusable input (got {code})")
        code, doc = target("valid_orders")
        check(code == 3, f"{fw}: a short target name is unusable input (got {code})")
        code, doc = r.answer(*base)
        rep = (doc or {}).get("report") or {}
        check(code == 0 and rep.get("targetNamed") is False and rep.get("supportedRangeJudged") is False and rep.get("target") is None,
              f"{fw}: without --target the report says that no supported range was judged")
        code, doc = target(P + "mart.valid_orders")
        rep = (doc or {}).get("report") or {}
        check(code == 0 and rep.get("targetNamed") is True and rep.get("supportedRangeJudged") is True,
              f"{fw}: with a target the report says that the supported range was judged")
    # an action outside the closure of the target is named as not analysed
    code, doc = r.answer(*sets["dataform"], "--target", P + "staging.order_events_log")
    not_analysed = ((doc or {}).get("report") or {}).get("target") or {}
    check(code == 0 and any(x["node"] == P + "staging.op_purge_old_events" for x in not_analysed.get("notAnalysed", [])),
          f"dataform: target staging.order_events_log is delivered and op_purge_old_events is listed as not analysed (got {code})")
    for fw in sets:
        code, doc = r.answer(*sets[fw])
        check(code == 0, f"{fw}: read without a target (got {code})")
        well_formed_extras(fw, doc)
    # (The creation set of dbt alone, with and without an incremental model in the closure of the
    # target, is read by the list of cases: "Real artifacts, read in other ways than the real pair".)


def cases(listing):
    """The rows of ALTERED-CASES.md: (is altered, artifact, read as, target, exit code)."""
    rows, real_table = [], False
    for line in listing.read_text(encoding="utf-8").splitlines():
        if line.startswith("## Real artifacts"):
            real_table = True
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if not line.startswith("| `") or len(cells) != 6:
            continue
        code = re.search(r"\((\d)\)", cells[4])
        read_as = cells[2] if real_table else ""
        rows.append((not real_table, cells[0].strip("`"), read_as, cells[3].strip("`"), int(code.group(1)) if code else None))
    return rows


def check_cases(r, shop, altered, listing):
    print("cases (artifacts/ALTERED-CASES.md)")
    real = shop / "artifacts" / "real"
    rows = cases(listing)
    creation, incremental = real / "dbt" / "creation", real / "dbt" / "incremental"
    alone = ["--framework", "dbt", "--compiled", creation]
    pair_only = [*alone, "--compiled-incremental", incremental]
    # the readings of real artifacts, by the artifact and the text of the column "Read as"
    real_runs = {
        ("dataform/compile-with-errors.json", "`--compiled`"):
            ["--framework", "dataform", "--compiled", real / "dataform" / "compile-with-errors.json"],
        ("dbt/incremental-empty-flag/", "`--compiled-incremental`, with `dbt/creation/` as `--compiled`"):
            ["--framework", "dbt", "--compiled", creation, "--compiled-incremental", real / "dbt" / "incremental-empty-flag"],
        ("dbt/parse/", "`--compiled`, with `dbt/incremental/` as `--compiled-incremental`"):
            ["--framework", "dbt", "--compiled", real / "dbt" / "parse", "--compiled-incremental", incremental],
        ("dbt/creation/", "`--compiled`, no `--compiled-incremental`"): alone,
        ("dbt/creation/", "`--compiled` and `--compiled-incremental` (the same directory)"):
            [*alone, "--compiled-incremental", creation],
        ("dbt/creation/", "`--compiled` and `--compiled-incremental`, no `--compiled-full-refresh`"): pair_only,
        ("dbt/creation/", "`--compiled`, with `dbt/incremental/` and `dbt/full-refresh/`"):
            [*pair_only, "--compiled-full-refresh", real / "dbt" / "full-refresh"],
        ("dbt/full-refresh/", "`--compiled-incremental`, with `dbt/creation/` as `--compiled`"):
            [*alone, "--compiled-incremental", real / "dbt" / "full-refresh"],
        ("dbt/incremental/", "`--compiled-full-refresh`, with `dbt/creation/` as `--compiled`"):
            [*alone, "--compiled-full-refresh", incremental],
        ("dataform/compile.json", "`--compiled`"):
            ["--framework", "dataform", "--compiled", real / "dataform" / "compile.json"],
    }
    listed = {row[1] for row in rows if row[0]}
    on_disk = {f"dataform/{p.name}" for p in (altered / "dataform").iterdir()} | {f"dbt/{p.name}/" for p in (altered / "dbt").iterdir()}
    check(listed == on_disk, "the list names exactly the altered cases that the script generates")
    check({(row[1], row[2]) for row in rows if not row[0]} == set(real_runs), "the list names exactly the readings of real artifacts that this script knows")
    print(f"  {'case':<52} {'target':<8} listed observed")
    for is_altered, artifact, read_as, target, expected in rows:
        if is_altered:
            path = altered / artifact
            if artifact.startswith("dataform/"):
                args = ["--framework", "dataform", "--compiled", path]
            else:
                args = ["--framework", "dbt", "--compiled", path / "creation", "--compiled-incremental", path / "incremental",
                        "--compiled-full-refresh", path / "full-refresh"]
        else:
            args = real_runs.get((artifact, read_as))
            if args is None:
                continue
        label = ("altered/" if is_altered else "real/") + artifact
        if not is_altered:
            label += " (" + read_as.replace("`", "") + ")"
        with_target = ["--target", target] if target else []
        code, doc = r.answer(*args, *AXES, *with_target)
        print(f"  {label:<52} {'yes' if target else '':<8} {expected}      {code}")
        check(expected is not None and code == expected, f"{label}{' with target ' + target if target else ''}: exit code {expected} as listed (got {code})")
        check(code in (0, 2, 3, 4) and doc is not None and doc.get("exit") == code, f"{label}: an answer, not a failure of the processing (got {code})")
        if code == 3:
            check(doc is not None and isinstance(doc.get("message"), str) and len(doc["message"]) > 0, f"{label}: the answer carries a message")
        if expected != 0:
            check(code != 0, f"{label}: listed as rejected and not delivered")
        if target and is_altered:
            code, _ = r.answer(*args, *AXES)
            check(code == 0, f"{label}: without --target the reading is delivered (got {code})")
    # the same compiled code in both dbt compile results is delivered, and named
    pair = altered / "dbt" / "pair-incremental-branch-not-rendered"
    code, doc = r.answer("--framework", "dbt", *AXES, "--compiled", pair / "creation", "--compiled-incremental", pair / "incremental",
                         "--compiled-full-refresh", pair / "full-refresh", "--target", P + "staging.order_events_log")
    same = (((doc or {}).get("report") or {}).get("target") or {}).get("sameBranches", [])
    check(code == 0 and P + "staging.order_events_log" in same,
          f"altered/dbt/pair-incremental-branch-not-rendered: target staging.order_events_log is delivered and named in target.sameBranches (got {code})")
    # the compile result with errors: the answer carries no stack trace and no path of the compiling machine
    for fmt in ("json", "human"):
        _, out, _ = r.run("--framework", "dataform", *AXES, "--compiled", real / "dataform" / "compile-with-errors.json", "--format", fmt)
        text = out.decode("utf-8", "replace")
        check(len(text) > 0 and "    at " not in text and "\\n    at" not in text and not re.search(r"[A-Za-z]:[\\/]", text) and "node_modules" not in text,
              f"compile-with-errors.json: no stack trace and no drive path in the answer ({fmt})")
    return len(rows)


def check_usage(r, real, tmp):
    print("command line")
    df = ["--compiled", real / "dataform" / "compile.json"]
    pair = dbt_sets(real)
    runs = [
        ("no --engine", 2, ["--framework", "dataform", "--dialect", "googlesql", *df]),
        ("no --compiled", 2, ["--framework", "dataform", *AXES]),
        ("an unknown option", 2, ["--framework", "dataform", *AXES, *df, "--no-such-option", "x"]),
        ("--framework twice", 2, ["--framework", "dataform", "--framework", "dataform", *AXES, *df]),
        ("an option without a value", 2, ["--framework", "dataform", *AXES, *df, "--target"]),
        ("--compiled-incremental with dataform", 2, ["--framework", "dataform", *AXES, *df, "--compiled-incremental", real / "dbt" / "incremental"]),
        ("--compiled-full-refresh with dataform", 2, ["--framework", "dataform", *AXES, *df, "--compiled-full-refresh", real / "dbt" / "full-refresh"]),
        ("a dbt directory read as dataform", 3, ["--framework", "dataform", *AXES, "--compiled", real / "dbt" / "creation"]),
        ("a Dataform file read as dbt", 3, ["--framework", "dbt", *AXES, *df]),
        ("a Dataform file read as dbt, as both sets", 3, ["--framework", "dbt", *AXES, *df, "--compiled-incremental", real / "dataform" / "compile.json"]),
        ("a path that does not exist", 3, ["--framework", "dataform", *AXES, "--compiled", Path(tmp) / "no-such-file.json"]),
        ("another dialect", 4, ["--framework", "dataform", "--dialect", "postgresql", "--engine", "bigquery", *df]),
        ("another engine", 4, ["--framework", "dbt", "--dialect", "googlesql", "--engine", "snowflake", *pair]),
        ("--time-limit (accepted; the run ends long before the limit)", 0, ["--framework", "dataform", *AXES, *df, "--time-limit", "60"]),
        ("--memory-limit (accepted; the run stays far below the limit)", 0, ["--framework", "dataform", *AXES, *df, "--memory-limit", "1024"]),
        ("--time-limit 0 (not a limit: the reader's judgement)", 2, ["--framework", "dataform", *AXES, *df, "--time-limit", "0"]),
    ]
    for label, expected, args in runs:
        code, _, _ = r.run(*args)
        check(code == expected, f"{label}: exit code {expected} (got {code})")
    print(f"  {len(runs)} invocations")


def check_same_output(r, real):
    print("determinism and measurements")
    sets = [
        ("Dataform artifact", [real / "dataform" / "compile.json"],
         ["--framework", "dataform", *AXES, "--compiled", real / "dataform" / "compile.json"]),
        ("dbt compile results (three)", [real / "dbt" / "creation", real / "dbt" / "incremental", real / "dbt" / "full-refresh"],
         ["--framework", "dbt", *AXES, *dbt_sets(real)]),
    ]
    for label, paths, args in sets:
        for fmt in ("json", "human"):
            a = r.run(*args, "--format", fmt)
            b = r.run(*args, "--format", fmt)
            check(a[0] == 0 and a[:2] == b[:2] and len(a[1]) > 0, f"{label}: two runs give the same output ({fmt})")
        times = [r.run(*args, "--format", "json")[2] for _ in range(5)]
        size = 0
        for p in paths:
            if p.is_file():
                size += p.stat().st_size
            else:
                size += sum(f.stat().st_size for f in p.glob("*.json"))
                size += sum(f.stat().st_size for f in (p / "compiled").rglob("*") if f.is_file())
        document = r.input_bytes(*args)
        answer = len(r.run(*args, "--format", "json")[1])
        print(f"  {label}: artifact files read {size} bytes; input document "
              f"{document if document is not None else 'not measured (no flowtract-dev beside the executable)'} bytes; "
              f"answer (json) {answer} bytes; wall time per read: median {statistics.median(times):.3f} s, "
              f"min {min(times):.3f} s, max {max(times):.3f} s (5 runs)")


def check_no_local_path(r, places):
    """No answer or message contains an absolute path of this machine. Every path was
    given to the command as an absolute path, so a path that was echoed would be found."""
    markers = set()
    for p in places:
        s = str(p)
        if len(s) > 3:
            markers |= {s.lower(), s.replace("\\", "/").lower(), s.replace("\\", "\\\\").lower()}
    found = 0
    for out in r.outputs:
        text = out.decode("utf-8", "replace").lower()
        found += any(m in text for m in markers)
    check(found == 0, f"no output contains an absolute path of this machine ({found} of {len(r.outputs)} outputs do)")
    print(f"no local path in {len(r.outputs)} outputs: {'yes' if found == 0 else 'NO'}")


def main():
    sys.stdout.reconfigure(errors="replace", line_buffering=True)  # every line is printed when it is written: a long run shows where it is
    if len(sys.argv) != 4:
        print(__doc__)
        return 2
    shop = Path(sys.argv[3]).resolve()
    real = shop / "artifacts" / "real"
    for p in (Path(sys.argv[1]), Path(sys.argv[2]), real / "dataform" / "compile.json"):
        if not p.is_file():
            print(f"not found: {p}")
            return 2
    with tempfile.TemporaryDirectory(prefix="flowtract-check-read-") as tmp:
        r = Runner(sys.argv[1], sys.argv[2], tmp)
        print(f"reading with: {r.how}")
        altered = Path(tmp) / "altered"
        made = subprocess.run([sys.executable, str(shop / "tools" / "make_altered.py"), str(altered)], capture_output=True, text=True)
        if made.returncode != 0:
            print("make_altered.py failed:", made.stdout, made.stderr)
            return 1
        check_dataform(r, real)
        check_dbt(r, real)
        check_targets(r, real)
        n = check_cases(r, shop, altered, Path(os.environ.get("CHECK_READ_CASES") or shop / "artifacts" / "ALTERED-CASES.md"))
        check_usage(r, real, tmp)
        check_same_output(r, real)
        check_no_local_path(r, [shop, Path(tmp), Path.home(), Path(sys.argv[1]).resolve().parent, Path.cwd()])
    print(f"{n} listed cases")
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(sections.recorded(lambda: main(), lambda: CHECKS, lambda: FAILURES))
