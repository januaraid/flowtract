#!/usr/bin/env python3
"""End-to-end check of `flowtract assess` on the shop fixture (trust boundary, not a proof).

    python scripts/check_assess.py <flowtract-dev executable> <flowtract-translate executable>
                                   <flowtract-model executable> <testdata/shop dir> [--write] [--skip-translate]
                                   [--translated <translate-cases.json>]

Needs the Lean toolchain on PATH and the formal package built. What a diagnosis is — the classes, the
obstacles, that a target `translate` refuses is never within the range, that a summary has only fixed texts —
is defined and proved in the specification (Flowtract.Assess, REQ-52); this script does not repeat it. It
checks what no proof covers:

* the whole chain on real compiled artifacts of Dataform and dbt: the committed outputs
  (testdata/shop/artifacts/assess) are what the product says now. They are expectations to compare with, no
  definition of the supported range; `--write` writes them anew, to be looked at in the difference;
* that the classes agree with real runs of `flowtract translate` for every table and view of both projects:
  within the range exactly where `translate` ends with 0 (one half is a theorem about the definitions; here
  the two commands are compared as they run). `--skip-translate` leaves this out (it takes minutes);
  `--translated` takes the exit codes from the file scripts/check_translate.py --answers has just written with the
  same executables, which runs `translate` for the same tables (a table that is not in it fails);
* that schemas from a metadata file, in UTF-8 and in the UTF-16 Windows PowerShell writes, and from the Lean
  declarations of a project give the same diagnosis;
* that texts planted in the SQL (names, a literal, a comment, functions of the user) arrive in the full
  diagnosis and not in either summary, through the executables as they are;
* that two or more independent obstacles of one statement are all listed, also around a function the analyzer
  does not know (the provisional declaration, through the real analyzer);
* that every function the pinned analyzer knows has a name in the list of the summary (Assess/Vocabulary.lean against
  the names the analyzer answered to, research/googlesql-full/inventory/data/analyzer-probe.json), so that a
  summary never calls one of them unnamed;
* that a project with a node that has a defect (an empty query, a dependency on nothing) is still diagnosed, in the
  artifacts of Dataform and of dbt, while `translate` refuses it; that a view whose query can fail is one `translate` refuses;
* the exit codes of wrong use and of unusable input, that no output holds a path of this machine, that two
  runs give the same bytes and that nothing is written beside the artifacts;
* that the programs of the run have no network connection while it runs (looked at a finite number of times,
  on Windows and Linux; scripts/check_no_network.py looks at the sources and the executables).

Standard library only. Nothing is written outside a temporary directory, except the build area of the fixture
projects (`.flowtract`, by the runs with --project) and, with `--write`, the committed outputs.
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_sections as sections  # noqa: E402

AXES = ["--dialect", "googlesql", "--engine", "bigquery"]
FAILURES, CHECKS = [], 0
RANGE = "inRange"  # the identifier in the JSON documents


def check(ok, what):
    global CHECKS
    CHECKS += 1
    if not ok:
        FAILURES.append(what)
        print("  FAILED:", what)
    return ok


def sockets_of(pids):
    """The network connections of these processes: a list, or None where this script cannot look."""
    if os.name == "nt":
        lines = subprocess.run(["netstat", "-ano"], capture_output=True, text=True, errors="replace").stdout.splitlines()
        return [line.strip() for line in lines if line.split() and line.split()[-1] in pids and line.split()[0] in ("TCP", "UDP")]
    if Path("/proc/self/fd").is_dir():
        own = set()
        for pid in pids:
            try:
                own |= {m.group(1) for fd in Path(f"/proc/{pid}/fd").iterdir() if (m := re.match(r"socket:\[(\d+)\]", os.readlink(fd)))}
            except OSError:
                pass
        rows = [r for t in ("tcp", "tcp6", "udp", "udp6") if Path("/proc/net", t).exists() for r in Path("/proc/net", t).read_text().splitlines()[1:]]
        return [r for r in rows if r.split()[9] in own]
    return None


def family(pid):
    """The process and what it started, as texts."""
    if os.name == "nt":
        out = subprocess.run(["powershell", "-NoProfile", "-Command", "Get-CimInstance Win32_Process | ForEach-Object { \"$($_.ProcessId) $($_.ParentProcessId)\" }"], capture_output=True, text=True).stdout
        pairs = [line.split() for line in out.splitlines() if len(line.split()) == 2]
    else:
        out = subprocess.run(["ps", "-eo", "pid=,ppid="], capture_output=True, text=True).stdout
        pairs = [line.split() for line in out.splitlines()]
    pids, grew = {str(pid)}, True
    while grew:
        more = {p for p, parent in pairs if parent in pids} - pids
        pids |= more
        grew = bool(more)
    return pids


class Product:
    def __init__(self, dev, translator, generator):
        self.dev, self.first = dev, ["--translator", translator, "--generator", generator]

    def command(self, operation, options):
        return [self.dev, operation, *self.first, *map(str, options)]

    def run(self, operation, options):
        done = subprocess.run(self.command(operation, options), capture_output=True)
        return done.returncode, done.stdout.decode("utf-8"), done.stderr.decode("utf-8", "replace")


def empty_dataform(real, folder):
    """The Dataform fixture with one empty query: the options and the node."""
    folder.mkdir()
    d = json.loads((real / "dataform" / "compile.json").read_text(encoding="utf-8"))
    table = next(t for t in d["tables"] if t["target"]["name"] == "stg_customers")
    table["query"] = "  "
    (folder / "compile.json").write_text(json.dumps(d), encoding="utf-8")
    t = table["target"]
    return ["--framework", "dataform", *AXES, "--compiled", folder / "compile.json"], ".".join((t["database"], t["schema"], t["name"]))


def empty_dbt(real, folder):
    """The dbt fixture with one model that compiled to nothing, in each of the three results."""
    for result in ("creation", "incremental", "full-refresh"):
        shutil.copytree(real / "dbt" / result, folder / result)
        manifest = folder / result / "manifest.json"
        d = json.loads(manifest.read_text(encoding="utf-8"))
        key, model = next((k, n) for k, n in d["nodes"].items() if n["name"] == "stg_customers")
        model["compiled_code"] = ""
        next(f for f in (folder / result / "compiled").rglob("stg_customers.sql")).write_text("", encoding="utf-8")
        manifest.write_text(json.dumps(d), encoding="utf-8")
    return ["--framework", "dbt", *AXES, "--compiled", folder / "creation", "--compiled-incremental", folder / "incremental", "--compiled-full-refresh", folder / "full-refresh"], ".".join((model["database"], model["schema"], model["alias"]))


def unnamed_functions(root):
    """The functions the pinned analyzer knows that have no name in the list of the summary."""
    text = (root / "formal" / "Flowtract" / "Assess" / "Vocabulary.lean").read_text(encoding="utf-8")
    listed = set(re.findall(r'"([^"]+)"', text.split("def functionNames", 1)[1].split("\n\n", 1)[0]))
    probe = json.loads((root / "research" / "googlesql-full" / "inventory" / "data" / "analyzer-probe.json").read_text(encoding="utf-8"))
    known = {name for name, x in probe["names"].items() if "known" in (x["scalar"], x["tvf"])}
    return sorted(known - listed), len(listed)


def main(argv):
    sys.stdout.reconfigure(errors="replace")  # a console of Windows has no letter for some of the texts
    write, skip = "--write" in argv, "--skip-translate" in argv
    args = [a for a in argv if a not in ("--write", "--skip-translate")]
    given = None
    if "--translated" in args[:-1]:
        at = args.index("--translated")
        given = json.loads(Path(args[at + 1]).read_text(encoding="utf-8"))
        del args[at:at + 2]
    if len(args) != 4:
        print(__doc__)
        return 2
    product, shop = Product(*(str(Path(a).resolve()) for a in args[:3])), Path(args[3])
    real, kept = shop / "artifacts" / "real", shop / "artifacts" / "assess"
    metadata = kept / "metadata.json"
    dbt = real / "dbt"
    projects = {
        "dataform": (["--framework", "dataform", *AXES, "--compiled", real / "dataform" / "compile.json"], shop / "dataform" / "flowtract"),
        "dbt": (["--framework", "dbt", *AXES, "--compiled", dbt / "creation", "--compiled-incremental", dbt / "incremental", "--compiled-full-refresh", dbt / "full-refresh"], shop / "dbt" / "flowtract"),
    }
    homes = {str(Path.home()), Path.home().as_posix(), str(shop.resolve()), shop.resolve().as_posix()}

    def delivered(options, what):
        code, out, err = product.run("assess", options)
        check(code == 0, f"{what}: exit code {code}: {err[:300]}")
        check(err == "", f"{what}: something on the standard error: {err[:200]}")
        check(not any(h.lower() in out.lower() for h in homes), f"{what}: a path of this machine in the output")
        return out

    nodes = {}
    missing, listed = unnamed_functions(shop.resolve().parent.parent)
    print(f"== names of functions: {listed} listed")
    check(not missing and listed > 100, f"functions of the analyzer without a name: {missing[:10]}")

    for name, (options, project) in projects.items():
        print(f"== {name}")
        with_metadata = [*options, "--metadata", metadata]
        outputs = {
            f"{name}.txt": with_metadata,
            f"{name}.json": [*with_metadata, "--format", "json"],
            f"{name}-summary.json": [*with_metadata, "--summary", "counts", "--format", "json"],
            f"{name}-presence.txt": [*with_metadata, "--summary", "presence"],
            f"{name}-without-schemas.txt": options,
        }
        got = {}
        for file, o in outputs.items():
            started = time.time()
            got[file] = delivered(o, file)
            print(f"  {file}: {time.time() - started:.1f} s, {len(got[file])} characters")
            if write:
                (kept / file).write_bytes(got[file].encode("utf-8"))
            else:
                want = (kept / file).read_bytes().replace(b"\r\n", b"\n") if (kept / file).is_file() else b""
                check(got[file].encode("utf-8") == want, f"{file}: differs from the committed output (after a wanted change: --write)")
        document = json.loads(got[f"{name}.json"])
        nodes[name] = sorted(n["name"] for n in document["nodes"])
        check(document["verification"] == "none" and "NOTHING WAS VERIFIED" in document["message"], f"{name}: the first statement")
        check(delivered(outputs[f"{name}.json"], "second run") == got[f"{name}.json"], f"{name}: two runs differ")

        with tempfile.TemporaryDirectory() as tmp:
            utf16 = Path(tmp) / "metadata.json"
            utf16.write_bytes(b"\xff\xfe" + metadata.read_text(encoding="utf-8").encode("utf-16-le"))
            check(delivered([*options, "--metadata", utf16, "--format", "json"], "UTF-16 metadata") == got[f"{name}.json"], f"{name}: metadata in UTF-16 give another diagnosis")
            check([p.name for p in Path(tmp).iterdir()] == ["metadata.json"], "a file was written beside the metadata")

        declared = json.loads(delivered([*options, "--project", project, "--format", "json"], "schemas of the project"))
        check({x["schemaFrom"] for x in declared["externalInputs"]} == {"declared"}, f"{name}: the declared schemas are not used")
        check(declared["tables"] == document["tables"] and declared["nodes"] == document["nodes"], f"{name}: declared schemas and metadata give different diagnoses")

        if not skip:
            inside = 0
            for table in declared["tables"]:
                if given is None:
                    code, _, _ = product.run("translate", [*options, "--project", project, "--target", table["name"], "--format", "json"])
                else:
                    code = given.get(f"real/{name} {table['name']}", [None])[0]
                    check(code is not None, f"{name}: {table['name']}: the file of --translated has no run of it")
                says = table["classes"] == [RANGE]
                inside += says
                check(says == (code == 0), f"{name}: {table['name']}: assess says {table['classes']}, translate ends with {code}")
            print(f"  compared with translate: {len(declared['tables'])} targets, {inside} within the range")
            check(0 < inside < len(declared["tables"]), f"{name}: the comparison has targets on one side only")

        some = next(t["name"] for t in document["tables"] if t["classes"] == [RANGE])
        one = json.loads(delivered([*with_metadata, "--target", some, "--format", "json"], "one target"))
        check([t["name"] for t in one["tables"]] == [some] and {n["name"] for n in one["nodes"]} == set(one["tables"][0]["closure"]), f"{name}: --target {some}: not the target with its closure")

    print("== external processing, with and without contracts of the project")
    compiled = real / "contracts" / "dataform" / "compile.json"
    options = ["--framework", "dataform", *AXES, "--compiled", compiled, "--format", "json"]
    with tempfile.TemporaryDirectory() as tmp:
        project = Path(tmp) / "flowtract"
        shutil.copytree(shop / "contracts" / "flowtract", project, ignore=shutil.ignore_patterns(".lake", ".flowtract"))
        for file in ("lakefile.toml", "lake-manifest.json"):
            text = (project / file).read_text(encoding="utf-8")
            check('"../../../../formal"' in text, f"{file} of the contracts project: the place of the formal package")
            (project / file).write_text(text.replace('"../../../../formal"', json.dumps((shop.resolve().parent.parent / "formal").as_posix())), encoding="utf-8")
        settings = project / "flowtract.toml"
        text = settings.read_text(encoding="utf-8")
        for stated in (True, False):
            what = "with contracts" if stated else "without contracts"
            settings.write_text(text if stated else re.sub(r"(?m)^contracts = .*\n", "", text), encoding="utf-8")
            document = json.loads(delivered([*options, "--project", project], what))
            classes = {t["name"]: t["classes"] for t in document["tables"]}
            print(f"  {what}: {classes}")
            check(len(classes) == 3 and all((c == [RANGE]) == stated for c in classes.values()), f"{what}: {classes}")
            if not stated:
                named = {x["feature"] for n in document["nodes"] for x in n["obstacles"]}
                check(all(t["restsOn"] is None for t in document["tables"]), f"{what}: a target that is not converted says what it rests on")
                check({"function ML.PREDICT", "function ML.GENERATE_EMBEDDING", "function ML.GENERATE_TEXT"} <= named and all("additionalDefinition" in c for c in classes.values()), f"{what}: {named} {classes}")
            if not skip:
                for name in classes:
                    code, _, _ = product.run("translate", [*options, "--project", project, "--target", name])
                    check((code == 0) == stated, f"{what}: {name}: assess says {classes[name]}, translate ends with {code}")

        # a target that rests on a contract only through an upstream table carries the mark too (R96)
        settings.write_text(text, encoding="utf-8")
        chained = json.loads(compiled.read_text(encoding="utf-8"))
        upstream = next(t for t in chained["tables"] if t["target"]["name"] == "churn_scores")
        above = {**upstream["target"], "name": "above"}
        chained["tables"].append({**upstream, "target": above, "canonicalTarget": above, "dependencyTargets": [upstream["target"]],
                                  "query": "SELECT COUNT(*) AS n FROM `flowtract-fixture.mart.churn_scores`".replace("flowtract-fixture.mart", f"{above['database']}.{above['schema']}")})
        chained["targets"].append(above)
        file = Path(tmp) / "chained.json"
        file.write_text(json.dumps(chained), encoding="utf-8")
        o = ["--framework", "dataform", *AXES, "--compiled", file, "--project", project]
        tables = {t["name"].split(".")[-1]: t for t in json.loads(delivered([*o, "--format", "json"], "contract upstream"))["tables"]}
        contract, counted = "rests on an external contract", "premise added by Flowtract"
        print(f"  contract upstream: {tables['above']['classes']} {tables['above']['restsOn']}")
        check(all(t["classes"] == [RANGE] and contract in t["restsOn"]["statements"] and len(t["restsOn"]["externalContracts"]) == 1 for t in tables.values()), "contract upstream: a target without the mark")
        check(any(x.startswith(counted) for x in tables["above"]["restsOn"]["statements"]) and len(tables["above"]["restsOn"]["generatedPremises"]) == 1, "COUNT: the premise added by Flowtract is not named")
        finals = sum(t["final"] for t in tables.values())
        words = delivered(o, "contract upstream, text")
        # said beside every final table and, in the list of the nodes, beside the table in the middle too
        check(finals == 3 and words.count("not unconditional: see below") == len(tables) == 4 and words.count("not unconditional: see above") == finals, "contract upstream: the text does not say it beside every table")
        summary = json.loads(delivered([*o, "--summary", "counts", "--format", "json"], "contract upstream, summary"))
        check({"restsOn": contract, "finalTables": finals}.items() <= next(x for x in summary["finalTablesRestOn"] if x["restsOn"] == contract).items(), f"contract upstream: the summary: {summary['finalTablesRestOn']}")
        check(summary["finalTablesByNumberOfContracts"] == [{"externalContracts": 1, "finalTables": finals}], f"contract upstream: {summary['finalTablesByNumberOfContracts']}")
        check(any(f["feature"] == "function ML.PREDICT" and f["nodesUsingUnderExternalContract"] == 1 for f in summary["features"]), "contract upstream: ML.PREDICT is not told apart from a built-in function")
        check("churn" not in json.dumps(summary), "contract upstream: the name of a model in the summary")

        # R99: a table with no obstacle of its own is not called within the range when something upstream blocks it,
        # and a table in the middle says what it rests on although its only reader is refused
        refused = {**upstream["target"], "name": "refused"}
        behind = {**upstream["target"], "name": "behind"}
        full = lambda t: f"{t['database']}.{t['schema']}.{t['name']}"
        for name, source, query in ((refused, upstream["target"], "SELECT SOUNDEX('a') AS s FROM `{}`"), (behind, refused, "SELECT 1 AS n FROM `{}`")):
            chained["tables"].append({**upstream, "target": name, "canonicalTarget": name, "dependencyTargets": [source], "query": query.format(full(source))})
            chained["targets"].append(name)
        chained["tables"] = [t for t in chained["tables"] if t["target"]["name"] != "above"]
        chained["targets"] = [t for t in chained["targets"] if t["name"] != "above"]
        file.write_text(json.dumps(chained), encoding="utf-8")
        words = delivered(o, "nodes in the middle, text").splitlines()
        listing = words[next(i for i, x in enumerate(words) if x.startswith("Nodes (")):]
        at = lambda t: next(i for i, x in enumerate(listing) if x.startswith("  " + full(t) + " ("))
        middle, blocked = at(upstream["target"]), listing[at(behind)]
        print(f"  in the middle: {listing[middle].strip()}\n  behind a refused table: {blocked.strip()}")
        check("not unconditional: see below" in listing[middle] and listing[middle + 1].strip().startswith(contract), "a table in the middle: the list of the nodes does not say what it rests on")
        check("no obstacle of its own" in blocked and "unsupported feature" in blocked and full(refused) in blocked and "within the technical range" not in blocked, "a table behind a refused one: its line")

    print("== planted texts, several obstacles")
    compiled = json.loads((real / "dataform" / "compile.json").read_text(encoding="utf-8"))
    target = next(t for t in compiled["tables"] if t["target"]["name"] == "valid_orders")
    planted = ["canaryfn", "canarycolumn", "canaryliteral", "canarycomment", "canarymodel"]
    source = "`flowtract-fixture.raw.orders`"
    statements = {
        "analysed": f"SELECT STRING_AGG('canaryliteral') AS canarycolumn, LOWER('x') AS l /* canarycomment */ FROM {source} GROUP BY customer_id ORDER BY 1 LIMIT 3",
        "not analysed": f"SELECT canarycolumn, 'canaryliteral' AS x -- canarycomment\nFROM (SELECT canaryfn(order_id) AS canarycolumn FROM {source}), ML.PREDICT(MODEL `flowtract-fixture.raw.canarymodel`, (SELECT * FROM {source}))",
    }
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "compile.json"
        # a function without a meaning below a construct without a rule: both are named
        target["query"] = f"SELECT order_id FROM {source} TABLESAMPLE SYSTEM (10 PERCENT) WHERE LOWER('A') = 'a' ORDER BY UPPER('b')"
        file.write_text(json.dumps(compiled), encoding="utf-8")
        node = next(n for n in json.loads(delivered(["--framework", "dataform", *AXES, "--compiled", file, "--metadata", metadata, "--target", "flowtract-fixture.mart.valid_orders", "--format", "json"], "below a construct"))["nodes"] if n["name"].endswith(".valid_orders"))
        check({"construct sample_scan", "function LOWER", "function UPPER"} <= {x["feature"] for x in node["obstacles"]}, f"below a construct without a rule: {[x['feature'] for x in node['obstacles']]}")
        # functions the analyzer does not know: declared provisionally, the second one fits only as a STRING
        target["query"] = f"SELECT canaryfn(order_id) AS a, LOWER(`flowtract-fixture.raw.canarymodel`(order_id)) AS b, COUNT(*) AS n FROM {source} GROUP BY 1, 2"
        file.write_text(json.dumps(compiled), encoding="utf-8")
        node = next(n for n in json.loads(delivered(["--framework", "dataform", *AXES, "--compiled", file, "--metadata", metadata, "--target", "flowtract-fixture.mart.valid_orders", "--format", "json"], "unknown functions"))["nodes"] if n["name"].endswith(".valid_orders"))
        seen = {(x["feature"], x["basis"]) for x in node["obstacles"]}
        check(("function LOWER", "provisional") in seen, f"unknown functions: {sorted(seen)}")
        check(sum("not known to the analyzer" in x["detail"] for x in node["obstacles"]) == 2, "unknown functions: not both are named")
        check(not any("flowtract_provisional" in x["detail"] for x in node["obstacles"]), "unknown functions: the provisional declaration is shown as an obstacle")
        check(not node.get("columns") and RANGE not in node["classes"], f"unknown functions: {node.get('columns')}, {node['classes']}")
        # places inside which a reader can lose an obstacle (independent review R85): the obstacle inside is listed,
        # or the diagnosis says that the statement was not examined as a whole
        wide = "`flowtract-fixture.raw.wide`"
        widened = json.loads(metadata.read_text(encoding="utf-8"))
        widened += [{"table_catalog": "flowtract-fixture", "table_schema": "raw", "table_name": "wide", "column_name": c, "ordinal_position": str(i + 1), "is_nullable": "YES", "data_type": t}
                    for i, (c, t) in enumerate((("id", "INT64"), ("s", "STRING"), ("price", "NUMERIC")))]
        wider = Path(tmp) / "wider.json"
        wider.write_text(json.dumps(widened), encoding="utf-8")
        compiled["declarations"].append({**compiled["declarations"][0], "target": {**compiled["declarations"][0]["target"], "name": "wide"}, "canonicalTarget": {**compiled["declarations"][0]["target"], "name": "wide"}})
        dependencies = target.get("dependencyTargets", [])
        target["dependencyTargets"] = [{"database": "flowtract-fixture", "schema": "raw", "name": "wide"}]
        for what, sql, want in (
            ("argument of a table function", f"SELECT * FROM ML.PREDICT(MODEL `flowtract-fixture.raw.m`, (SELECT id FROM {wide} TABLESAMPLE SYSTEM (10 PERCENT)))", {"function ML.PREDICT", "construct sample_scan"}),
            ("HAVING MAX", f"SELECT ANY_VALUE(id HAVING MAX EXT.f(s)) AS x FROM {wide}", {"function defined by a user", "construct having_modifier"}),
            ("HAVING MAX, known function", f"SELECT ANY_VALUE(id HAVING MAX LOWER(s)) AS x FROM {wide}", {"function LOWER", "construct having_modifier"}),
            ("WHERE in an aggregate", f"SELECT SUM(id WHERE EXT.f(s) = 'a') AS x FROM {wide}", {"function defined by a user"}),
            ("lambda", f"SELECT ARRAY_TRANSFORM([1, 2], e -> EXT.f(CAST(e AS STRING))) AS x FROM {wide}", {"function defined by a user"}),
            ("FOR SYSTEM_TIME", f"SELECT id FROM {wide} FOR SYSTEM_TIME AS OF TIMESTAMP_SUB(CURRENT_TIMESTAMP(), INTERVAL 1 HOUR)", {"construct for_system_time_expr", "function TIMESTAMP_SUB", "function CURRENT_TIMESTAMP"}),
            ("WITH RECURSIVE", f"WITH RECURSIVE r AS (SELECT id AS n FROM {wide} UNION ALL SELECT n + 1 FROM r WHERE n < 3) SELECT LOWER('a') AS l FROM r", {"construct recursive_scan", "function LOWER"}),
            ("window frame", f"SELECT SUM(id) OVER (PARTITION BY LOWER(s) ORDER BY id ROWS BETWEEN 1 PRECEDING AND CURRENT ROW) AS w FROM {wide}", {"construct window_frame", "function LOWER"}),
            ("casts", f"SELECT CAST(s AS INT64) AS a, price FROM {wide}", {"construct cast", "type NUMERIC"}),
            ("two output columns of one name", f"SELECT id AS a, LOWER(s) AS a FROM {wide}", {"function LOWER", "output column that cannot be stored under its name or type"}),
            # an obstacle behind a part the reader refuses, under a construct without a rule (independent review R96)
            ("cast behind PIVOT", f"SELECT * FROM (SELECT id, CAST(JSON_VALUE(s, '$.a') AS INT64) AS v, MOD(id, 2) AS k FROM {wide}) PIVOT(SUM(v) FOR k IN (0 AS a, 1 AS b))", {"construct pivot_scan", "construct cast", "function JSON_VALUE"}),
            ("cast behind UNPIVOT", f"SELECT * FROM (SELECT id AS a, CAST(JSON_VALUE(s, '$.a') AS INT64) AS b FROM {wide}) UNPIVOT(v FOR k IN (a, b))", {"construct unpivot_scan", "construct cast", "function JSON_VALUE"}),
            ("cast behind WITH RECURSIVE", f"WITH RECURSIVE r AS (SELECT CAST(JSON_VALUE(s, '$.a') AS INT64) AS n FROM {wide} UNION ALL SELECT n + 1 FROM r WHERE n < 3) SELECT n FROM r", {"construct recursive_scan", "construct cast", "function JSON_VALUE"}),
            ("a long sum", f"SELECT {' + '.join(['id'] * 150)} AS a FROM {wide}", {"statement nested deeper than the reader follows"}),
            ("not readable as a whole", f"SELECT AS STRUCT id, LOWER(s) AS l FROM {wide}", {"construct make_struct", "construct is_value_table", "function LOWER", "part of a statement that was not examined in full"}),
        ):
            target["query"] = sql
            file.write_text(json.dumps(compiled), encoding="utf-8")
            o = ["--framework", "dataform", *AXES, "--compiled", file, "--metadata", wider, "--target", "flowtract-fixture.mart.valid_orders", "--format", "json"]
            node = next(n for n in json.loads(delivered(o, what))["nodes"] if n["name"].endswith(".valid_orders"))
            print(f"  {what}: {[(x['feature'], x['basis']) for x in node['obstacles']]}")
            whole = "part of a statement that was not examined in full" not in want
            check(want <= {x["feature"] for x in node["obstacles"]} and RANGE not in node["classes"] and (whole or "undetermined" in node["classes"]), f"{what}: {node['classes']} {[(x['feature'], x['detail']) for x in node['obstacles']]}")
        target["query"] = f"SELECT id FROM {wide}"
        file.write_text(json.dumps(compiled), encoding="utf-8")
        node = next(n for n in json.loads(delivered(o, "an unread NUMERIC column"))["nodes"] if n["name"].endswith(".valid_orders"))
        check(node["classes"] == [RANGE] and not node["obstacles"], f"an unread NUMERIC column: {node['classes']} {node['obstacles']}")
        target["query"] = f"SELECT id FROM {wide} TABLESAMPLE SYSTEM (10 PERCENT)"
        file.write_text(json.dumps(compiled), encoding="utf-8")
        node = next(n for n in json.loads(delivered(o, "an unread NUMERIC column behind an obstacle"))["nodes"] if n["name"].endswith(".valid_orders"))
        check(node["obstacles"] and not any("NUMERIC" in x["feature"] + x["detail"] for x in node["obstacles"]), f"an unread NUMERIC column behind an obstacle: {node['obstacles']}")
        target["dependencyTargets"] = dependencies
        for what, sql in statements.items():
            target["query"] = sql
            file.write_text(json.dumps(compiled), encoding="utf-8")
            o = ["--framework", "dataform", *AXES, "--compiled", file, "--metadata", metadata, "--target", "flowtract-fixture.mart.valid_orders"]
            full = delivered([*o, "--format", "json"], what)
            check(any(p in full for p in planted), f"{what}: none of the planted texts is in the full diagnosis")
            node = next(n for n in json.loads(full)["nodes"] if n["name"].endswith(".valid_orders"))
            print(f"  {what}: {[x['feature'] for x in node['obstacles']]}")
            check(len({x["feature"] for x in node["obstacles"]}) >= 2, f"{what}: fewer than two obstacles")
            for form in ("counts", "presence"):
                for f in ("json", "human"):
                    s = delivered([*o, "--summary", form, "--format", f], f"{what}, summary {form}")
                    hits = [p for p in [*planted, "flowtract-fixture", "valid_orders", "order_id", tmp] if p.lower() in s.lower()]
                    check(not hits, f"{what}, summary {form} {f}: {hits}")
                    if form == "presence" and f == "json":
                        check(not re.search(r"[:\[,]\s*\d", s), f"{what}: a number in the summary without counts")

        print("== a node with a defect")
        for name, empty in (("dataform", empty_dataform), ("dbt", empty_dbt)):
            options, node = empty(real, Path(tmp) / name)
            document = json.loads(delivered([*options, "--metadata", metadata, "--format", "json"], f"{name}: an empty query"))
            classes = {t["name"]: t["classes"] for t in document["tables"]}
            check("defectiveInput" in classes[node] and RANGE not in classes[node], f"{name}: the node with the empty query: {classes[node]}")
            check([RANGE] in classes.values(), f"{name}: an empty query: no other table is within the range")
            check(sorted(n["name"] for n in document["nodes"]) == nodes[name], f"{name}: an empty query: other nodes than without the defect")
            code, _, _ = product.run("translate", [*options, "--project", projects[name][1], "--target", "flowtract-fixture.mart.valid_orders"])
            check(code == 3, f"{name}: an empty query: translate ends with {code}")
        compiled = json.loads((real / "dataform" / "compile.json").read_text(encoding="utf-8"))
        view = next(t for t in compiled["tables"] if t["target"]["name"] == "valid_orders")
        view.update({"type": "view", "enumType": "VIEW"})
        options, project = ["--framework", "dataform", *AXES, "--compiled", file, "--target", "flowtract-fixture.mart.valid_orders", "--format", "json"], projects["dataform"][1]
        # a view whose query can fail is inside the range since the semantics of views has failures
        for sql in (f"SELECT order_id FROM {source}", f"SELECT order_id + 1 AS n FROM {source}"):
            view["query"] = sql
            file.write_text(json.dumps(compiled), encoding="utf-8")
            table = json.loads(delivered([*options, "--metadata", metadata], "a view"))["tables"][0]
            check(table["classes"] == [RANGE], f"{sql} as a view: {table['classes']}")
            if not skip:
                code, _, _ = product.run("translate", [*options, "--project", project])
                check(code == 0, f"{sql} as a view: translate ends with {code}")

        print("== a defect outside the closure of the target, in an assertion")
        compiled = json.loads((real / "dataform" / "compile.json").read_text(encoding="utf-8"))
        assertion = compiled["assertions"][0]
        assertion["dependencyTargets"] = [*assertion.get("dependencyTargets", []), {"database": "flowtract-fixture", "schema": "mart", "name": "nothing_here"}]
        name_ = ".".join(assertion["target"][k] for k in ("database", "schema", "name"))
        file.write_text(json.dumps(compiled), encoding="utf-8")
        o = ["--framework", "dataform", *AXES, "--compiled", file, "--metadata", metadata]
        node = next(n for n in json.loads(delivered([*o, "--format", "json"], "assertion"))["nodes"] if n["name"] == name_)
        check(node["classes"] == ["defectiveInput"] and any("nothing_here" in x["detail"] for x in node["obstacles"]), f"a defective assertion: {node['classes']} {node['obstacles']}")
        text = delivered(o, "assertion, text")
        check(re.search(re.escape(name_) + r" \([a-z ]+\) — defective input\n(.*\n)*?.*nothing_here", text), "a defective assertion: the text does not say what is wrong with it")
        summary = json.loads(delivered([*o, "--summary", "counts", "--format", "json"], "assertion, summary"))
        check(summary["defectiveNodes"] == 1 and any(f.get("class") == "defective input" and f["nodesBlocked"] == 1 for f in summary["features"]), f"a defective assertion: not counted in the summary ({summary['defectiveNodes']}, {[f for f in summary['features'] if f.get('class') == 'defective input']})")
        for form in ("counts", "presence"):
            summary = json.loads(delivered([*o, "--target", "flowtract-fixture.mart.valid_orders", "--summary", form, "--format", "json"], "defect elsewhere"))
            check("refuse the whole artifact" in summary.get("defects", ""), f"a defect outside the closure of the target: the summary ({form}) does not say that translate refuses the artifact")

        print("== metadata as BigQuery writes it, and names that only look public")
        compiled = json.loads((real / "dataform" / "compile.json").read_text(encoding="utf-8"))
        target = next(t for t in compiled["tables"] if t["target"]["name"] == "valid_orders")
        rows = json.loads(metadata.read_text(encoding="utf-8"))
        orders = [x for x in rows if x["table_name"] == "orders"]
        others = [x for x in rows if x["table_name"] != "orders"]
        spread = [{**x, "ordinal_position": str(2 * int(x["ordinal_position"]))} for x in orders]
        hidden = {**orders[0], "column_name": "_PARTITIONTIME", "ordinal_position": None, "is_nullable": "YES", "data_type": "TIMESTAMP"}
        changed = Path(tmp) / "changed.json"
        def diagnosed(sql, table_rows, what):
            target["query"] = sql
            file.write_text(json.dumps(compiled), encoding="utf-8")
            changed.write_text(json.dumps([*others, *table_rows]), encoding="utf-8")
            document = json.loads(delivered(["--framework", "dataform", *AXES, "--compiled", file, "--metadata", changed, "--target", "flowtract-fixture.mart.valid_orders", "--format", "json"], what))
            return document, next(n for n in document["nodes"] if n["name"].endswith(".valid_orders"))
        _, node = diagnosed(f"SELECT order_id FROM {source}", [*spread, hidden], "gaps and a hidden column")
        check(node["classes"] == [RANGE], f"gaps between the positions and a hidden column: {node['classes']} {node['obstacles']}")
        _, node = diagnosed(f"SELECT * FROM {source}", [*spread, hidden], "SELECT * over a hidden column")
        check([c["name"] for c in node["columns"] or []] == [x["column_name"] for x in sorted(orders, key=lambda x: int(x["ordinal_position"]))], f"SELECT * over a hidden column: {node['columns']}")
        _, node = diagnosed(f"SELECT order_id FROM {source} WHERE _PARTITIONTIME IS NULL", [*spread, hidden], "a pseudo column that is read")
        check(any(x["feature"] == "construct pseudo_column" for x in node["obstacles"]) and RANGE not in node["classes"], f"a pseudo column that is read: {node['obstacles']}")
        document, _ = diagnosed(f"SELECT order_id FROM {source}", [*orders, {**orders[0], "column_name": "twice"}], "a repeated position")
        check(any("given twice" in x["reason"] for x in document["metadataNotUsed"]["refused"]), f"a repeated position: {document['metadataNotUsed']}")
        _, node = diagnosed(f"SELECT `ABS `(order_id) AS a FROM {source}", orders, "a name with a blank")
        check(not any(x["feature"] == "function ABS" for x in node["obstacles"]) and any("function" in x["feature"] for x in node["obstacles"]), f"a quoted name with a blank is taken for a public one: {node['obstacles']}")
        broken_compile = json.loads((real / "dataform" / "compile-with-errors.json").read_text(encoding="utf-8"))
        file.write_text(json.dumps(broken_compile), encoding="utf-8")
        code, _, err = product.run("assess", ["--framework", "dataform", *AXES, "--compiled", file])
        check(code == 3 and "definitions/mart/broken_ref.sqlx" in err and "reports no error" in err, f"errors of the compiler: exit {code}: {err[:300]}")

        print("== ends that are no diagnosis")
        base = projects["dataform"][0]
        broken = Path(tmp) / "broken.json"
        broken.write_text("[", encoding="utf-8")
        for what, o, want in (
            ("no --compiled", base[:6], 2),
            ("an unknown form of summary", [*base, "--summary", "all"], 2),
            ("an unknown target", [*base, "--target", "a.b.c"], 3),
            ("a missing artifact", [*base[:6], "--compiled", Path(tmp) / "none.json"], 3),
            ("metadata that is no JSON", [*base, "--metadata", broken], 3),
            ("a missing metadata file", [*base, "--metadata", Path(tmp) / "none.json"], 3),
            ("a time limit that is reached", [*base, "--time-limit", "1"], None),
        ):
            code, out, err = product.run("assess", o)
            if want is None:
                check(code == 5 or (code == 0 and out), f"{what}: {code}")
                want = code
            check(code == want and (code == 0 or (out == "" and err != "")), f"{what}: exit code {code}, wanted {want}: {err[:200]}")

    print("== connections")
    looks, seen, most = 0, [], 0
    for _ in range(10):  # a run is short: several runs, until it was looked at often enough
        child = subprocess.Popen(product.command("assess", [*projects["dbt"][0], "--metadata", metadata]), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        drain = threading.Thread(target=child.communicate)
        drain.start()
        while drain.is_alive():
            pids = family(child.pid)
            found = sockets_of(pids)
            if found is not None and drain.is_alive():
                looks, seen, most = looks + 1, seen + found, max(most, len(pids))
            time.sleep(0.05)
        drain.join()
        if looks >= 5 or (os.name != "nt" and not Path("/proc/self/fd").is_dir()):
            break
    if looks:
        check(not seen, f"a network connection during the run: {seen[:3]}")
        check(most >= 2, "the diagnosis program was not among the processes looked at")
    print(f"  looked {looks} times, {len(seen)} connections" if looks else "  not looked at on this system")

    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(sections.recorded(lambda: main(sys.argv[1:]), lambda: CHECKS, lambda: FAILURES))
