#!/usr/bin/env python3
"""End-to-end check of `flowtract translate` on the shop fixture (trust boundary, not a proof).

    python scripts/check_translate.py <flowtract-dev executable> <flowtract-translate executable>
                                      <flowtract-model executable> <analyzer bundle dir> <testdata/shop dir>
                                      [--answers <dir>] [--jobs <n>] [--only <section>,...] [--measure-runs <n>]

Needs the Lean toolchain (`lake`, `lean`) on PATH, the formal package built (the two Lean executables and the
modules they import) and the two fixture projects built (`lake build` in testdata/shop/dataform/flowtract and
testdata/shop/dbt/flowtract: `translate` itself does not read that build — it compiles a copy of the sources
of the project in its build area `.flowtract` in every run —, but this script computes the schemas from it for
a comparison and has Lean read the Lean form of an answer in the project). `--answers <dir>` copies the two answers for mart.valid_orders (JSON) into the
directory named, with the exit code and the SHA-256 of the answer of every listed case (translate-cases.json), for a comparison
between machines. The sections are valid-orders, usage, catalog-record and cases; `--measure-runs <n>` adds measurements, which are
no check. How a run ends: scripts/check_sections.py. What was removed, and why
nothing is lost by it: principles/Principles/Checks/Removed.lean. `--jobs <n>` (default 1) lets up to n runs of the
command line go on at the same time; see "Several runs at the same time" below.

What a translation is — which SQL is inside the supported range, what the formal model of a query is, every
exit code — is decided by the definitions of the formal specification, which the translator runs; this script
does not repeat them. It checks what no proof covers:

* the hand-over: the SHA-256 of the artifact files, of the analyzer module, of the descriptor set and of the
  schemas the model generator printed arrive in the answer as this script computes them from the disk; the
  requests of the answer are the ones the analyzer answered, in order;
* that the same table translated from the Dataform artifact and from the dbt compile results gives the same
  query, the same layout of the source and the same derived columns (two frameworks, one model);
* that the fields of the answer arrive in the printed output (`verification` is `none`, the message starts
  with the statement that nothing was verified; an INT64 constant of a query is a text of decimal digits and
  not a JSON number), that the Lean form of the answer is accepted by Lean in the
  fixture project, that the file written with `--out` has the text of the standard output after its marker line, that an existing
  file is not replaced without `--overwrite yes` and that nothing is written into a place the run reads;
* that the exit code is the one the list of cases states (testdata/shop/artifacts/TRANSLATE-CASES.md: the
  expectations written there, compared with what the executables return, to see that the executable boundary
  delivers the judgement of the translator), that a run which does not end with 0 prints no translation, and
  that the cases listed as failures of the tool never end with 0;
* that two runs give the same bytes, that no output contains a path of this machine (other than an argument
  repeated as it was typed), and that no file of the
  fixture was changed by the runs.

It does not assert the wording of a refusal, which node is refused for which reason, or the content of a
query: asserting them here would repeat the specification. Standard library only. Nothing is written outside
a temporary directory (and the directory `--answers` names); the cases are generated into it. The environment
variable CHECK_TRANSLATE_CASES names another list of cases: the means to see this script fail on a wrong
expectation.

Several runs at the same time (`--jobs <n>`, n > 1). Every run of the command line compiles the analyzer
module (seconds, about 1 GiB of memory), and most runs of this script do not depend on each other. The
compilation already uses all processors, so the gain is limited to the rest of a run: on one machine with 16
logical processors the script took 423 s with one job and 323 s with four (one run each, a shared machine). With n > 1 the script works through the same parts in the same order, and inside a part it
starts up to n of the independent pieces at once: the two frameworks of mart.valid_orders (each framework
keeps its own runs in their order: they write into the same directory and compare one run with another),
the invocations of the command line check, the listed cases (one run each) and the pairs of runs of a
failure of the tool (the two runs of a pair one after the other). What a piece prints and checks is kept and
is printed and counted when every piece before it has ended, so the lines, the checks, their order and the
counts are those of `--jobs 1`; only the times differ. Two runs on one Lean project wait for each other (a
run holds the lock of the build area of the project), so with n > 1 every worker gives the listed cases that
use a fixture project a copy of that project of its own (the sources, without build outputs). Alone, with nothing else of this script running: the
run with `--time-limit 1` (with the two runs it is compared with) and the measured runs, because other runs
on the same machine would change what they show. With `--jobs 1` nothing is kept back: every line is
printed when it happens, as before the option existed. The number must suit the machine: n runs have to fit
into its memory (about 1 GiB each); the script does not choose it.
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
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_sections as summary  # noqa: E402

FAILURES = []
CHECKS = 0
AXES = ["--dialect", "googlesql", "--engine", "bigquery"]
P = "flowtract-fixture."
VALID_ORDERS = P + "mart.valid_orders"
REPO = Path(__file__).resolve().parent.parent


# What a piece that runs beside others would print, check and record: kept in the order it happened and done
# by `in_order` when its turn comes. None in the main thread, where everything is done at once.
KEPT = threading.local()


def as_printed(file):
    """The text of a generated file as it is printed without `--out`: without the marker line (for a JSON
    document the marker line also holds the opening brace). An empty text if there is no marker line."""
    line, _, rest = file.read_bytes().partition(b"\n")
    if b"GENERATED BY FLOWTRACT." not in line:
        return b""
    return b"{" + rest if file.suffix == ".json" else rest


def later(action, *args):
    """Does the action now, or keeps it for the turn of the piece this thread works on."""
    kept = getattr(KEPT, "actions", None)
    if kept is None:
        action(*args)
    else:
        kept.append((action, args))


def count_check(ok, what):
    global CHECKS
    CHECKS += 1
    if not ok:
        FAILURES.append(what)
        print("  FAILED:", what)


def check(ok, what):
    later(count_check, bool(ok), what)
    return ok


def say(*parts):
    later(print, *parts)


def in_order(jobs, pieces):
    """Calls every piece (a function without arguments) and gives their results in the order of the list.

    With one job: one after the other, each printing and checking as it goes. With more: up to `jobs` at the
    same time; what a piece printed, checked and recorded is done here, in the order of the list, as soon as
    every piece before it has ended. An exception of a piece is raised here at its turn, after what it kept."""
    if jobs <= 1 or len(pieces) <= 1:
        return [piece() for piece in pieces]

    def work(piece):
        KEPT.actions = []
        try:
            return piece(), KEPT.actions, None
        except BaseException as error:  # raised again in the main thread
            return None, KEPT.actions, error
        finally:
            KEPT.actions = None

    results = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for future in [pool.submit(work, piece) for piece in pieces]:
            result, kept, error = future.result()
            for action, args in kept:
                action(*args)
            sys.stdout.flush()
            if error is not None:
                raise error
            results.append(result)
    return results


def sha(data):
    return hashlib.sha256(data if isinstance(data, bytes) else Path(data).read_bytes()).hexdigest()


def lean_environment(formal):
    """The environment in which a Lean program that this script starts itself finds the shared libraries of the
    toolchain (the product names them to the programs it starts)."""
    env = dict(os.environ)
    prefix = subprocess.run(["lean", "--print-prefix"], cwd=formal, capture_output=True, encoding="utf-8", errors="replace", check=True).stdout.strip()
    if os.name == "nt":
        env["PATH"] = str(Path(prefix) / "bin") + os.pathsep + env.get("PATH", "")
    else:
        for name in ("LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"):
            env[name] = str(Path(prefix) / "lib" / "lean") + (os.pathsep + env[name] if env.get(name) else "")
    return env


def peak_memory(process):
    """Waits for the process; its peak resident memory in bytes where the system tells (else None)."""
    if os.name == "nt":
        import ctypes
        import ctypes.wintypes as w

        class Counters(ctypes.Structure):
            _fields_ = [("cb", w.DWORD), ("PageFaultCount", w.DWORD)] + [(n, ctypes.c_size_t) for n in (
                "PeakWorkingSetSize", "WorkingSetSize", "QuotaPeakPagedPoolUsage", "QuotaPagedPoolUsage",
                "QuotaPeakNonPagedPoolUsage", "QuotaNonPagedPoolUsage", "PagefileUsage", "PeakPagefileUsage")]
        process.wait()
        c = Counters()
        c.cb = ctypes.sizeof(Counters)
        psapi = ctypes.WinDLL("psapi")
        psapi.GetProcessMemoryInfo.argtypes = [w.HANDLE, ctypes.POINTER(Counters), w.DWORD]
        return c.PeakWorkingSetSize if psapi.GetProcessMemoryInfo(int(process._handle), ctypes.byref(c), c.cb) else None
    try:
        _, status, usage = os.wait4(process.pid, 0)
    except (OSError, AttributeError):
        process.wait()
        return None
    process.returncode = os.waitstatus_to_exitcode(status)
    return usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)


class Runner:
    def __init__(self, dev, translator, generator, bundle, shop, env):
        self.dev, self.bundle, self.shop, self.env = Path(dev).resolve(), Path(bundle).resolve(), shop, env
        self.translator, self.generator = Path(translator).resolve(), Path(generator).resolve()
        self.real = shop / "artifacts" / "real"
        self.outputs = []
        self.runs = 0
        self.copies = None  # where `own_project` makes its copies (a temporary directory)

    def tools(self, bundle=None):
        return ["--translator", str(self.translator), "--generator", str(self.generator), "--analyzer-bundle", str(bundle or self.bundle)]

    def artifacts(self, framework):
        if framework == "dataform":
            return ["--compiled", self.real / "dataform" / "compile.json"]
        return ["--compiled", self.real / "dbt" / "creation", "--compiled-incremental", self.real / "dbt" / "incremental",
                "--compiled-full-refresh", self.real / "dbt" / "full-refresh"]

    def project(self, framework):
        return self.shop / framework / "flowtract"

    def own_project(self, framework):
        """The fixture project for a piece that runs beside others: a copy of the sources per worker (runs on one
        project wait for the lock of its build area), the fixture project itself in the main thread. In the copy
        the formal package is named by its place, as the fixture names it relative to the repository."""
        if getattr(KEPT, "actions", None) is None or self.copies is None:
            return self.project(framework)
        copy = self.copies / f"worker-{threading.get_ident()}" / framework / "flowtract"
        if not copy.exists():
            shutil.copytree(self.project(framework), copy, ignore=shutil.ignore_patterns(".lake", ".flowtract"))
            formal = json.dumps((REPO / "formal").resolve().as_posix())
            for name in ("lakefile.toml", "lake-manifest.json"):
                text = (copy / name).read_text(encoding="utf-8")
                assert '"../../../../formal"' in text, name
                (copy / name).write_text(text.replace('"../../../../formal"', formal), encoding="utf-8", newline="\n")
        return copy

    def run(self, args, operation="translate", bundle=None):
        """Exit code, standard output, standard error."""
        p = subprocess.run([str(self.dev), operation, *self.tools(bundle), *[str(a) for a in args]], capture_output=True, env=self.env)
        later(self.record, operation, [str(a) for a in args], p.stdout + p.stderr)
        return p.returncode, p.stdout, p.stderr

    def record(self, operation, typed, output):
        self.runs += 1
        if operation == "translate":
            self.outputs.append((typed, output))

    def target(self, framework, target, *more, compiled=None, project=None, bundle=None, operation="translate"):
        args = ["--framework", framework, *AXES, "--project", project or self.project(framework),
                *(compiled or self.artifacts(framework)), "--target", target, *more]
        return self.run(args, operation, bundle)

    def measured(self, framework, target):
        args = [str(self.dev), "translate", *self.tools(), "--framework", framework, *AXES, "--project", str(self.project(framework)),
                *[str(a) for a in self.artifacts(framework)], "--target", target]
        start = time.perf_counter()
        p = subprocess.Popen(args, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=self.env)
        peak = peak_memory(p)
        return time.perf_counter() - start, peak, p.returncode


def answer(out):
    try:
        return json.loads(out.decode("utf-8"))
    except ValueError:
        return None


def files_of(framework, r):
    """(option, name) -> path, for every artifact file `read` describes."""
    if framework == "dataform":
        return {("compiled", ""): r.real / "dataform" / "compile.json"}
    found = {}
    for option, d in (("compiled", "creation"), ("compiled-incremental", "incremental"), ("compiled-full-refresh", "full-refresh")):
        root = r.real / "dbt" / d
        for f in root.glob("*.json"):
            found[(option, f.name)] = f
        for f in (root / "compiled").rglob("*"):
            if f.is_file():
                found[(option, f.relative_to(root).as_posix())] = f
    return found


def check_valid_orders_of(r, tmp, answers, fw):
    """The checks of one framework; the answer (parsed, bytes) or None. The runs of one framework stay in
    their order (they write into one directory and are compared with each other); the two frameworks use
    different projects, artifacts and directories and do not depend on each other."""
    code, out, err = r.target(fw, VALID_ORDERS)
    doc = answer(out)
    if not check(code == 0 and doc is not None and doc.get("exit") == 0 and doc.get("outcome") == "delivered", f"{fw}: delivered with exit code 0 (got {code})"):
        say("   ", err.decode("utf-8", "replace")[:400])
        return None
    check(doc.get("verification") == "none", f"{fw}: the answer states verification: none")
    # an INT64 constant of a query is a text of decimal digits, never a JSON number (a reader of floating point
    # loses digits beyond 2^53); the type is beside it
    literals = []
    def walk(x):
        if isinstance(x, dict):
            if x.get("kind") == "lit" and x.get("type") == {"kind": "int64"}:
                literals.append(x.get("value"))
            for v in x.values():
                walk(v)
        elif isinstance(x, list):
            for v in x:
                walk(v)
    walk(doc.get("nodes"))
    int64 = [x for x in literals if x is not None]
    check(doc.get("schema") == "flowtract-translate-output/3" and len(int64) > 0
          and all(isinstance(x["value"], str) and x["value"].lstrip("-").isdigit() for x in int64),
          f"{fw}: the answer is the format flowtract-translate-output/3, and every INT64 constant of a query is a text of decimal digits ({[x.get('value') for x in int64][:3]!r})")
    first = str(doc.get("message", "")).split(".")[0].upper()
    check("NO VERIFICATION" in first, f"{fw}: the message begins with the statement that nothing was verified")
    check(doc.get("target") == VALID_ORDERS and isinstance(doc.get("outsidePremises"), list) and len(doc["outsidePremises"]) > 0
          and isinstance(doc.get("warnings"), list) and isinstance(doc.get("nodes"), list), f"{fw}: target, nodes, warnings and outsidePremises arrive in the answer")
    again = r.target(fw, VALID_ORDERS)
    check(again[0] == 0 and again[1] == out and again[2] == err, f"{fw}: two runs give the same bytes")
    # the hand-over
    identity = doc.get("identity") or {}
    analyzer = identity.get("analyzer") or {}
    check(analyzer.get("moduleSha256") == sha(r.bundle / "flowtract_analyzer.wasm") and analyzer.get("descriptorSha256") == sha(r.bundle / "flowtract_analyzer.desc"),
          f"{fw}: the SHA-256 of the module and of the descriptor set are the ones of the bundle files")
    on_disk = files_of(fw, r)
    named = {(a["option"], a["name"]): a["sha256"] for a in identity.get("artifacts", [])}
    check(set(named) == set(on_disk) and all(named[k] == sha(on_disk[k]) for k in named if k in on_disk),
          f"{fw}: the artifact files of the answer are the files on disk, with their SHA-256 ({len(named)} files)")
    project = r.project(fw)
    manifest = (project / "flowtract.toml").read_text(encoding="utf-8")
    constant = re.search(r'^schemas\s*=\s*"([^"]+)"', manifest, re.M).group(1)
    root = re.search(r'^roots\s*=\s*\["([^"]+)"', manifest, re.M).group(1)
    lib = re.search(r'^lib\s*=\s*"([^"]+)"', manifest, re.M).group(1)
    printed = subprocess.run([str(r.generator), "--root", root, "--lib", str(project / lib), "--schemas", constant], cwd=project, capture_output=True, env=r.env)
    check(printed.returncode == 0 and identity.get("schemasSha256") == sha(printed.stdout), f"{fw}: schemasSha256 is the SHA-256 of what the model generator prints")
    code, last, _ = r.target(fw, VALID_ORDERS, operation="translate-input")
    handed = answer(last) or {}
    asked = [x.get("id") for x in identity.get("requests", [])]
    check(code == 0 and len(asked) > 0 and asked == [x.get("id") for x in handed.get("responses", [])],
          f"{fw}: the requests of the answer are the ones the analyzer answered, in order ({len(asked)})")
    # the Lean form
    code, source, err = r.target(fw, VALID_ORDERS, "--format", "lean")
    check(code == 0 and len(source) > 0 and "NO VERIFICATION" in err.decode("utf-8", "replace").upper(), f"{fw}: --format lean is delivered, with the statement on the standard error (got {code})")
    lean_file = Path(tmp) / f"Translated-{fw}.lean"
    lean_file.write_bytes(source)
    accepted = subprocess.run(["lake", "env", "lean", str(lean_file)], cwd=project, capture_output=True, encoding="utf-8", errors="replace", env=r.env)
    if not check(accepted.returncode == 0, f"{fw}: Lean accepts the Lean form of the answer in the fixture project"):
        say("   ", (accepted.stdout + accepted.stderr)[:600])
    if fw == "dataform":  # where an output may be written does not depend on the framework: one is enough
        check_out(r, tmp, fw, project, on_disk, out, source)
    if answers is not None:
        (answers / f"valid_orders-{fw}.json").write_bytes(out)
    return doc, out


def check_out(r, tmp, fw, project, on_disk, out, source):
    """`--out`: `out` and `source` are the standard output of runs without it (JSON and Lean)."""
    # the output directory
    out_dir = Path(tmp) / f"out-{fw}"
    code, printed_out, _ = r.target(fw, VALID_ORDERS, "--out", out_dir)
    written = sorted(p.name for p in out_dir.iterdir()) if out_dir.is_dir() else []
    check(code == 0 and printed_out == b"" and len(written) == 1 and as_printed(out_dir / written[0]) == out,
          f"{fw}: with --out one file is written, with the marker line and the text of the standard output of a run without --out (got {code}, {written})")
    if len(written) == 1:
        first = (out_dir / written[0]).read_bytes()
        code, _, _ = r.target(fw, VALID_ORDERS, "--out", out_dir)
        check(code == 0 and (out_dir / written[0]).read_bytes() == first, f"{fw}: the next run writes the file again while nobody has changed it, with the same bytes (got {code})")
        (out_dir / written[0]).write_bytes(b"kept")
        code, _, _ = r.target(fw, VALID_ORDERS, "--out", out_dir)
        check(code == 3 and (out_dir / written[0]).read_bytes() == b"kept", f"{fw}: an existing file is not replaced without --overwrite yes (got {code})")
        code, _, _ = r.target(fw, VALID_ORDERS, "--out", out_dir, "--overwrite", "yes")
        check(code == 0 and (out_dir / written[0]).read_bytes() == first, f"{fw}: with --overwrite yes the file is replaced (got {code})")
        code, _, _ = r.target(fw, VALID_ORDERS, "--out", out_dir, "--format", "lean")
        check(code == 0 and sorted(p.name for p in out_dir.iterdir()) != written and any(as_printed(out_dir / n) == source for n in os.listdir(out_dir)),
              f"{fw}: the Lean form is written under a name of its own, with the text of the standard output (got {code})")
    # a source of the project that a person wrote, with the name of the output
    mine = project / "Shop" / "Translated.lean"
    if check(not mine.exists(), f"{fw}: the fixture has no file {mine.name}"):
        try:
            mine.write_bytes(b"-- written by a person\n")
            code, printed_out, err = r.target(fw, VALID_ORDERS, "--format", "lean", "--out", mine.parent, "--overwrite", "yes")
            check(code == 3 and printed_out == b"" and mine.read_bytes() == b"-- written by a person\n",
                  f"{fw}: a source of the project that a person wrote is not replaced, also not with --overwrite yes (got {code}: {err.decode('utf-8', 'replace')[:200]})")
        finally:
            mine.unlink()
    lake = project / ".lake"
    before_lake = sorted(p.name for p in lake.iterdir())
    for inside in (project, lake, lake / "build" / "lib" / "lean", lake / "new-directory", on_disk[next(iter(sorted(on_disk)))]):
        code, printed_out, _ = r.target(fw, VALID_ORDERS, "--out", inside, "--overwrite", "yes")
        check(code == 3 and printed_out == b"", f"{fw}: nothing is written into the project directory itself or a place the run reads (--out .../{inside.name}; got {code})")
    check(sorted(p.name for p in lake.iterdir()) == before_lake, f"{fw}: nothing was created in a place the run reads")


def check_valid_orders(r, tmp, answers, jobs):
    print("mart.valid_orders from the Dataform artifact and from the dbt compile results")
    frameworks = ("dataform", "dbt")
    delivered = in_order(jobs, [lambda fw=fw: check_valid_orders_of(r, tmp, answers, fw) for fw in frameworks])
    docs = {fw: d[0] for fw, d in zip(frameworks, delivered) if d is not None}
    texts = {fw: d[1] for fw, d in zip(frameworks, delivered) if d is not None}
    if len(docs) == 2:
        a, b = docs["dataform"], docs["dbt"]
        node = lambda d: [n for n in d["nodes"] if n["name"] == VALID_ORDERS]
        check(len(node(a)) == 1 and len(node(b)) == 1 and node(a)[0]["query"] == node(b)[0]["query"] and node(a)[0]["query"],
              "the query of mart.valid_orders is the same from both frameworks")
        check(node(a)[0]["columns"] == node(b)[0]["columns"] and len(node(a)[0]["columns"]) > 0, "the derived columns of mart.valid_orders are the same from both frameworks")
        check(a["sources"] == b["sources"] and len(a["sources"]) > 0, "the layout of the sources is the same from both frameworks")
        check(a["identity"]["analyzer"] == b["identity"]["analyzer"] and a["identity"]["schemasSha256"] == b["identity"]["schemasSha256"],
              "the analyzer and the declared schemas are the same for both frameworks")
    return texts


def cases_module(shop):
    """The generator of the cases, for what it says about its own cases."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("make_translate_cases", shop / "tools" / "make_translate_cases.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def cases(listing):
    """The rows of TRANSLATE-CASES.md: (case, target, exit code)."""
    rows = []
    for line in listing.read_text(encoding="utf-8").splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if not line.startswith("| `") or len(cells) < 3:
            continue
        code = re.search(r"\((\d)\)", cells[-1])
        rows.append((cells[0].strip("`"), cells[-2].strip("`"), int(code.group(1)) if code else None))
    return rows


def build_projects(made, env):
    """Builds the Lean project of the project cases once (its source is accepted by Lean, and lake writes its
    manifest) and gives every case, which is a Lean project with the same source and lakefile, that manifest:
    `translate` compiles a project itself and writes no manifest."""
    built = subprocess.run(["lake", "build"], cwd=made / "lean", capture_output=True, encoding="utf-8", errors="replace", env=env)
    manifest = made / "lean" / "lake-manifest.json"
    if built.returncode != 0 or not manifest.is_file():
        print("lake build of the project cases failed:", built.stdout[-2000:], built.stderr[-2000:])
        return False
    for case in list((made / "project").iterdir()) + list((made / "combined").iterdir()):
        shutil.copyfile(manifest, case / "lake-manifest.json")
    return True


def check_case(r, made, case, target, expected, unused_case, unused):
    """One listed case: one run, its line and its checks; the exit code observed."""
    if case.startswith("real/"):
        code, out, err = r.target(case.split("/")[1], target, project=r.own_project(case.split("/")[1]))
    elif case.startswith("dataform/"):
        code, out, err = r.target("dataform", target, compiled=["--compiled", made / case], project=r.own_project("dataform"))
    elif case.startswith("project/"):
        code, out, err = r.target("dataform", target, project=made / case)
    elif case.startswith("combined/"):
        code, out, err = r.target("dataform", target, project=made / case, compiled=["--compiled", made / case / "compile.json"])
    else:
        code, out, err = r.target("dataform", target, bundle=made / case, project=r.own_project("dataform"))
    r.seen[(case, target)] = (code, out, err)
    say(f"  {case:<44} {target[:62]:<62} {expected}      {code}")
    label = f"{case} with target {target}"
    check(expected is not None and code == expected, f"{label}: exit code {expected} as listed (got {code})")
    if code == 0:
        doc = answer(out)
        check(doc is not None and doc.get("exit") == 0 and doc.get("verification") == "none" and doc.get("target") == target, f"{label}: a delivered answer for the target, with verification: none")
    else:
        check(out == b"" and len(err.strip()) > 0, f"{label}: no translation on the standard output, and a message on the standard error")
    if expected == 5:
        check(code != 0, f"{label}: a failure of the tool is never delivered")
    if case == unused_case and code == 0:
        # the hand-over of the columns that are left out of the model: the ones the case declares unused
        doc = answer(out) or {}
        dropped = [[c.get("name") for c in s_.get("dropped", [])] for s_ in doc.get("sources", [])]
        check(dropped == [unused], f"{label}: the answer lists the unused columns of the source as left out of the model ({dropped})")
    if case == "dataform/pipe-where-select.json" and code == 0:
        # the SQL of the fixture in pipe syntax: the same formal model as the standard notation gives
        standard = answer(r.target("dataform", target, project=r.own_project("dataform"))[1]) or {}
        doc = answer(out) or {}
        same = lambda d: ([(n.get("name"), n.get("query"), n.get("columns")) for n in d.get("nodes", [])], d.get("sources"))
        check(len(doc.get("nodes", [])) > 0 and same(doc) == same(standard),
              f"{label}: the translation is the one of the same SQL in the standard notation (the query and the derived columns of every node, the sources)")
    if case == "project/unknown-type-in-the-source/":
        text = err.decode("utf-8", "replace")
        check(all(part in text for part in ("flowtract-fixture.raw.orders", "note", "FUTURETYPE")), f"{label}: the message names the table, the column and the type")
    return code


def check_same_failure(r, made, case, target):
    a = r.seen[(case, target)]
    b = r.target("dataform", target, compiled=["--compiled", made / case], project=r.own_project("dataform"))
    check(a == b and a[0] == 5, f"{case}: the failure is the same on a second run (got {a[0]}, {b[0]})")


def check_cases(r, made, listing, answers, jobs):
    print(f"cases ({listing.name})")
    rows = cases(listing)
    generated = {f"dataform/{p.name}" for p in (made / "dataform").iterdir()} | {f"{kind}/{p.name}/" for kind in ("project", "combined", "bundle") for p in (made / kind).iterdir()}
    unused_case, unused = cases_module(r.shop).unused_columns()
    check({c for c, _, _ in rows if not c.startswith("real/")} == generated, "the list names exactly the cases that the script generates")
    check(len({(c, t) for c, t, _ in rows}) == len(rows), "no case is listed twice")
    counts = {}
    print(f"  {'case':<44} {'target':<62} listed observed")
    # no case writes anything (no --out): each is one run that only reads
    observed = in_order(jobs, [lambda row=row: check_case(r, made, *row, unused_case, unused) for row in rows])
    for code in observed:
        counts[code] = counts.get(code, 0) + 1
    if answers is not None:
        said = {f"{case} {target}": [code, hashlib.sha256(out).hexdigest()] for (case, target), (code, out, _) in sorted(r.seen.items())}
        (answers / "translate-cases.json").write_text(json.dumps(said, indent=1) + "\n", encoding="utf-8", newline="\n")
    print("  exit codes observed: " + ", ".join(f"{k}: {v}" for k, v in sorted(counts.items())))
    # a failure of the tool is the same failure on a second run
    in_order(jobs, [lambda case=case, target=target: check_same_failure(r, made, case, target)
                    for case, target, expected in rows if expected == 5 and case.startswith("dataform/")])


def check_usage(r, jobs):
    print("command line (judged by the translator before anything else is started)")
    df = r.artifacts("dataform")
    base = ["--framework", "dataform", *AXES, "--project", r.project("dataform"), *df, "--target", VALID_ORDERS]
    runs = [
        ("no --project", 2, ["--framework", "dataform", *AXES, *df, "--target", VALID_ORDERS]),
        ("no --target", 2, ["--framework", "dataform", *AXES, "--project", r.project("dataform"), *df]),
        ("an unknown option", 2, [*base, "--no-such-option", "x"]),
        ("--target twice", 2, [*base, "--target", VALID_ORDERS]),
        ("an option without a value", 2, [*base, "--out"]),
        ("--format human", 2, [*base, "--format", "human"]),
        ("--overwrite no", 2, [*base, "--overwrite", "no"]),
        ("--time-limit 0", 2, [*base, "--time-limit", "0"]),
        ("--memory-limit below the fixed memory of the analyzer", 3, [*base, "--memory-limit", "100"]),
        ("a project directory that does not exist", 3, ["--framework", "dataform", *AXES, "--project", r.shop / "no-such-project", *df, "--target", VALID_ORDERS]),
    ]
    def invocation(label, expected, args):
        code, out, _ = r.run(args)
        check(code == expected and out == b"", f"{label}: exit code {expected} and no translation (got {code})")

    in_order(jobs, [lambda run=run: invocation(*run) for run in runs])
    print(f"  {len(runs)} invocations")
    # The shortest time limit. Whether this machine finishes within one second is not known and nothing here
    # assumes it (that a started program is stopped at the deadline, and at the memory limit, is checked with
    # stand-ins that never end, in crates/flowtract-cli/tests/translate_loop.rs). Checked is what holds either
    # way: the run is stopped (5: nothing printed, nothing written) or delivered completely (0: the one file,
    # with the text of a run without a limit), and nothing else. These runs are made one after the other with
    # any number of jobs: beside other runs the one-second limit would be met for another reason.
    code, whole, _ = r.run([*base])
    never = Path(tempfile.gettempdir()) / f"flowtract-check-translate-limit-{os.getpid()}"
    shutil.rmtree(never, ignore_errors=True)
    start = time.perf_counter()
    limited, out, err = r.run([*base, "--time-limit", "1", "--out", never])
    seconds = time.perf_counter() - start
    written = sorted(p.name for p in never.iterdir()) if never.is_dir() else []
    if limited == 5:
        check(out == b"" and len(err.strip()) > 0 and written == [], f"--time-limit 1, stopped: a message, no translation and no file (files: {written})")
    else:
        check(limited == 0 and code == 0 and out == b"" and len(written) == 1 and as_printed(never / written[0]) == whole,
              f"--time-limit 1: stopped (5) or delivered completely (0), nothing else (got {limited}, files: {written})")
    shutil.rmtree(never, ignore_errors=True)
    print(f"  a run with --time-limit 1 ended after {seconds:.1f} s with exit code {limited} ({'stopped' if limited == 5 else 'not stopped: this says nothing about the limit'})")
    code, out, _ = r.run([*base, "--time-limit", "3600", "--memory-limit", "8192"])
    check(code == 0 and answer(out) is not None, f"with limits the run can keep, the translation is delivered (got {code})")


def check_catalog_record(r):
    """The record of a catalog is read by a definition of the specification and by code of the shell."""
    print("the record of a catalog, read by Effects.recordedFiles and by the shell")
    mark = "GENERATED BY FLOWTRACT. Replaced by the next run while nobody has changed it (a changed file is replaced only with --overwrite yes). Content: "

    def record(names, before=mark, after=""):
        return before + hashlib.sha256(names.encode("utf-8")).hexdigest() + after + "\n" + names

    good = record("catalog.json\ndecl/3.json\n")
    texts = [good, good + "notes.txt\n", good.replace("3", "4", 1), good.replace("\n", "\r\n"), "catalog.json\n", "", "\n", mark, mark + "\n",
             record(""), record("a"), record("\n\na\n\nb"), record("a b\n"), record("\u3042\n"), record("a\r\n"), record("a", "-- " + mark), record("a", mark, " "),
             *[record(n + "\n") for n in ("../x", "x/..", "./x", "/x", "x/", "a//b", "C:/x", "a\\b", ".", "..", "-", ".flowtract-catalog", "a/b/c.d")]]
    given = json.dumps(texts, ensure_ascii=False).encode("utf-8")
    shell = subprocess.run([str(r.dev), "catalog-record"], input=given, capture_output=True, env=r.env)
    lean = subprocess.run([str(r.translator), "--catalog-record"], input=given, capture_output=True, env=r.env)
    try:
        a, b = json.loads(shell.stdout), json.loads(lean.stdout)
    except ValueError:
        a = b = None
    check(isinstance(a, list) and len(a) == len(texts) and a == b and a[0] == ["catalog.json", "decl/3.json"] and a.count(None) > 10,
          f"both read the same names from {len(texts)} texts ({(shell.stderr + lean.stderr).decode('utf-8', 'replace')[:300]}; {[t[-40:] for t, x, y in zip(texts, a or [], b or []) if x != y]})")


def check_no_local_path(r, places):
    markers = set()
    for p in places:
        s = str(p)
        if len(s) > 3:
            markers |= {s.lower(), s.replace("\\", "/").lower(), s.replace("\\", "\\\\").lower()}
    found = 0
    for typed, out in r.outputs:
        text = out.decode("utf-8", "replace")
        # a message may repeat an argument as it was typed: that is not a path the program found out
        for a in sorted(typed, key=len, reverse=True):
            if len(a) > 3:
                # as typed, and as a JSON text repeats it
                text = text.replace(a, "<argument>").replace(a.replace("\\", "\\\\"), "<argument>")
        if any(m in text.lower() for m in markers):
            found += 1
            if found <= 3:
                print("  an output with a local path:", text.strip()[:500])
    check(found == 0, f"no output contains an absolute path of this machine, other than an argument as typed ({found} of {len(r.outputs)} outputs do)")
    print(f"no local path in {len(r.outputs)} outputs: {'yes' if found == 0 else 'NO'}")


def fixture_state(shop):
    """SHA-256 of every file of the fixture that a run may read (build outputs of Lean excluded: the `.lake`
    directory of a project and the build area `.flowtract` of Flowtract inside it)."""
    state = {}
    for root in (shop / "artifacts" / "real", shop / "dataform" / "flowtract", shop / "dbt" / "flowtract"):
        for f in root.rglob("*"):
            if f.is_file() and ".lake" not in f.parts and ".flowtract" not in f.parts:
                state[str(f)] = sha(f)
    return state


def measure(r, count):
    print("measurements (mart.valid_orders, one run of flowtract-dev translate each)")
    for fw in ("dataform", "dbt"):
        runs = [r.measured(fw, VALID_ORDERS) for _ in range(count)]
        check(all(code == 0 for _, _, code in runs), f"{fw}: the measured runs are delivered")
        times = [t for t, _, _ in runs]
        peaks = [p for _, p, _ in runs if p]
        peak = f"{max(peaks) / 2**20:.0f} MiB" if peaks else "not measured"
        print(f"  {fw}: wall time median {statistics.median(times):.2f} s, min {min(times):.2f} s, max {max(times):.2f} s ({count} runs); "
              f"peak resident memory of the flowtract-dev process {peak} (the machine code of the analyzer module is part of the program; nothing is compiled at start)")


def main():
    if sys.version_info < (3, 10):
        print("this script needs Python 3.10 or later (it uses Path.write_text(newline=...)); found Python " + sys.version.split()[0])
        return 2
    sys.stdout.reconfigure(errors="replace", line_buffering=True)  # every line is printed when it is written: a long run shows where it is
    started = time.perf_counter()
    args = sys.argv[1:]
    answers, measured_runs, jobs, only = None, 0, 1, None
    while len(args) >= 7 and args[-2] in ("--answers", "--measure-runs", "--jobs", "--only"):
        if args[-2] == "--answers":
            answers = Path(args[-1])
            answers.mkdir(parents=True, exist_ok=True)
        elif args[-2] == "--only":
            only = args[-1].split(",")
        elif not (args[-1].isdigit() and int(args[-1]) >= 1):
            print(__doc__)
            return 2
        elif args[-2] == "--jobs":
            # how many runs of the command line may go on at the same time (1: one after the other)
            jobs = int(args[-1])
        else:
            # how often the measured run is repeated; the measurements are printed, no check depends on the number
            measured_runs = int(args[-1])
        args = args[:-2]
    if len(args) != 5:
        print(__doc__)
        return 2
    shop = Path(args[4]).resolve()
    formal = REPO / "formal"
    for p in (Path(args[0]), Path(args[1]), Path(args[2]), Path(args[3]) / "flowtract_analyzer.wasm", shop / "artifacts" / "real" / "dataform" / "compile.json"):
        if not p.is_file():
            print(f"not found: {p}")
            return 2
    env = lean_environment(formal)
    r = Runner(args[0], args[1], args[2], args[3], shop, env)
    r.seen = {}  # the outcome of every listed case
    before = fixture_state(shop)
    with tempfile.TemporaryDirectory(prefix="flowtract-check-translate-") as tmp:
        made = Path(tmp) / "cases"
        r.copies = Path(tmp) / "copies"
        generated = subprocess.run([sys.executable, str(shop / "tools" / "make_translate_cases.py"), str(made), "--formal", str(formal), "--bundle", str(r.bundle)],
                                   capture_output=True, encoding="utf-8", errors="replace")
        if generated.returncode != 0:
            print("make_translate_cases.py failed:", generated.stdout, generated.stderr)
            return 1
        if not build_projects(made, env):
            return 1
        # the time and the runs of every section are printed at the end (a measurement, no check depends on it)
        sections = []

        def timed(name, section):
            section_started, runs_before = time.perf_counter(), r.runs
            result = section()
            sections.append(f"{name} {time.perf_counter() - section_started:.0f} s ({r.runs - runs_before} runs)")
            return result

        work = {"valid-orders": lambda: check_valid_orders(r, tmp, answers, jobs), "usage": lambda: check_usage(r, jobs), "catalog-record": lambda: check_catalog_record(r),
                "cases": lambda: check_cases(r, made, Path(os.environ.get("CHECK_TRANSLATE_CASES") or shop / "artifacts" / "TRANSLATE-CASES.md"), answers, jobs)}
        if only and set(only) - set(work):
            print(__doc__)
            return 2
        ran = [name for name in work if not only or name in only]
        for name in ran:
            timed(name, work[name])
        if measured_runs:
            timed("measure", lambda: measure(r, measured_runs))
        check_no_local_path(r, [shop, Path(tmp), Path.home(), r.dev.parent, r.translator.parent, r.bundle, Path.cwd(), REPO])
    check(fixture_state(shop) == before, "no file of the fixture (artifacts, projects) was changed or added by the runs")
    print("times: " + "; ".join(sections))
    print(f"{len(r.seen)} listed cases")
    if jobs > 1:
        print(f"up to {jobs} runs at the same time (--jobs {jobs}); the run with --time-limit 1 and the measured runs were made alone")
    return summary.finish(ran, CHECKS, r.runs, started, FAILURES)


if __name__ == "__main__":
    sys.exit(main())
