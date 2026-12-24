#!/usr/bin/env python3
"""End-to-end check of `flowtract verify --save-result` and `flowtract docs --results` on the shop fixture (trust boundary, not a proof).

    python scripts/check_saved_results.py <flowtract-dev executable> <flowtract-verify executable>
                                          <flowtract-model executable> <analyzer bundle dir> <testdata/shop dir>
                                          [--jobs <n>] [--os-only]
                                          [--answers <dir>] [--only <section>,...]

Needs the Lean toolchain (`lake`, `lean`) on PATH and the formal package built, as scripts/check_verify.py
(whose copies of the fixture projects it uses). `--answers <dir>` puts two results into the directory named, for a
comparison between machines: they are saved for projects whose files are the same on every machine (`comparable`). `--jobs n` runs up to n sections at the same time, each in a
process of its own; `--os-only` leaves out the sections whose result does not depend on the system (ANY_SYSTEM); `--only`
runs the sections named. How a run ends: scripts/check_sections.py. What was
removed, and why nothing is lost by it: principles/Principles/Checks/Removed.lean.

What a saved result contains, when one is accepted, and what it has to do with the present object is decided by
the definitions of `Flowtract.Verify.Saved`, and the theorems there say what those decisions mean; this script
repeats none of them. It checks what no theorem covers: that the bytes the product writes are the same in two
runs and contain no path of the machine and no time; that the identifications computed by the run that verified
(from the build area) and by `docs` (from the build of the user and the files as they are) are equal when
nothing was changed, and when only titles, purposes, condition texts, descriptions, comments or conditions without
a proposition were; that a changed
artifact, proof, statement, assumption, contract or place of a proposition arrives as a difference of the identification it
belongs to; that a source edited without a new build of the user is never shown as corresponding (what `lake` says
reaches the judgement), nor one of a project in which a module can read a Lean source or flowtract.toml as text, also
when it was built again, nor a file that a module reads while it is compiled; that `docs --results` fetches no toolchain;
that compiled modules in another directory than the one of lake, or changed during the run, are never the ground of "corresponds", and are named;
that the record of a requirement stays readable when another one is changed; that a file of an earlier format does not
take the other results with it; that a requirement of the author under the reserved identifier is named;
that files that were altered, are of another version or contradict themselves (also when the hash of the first
line was computed again: a result made "established", an empty list of conditions) reach the
refusal; that a result is not saved inside the Lean project; that the writing follows
the rules for generated files; that the catalog carries the results, and that `verify` takes none; that `docs` and
`docs-site` change no file they read and none that is not in the record of their earlier catalog, also when they
fail, two of them run at once or one is killed; that a proposition of a required package is looked at by the quality check, and one that is not declared is listed and shown as missing.

It also runs the comparison of two sets of requirements (`docs --baseline`) through the product: a change of the
content of an assumption (also of one in a module the catalog is not about), of a definition below it, or of which
proposition is under it, with every statement as it was, is listed at the requirement as a change of a premise; a
changed input schema is listed once, per table; an assumption that cannot be read is listed as not confirmed.
"""
import hashlib
import json
import os
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_sections as sections  # noqa: E402
import check_verify as cv  # noqa: E402
from check_verify import AXES, ORDERS, REPO, TEST, VALID_ORDERS, Made, Runner, check, proofs_file, replace_in, says_established, text  # noqa: E402
from check_translate import fixture_state, lean_environment  # noqa: E402

NAME = VALID_ORDERS + ".flowtract-result.json"
SCHEMA = "flowtract-saved-result/5"
ALL = ["configuration", "otherFiles", "specification", "schemas", "contracts", "implementation", "proofs", "projectSemantics", "toolSemantics", "analyzer"]


def docs(r, project, out, args=(), env=None):
    """`flowtract docs` (as `flowtract-dev catalog`): exit code, output, and the saved results of the catalog."""
    command = [str(r.dev), "catalog", "--generator", str(r.generator), "--verifier", str(r.verifier), "--requirements", str(project), "--out", str(out), *[str(a) for a in args]]
    p = subprocess.run(command, capture_output=True, env=env or r.env)
    cv.LAST = [command[1:], p.returncode, p.stdout, p.stderr, False]
    r.runs += 1
    part = Path(out) / "results.json"
    return p.returncode, p.stdout + p.stderr, json.loads(part.read_text(encoding="utf-8")) if p.returncode == 0 and part.is_file() else None


def lake(r, project, *targets):
    p = subprocess.run(["lake", "build", *targets], cwd=project, capture_output=True, env=r.env)
    assert p.returncode == 0, text(p.stdout + p.stderr)


def different(result):
    return [c["identification"] for c in result["comparisons"] if c["result"] == "different"]


def missing(result):
    return [c["identification"] for c in result["comparisons"] if c["result"] == "missing"]


def rehashed(data):
    """The file with the hash of its present content in the first line: what anybody can write."""
    first, rest = data.split(b"\n", 1)
    return re.sub(rb"[0-9a-f]{64}", hashlib.sha256(rest).hexdigest().encode(), first) + b"\n" + rest


class Run:
    def __init__(self, r, made, tmp):
        self.r, self.made, self.tmp, self.count = r, made, tmp, 0

    def fresh(self, name="out"):
        self.count += 1
        return self.tmp / f"{name}-{self.count}"

    def shown(self, framework, project, results, compiled=None, what=""):
        """The one saved result as the catalog shows it, compared with the compiled artifacts."""
        code, said, found = docs(self.r, project, self.fresh("catalog"), ["--results", results, "--framework", framework, *AXES, *(compiled or self.r.artifacts(framework))])
        ok = check(code == 0 and found is not None and len(found) == 1, f"{what}: docs ends with 0 and the catalog has one saved result (exit {code}: {text(said)[:300]})")
        return found[0] if ok else {"correspondence": None, "comparisons": [], "result": {}}


def comparable(x, framework, answers):
    """A saved result to compare between machines. The other projects of this script name the formal package by its
    absolute path, so their configuration files, whose hashes a saved result carries, differ from machine to machine.
    This copy lies as deep below the repository as the fixture does, and the relative path of the fixture stays."""
    (REPO / "out").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="saved-answers-", dir=REPO / "out") as place:
        project, results = Path(place) / framework / "flowtract", x.fresh("results")
        shutil.copytree(x.made.source(framework), project, ignore=shutil.ignore_patterns(".lake", cv.AREA))
        code, _, err = x.r.run("verify", [*x.r.pipeline(framework, project), "--save-result", results])
        if not check(code == 0 and (results / NAME).is_file(), f"{framework}: the project as the repository has it is verified and saved (exit {code}: {text(err)[:300]})"):
            return
        data = (results / NAME).read_bytes()
        files = {s["path"]: s["sha256"] for s in json.loads(data)["sources"] if s["place"] == "project"}
        same = {f: hashlib.sha256((x.made.source(framework) / f).read_bytes()).hexdigest() for f in ("lakefile.toml", "lake-manifest.json")}
        check(all(files.get(f) == h for f, h in same.items()), f"{framework}: the saved result names the configuration files of the repository")
        (answers / f"saved-{framework}.json").write_bytes(data)


def check_saving(x, framework, answers):
    print(f"{framework}: a result saved twice and read back")
    r = x.r
    project = x.made.project(framework, f"saved-{framework}")
    first, second = x.fresh("results"), x.fresh("results")
    code, out, err = r.run("verify", [*r.pipeline(framework, project), "--save-result", first])
    file = first / NAME
    if not check(code == 0 and file.is_file() and [f.name for f in first.iterdir()] == [NAME], f"{framework}: verify --save-result ends with 0 and writes {NAME} and nothing else (exit {code}: {text(err)[:300]})"):
        return None
    check("can be confidential" in text(err), f"{framework}: the run that saves warns that the file can be confidential")
    data = file.read_bytes()
    if framework == "dataform":  # what a run without --save-result does, and a second one, does not depend on the framework
        plain = r.run("verify", r.pipeline(framework, project))
        check((code, out) == plain[:2], f"{framework}: the exit code and the report are those of a run without --save-result")
        check("confidential" not in text(plain[2]), f"{framework}: a run that saves nothing does not warn")
        r.run("verify", [*r.pipeline(framework, project), "--save-result", second])
        check(data == (second / NAME).read_bytes(), f"{framework}: two runs save the same bytes")
    if answers is not None:
        comparable(x, framework, answers)
    check(b"\r" not in data and data.endswith(b"\n}\n"), f"{framework}: the lines of the file end with a line feed, the last one too")
    content = data.decode("utf-8")
    places = [x.tmp, r.shop, REPO, Path.home(), project]
    check(not any(s in content.replace("\\\\", "/") for p in places for s in (p.as_posix(), p.resolve().as_posix())), f"{framework}: no path of this machine is in the file")
    check(not re.search(r"\b20\d\d-\d\d-\d\d|\b\d\d:\d\d:\d\d\b", content), f"{framework}: no time is in the file")
    saved = json.loads(content)
    check(saved["schema"] == SCHEMA and saved["established"] is True and saved["exit"] == 0, f"{framework}: the document is {SCHEMA}, established, exit 0")
    check(all(p["result"] == "proved" for p in saved["propositions"]) and saved["normalExecution"]["result"] == "proved", f"{framework}: the results of the propositions and of normal execution are in it")
    node = saved["implementation"]["closure"][0]
    check("WHERE NOT is_cancelled AND 0 < amount_cents" in node["sql"] and node["dependencies"] == ["flowtract-fixture.raw.orders"], f"{framework}: the compiled SQL of the target, line by line, and its dependencies are in it")
    # reading back
    lake(r, project)
    shown = x.shown(framework, project, first, what=f"{framework}, nothing changed")
    check(shown["correspondence"] == "corresponds" and [c["identification"] for c in shown["comparisons"]] == ALL, f"{framework}: the unchanged project and artifacts correspond, with every identification listed ({shown['correspondence']}: {different(shown)}, {missing(shown)})")
    check(shown["result"].get("propositions") == saved["propositions"] and shown["result"].get("implementation") == saved["implementation"], f"{framework}: the catalog carries the content of the saved result")
    code, said, found = docs(r, project, x.fresh("catalog"), ["--results", first])
    check(code == 0 and found[0]["correspondence"] == "cannotBeConfirmed" and missing(found[0]) == ["configuration", "implementation"] and not different(found[0]),
          f"{framework}: without compiled artifacts the correspondence cannot be confirmed, for the configuration and the implementation (exit {code})")
    return project, first, data


def check_changes(x, project, results):
    print("changes after the result was saved")
    r = x.r
    changed = x.fresh("changed") / "compile.json"
    changed.parent.mkdir(parents=True)
    source = (r.real / "dataform" / "compile.json").read_text(encoding="utf-8")
    assert source.count("0 < amount_cents") >= 1
    changed.write_text(source.replace("0 < amount_cents", "1 < amount_cents"), encoding="utf-8", newline="\n")
    s = x.shown("dataform", project, results, ["--compiled", changed], "changed SQL")
    check(s["correspondence"] == "needsReverification" and different(s) == ["implementation"], f"another compiled SQL needs re-verification, for the implementation ({different(s)})")
    # one proof is replaced under the same name and statement, and everything it used is still used by another: only the
    # body of the theorem tells the two apart
    before = proofs_file(project).read_text(encoding="utf-8")
    replace_in(proofs_file(project), ".post := (goals_iff.2 both).2\n", ".post := by sorry\n")
    lake(r, project)
    s = x.shown("dataform", project, results, what="changed proof")
    check(s["correspondence"] == "needsReverification" and different(s) == ["proofs"], f"a proof replaced by sorry needs re-verification, for the proofs ({different(s)})")
    proofs_file(project).write_text(before, encoding="utf-8", newline="\n")
    # a module of the proofs that was never compiled
    lake(r, project)
    toml = (project / "flowtract.toml").read_text(encoding="utf-8")
    replace_in(project / "flowtract.toml", f'["{TEST}.Proofs"]', f'["{TEST}.Proofs", "{TEST}.NotCompiled"]')
    s = x.shown("dataform", project, results, what="proofs not compiled")
    check(s["correspondence"] == "cannotBeConfirmed" and missing(s) == COMPILED and different(s) == [], f"with a module of the proofs that is not compiled the compiled project is not known to be up to date, and the settings of the project are no difference of their own ({missing(s)}, {different(s)})")
    check(not any(p.as_posix() in json.dumps(s).replace("\\\\", "/") for p in (x.tmp, x.tmp.resolve(), REPO)), "the reason why an identification is missing names no path of this machine")
    (project / "flowtract.toml").write_text(toml, encoding="utf-8", newline="\n")
    lake(r, project)
    check_display(x, project, results)
    check_moves(x, project, results)
    check_columns(x, project, results)
    check_read_files(x, project, results)
    check_no_fetch(x, project, results)


COMPILED = ["specification", "schemas", "contracts", "proofs", "projectSemantics"]


def check_contract_change(x):
    """A result that rests on a contract is not shown for another contract."""
    print("a contract of external processing changed after the result was saved")
    r = x.r
    project, results = cv.contract_project(r, x.made, "saved-contract"), x.fresh("results")
    code, _, err = r.run("verify", [*cv.contract_args(r, project), "--save-result", results])
    check(code == 0, f"the verification under the contract is established and saved (exit {code}: {text(err)[:300]})")
    compiled = ["--compiled", r.real / "contracts" / "dataform" / "compile.json"]
    lake(r, project)
    s = x.shown("dataform", project, results, compiled, "contract unchanged")
    check(s["correspondence"] == "corresponds", f"with the contract as it was the result corresponds ({different(s)}, {missing(s)})")
    states_current(x, project, results, compiled, "a result that rests on a contract")
    cv.change_contract(project)
    lake(r, project)
    s = x.shown("dataform", project, results, compiled, "contract changed")
    check(s["correspondence"] == "needsReverification" and "contracts" in different(s), f"a changed clause needs re-verification, for the contracts ({different(s)})")
    project, args = cv.capacity_project(r, x.made, "saved-capacity")
    results = x.fresh("results")
    code, _, err = r.run("verify", [*args, "--save-result", results])
    check(code == 0, f"the verification of the query with COUNT is established and saved (exit {code}: {text(err)[:300]})")
    lake(r, project)
    states_current(x, project, results, args[args.index("--compiled"):][:2], "a result that rests on a premise about the execution environment")


def states_current(x, project, results, compiled, what):
    """The catalog matches every proposition of the saved result with the present one: its states are the present states."""
    out = x.fresh("catalog")
    code, said, found = docs(x.r, project, out, ["--results", results, "--framework", "dataform", *AXES, *compiled])
    targets = (json.loads((out / "catalog.json").read_text(encoding="utf-8")).get("status") or {}).get("targets") or [{}] if code == 0 else [{}]
    states = [p["status"] for q in targets[0].get("requirements", []) for c in q["conditions"] for p in c["propositions"]]
    saved = json.loads(next(Path(results).glob("*.flowtract-result.json")).read_text(encoding="utf-8"))
    check(code == 0 and found[0]["correspondence"] == "corresponds" and len(states) == len(saved["propositions"]) + 1 and set(states) == {"proved"},
          f"{what}: the catalog shows the states of its propositions and of normal execution as the present ones (exit {code}: {states}; {text(said)[:200]})")


def check_directories(x):
    """The compiled modules `docs` reads are not those lake speaks about, or change while it reads them."""
    print("compiled modules in another directory than the one of lake, or changed during the run")
    r = x.r
    project = x.made.project("dataform", "saved-directories")
    requirements, toml, lakefile = project / "Shop" / "PipelineTest" / "Requirements.lean", project / "flowtract.toml", project / "lakefile.toml"
    lake(r, project)
    shutil.copytree(project / ".lake" / "build" / "lib" / "lean", project / ".lake" / "kept")
    replace_in(toml, 'lib = ".lake/build/lib/lean"', 'lib = ".lake/kept"')
    results = x.fresh("results")
    code, _, err = r.run("verify", [*r.pipeline("dataform", project), "--save-result", results])
    check(code == 0, f"the project whose lib is a copy of the compiled modules is verified and saved (exit {code}: {text(err)[:200]})")

    def unconfirmed(what, words, options=()):
        out = x.fresh("catalog")
        code, said, found = docs(r, project, out, ["--results", results, *AXES, "--framework", "dataform", "--compiled", r.real / "dataform" / "compile.json", *options])
        s = found[0] if found else {"correspondence": None, "comparisons": []}
        catalog = json.loads((out / "catalog.json").read_text(encoding="utf-8")) if code == 0 else {"project": {}}
        check(code == 0 and s["correspondence"] == "cannotBeConfirmed" and missing(s) == COMPILED and not different(s), f"{what}: the saved result cannot be confirmed (exit {code}, {s['correspondence']}: {missing(s)}, {different(s)} {text(said)[:200]})")
        check(words in text(said) and '"compiledUpToDate":false' in text(said) and catalog["project"].get("notCurrent") == ["project"], f"{what}: the warning says why, and the answer and the catalog that it is not known to be current ({text(said)[:400]})")
        whole = json.dumps([s, catalog["project"]]).replace("\\\\", "/")
        check(words in whole and not any(p.as_posix() in whole for p in (x.tmp, x.tmp.resolve(), REPO)), f"{what}: the reason stands at the identifications and names no path of this machine")

    unconfirmed("lib names a copy, nothing changed", ".lake/kept (lib in flowtract.toml)")
    old = requirements.read_text(encoding="utf-8")
    requirements.write_text(old.replace('title := "', 'title := "changed '), encoding="utf-8", newline="\n")
    lake(r, project)
    unconfirmed("lib names an older copy, the project built again", ".lake/kept (lib in flowtract.toml)")
    # the reason stands in the catalog: it does not repeat an absolute path
    replace_in(toml, 'lib = ".lake/kept"', f'lib = "{(project / ".lake" / "kept").as_posix()}"')
    unconfirmed("lib names the older copy by an absolute path", "the directory lib in flowtract.toml names by an absolute path")
    replace_in(toml, f'lib = "{(project / ".lake" / "kept").as_posix()}"', 'lib = ".lake/kept"')
    # lib names the build directory of a required package, in which older modules of the project are left: a directory
    # of lake, and not that of the project
    helper, manifest, required = project / "helper", project / "lake-manifest.json", lakefile.read_text(encoding="utf-8")
    kept_manifest = manifest.read_bytes()
    helper.mkdir()
    (helper / "lakefile.toml").write_text('name = "helper"\n[[lean_lib]]\nname = "Helper"\n', encoding="utf-8", newline="\n")
    (helper / "Helper.lean").write_text("def Helper.one := 1\n", encoding="utf-8", newline="\n")
    shutil.copyfile(project / "lean-toolchain", helper / "lean-toolchain")
    lakefile.write_text(required + '\n[[require]]\nname = "helper"\npath = "helper"\n', encoding="utf-8", newline="\n")
    lock = json.loads(kept_manifest)
    lock["packages"].insert(0, {"type": "path", "scope": "", "name": "helper", "manifestFile": "lake-manifest.json", "inherited": False, "dir": "helper", "configFile": "lakefile.toml"})
    manifest.write_text(json.dumps(lock), encoding="utf-8", newline="\n")
    lake(r, project)
    shutil.copytree(project / ".lake" / "kept", helper / ".lake" / "build" / "lib" / "lean", dirs_exist_ok=True)
    replace_in(toml, 'lib = ".lake/kept"', 'lib = "helper/.lake/build/lib/lean"')
    code, said, _ = docs(r, project, x.fresh("catalog"))
    check(code == 0 and '"compiledUpToDate":false' in text(said) and "helper/.lake/build/lib/lean (lib in flowtract.toml)" in text(said), f"lib names the build directory of a required package: said (exit {code}: {text(said)[:400]})")
    replace_in(toml, 'lib = "helper/.lake/build/lib/lean"', 'lib = ".lake/build/lib/lean"')
    # the same modules compiled in the project and in the package: which one is read is not left to the order
    code, said, _ = docs(r, project, x.fresh("catalog"))
    check(code == 0 and '"compiledUpToDate":false' in text(said) and "lies in two of the directories" in text(said), f"modules compiled in the project and in a package: said (exit {code}: {text(said)[:400]})")
    shutil.rmtree(helper / ".lake" / "build" / "lib" / "lean" / "Shop")
    (helper / ".lake" / "build" / "lib" / "lean" / "Shop.olean").unlink(missing_ok=True)
    # a module of the package that the project had before: its older compiled file is still in the project
    leftover, compiled = project / ".lake" / "build" / "lib" / "lean" / "Helper.olean", helper / ".lake" / "build" / "lib" / "lean" / "Helper.olean"
    lake(r, project, "Helper")
    shutil.copyfile(compiled, leftover)
    code, said, _ = docs(r, project, x.fresh("catalog"))
    check(code == 0 and '"compiledUpToDate":false' in text(said) and "the compiled module Helper lies in two" in text(said) and x.tmp.name not in text(said).split("older than its Lean sources:")[-1], f"a leftover of a module that moved to a package: said (exit {code}: {text(said)[:400]})")
    leftover.unlink()
    code, said, _ = docs(r, project, x.fresh("catalog"))
    check(code == 0 and '"compiledUpToDate":true' in text(said), f"the same project with its own directory is current (exit {code}: {text(said)[:400]})")
    replace_in(toml, 'lib = ".lake/build/lib/lean"', 'lib = ".lake/kept"')
    lakefile.write_text(required, encoding="utf-8", newline="\n")
    manifest.write_bytes(kept_manifest)
    shutil.rmtree(helper)
    # lake compiles into another directory, and lib still names the default one with the older modules
    replace_in(toml, 'lib = ".lake/kept"', 'lib = ".lake/build/lib/lean"')
    settings = lakefile.read_text(encoding="utf-8")
    lakefile.write_text('buildDir = "build2"\n' + settings, encoding="utf-8", newline="\n")
    requirements.write_text(old, encoding="utf-8", newline="\n")
    lake(r, project)
    code, said, _ = docs(r, project, x.fresh("catalog"))
    check(code == 0 and "build2/lib/lean" in text(said) and '"compiledUpToDate":false' in text(said), f"buildDir of the lakefile names another directory than lib: said (exit {code}: {text(said)[:300]})")
    shutil.rmtree(project / "build2")
    lakefile.write_text(settings, encoding="utf-8", newline="\n")
    lake(r, project)
    # the same project as the baseline of one that is current: the answer tells the two apart
    base = x.fresh("baseline")
    shutil.copytree(project, base)
    replace_in(base / "flowtract.toml", 'lib = ".lake/build/lib/lean"', 'lib = ".lake/kept"')
    code, said, _ = docs(r, project, x.fresh("catalog"), ["--baseline", base])
    check(code == 0 and "compiled modules of the baseline" in text(said) and '"compiledUpToDate":true,"baselineUpToDate":false' in text(said), f"a baseline read from another directory is named as the baseline (exit {code}: {text(said)[:300]})")
    code, _, _ = r.run("verify", [*r.pipeline("dataform", project), "--save-result", results])
    # a compiled module is written again and again while docs runs, with the same content: lake finds it up to date
    module, done = project / ".lake" / "build" / "lib" / "lean" / "Shop" / "PipelineTest" / "Requirements.olean", threading.Event()

    def touch():
        while not done.wait(0.05):
            try:
                os.utime(module)
            except OSError:
                pass

    writer = threading.Thread(target=touch)
    writer.start()
    try:
        unconfirmed("a compiled module written during the run", "were changed while the catalog was generated")
    finally:
        done.set()
        writer.join()
    s = x.shown("dataform", project, results, what="the same project left alone")
    check(code == 0 and s["correspondence"] == "corresponds", f"the same project left alone corresponds ({s['correspondence']}: {missing(s)}, {different(s)})")


def check_display(x, project, results):
    """Only display data of the requirement system change: titles, the words of a condition, a comment."""
    r, requirements = x.r, project / "Shop" / "PipelineTest" / "Requirements.lean"
    old = requirements.read_text(encoding="utf-8")
    assert 'title := "' in old and '{ text := "' in old
    changed = old.replace('title := "', 'title := "changed ').replace('{ text := "', '{ text := "changed ') + "\n-- Process: Handle orders (FS, readFile): words of ordinary text\n"
    requirements.write_text(changed, encoding="utf-8", newline="\n")
    # edited and not compiled again: what the compiled project gives is not known to be about the present sources
    s = x.shown("dataform", project, results, what="display data changed, not compiled")
    check(s["correspondence"] == "cannotBeConfirmed" and missing(s) == COMPILED and not different(s), f"sources edited and not compiled again cannot be confirmed ({s['correspondence']}: {missing(s)}, {different(s)})")
    whys = {c["whyNotAvailable"] for c in s["comparisons"] if c["result"] == "missing"}
    check(len(whys) == 1 and "lake build" in next(iter(whys)), f"the reason names the remedy ({whys})")
    # the result is saved for the edited sources, which verify compiles in an area of its own: the project as the user
    # has it compiled is still the old one, and the catalog read from it must not say that the result corresponds
    newer = x.fresh("results")
    code, _, err = r.run("verify", [*r.pipeline("dataform", project), "--save-result", newer])
    s = x.shown("dataform", project, newer, what="saved for the present sources, over an older compiled project")
    check(code == 0 and s["correspondence"] == "cannotBeConfirmed" and missing(s) == COMPILED and not different(s), f"a result of the present sources over an older compiled project cannot be confirmed (exit {code}, {s['correspondence']}: {missing(s)}, {different(s)})")
    code, said, _ = docs(r, project, x.fresh("catalog"))
    check(code == 0 and "WARNING: the catalog is generated from the compiled modules" in text(said) and '"compiledUpToDate":false' in text(said), f"docs without results says that the compiled modules may be older than the sources (exit {code}: {text(said)[:300]})")
    lake(r, project)
    code, said, _ = docs(r, project, x.fresh("catalog"))
    check(code == 0 and "may be older" not in text(said) and '"compiledUpToDate":true' in text(said), f"after lake build it does not (exit {code}: {text(said)[:300]})")
    s = x.shown("dataform", project, results, what="display data changed")
    check(s["correspondence"] == "corresponds", f"a change of titles, condition texts and comments alone needs no new verification ({s['correspondence']}: {different(s)}, {missing(s)})")
    # the change is in the requirement difference
    base = x.fresh("baseline")
    shutil.copytree(project, base)
    (base / "Shop" / "PipelineTest" / "Requirements.lean").write_text(old, encoding="utf-8", newline="\n")
    lake(r, base)
    out = x.fresh("catalog")
    code, said, _ = docs(r, project, out, ["--baseline", base])
    diff = json.loads((out / "diff.json").read_text(encoding="utf-8")) if (out / "diff.json").is_file() else {}
    kinds = sorted({k for c in diff.get("diff", {}).get("changed", []) for k in c["kinds"]})
    check(code == 0 and kinds == ["guarantees", "title"], f"the requirement difference shows the changed titles and condition texts, and no other kind (exit {code}: {kinds} {text(said)[:200]})")
    requirements.write_text(old, encoding="utf-8", newline="\n")
    lake(r, project)


def check_moves(x, project, results):
    """Conditions are added, reworded and reordered; a proposition moves to another condition."""
    r, requirements = x.r, project / "Shop" / "PipelineTest" / "Requirements.lean"
    old = requirements.read_text(encoding="utf-8")
    first, word = '{ text := "Every row consists', '{ text := "Cancelled orders are not included.'
    proposition = re.search(r" *propositions :=\s*\[ \{ id := \"T-01\.from-orders\".*?\} \]\n", old, re.S).group(0)
    assert first in old and word in old
    new = '{ text := "a new first condition" },\n                '
    moved = old.replace(proposition, "").replace('(Not formalized in this test system.)"\n', '(Not formalized in this test system.)"\n' + proposition)
    words = re.findall(r'\{ text := ("(?:[^"\\]|\\.)*")', old)
    assert len(words) == 2
    exchanged = old.replace(words[0], "§").replace(words[1], words[0]).replace("§", words[1])
    cases = [("a condition without a proposition added before", old.replace(first, new + first, 1), True, "position"),
             ("another condition without a proposition reworded", old.replace(word, '{ text := "No cancelled order is there.', 1), True, None),
             ("the condition of a proposition reworded", old.replace(first, '{ text := "Each row consists', 1), True, "words"),
             ("the words of two conditions exchanged", exchanged, True, "moved"),
             ("a proposition moved to another condition", moved, None, "moved")]
    for name, changed, corresponds, what in cases:
        assert changed != old, name
        requirements.write_text(changed, encoding="utf-8", newline="\n")
        lake(r, project)
        out = x.fresh("catalog")
        code, said, found = docs(r, project, out, ["--results", results, "--framework", "dataform", *AXES, *r.artifacts("dataform")])
        if not check(code == 0, f"{name}: docs ends with 0 (exit {code}: {text(said)[:300]})"):
            continue
        s, t = found[0], json.loads((out / "catalog.json").read_text(encoding="utf-8"))["status"]["targets"][0]
        # (moving the only proposition to the other condition leaves one condition with it: the same system as before
        # for the proof, and other words for a person)
        check(corresponds is None or s["correspondence"] == "corresponds", f"{name}: no new verification is asked for ({s['correspondence']}: {different(s)}, {missing(s)})")
        check(all(p["status"] == "proved" for q in t["requirements"] for c in q["conditions"] for p in c["propositions"]), f"{name}: the states are those of the saved result")
        check([m["change"] for m in t["changes"]] == ([what] if what else []), f"{name}: what changed about the condition is named ({t['changes']})")
    requirements.write_text(old, encoding="utf-8", newline="\n")
    lake(r, project)


def check_columns(x, project, results):
    """The output columns the specification states reach the catalog with and without a result; a renamed one is a change
    of the specification; a name stated twice is named on the page."""
    r, requirements = x.r, project / "Shop" / "PipelineTest" / "Requirements.lean"
    old = requirements.read_text(encoding="utf-8")
    stated = [["order_id", "INT64"], ["customer_id", "INT64"], ["amount_cents", "INT64"]]
    base = x.fresh("baseline")
    shutil.copytree(project, base)
    for name, to, problems in [("as it was", None, 0), ("a renamed column", "orders_id", 0), ("a name stated twice", "CUSTOMER_ID", 1)]:
        changed = old if to is None else re.sub(r"columns := [^\n]*", 'columns := [⟨"%s", .int64⟩, ⟨"customer_id", .int64⟩, ⟨"amount_cents", .int64⟩]' % to, old)
        assert to is None or changed != old
        requirements.write_text(changed, encoding="utf-8", newline="\n")
        lake(r, project)
        out = x.fresh("catalog")
        code, said, _ = docs(r, project, out, ["--baseline", base])
        if not check(code == 0, f"{name}: docs ends with 0 without a result (exit {code}: {text(said)[:300]})"):
            continue
        now = [[to or "order_id", "INT64"], *stated[1:]]
        found = [t for t in json.loads((out / "catalog.json").read_text(encoding="utf-8"))["targets"] if t["name"] == VALID_ORDERS]
        check([t["columns"] for t in found] == [now], f"{name}: the page has the stated columns ({found})")
        check([len(t["columnProblems"]) for t in found] == [problems], f"{name}: a fault of the stated columns is named ({found})")
        diff = json.loads((out / "diff.json").read_text(encoding="utf-8"))["diff"]
        check(diff["outputColumns"] == ([] if to is None or problems else [{"target": VALID_ORDERS, "differences": [{"position": 0, "old": stated[0], "new": now[0]}]}]),
              f"{name}: the requirement difference shows the changed column ({diff['outputColumns']})")
        # (a list with a fault is not compared: the fault stands there instead, on the side it is on)
        check([(u["target"], len(u["old"]), len(u["new"])) for u in diff["outputColumnsUnread"]] == ([(VALID_ORDERS, 0, problems)] if problems else []),
              f"{name}: the requirement difference names a list that cannot be compared ({diff['outputColumnsUnread']})")
        if to:
            s = x.shown("dataform", project, results, what=name)
            check(s["correspondence"] != "corresponds" and "specification" in different(s), f"{name}: the saved result is not taken for the changed specification ({s['correspondence']}: {different(s)})")
    requirements.write_text(re.sub(r"columns := \[(.*)\]", r"columns := [\1] ++ []", old), encoding="utf-8", newline="\n")
    lake(r, project)
    out = x.fresh("catalog")
    code, said, _ = docs(r, project, out)
    found = [t for t in json.loads((out / "catalog.json").read_text(encoding="utf-8"))["targets"] if t["name"] == VALID_ORDERS]
    check(code == 0 and [(t["columns"], len(t["columnProblems"])) for t in found] == [(None, 1)], f"a computed list of columns, which a verification refuses, is named as a fault ({code}: {found})")
    requirements.write_text(old, encoding="utf-8", newline="\n")
    lake(r, project)


def check_texts_read(x):
    """A module reads another Lean source, and flowtract.toml, as text: lake does not see a change, a build cures nothing."""
    print("Lean sources that are read as text")
    r, project = x.r, x.made.project("dataform", "reads-text")
    note, toml = project / "Shop" / "PipelineTest" / "Note.lean", project / "flowtract.toml"
    note.write_text("-- 1\n", encoding="utf-8", newline="\n")
    replace_in(project / "Shop" / "PipelineTest" / "Requirements.lean", "open Flowtract Flowtract.GoogleSql.Core\n", 'open Flowtract Flowtract.GoogleSql.Core\n\ndef note : String := include_str "Note.lean"\ndef settings : String := include_str "../../flowtract.toml"\n')
    results = x.fresh("results")
    code, _, err = r.run("verify", [*r.pipeline("dataform", project), "--save-result", results])
    lake(r, project)
    s = x.shown("dataform", project, results, what="text read, nothing changed")
    check(code == 0 and s["correspondence"] == "corresponds", f"nothing changed: the saved result corresponds (exit {code}: {text(err)[:300]}; {missing(s)}, {different(s)})")
    for path in (note, toml):
        was = path.read_text(encoding="utf-8")
        path.write_text(was + ("-- 2\n" if path == note else "# 2\n"), encoding="utf-8", newline="\n")
        lake(r, project)
        s = x.shown("dataform", project, results, what=f"{path.name} changed")
        check(s["correspondence"] == "cannotBeConfirmed" and missing(s) == COMPILED and not different(s), f"{path.name}, read as text by a module, changed and lake build done: cannot be confirmed ({s['correspondence']}: {missing(s)}, {different(s)})")
        check(any("verify" in (c["whyNotAvailable"] or "") for c in s["comparisons"] if c["result"] == "missing"), f"{path.name}: the reason says to verify again")
        path.write_text(was, encoding="utf-8", newline="\n")


class Recorder:
    """A proxy that answers nothing and counts who connects."""

    def __enter__(self):
        self.seen, self.socket = 0, socket.create_server(("127.0.0.1", 0))
        threading.Thread(target=self.serve, daemon=True).start()
        return self

    def serve(self):
        while True:
            try:
                connection, _ = self.socket.accept()
            except OSError:
                return
            self.seen += 1
            connection.close()

    def env(self, env):
        proxy = f"http://127.0.0.1:{self.socket.getsockname()[1]}"
        return {**env, **{k: proxy for k in ("HTTP_PROXY", "HTTPS_PROXY", "ALL_PROXY", "http_proxy", "https_proxy", "all_proxy")}, "NO_PROXY": "", "no_proxy": ""}

    def __exit__(self, *_):
        self.socket.close()


def check_no_fetch(x, project, results):
    """The project names a toolchain that is not installed, and lake would be asked."""
    print("docs --results fetches nothing")
    r, named, requirements = x.r, project / "lean-toolchain", project / "Shop" / "PipelineTest" / "Requirements.lean"
    was, source = named.read_bytes(), requirements.read_bytes()
    requirements.write_bytes(source + b"\n-- edited\n")
    with Recorder() as proxy:
        # the recorder does see what elan does with such a toolchain
        if shutil.which("elan", path=r.env.get("PATH")):
            subprocess.run(["elan", "run", "--install", "leanprover/lean4:v4.0.0-flowtract-none", "lean", "--version"], capture_output=True, env=proxy.env(r.env), timeout=120)
            check(proxy.seen > 0, "the recording proxy sees a fetch of elan")
        proxy.seen = 0
        for toolchain, others in ((was, []), (b"leanprover/lean4:v4.0.0-flowtract-none\n", ["otherFiles"])):
            named.write_bytes(toolchain)
            code, said, found = docs(r, project, x.fresh("catalog"), ["--results", results, "--framework", "dataform", *AXES, *r.artifacts("dataform")], proxy.env(r.env))
            s = found[0] if code == 0 else {"comparisons": []}
            check(code == 0 and proxy.seen == 0, f"{toolchain.decode().strip()}: docs ends with 0 and nothing connected (exit {code}, {proxy.seen} connections: {text(said)[:300]})")
            check(missing(s) == COMPILED and different(s) == others, f"{toolchain.decode().strip()}: what comes from the compiled project cannot be confirmed ({missing(s)}, {different(s)})")
        check(all("elan toolchain install" in c["whyNotAvailable"] for c in s["comparisons"] if c["result"] == "missing"), "the reason names the command that installs the toolchain")
    named.write_bytes(was)
    requirements.write_bytes(source)


def check_records(x):
    """One statement is changed: what the saved result recorded about every requirement stays readable."""
    print("the record of every requirement")
    r, project = x.r, x.made.project("dataform", "records")
    toml = project / "flowtract.toml"
    toml.write_text(toml.read_text(encoding="utf-8").replace(TEST, "Shop"), encoding="utf-8", newline="\n")
    results = x.fresh("results")
    code, _, err = r.run("verify", [*r.pipeline("dataform", project), "--save-result", results])
    lake(r, project)

    def status():
        out = x.fresh("catalog")
        code, said, _ = docs(r, project, out, ["--results", results, "--framework", "dataform", *AXES, *r.artifacts("dataform")])
        found = json.loads((out / "catalog.json").read_text(encoding="utf-8"))["status"]["targets"][0] if code == 0 else None
        check(code == 0, f"docs ends with 0 (exit {code}: {text(said)[:300]})")
        return found or {"requirements": [], "recorded": None, "correspondence": None}

    now = {q["key"][1]: q["status"] for q in status()["requirements"]}
    check(code == 0 and len(now) >= 4, f"the saved result gives the states of every requirement (exit {code}: {text(err)[:300]}; {now})")
    # only the specification is built: the proofs are about the statement as it was
    requirements = project / "Shop" / "Requirements.lean"
    text_ = requirements.read_text(encoding="utf-8")
    changed = re.sub(r"(def amountsPositive[^§]*?)0 < ", r"\g<1>1 < ", text_, count=1)
    assert changed != text_
    requirements.write_text(changed, encoding="utf-8", newline="\n")
    replace_in(toml, 'roots = ["Shop"]', 'roots = ["Shop.Inputs", "Shop.Requirements"]')
    p = subprocess.run(["lake", "build", "Shop.Requirements"], cwd=project, env=r.env, capture_output=True)
    check(p.returncode == 0, f"lake builds the specification ({text(p.stdout)[-300:]})")
    t = status()
    recorded = {q["key"][1]: q["status"] for q in (t["recorded"] or {}).get("requirements", [])}
    check(t["requirements"] == [] and t["correspondence"] != "corresponds" and recorded == now, f"no state is given as present, and the record of every requirement is there ({t['correspondence']}: {recorded})")


def check_reserved(x):
    """The author uses the reserved identifier: verify and check refuse it, and docs names it and calls nothing Flowtract's that is not."""
    print("the reserved identifier used by the author")
    r, project = x.r, x.made.project("dataform", "reserved")
    replace_in(project / "Shop" / "PipelineTest" / "Requirements.lean", '{ id := "T-01"\n', '{ id := "flowtract:normal-execution"\n')
    lake(r, project)
    out = x.fresh("catalog")
    code, said, _ = docs(r, project, out)
    catalog = json.loads((out / "catalog.json").read_text(encoding="utf-8")) if code == 0 else {"requirements": [], "descriptionProblems": []}
    check(code == 0 and [p["subject"] for p in catalog["descriptionProblems"] if p["fault"] == "reserved-identifier"] != [], f"docs names the problem (exit {code}: {text(said)[:300]}; {catalog['descriptionProblems']})")
    marks = [(q["item"]["title"], any(a[0] == "addedBy" for a in q["item"]["attributes"])) for q in catalog["requirements"]]
    check(len(marks) == 2 and [m for t, m in marks if t.startswith("Every valid order")] == [False] and sum(m for _, m in marks) == 1, f"the author's requirement is not marked as added by Flowtract, the common one is ({marks})")


def check_read_files(x, project, results):
    """A file that is no Lean source: a module can read it while it is compiled, and lake does not track it."""
    extra = project / "notes.txt"
    extra.write_text("a note\n", encoding="utf-8", newline="\n")
    s = x.shown("dataform", project, results, what="a file added")
    check(s["correspondence"] == "needsReverification" and different(s) == ["otherFiles"], f"a file that is no Lean source, added to the project, is a difference ({different(s)})")
    extra.unlink()


def check_refusals(x, project, data):
    print("files that are not read")
    r = x.r
    swap = lambda a, b: data.replace(a, b, 1)
    doubled = swap(b'\n  "established": true,', b'\n  "established": true,\n  "established": true,')
    # one of every kind of refusal; that every accepted document has the right identifications, conditions, first line, notice and
    # trust statements is a theorem about the function that reads it (Flowtract.Verify.Saved: read_accepted, consistent_expected)
    cases = [
        ("changed", swap(b'"established": true', b'"established": false'), "changed after it was written"),
        ("another document", rehashed(swap(SCHEMA.encode(), b"flowtract-verify-output/3")), "flowtract-verify-output/3"),
        ("contradictory", rehashed(swap(b'\n  "exit": 0,', b'\n  "exit": 1,')), "contradicts itself"),
        ("other SQL shown", rehashed(swap(b"0 < amount_cents", b"9 < amount_cents")), "identification of the implementation"),
        ("a source file shown otherwise", rehashed(swap(b'"path": "lakefile.toml"', b'"path": "lakefile2.toml"')), "identification of the files"),
        ("no conditions", rehashed(re.sub(rb'\n  "conditions": \[\n.*?\n  \],', b'\n  "conditions": [],', data, count=1, flags=re.S)), "not exactly the conditions of a verification"),
        ("a member more", rehashed(swap(b'\n  "established"', b'\n  "approved": true,\n  "established"')), "members"),
        ("a key twice", rehashed(doubled), "cannot be used"),
        ("not JSON", data[:200], "cannot be used"),
    ]
    for name, content, word in cases:
        assert content != data, name
        directory, out = x.fresh("refused"), x.fresh("catalog")
        directory.mkdir()
        (directory / NAME).write_bytes(content)
        code, said, _ = docs(r, project, out, ["--results", directory])
        check(code == 3 and word in text(said) and not (out / "catalog.json").exists(), f"{name}: docs ends with 3 and a reason and writes no catalog (exit {code}: {text(said)[:300]})")
    # a file of an earlier version of the format is one file that cannot be used
    earlier = rehashed(swap(SCHEMA.encode(), b"flowtract-saved-result/3"))
    for what, target, good in (("beside a good one", b"flowtract-fixture.mart.other", True), ("alone", VALID_ORDERS.encode(), False)):
        directory, out = x.fresh("earlier"), x.fresh("catalog")
        directory.mkdir()
        (directory / "earlier.flowtract-result.json").write_bytes(rehashed(earlier.replace(b'"target": "' + VALID_ORDERS.encode(), b'"target": "' + target, 1)))
        if good:
            (directory / NAME).write_bytes(data)
        code, said, found = docs(r, project, out, ["--results", directory])
        status = json.loads((out / "catalog.json").read_text(encoding="utf-8"))["status"] if code == 0 else {}
        check(code == 0 and len(found or []) == good and [u["file"] for u in status["unusable"]] == ["earlier.flowtract-result.json"] and "flowtract-saved-result/3" in status["unusable"][0]["text"],
              f"a file of the format before {what}: it is named with the reason, and the rest is shown (exit {code}: {text(said)[:300]})")
        of = [t for t in status.get("targets", []) if t["target"] == target.decode()]
        check(len(of) == 1 and of[0]["correspondence"] == "cannotBeConfirmed" and of[0]["requirements"] == [], f"a file of the format before {what}: its target is not confirmed and has no state ({of})")
    directory = x.fresh("refused")
    directory.mkdir()
    code, _, _ = docs(r, project, x.fresh("catalog"), ["--results", directory])
    check(code == 3, f"a directory without a saved result ends with 3 (exit {code})")
    (directory / NAME).write_bytes(data)
    (directory / ("copy-" + NAME)).write_bytes(data)
    code, _, _ = docs(r, project, x.fresh("catalog"), ["--results", directory])
    check(code == 3, f"two files about one target end with 3 (exit {code})")
    (directory / ("copy-" + NAME)).unlink()
    (directory / NAME).write_bytes(data.replace(b"\n", b"\r\n"))
    s = x.shown("dataform", project, directory, what="other line ends")
    check(s["correspondence"] == "corresponds", "a file whose line ends were converted is still read")


def check_writing(x, project):
    print("where and over what a result is saved")
    r = x.r
    results = x.fresh("results")
    base = [*r.pipeline("dataform", project), "--save-result"]
    codes = [r.run("verify", [*base, results])[0] for _ in range(2)]
    check(codes == [0, 0], f"a saved result nobody changed is replaced by the next run ({codes})")
    file = results / NAME
    data = file.read_bytes()
    file.write_bytes(data.replace(b'"target"', b'"target" ', 1))
    mine = file.read_bytes()
    code, out, err = r.run("verify", [*base, results])
    check(code == 3 and file.read_bytes() == mine and not says_established(out, err), f"a saved result somebody changed is not replaced, and the run ends with 3 (exit {code})")
    code, _, _ = r.run("verify", [*base, results, "--overwrite", "yes"])
    check(code == 0 and file.read_bytes() == data, f"with --overwrite yes it is replaced (exit {code})")
    for place in (project, project / ".flowtract" / "results", project / ".lake" / "results", project / "results", project / "Shop"):
        code, _, err = r.run("verify", [*base, place])
        check(code == 3 and not (place / NAME).exists(), f"nothing is saved into a place the run reads or inside the Lean project ({place.name}: exit {code})")
    check("outside the Lean project" in text(err), f"the refusal of a place inside the project says what to do ({text(err)[:300]})")
    # the report and the saved result in one run
    out_dir, results = x.fresh("report"), x.fresh("results")
    code, _, _ = r.run("verify", [*base, results, "--out", out_dir, "--format", "json"])
    check(code == 0 and (out_dir / "flowtract-verify-report.json").is_file() and (results / NAME).read_bytes() == data, f"--out and --save-result in one run write the report and the saved result (exit {code})")
    # wrong use
    code, _, _ = r.run("verify", [*r.pipeline("dataform", project), "--results", results])
    check(code == 2, f"verify has no option for saved results: wrong use (exit {code})")
    code, _, _ = docs(r, project, x.fresh("catalog"), ["--framework", "dataform", *AXES, *r.artifacts("dataform")])
    check(code == 2, f"docs with compiled artifacts and without --results is wrong use (exit {code})")


def check_not_established(x, project):
    print("results that are not established")
    r = x.r
    for name, query, expected, saves in [
        ("the filter is gone", f"SELECT order_id, customer_id, amount_cents FROM {ORDERS}", 1, True),
        ("unsupported SQL", f"SELECT order_id, customer_id, amount_cents FROM {ORDERS} FOR SYSTEM_TIME AS OF CURRENT_TIMESTAMP()", 4, False),
    ]:
        compiled = cv.sql(query)(project, x.made)
        compiled = compiled if isinstance(compiled, list) else ["--compiled", compiled]
        results = x.fresh("results")
        code, out, err = r.run("verify", [*r.pipeline("dataform", project, compiled), "--save-result", results])
        check(code == expected and (results / NAME).is_file() == saves, f"{name}: verify ends with {expected}, and a result is {'saved' if saves else 'not saved, because the run has no report'} (exit {code}: {text(err)[:300]})")
        if saves:
            saved = json.loads((results / NAME).read_bytes())
            check(saved["established"] is False and saved["exit"] == expected and saved["reason"]["code"] != "established", f"{name}: the saved result says that it is not established, with the reason")
            s = x.shown("dataform", project, results, compiled, name)
            check(s["correspondence"] == "corresponds" and s["result"].get("established") is False, f"{name}: a result that is not established can correspond to the present object, and stays not established")
            # made "established" by hand, the hash of the first line computed again (the probe of the review)
            data = (results / NAME).read_bytes()
            forged = data.replace(b'\n  "established": false,', b'\n  "established": true,', 1).replace(b'\n  "exit": 1,', b'\n  "exit": 0,', 1).replace(b'"result": "notProved"', b'"result": "proved"')
            forged = re.sub(rb'\n  "message": "VERIFICATION NOT ESTABLISHED for [^\n]*', b'\n  "message": "VERIFICATION ESTABLISHED: every formal proposition of the requirement system is proved.",', forged, count=1)
            directory = x.fresh("forged")
            directory.mkdir()
            (directory / NAME).write_bytes(rehashed(forged))
            code, said, _ = docs(r, project, x.fresh("catalog"), ["--results", directory, "--framework", "dataform", *AXES, *compiled])
            check(code == 3 and "contradicts itself" in text(said), f"{name}: the result made established by hand, its hash computed again, is refused (exit {code}: {text(said)[:300]})")


def check_counterexample(x):
    print("a result with a counterexample")
    r = x.r
    project = x.made.project("dataform", "saved-counterexample")
    toml = project / "flowtract.toml"
    toml.write_text(toml.read_text(encoding="utf-8").replace(TEST, "Shop.CounterexampleTest"), encoding="utf-8", newline="\n")
    results = x.fresh("results")
    code, out, err = r.run("verify", [*r.pipeline("dataform", project), "--save-result", results])
    if check(code == 1 and (results / NAME).is_file(), f"verify ends with 1 and the result is saved (exit {code}: {text(err)[:300]})"):
        found = json.loads((results / NAME).read_bytes())["counterexamples"]
        check(len(found) >= 1 and "input" in json.dumps(found), f"the confirmed counterexample is in the saved result with its data ({len(found)})")
        lake(r, project)
        s = x.shown("dataform", project, results, what="counterexample")
        check(s["correspondence"] == "corresponds" and s["result"].get("counterexamples") == found, "the catalog carries it")


def check_page(x, project, results):
    print("the page")
    catalogs, site = x.fresh("catalogs"), x.fresh("site")
    code, _, found = docs(x.r, project, catalogs / "shop", ["--results", results])
    catalog = json.loads((catalogs / "shop" / "catalog.json").read_text(encoding="utf-8"))
    check(code == 0 and catalog.get("savedResults") == "results.json" and "results.json" in [p[0] for p in catalog["parts"]], "catalog.json names the part with the saved results")
    # transport of the states of proof the verifier computes (Flowtract.Verify.Status): one entry per saved result, for
    # its target, carried into catalog.json; what the states are is decided by the definitions and not repeated here
    status = catalog.get("status") or {}
    check(code == 0 and sorted(t.get("target") for t in status.get("targets", [])) == sorted(r["target"] for r in found or [])
          and all(set(t) >= {"run", "correspondence", "provenanceText", "requirements"} for t in status.get("targets", [])),
          "catalog.json carries the states of proof of every saved result, apart from the run and the provenance")
    _, said, _ = docs(x.r, project, x.fresh("catalog"), ["--results", results])
    check("can be confidential" in text(said), "docs with saved results warns that the catalog can contain confidential data")
    product = x.r.dev.with_name(x.r.dev.name.replace("flowtract-dev", "flowtract"))
    p = subprocess.run([str(product), "docs-site", "--catalogs", str(catalogs), "--out", str(site)], capture_output=True, env=x.r.env)
    check(p.returncode == 0 and (site / "flowtract-catalog.html").is_file(), f"docs-site assembles a catalog with saved results ({text(p.stderr)[:300]})")
    p = subprocess.run([sys.executable, str(REPO / "scripts" / "check_catalog.py"), str(site / "flowtract-catalog.html"), str(catalogs)], capture_output=True)
    check(p.returncode == 0, f"check_catalog.py accepts the page ({text(p.stdout)[-300:]})")
    # a catalog that docs-site reads through a link is not the one it replaces
    elsewhere, linked = x.fresh("elsewhere"), x.fresh("linked")
    shutil.copytree(catalogs / "shop", elsewhere)
    linked.mkdir()
    was = state(elsewhere)
    if cv.link_directory(linked / "one", elsewhere):
        p = subprocess.run([str(product), "docs-site", "--catalogs", str(linked), "--out", str(elsewhere), "--overwrite", "yes"], capture_output=True, env=x.r.env)
        check(p.returncode == 3 and state(elsewhere) == was, f"docs-site does not replace a catalog it reads through a link (exit {p.returncode}: {text(p.stderr)[:200]})")
        # a link inside the earlier catalog is not followed
        again = x.fresh("again")
        shutil.copytree(elsewhere, again)
        shutil.rmtree(again / "decl")
        cv.link_directory(again / "decl", elsewhere / "decl")
        code, said, _ = docs(x.r, project, again, ["--overwrite", "yes"])
        check(code == 3 and state(elsewhere) == was and (again / "catalog.json").read_bytes() == was["catalog.json"], f"docs does not follow a link inside the earlier catalog (exit {code}: {text(said)[:200]})")
    else:
        print("  SKIPPED: this system does not let the script make a link to a directory")
    plain = x.fresh("catalog")
    code, _, found = docs(x.r, project, plain)
    check(code == 0 and found is None and not {"savedResults", "status"} & set(json.loads((plain / "catalog.json").read_text(encoding="utf-8"))), f"without --results the catalog has no such part and no states (exit {code})")


def state(directory):
    return {f.relative_to(directory).as_posix(): f.read_bytes() for f in sorted(Path(directory).rglob("*")) if f.is_file()}


def check_outputs(x, project, results):
    """What `docs` and `docs-site` leave alone in the place they write to, and where they refuse to write."""
    print("the output place of a catalog")
    r, model = x.r, ".flowtract-model.json"
    made = x.fresh("catalog")
    docs(r, project, made)
    own = state(made)
    # a file a person has in the directory of an earlier catalog, under the name of the intermediate file of earlier versions
    source = project / "Shop" / "Inputs.lean"
    was = source.read_bytes()
    for what in ("a file of a person", "a hard link to a source of the project"):
        (made / model).unlink(missing_ok=True)
        if what.startswith("a file"):
            (made / model).write_bytes(b"notes")
        else:
            os.link(source, made / model)
        kept = (made / model).read_bytes()
        code, said, _ = docs(r, project, made, ["--overwrite", "yes"])
        check(code == 0 and source.read_bytes() == was and state(made) == {**own, model: kept}, f"docs replaces its catalog and leaves {what} beside it (exit {code}: {text(said)[:200]})")
    before = state(made)
    broken = x.made.project("dataform", "broken-constant")
    replace_in(broken / "flowtract.toml", '[catalog]\n', '[catalog]\ngoals = "Shop.notThere"\n')
    lake(r, broken)
    code, _, _ = docs(r, broken, made, ["--overwrite", "yes"])
    check(code == 3 and state(made) == before, f"docs that ends with 3 changes nothing in the output place (exit {code})")
    # two runs at once into one new directory
    command = lambda out: [str(r.dev), "catalog", "--generator", str(r.generator), "--verifier", str(r.verifier), "--requirements", str(project), "--out", str(out)]  # noqa: E731
    both = x.fresh("both")
    runs = [subprocess.Popen(command(both), stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=r.env) for _ in range(2)]
    said = [p.communicate()[1] for p in runs]
    codes = sorted(p.returncode for p in runs)
    r.runs += 2
    check(codes in ([0, 0], [0, 3]) and state(both) == own, f"two runs at once into one directory: one delivers the whole catalog, the other ends with 0 or 3 (exits {codes}: {[text(s)[-200:] for s in said]})")
    # a run that is killed while it writes: the next one is not blocked, delivers the whole catalog and leaves nothing else
    # (every step of the writing is gone through by the unit test of claim.rs; here the process is really ended)
    for place in ("a new directory", "an earlier catalog"):
        for after in (0, 0.002, 0.005):
            out = x.fresh("killed")
            if place == "an earlier catalog":
                shutil.copytree(both, out, dirs_exist_ok=True)
            more = [] if place == "a new directory" else ["--overwrite", "yes"]
            p = subprocess.Popen(command(out) + more, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=r.env)
            while p.poll() is None and not (out / ".flowtract-catalog.writing").exists():
                pass
            time.sleep(after)
            p.kill()
            p.wait()
            found = len(state(out)) if out.is_dir() else 0
            code, said, _ = docs(r, project, out, ["--overwrite", "yes"])
            check(code == 0 and state(out) == own, f"after a run killed while it wrote into {place} ({found} files found), the next one delivers the catalog and nothing else (exit {code}: {text(said)[:200]})")
    # docs-site meets a file that is not in the record of the catalog it would replace
    product = r.dev.with_name(r.dev.name.replace("flowtract-dev", "flowtract"))
    catalogs, page = x.fresh("catalogs"), "flowtract-catalog.html"
    shutil.copytree(made, catalogs / "shop", ignore=shutil.ignore_patterns(model))
    (made / page).write_bytes(b"a page of a person")
    before = state(made)
    p = subprocess.run([str(product), "docs-site", "--catalogs", str(catalogs), "--out", str(made), "--overwrite", "yes"], stdin=subprocess.DEVNULL, capture_output=True, env=r.env)
    check(p.returncode == 3 and state(made) == before, f"docs-site that cannot place its page removes nothing of the earlier catalog (exit {p.returncode}: {text(p.stderr)[:200]})")


def check_shared(x, results):
    """A project that requires a package by a local path: where `docs` writes, and a proposition declared there."""
    print("a package required by a local path")
    r = x.r
    project = x.made.project("dataform", "shared")
    common = project.parent / "common"
    common.mkdir()
    formal = json.dumps(x.made.formal.resolve().as_posix())
    require = f'\n[[require]]\nname = "flowtract-formal"\npath = {formal}\n'
    (common / "lakefile.toml").write_text('name = "common"\nversion = "0.1.0"\n\n[[lean_lib]]\nname = "Common"\n' + require, encoding="utf-8", newline="\n")
    shutil.copyfile(project / "lean-toolchain", common / "lean-toolchain")
    statement = """import Flowtract.Verify

open Flowtract Flowtract.GoogleSql.Core

/-- %sA statement shared by several projects. -/
def Common.sharedStatement : ReqDef :=
  { target := "flowtract-fixture.mart.valid_orders"
    columns := [⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩, ⟨"amount_cents", .int64⟩]
    post := fun _ _ => True }
"""
    (common / "Common.lean").write_text(statement % "", encoding="utf-8", newline="\n")
    with open(project / "lakefile.toml", "a", encoding="utf-8", newline="\n") as f:
        f.write('\n[[require]]\nname = "common"\npath = "../common"\n')
    manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
    manifest["packages"].append({**manifest["packages"][0], "name": "common", "dir": "../common"})
    (project / "lake-manifest.json").write_text(json.dumps(manifest, ensure_ascii=False), encoding="utf-8", newline="\n")
    requirements = project / "Shop" / "PipelineTest" / "Requirements.lean"
    replace_in(requirements, "import Flowtract.Spec\n", "import Flowtract.Spec\nimport Common\n")
    replace_in(requirements, "statement := ``Shop.PipelineTest.rowsFromOrders }", "statement := ``Shop.PipelineTest.rowsFromOrders }, { id := \"T-01.shared\", statement := ``Common.sharedStatement }")
    replace_in(project / "flowtract.toml", 'roots = ["Shop"]', 'roots = ["Shop.Inputs", "Shop.PipelineTest.Requirements"]')

    def build():
        p = subprocess.run(["lake", "build", "Shop.PipelineTest.Requirements"], cwd=project, env=r.env, stdin=subprocess.DEVNULL, capture_output=True)
        check(p.returncode == 0, f"lake builds the specification ({text(p.stdout)[-300:]})")

    build()
    sources = lambda: {k: v for d in (project, common) for k, v in ((d.name + "/" + k, v) for k, v in state(d).items()) if "/.lake/" not in k}  # noqa: E731
    was = sources()
    with_results = ["--results", results]
    for what, out, more in (("in the package, with --results", common / "cat", with_results), ("in the project, with --results", project / "cat", with_results),
                            ("among the sources that are shown", project / "Shop" / "PipelineTest" / "Requirements" / "cat", []), ("in .lake", project / ".lake" / "cat", []),
                            ("at the project", project, [])):
        code, said, _ = docs(r, project, out, more)
        check(code == 3 and "model generator" not in text(said) and sources() == was and (out == project or not out.exists()), f"docs does not write {what} (exit {code}: {text(said)[:300]})")
    baseline = ["--baseline", project, *with_results]
    code, said, _ = docs(r, x.made.project("dataform", "shared-after"), common / "cat", baseline)
    check(code == 3 and "model generator" not in text(said) and sources() == was, f"docs --results does not write into a package of the baseline (exit {code})")
    for what, out in (("package", common / "cat"), ("project", project / "cat")):
        for more in ([], ["--overwrite", "yes"]):
            code, said, _ = docs(r, project, out, more)
            check(code == 0 and {k: v for k, v in sources().items() if "/cat/" not in k} == was, f"without --results the output can be a directory in the {what} (exit {code}: {text(said)[:200]})")
        shutil.rmtree(out)
    # the titles of the propositions the systems name, wherever they are declared; the added requirement is not asked about
    for title in ("", "題名: 共有の命題\n\n"):
        (common / "Common.lean").write_text(statement % title, encoding="utf-8", newline="\n")
        build()
        pages = x.fresh("catalog")
        code, _, _ = docs(r, project, pages)
        quality = json.loads((pages / "quality.json").read_text(encoding="utf-8")) if code == 0 else {"findings": []}
        untitled = [f.get("declaration") for f in quality["findings"] if f.get("issue") == "no-title"]
        check(code == 0 and ("Common.sharedStatement" in untitled) == (not title), f"the quality check {'lists' if not title else 'does not list'} the proposition of the package as untitled ({untitled})")
        check(code == 0 and not [f for f in quality["findings"] if f.get("issue") == "not-found"], "the quality check finds every proposition the systems name")
        check(code == 0 and "flowtract:normal-execution" not in json.dumps(quality), "the quality check asks the author nothing about the requirement Flowtract adds")


def check_untitled(x):
    """The quality check on a project of a user, whose formal propositions are definitions."""
    print("a proposition without a title")
    project, name = x.made.project("dataform", "untitled"), "rowsFromOrders"
    requirements = project / "Shop" / "PipelineTest" / "Requirements.lean"
    for titled in (False, True):
        if titled:
            written = re.sub(rf"(/-- )([^/]*?-/\s*def {name} )", r"\1題名: 出力の行は、注文から作られる\n\n\2", requirements.read_text(encoding="utf-8"), count=1)
            requirements.write_text(written, encoding="utf-8", newline="\n")
        check(("題名:" in requirements.read_text(encoding="utf-8")) == titled, f"the test system has {'a' if titled else 'no'} title")
        lake(x.r, project)
        pages = x.fresh("catalog")
        code, _, _ = docs(x.r, project, pages)
        found = [f for f in json.loads((pages / "quality.json").read_text(encoding="utf-8")).get("findings", []) if f.get("issue") == "no-title"] if code == 0 else None
        expected = [] if titled else [f"{TEST}.{name}"]
        check(found is not None and [f.get("declaration") for f in found] == expected and all(f.get("place") for f in found),
              f"the quality check lists the proposition {'no more' if titled else 'with its place'} ({found})")
    # a condition that names a proposition nobody declared
    replace_in(requirements, "statement := ``Shop.PipelineTest.rowsFromOrders }", "statement := ``Shop.PipelineTest.rowsFromOrders }, { id := \"T-01.gone\", statement := `Shop.PipelineTest.notThere }")
    lake(x.r, project)
    pages = x.fresh("catalog")
    code, said, _ = docs(x.r, project, pages)
    quality = json.loads((pages / "quality.json").read_text(encoding="utf-8")) if code == 0 else {}
    found = [(f.get("declaration"), bool(f.get("place"))) for f in quality.get("findings", []) if f.get("issue") == "not-found"]
    check(found == [(f"{TEST}.notThere", True)], f"the quality check lists a named proposition that is not declared, with its place ({code}, {found}: {text(said)[:200]})")
    shown = [p.get("missing") for c in json.loads((pages / "catalog.json").read_text(encoding="utf-8"))["requirements"] for p in c["item"]["parts"] if p.get("missing")] if code == 0 else None
    check(shown == [[f"{TEST}.notThere"]], f"the catalog gives its condition the missing name ({shown})")


ASSUMPTIONS = """def enough (n : Nat) : Prop := 0 ≤ n

/-- An assumption of one proposition. -/
def ordersLarge : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.orders"], pred := fun db => ∃ t, db "flowtract-fixture.raw.orders" = some t ∧ 0 ≤ t.length }

/-- A common assumption, through a definition. -/
def ordersEnough : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.orders"], pred := fun db => ∃ t, db "flowtract-fixture.raw.orders" = some t ∧ enough t.length }

/-- 意味: 製品の経路の検査に使う、小さな要件体系。"""


FAR = """import Flowtract.Verify

namespace Shop.PipelineTest

/-- An assumption in a module the catalog is not about. -/
def far : Flowtract.AssumptionDef :=
  { tables := ["flowtract-fixture.raw.orders"], pred := fun db => ∃ t, db "flowtract-fixture.raw.orders" = some t ∧ 0 ≤ t.length }

end Shop.PipelineTest
"""


def check_difference(x):
    """`docs --baseline`: a change of what a requirement assumes, with every statement left as it is, is never lost, and
    what could not be read is never shown as unchanged. One requirement of the author with two propositions (the second one
    under an assumption of a module outside `roots`), and the common requirement of normal execution."""
    print("the comparison of two sets of requirements: changed premises and schemas")
    r, common = x.r, "flowtract:normal-execution"
    large, enough, far = (f"Shop.PipelineTest.{n}" for n in ("ordersLarge", "ordersEnough", "far"))

    def project(name, first="[``Shop.PipelineTest.ordersLarge]"):
        made = x.made.project("dataform", name)
        here = made / "Shop" / "PipelineTest"
        requirements = here / "Requirements.lean"
        (here / "Far.lean").write_text(FAR, encoding="utf-8", newline="\n")
        replace_in(requirements, "import Flowtract.Spec\n", "import Flowtract.Spec\nimport Shop.PipelineTest.Far\n")
        replace_in(requirements, "/-- 意味: 製品の経路の検査に使う、小さな要件体系。", ASSUMPTIONS)
        replace_in(requirements, "statement := ``Shop.PipelineTest.rowsFromOrders }", f"statement := ``Shop.PipelineTest.rowsFromOrders, assumptions := {first} }}")
        replace_in(requirements, '(Not formalized in this test system.)"', '"\n                  propositions := [ { id := "T-01.second", statement := ``Shop.PipelineTest.rowsFromOrders, assumptions := [``Shop.PipelineTest.far] } ]')
        replace_in(requirements, '      title := "Valid orders (pipeline test)"', '      title := "Valid orders (pipeline test)"\n      commonAssumptions := [``Shop.PipelineTest.ordersEnough]')
        # only the specification is compared: the proofs of the test system are about other assumptions
        replace_in(made / "flowtract.toml", 'roots = ["Shop"]', 'roots = ["Shop.Inputs", "Shop.PipelineTest.Requirements"]')
        return made

    def build(made):
        p = subprocess.run(["lake", "build", "Shop.PipelineTest.Requirements"], cwd=made, env=r.env, stdin=subprocess.DEVNULL, capture_output=True)
        check(p.returncode == 0, f"lake builds the specification ({text(p.stdout)[-600:]})")

    def compared(what, new, old):
        """The difference as the page gets it: requirements by what they are listed as, and the whole."""
        build(new)
        out = x.fresh("catalog")
        code, said, _ = docs(r, new, out, ["--baseline", old])
        if not check(code == 0, f"{what}: docs compares the two projects (exit {code}: {text(said)[:300]})"):
            return None
        d = json.loads((out / "diff.json").read_text(encoding="utf-8"))["diff"]
        check(not d["added"] and not d["removed"], f"{what}: no requirement is listed as added or removed")
        return d, {c["new"]["item"]["id"]: c for c in d["changed"]}, {a["key"][2]: a for a in d["impacts"] if a["impact"] == "affected"}, {a["key"][2]: a for a in d["impacts"] if a["impact"] == "unconfirmed"}

    def content(name):
        def expect(what, d, changed, affected, unconfirmed):
            both = {"T-01", common}
            check(set(changed) == both and not affected and not unconfirmed and name in d["premiseDeclarations"]
                  and all("premises" in c["kinds"] and "statements" not in c["kinds"] and name in c["premisesAdded"] and name in c["premisesRemoved"] for c in changed.values()),
                  f"{what}: every requirement under it is listed as changed in its premises, with the assumption ({ {k: c['kinds'] for k, c in changed.items()} })")
        return expect

    def moved(what, d, changed, affected, unconfirmed):
        c = changed.get("T-01", {"kinds": [], "premiseMoves": []})
        check("premises" in c["kinds"] and "statements" not in c["kinds"] and [(m["proposition"], m["added"], m["removed"]) for m in c["premiseMoves"]] == [("T-01.second", [large], [])],
              f"{what}: the requirement is listed as changed in its premises, with the proposition and the assumption it got ({c['kinds']}, {c['premiseMoves']})")
        check("premises" not in changed.get(common, {"kinds": []})["kinds"] and not affected and not unconfirmed, f"{what}: the assumptions of normal execution are the same ones")

    def below(what, d, changed, affected, unconfirmed):
        check(not changed and not unconfirmed and set(affected) == {"T-01", common} and all(any(c["premise"] for c in a["causes"]) for a in affected.values()),
              f"{what}: every requirement is listed as possibly affected through a premise ({sorted(affected)})")

    def retitled(what, d, changed, affected, unconfirmed):
        """A changed definition below a premise is told of a requirement whose title changed at the same time too."""
        check(changed.get("T-01", {}).get("kinds") == ["title"] and not unconfirmed and set(affected) == {"T-01", common}
              and all(any(c["premise"] for c in a["causes"]) for a in affected.values()),
              f"{what}: both requirements are listed as possibly affected through a premise, the retitled one too ({sorted(affected)}, {sorted(changed)})")

    def renamed(more):
        def expect(what, d, changed, affected, unconfirmed):
            c = changed.get("T-01", {"kinds": [], "propositionsAdded": [], "propositionsRemoved": []})
            check([p["id"] for p in c["propositionsRemoved"]] == ["T-01.second"] and [(p["id"], large in p["premises"], far in p["premises"]) for p in c["propositionsAdded"]] == [("T-01.other", more, True)],
                  f"{what}: both propositions are shown, with the assumptions of each ({c['propositionsRemoved']}, {c['propositionsAdded']})")
            check(("premises" in c["kinds"]) is more and not affected, f"{what}: the requirement is listed as changed in its premises: {more} ({c['kinds']})")
        return expect

    def unreadable(what, d, changed, affected, unconfirmed):
        check(d["schemas"]["compared"] is False and not d["schemas"]["oldWhy"] and d["schemas"]["newWhy"], f"{what}: the schemas are not compared, with the reason ({d['schemas']})")

    def undeclared(what, d, changed, affected, unconfirmed):
        check(d["schemas"]["compared"] is True and d["schemas"]["premiseChanged"] is True and len(d["schemas"]["tables"]) == tables and all(t["change"] == "removed" for t in d["schemas"]["tables"]),
              f"{what}: every table the baseline declares is listed as removed, as a changed premise ({d['schemas']})")

    def schema(table, change, columns, premise):
        def expect(what, d, changed, affected, unconfirmed):
            named = d["schemas"]["tables"][0]["premises"] if d["schemas"]["tables"] else []
            check(d["schemas"]["premiseChanged"] is premise and (set(named) == {large, enough, far}) is premise,
                  f"{what}: announced as a changed premise, with the assumptions about the table: {premise} ({d['schemas']['premiseChanged']}, {named})")
            check(not changed and not affected and not unconfirmed and d["schemas"]["compared"] is True
                  and [(t["table"], t["change"], [(c["name"], c["change"]) for c in t["columns"]]) for t in d["schemas"]["tables"]] == [(table, change, columns)],
                  f"{what}: the table is listed once, and no requirement ({d['schemas']})")
        return expect

    def nothing(what, d, changed, affected, unconfirmed):
        check(not changed and not affected and not unconfirmed and not d["premiseDeclarations"] and d["schemas"] == {"compared": True, "premiseChanged": False, "undetermined": [], "tables": []}, f"{what} changed: nothing is listed")

    def required(new):
        cv.declare_required(new, "customer_id")

    def edit(name, before, after):
        return lambda new: replace_in(new / "Shop" / name, before, after)

    def schemas_renamed(new):
        replace_in(new / "flowtract.toml", 'schemas = "Shop.inputs"', 'schemas = "Shop.inputTables"')
        replace_in(new / "Shop" / "Inputs.lean", "def inputs :", "def inputTables :")

    requirements = "PipelineTest/Requirements.lean"
    old = project("difference-old")
    tables = (old / "Shop" / "Inputs.lean").read_text(encoding="utf-8").count("{ table := ")
    build(old)
    new = project("difference-new")
    cases = [("nothing", lambda new: None, nothing),
             ("the content of the assumption of one proposition", edit(requirements, "some t ∧ 0 ≤ t.length", "some t ∧ 1000 ≤ t.length"), content(large)),
             ("the content of a common assumption", edit(requirements, "some t ∧ enough t.length", "some t ∧ enough t.length ∧ t.length ≠ 7"), content(enough)),
             ("the content of an assumption in a module outside roots", edit("PipelineTest/Far.lean", "0 ≤ t.length", "1000 ≤ t.length"), content(far)),
             ("a definition below a common assumption", edit(requirements, "Prop := 0 ≤ n", "Prop := 1000 ≤ n"), below),
             ("an assumption of one proposition, put on another one too", edit(requirements, "assumptions := [``Shop.PipelineTest.far]", "assumptions := [``Shop.PipelineTest.far, ``Shop.PipelineTest.ordersLarge]"), moved),
             ("an assumption of one proposition, made a common one", lambda new: (edit(requirements, "assumptions := [``Shop.PipelineTest.ordersLarge]", "assumptions := []")(new),
                                                                                edit(requirements, "commonAssumptions := [``Shop.PipelineTest.ordersEnough]", "commonAssumptions := [``Shop.PipelineTest.ordersEnough, ``Shop.PipelineTest.ordersLarge]")(new)), moved),
             ("the mode of a column of a declared input schema", required, schema("flowtract-fixture.raw.orders", "changed", [("customer_id", "changed")], True)),
             ("the type of a column of a declared input schema", edit("Inputs.lean", 'name := "amount_cents", type := .int64', 'name := "amount_cents", type := .numeric'), schema("flowtract-fixture.raw.orders", "changed", [("amount_cents", "changed")], True)),
             ("the name of the constant that declares the schemas", schemas_renamed, nothing),
             ("the schemas, which cannot be read any more", edit("Inputs.lean", "def inputs :", "def inputTables :"), unreadable),
             ("the key that names the schemas, which is gone", lambda new: replace_in(new / "flowtract.toml", 'schemas = "Shop.inputs"\n', ""), undeclared),
             ("the content of an assumption, which uses a definition now that was there before", edit(requirements, "some t ∧ 0 ≤ t.length", "some t ∧ enough t.length"), content(large)),
             ("a definition below a common assumption, and the title of the requirement", lambda new: (edit(requirements, "Prop := 0 ≤ n", "Prop := 1000 ≤ n")(new), edit(requirements, 'title := "Every valid order is an order of the source."', 'title := "Valid orders come from the source."')(new)), retitled),
             ("the identifier of a proposition, and one more assumption of it", lambda new: (edit(requirements, "T-01.second", "T-01.other")(new), edit(requirements, "assumptions := [``Shop.PipelineTest.far]", "assumptions := [``Shop.PipelineTest.far, ``Shop.PipelineTest.ordersLarge]")(new)), renamed(True)),
             ("the identifier of a proposition", edit(requirements, "T-01.second", "T-01.other"), renamed(False)),
             ("a table added to the declared input schemas", edit("Inputs.lean", '  [ { table := "flowtract-fixture.raw.orders"', '  [ { table := "flowtract-fixture.raw.new", columns := [ { name := "a", type := .int64 } ] },\n    { table := "flowtract-fixture.raw.orders"'),
              schema("flowtract-fixture.raw.new", "added", [], False))]
    files = [new / "flowtract.toml", new / "Shop" / requirements, new / "Shop" / "PipelineTest" / "Far.lean", new / "Shop" / "Inputs.lean"]
    originals = [f.read_bytes() for f in files]
    for what, change, expect in cases:
        change(new)
        found = compared(what, new, old)
        if found:
            expect(what, *found)
        for f, data in zip(files, originals):
            f.write_bytes(data)

    # a name that no declaration has: compared with itself, the requirement is not "unchanged"
    # and neither is it when its title changed at the same time
    unread = project("difference-unread", "[`Shop.PipelineTest.nowhere]")
    build(unread)
    other = project("difference-unread-title", "[`Shop.PipelineTest.nowhere]")
    edit(requirements, 'title := "Every valid order is an order of the source."', 'title := "Valid orders come from the source."')(other)
    for what, made, kinds in (("an assumption that cannot be read", unread, {}), ("an assumption that cannot be read, and the title", other, {"T-01": ["title"]})):
        found = compared(what, made, unread)
        if found:
            _, changed, affected, unconfirmed = found
            check(set(unconfirmed) == {"T-01", common} and {k: c["kinds"] for k, c in changed.items() if k == "T-01"} == kinds and not affected
                  and all(x["missing"] == ["Shop.PipelineTest.nowhere"] for x in unconfirmed.values()),
                  f"{what}: the requirements are listed as not confirmed, with the name ({unconfirmed}, {sorted(changed)})")


def saved_dataform(x):
    """A project of its own whose result is saved and which is built: what `check_saving` leaves for the sections after it."""
    project, results = x.made.project("dataform", "saved-dataform"), x.fresh("results")
    code, _, err = x.r.run("verify", [*x.r.pipeline("dataform", project), "--save-result", results])
    check(code == 0, f"the verification is established and saved (exit {code}: {text(err)[:300]})")
    lake(x.r, project)
    return project, results


def section_saving(x, answers):
    check_saving(x, "dbt", answers)
    saved = check_saving(x, "dataform", answers)
    if saved:
        project, results, data = saved
        check_refusals(x, project, data)
        check_page(x, project, results)
        check_outputs(x, project, results)
        check_shared(x, results)


def section_writing(x, answers):
    project = x.made.project("dataform", "saved-dataform")
    lake(x.r, project)
    check_writing(x, project)
    check_not_established(x, project)


# Every section makes its own projects and results: they can run at the same time.
SECTIONS = {"saving": section_saving, "writing": section_writing, "changes": lambda x, answers: check_changes(x, *saved_dataform(x)),
            "contract-change": lambda x, answers: check_contract_change(x), "directories": lambda x, answers: check_directories(x), "texts-read": lambda x, answers: check_texts_read(x),
            "records": lambda x, answers: check_records(x), "reserved": lambda x, answers: check_reserved(x), "counterexample": lambda x, answers: check_counterexample(x),
            "untitled": lambda x, answers: check_untitled(x), "difference": lambda x, answers: check_difference(x)}
# What the definitions of the specification decide, carried by the same program code on every system: one system is enough
# (`--os-only`). The other sections are about files, line ends, directories, links, times of files and what lake says about them.
ANY_SYSTEM = {"contract-change", "records", "reserved", "counterexample", "untitled", "difference"}
LONGEST = ["saving", "changes", "difference", "writing", "directories"]


def main():
    if sys.version_info < (3, 10):
        print("this script needs Python 3.10 or later; found Python " + sys.version.split()[0])
        return 2
    sys.stdout.reconfigure(errors="replace", line_buffering=True)
    started = time.perf_counter()
    args = sys.argv[1:]
    jobs, os_only, answers, names = sections.number(args, "--jobs", 1), sections.flag(args, "--os-only"), None, list(SECTIONS)
    while len(args) >= 7 and args[-2] in ("--answers", "--only"):
        if args[-2] == "--answers":
            answers = Path(args[-1])
            answers.mkdir(parents=True, exist_ok=True)
        else:
            names = [n for n in SECTIONS if n in args[-1].split(",")]
            if set(names) != set(args[-1].split(",")):
                print(__doc__)
                return 2
        args = args[:-2]
    if len(args) != 5:
        print(__doc__)
        return 2
    names = [n for n in names if not (os_only and n in ANY_SYSTEM)]
    if jobs > 1 and len(names) > 1:
        common = [*args, *(["--answers", str(answers)] if answers else [])]
        return sections.run_apart(__file__, common, [[n] for n in sorted(names, key=lambda n: LONGEST.index(n) if n in LONGEST else len(LONGEST))], jobs)
    shop, formal = Path(args[4]).resolve(), REPO / "formal"
    r = Runner(args[0], args[1], args[2], args[3], shop, lean_environment(formal))
    before = fixture_state(shop)
    with tempfile.TemporaryDirectory(prefix="flowtract-check-saved-") as tmp:
        tmp = Path(tmp)
        made = Made(tmp / "projects", shop, formal)
        made.tmp.mkdir(parents=True, exist_ok=True)
        x = Run(r, made, tmp)
        for name in names:
            section_started, runs_before = time.perf_counter(), r.runs
            SECTIONS[name](x, answers)
            print(f"  [section {name}: {time.perf_counter() - section_started:.0f} s, {r.runs - runs_before} runs of flowtract-dev]")
    check(fixture_state(shop) == before, "no file of the fixture was changed or added by the runs")
    return sections.finish(names, cv.CHECKS, r.runs, started, cv.FAILURES)


if __name__ == "__main__":
    sys.exit(main())
