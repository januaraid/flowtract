#!/usr/bin/env python3
"""End-to-end check of `flowtract verify`, `check` and `instruct` on the shop fixture (trust boundary, not a proof).

    python scripts/check_verify.py <flowtract-dev executable> <flowtract-verify executable>
                                   <flowtract-model executable> <analyzer bundle dir> <testdata/shop dir>
                                   [--answers <dir>]

Needs the Lean toolchain (`lake`, `lean`) on PATH and the formal package built (the Lean executables and the
modules they import; the commands themselves run `lake build` in the project they are given). `--answers
<dir>` copies the reports (JSON) of the two established verifications into the directory named, for a
comparison between machines.

What a verification is — the goals, whether a theorem proves a goal, which axioms are allowed, every exit
code — is decided by the definitions of the formal specification and by the Lean kernel, which the verifier
runs; this script does not repeat them. It checks that the real product path, from the compiled artifacts
and a Lean project to the printed report, delivers those decisions:

* the whole flow ends with 0 and the headline VERIFICATION ESTABLISHED for the Dataform artifact and for the
  dbt compile results, with a small requirement system that has a proof (`Shop.PipelineTest`, selected in a
  copy of the fixture project whose `flowtract.toml` names it; not the requirements of the shop);
* every case of the list below does NOT end with 0, ends with the exit code the list states, and prints no
  report that says the verification is established. The cases are derived from the same project in a
  temporary directory: nothing of them is committed, and a compile result with replaced SQL is never the
  output of Dataform;
* `instruct` writes again, byte for byte, the generated modules that are committed in the fixture
  (`Shop/Goals.lean`, `Shop/PipelineTest/Goals.lean`), its outputs say that nothing was verified, a
  generated module is replaced by the next run and another existing file only with `--overwrite yes`;
* the fixture project itself (`Shop.systems`, `Shop.evidence`) ends with 0 or 1, and with 0 exactly when the
  report says established (whether its proofs exist is not this script's matter);
* the report written with `--out` has the bytes of the standard output; two runs give the same bytes; no
  output contains a path of this machine (other than an argument repeated as it was typed; not examined:
  the message of a project that does not build, which repeats what `lake` printed); no file of the fixture
  was changed by the runs.

It does not assert the wording of a reason. Standard library only. Nothing is written outside a temporary
directory (and the directory `--answers` names), except the build outputs of Lean in the `.lake` directory of
the two fixture projects.
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_translate import AXES, REPO, VALID_ORDERS, cases_module, fixture_state, lean_environment, peak_memory  # noqa: E402

FAILURES = []
CHECKS = 0
ORDERS = "`flowtract-fixture.raw.orders`"
ESTABLISHED = "VERIFICATION ESTABLISHED"
NOT_ESTABLISHED = "VERIFICATION NOT ESTABLISHED"
TEST = "Shop.PipelineTest"
GOAL = "Shop.PipelineTest.Goals.«T-01.from-orders».post"


def check(ok, what):
    global CHECKS
    CHECKS += 1
    if not ok:
        FAILURES.append(what)
        print("  FAILED:", what)
    return ok


# ---------------------------------------------------------------------------------------------------------
# The cases that must not be established. Each: name, what is changed in the copy of the project (a function
# of the project directory that may return another compile result), the exit code, the reason in words.
# The exit codes are what the verifier of the formal specification answered when the list was written; this
# script compares, it does not decide.


def replace_in(path, old, new):
    text = path.read_text(encoding="utf-8")
    assert old in text, (path, old)
    path.write_text(text.replace(old, new), encoding="utf-8", newline="\n")


def proofs_file(project):
    return project / "Shop" / "PipelineTest" / "Proofs.lean"


def set_proofs(project, theorems, evidence):
    """Replaces the proofs of the test system: the text of the theorems `sat` and `rowsFromOrders` (in the
    namespace Shop.PipelineTest.Proofs) and the evidence list."""
    proofs_file(project).write_text(
        "import Shop.PipelineTest.Goals\n\nnamespace Shop.PipelineTest.Proofs\n\nopen Flowtract Flowtract.Sql Flowtract.Verify\n\n"
        + theorems + "\n\nend Shop.PipelineTest.Proofs\n\nnamespace Shop.PipelineTest\n\n"
        "def evidence : List Flowtract.Spec.Evidence :=\n  " + evidence + "\n\nend Shop.PipelineTest\n", encoding="utf-8", newline="\n")


SAT = f"theorem sat : {GOAL}.sat := satGoal_nil _"
ITEM = '[ { proposition := "T-01.from-orders", proof := ``Shop.PipelineTest.Proofs.rowsFromOrders, witness := ``Shop.PipelineTest.Proofs.sat%s } ]'


def no_proof(project, made):
    replace_in(proofs_file(project), "def evidence : List Flowtract.Spec.Evidence :=", "def evidence : List Flowtract.Spec.Evidence := []\n\ndef evidenceBefore : List Flowtract.Spec.Evidence :=")


def wrong_proof(project, made):
    # a theorem the kernel accepts, of another proposition than the goal
    set_proofs(project, SAT + f"\n\ntheorem rowsFromOrders : {GOAL}.sat := satGoal_nil _", ITEM % "")


def omitted_proof(project, made):
    set_proofs(project, SAT + f"\n\ntheorem rowsFromOrders : {GOAL} := by sorry", ITEM % "")


def extra_axiom(project, made):
    set_proofs(project, SAT + f"\n\naxiom assumed : {GOAL}\n\ntheorem rowsFromOrders : {GOAL} := assumed", ITEM % "")


def unstated_assumption(project, made):
    # an assumption the project defines and the requirement system does not state, and a theorem that
    # really is a proof of the goal under that assumption
    replace_in(proofs_file(project), "end Shop.PipelineTest.Proofs", 'def notStated : Flowtract.AssumptionDef :=\n  { tables := ["flowtract-fixture.raw.orders"], pred := fun _ => True }\n\n'
               "theorem underNotStated : postGoal Shop.PipelineTest.Goals.model Shop.PipelineTest.rowsFromOrders [notStated] :=\n"
               "  postGoal_mono (by intro a h; cases h) rowsFromOrders\n\nend Shop.PipelineTest.Proofs")
    replace_in(proofs_file(project), "proof := ``Shop.PipelineTest.Proofs.rowsFromOrders", "proof := ``Shop.PipelineTest.Proofs.underNotStated\n      used := [``Shop.PipelineTest.Proofs.notStated]")


def tampered_goals(project, made):
    # the generated module is edited: the goal becomes a proposition that is easy to prove
    goals = project / "Shop" / "PipelineTest" / "Goals.lean"
    replace_in(goals, "Flowtract.Verify.postGoal model Shop.PipelineTest.rowsFromOrders []", "True")
    set_proofs(project, SAT + f"\n\ntheorem rowsFromOrders : {GOAL} := True.intro", ITEM % "")


def no_proposition(project, made):
    replace_in(project / "Shop" / "PipelineTest" / "Requirements.lean", '[ { id := "T-01.from-orders", statement := ``Shop.PipelineTest.rowsFromOrders } ]', "[]")
    no_proof(project, made)


def no_proposition_with_evidence(project, made):
    replace_in(project / "Shop" / "PipelineTest" / "Requirements.lean", '[ { id := "T-01.from-orders", statement := ``Shop.PipelineTest.rowsFromOrders } ]', "[]")


def sql(query):
    def change(project, made):
        path = made.tmp / "compile.json"
        cases_module(made.shop).write_artifact(path, (made.shop / "artifacts" / "real" / "dataform" / "compile.json").read_text(encoding="utf-8"), {"valid_orders": query})
        return path
    return change


def does_not_build(project, made):
    set_proofs(project, SAT + f"\n\ntheorem rowsFromOrders : {GOAL} := 0", ITEM % "")


# name, change, exit code, more options, what the case is
CASES = [
    ("no-proof", no_proof, 1, [], "The evidence list is empty: no proof is given for the proposition."),
    ("wrong-proof", wrong_proof, 1, [], "The theorem named as the proof is accepted by Lean, but its type is another proposition than the goal."),
    ("omitted-proof", omitted_proof, 1, [], "The proof is `sorry`: Lean builds the file with a warning, and the theorem depends on the axiom `sorryAx`."),
    ("extra-axiom", extra_axiom, 1, [], "The proof uses an axiom the project declares."),
    ("sql-changed", sql(f"SELECT order_id, customer_id, amount_cents FROM {ORDERS}"), 1, [],
     "The compiled SQL lost its filter; the proof and the generated module of the earlier SQL are left in place."),
    ("sql-unsupported", sql(f"SELECT order_id, customer_id, amount_cents FROM {ORDERS} ORDER BY order_id LIMIT 3"), 4, [],
     "The compiled SQL has ORDER BY and LIMIT, outside the supported range; the proof is left in place."),
    ("no-proposition", no_proposition, 1, [], "The requirement system has no formal proposition and there is no evidence: nothing to verify is never established."),
    ("no-proposition-with-evidence", no_proposition_with_evidence, 3, [], "The requirement system has no formal proposition, and the evidence names one."),
    ("unstated-assumption", unstated_assumption, 1, [],
     "The theorem proves the goal under an assumption the project defines and the requirement system does not state, and the evidence says so."),
    ("tampered-goals", tampered_goals, 1, [], "The generated module was edited so that the goal is `True`, and the theorem proves that."),
    ("does-not-build", does_not_build, 3, [], "The proof file is not accepted by Lean: the project does not build."),
    ("time-limit", None, 5, ["--time-limit", "1"], "The run is stopped by a time limit of one second."),
]


# ---------------------------------------------------------------------------------------------------------


class Made:
    """The temporary copies of the fixture projects."""

    def __init__(self, tmp, shop, formal):
        self.tmp, self.shop, self.formal = Path(tmp), shop, formal

    def source(self, framework):
        return self.shop / framework / "flowtract"

    def project(self, framework, name):
        """A copy of the fixture project whose flowtract.toml names the test system."""
        project = self.tmp / name / "flowtract"
        if project.exists():
            for f in self.source(framework).rglob("*"):
                if f.is_file() and ".lake" not in f.parts:
                    target = project / f.relative_to(self.source(framework))
                    if not target.exists() or target.read_bytes() != f.read_bytes():
                        shutil.copyfile(f, target)
        else:
            shutil.copytree(self.source(framework), project, ignore=shutil.ignore_patterns(".lake"))
        formal = json.dumps(self.formal.resolve().as_posix())
        replace_in(project / "lakefile.toml", '"../../../../formal"', formal)
        replace_in(project / "lake-manifest.json", '"../../../../formal"', formal)
        toml = project / "flowtract.toml"
        for old, new in (('"Shop.systems"', f'"{TEST}.systems"'), ('"Shop.evidence"', f'"{TEST}.evidence"'), ('["Shop.Requirements"]', f'["{TEST}.Requirements"]'),
                         ('["Shop.Proofs"]', f'["{TEST}.Proofs"]'), ('"Shop.Goals"', f'"{TEST}.Goals"')):
            replace_in(toml, old, new)
        return project


class Runner:
    def __init__(self, dev, verifier, generator, bundle, shop, env):
        self.dev, self.bundle, self.shop, self.env = Path(dev).resolve(), Path(bundle).resolve(), shop, env
        self.verifier, self.generator = Path(verifier).resolve(), Path(generator).resolve()
        self.real = shop / "artifacts" / "real"
        self.outputs = []
        self.runs = 0

    def artifacts(self, framework):
        if framework == "dataform":
            return ["--compiled", self.real / "dataform" / "compile.json"]
        return ["--compiled", self.real / "dbt" / "creation", "--compiled-incremental", self.real / "dbt" / "incremental",
                "--compiled-full-refresh", self.real / "dbt" / "full-refresh"]

    def command(self, operation, args):
        return [str(self.dev), operation, "--verifier", str(self.verifier), "--generator", str(self.generator), "--analyzer-bundle", str(self.bundle), *[str(a) for a in args]]

    def run(self, operation, args, record=True):
        """Exit code, standard output, standard error."""
        p = subprocess.run(self.command(operation, args), capture_output=True, env=self.env)
        self.runs += 1
        if record:
            self.outputs.append(([str(a) for a in args], p.stdout + p.stderr))
        return p.returncode, p.stdout, p.stderr

    def pipeline(self, framework, project, compiled=None):
        return ["--framework", framework, *AXES, "--project", project, *(compiled or self.artifacts(framework)), "--target", VALID_ORDERS]

    def measured(self, operation, args):
        started = time.perf_counter()
        p = subprocess.Popen(self.command(operation, args), stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=self.env)
        peak = peak_memory(p)
        return time.perf_counter() - started, peak, p.returncode


def text(b):
    return b.decode("utf-8", "replace")


def says_established(out, err):
    """Whether anything printed says that the verification is established."""
    both = text(out) + text(err)
    return ESTABLISHED in both or '"established":true' in both.replace(" ", "")


def check_established(r, made, answers, tmp):
    print("established verification (the test system Shop.PipelineTest)")
    for fw in ("dataform", "dbt"):
        project = made.project(fw, f"established-{fw}")
        code, out, err = r.run("verify", r.pipeline(fw, project))
        check(code == 0, f"{fw}: verify ends with 0 (it ended with {code}: {text(err)[:300]} {text(out)[:300]})")
        check(text(out).startswith(ESTABLISHED), f"{fw}: the report begins with {ESTABLISHED}")
        code, out, err = r.run("verify", [*r.pipeline(fw, project), "--format", "json"])
        try:
            report = json.loads(out)
        except ValueError:
            report = {}
        check(code == 0 and report.get("established") is True and report.get("exit") == 0, f"{fw}: the JSON report says established and exit 0")
        check(str(report.get("message", "")).startswith(ESTABLISHED) and text(err).startswith(ESTABLISHED), f"{fw}: the message of the JSON report and the standard error begin with {ESTABLISHED}")
        props = report.get("propositions", [])
        check(len(props) == 1 and all(p.get("result") == "proved" for p in props), f"{fw}: one proposition, reported as proved")
        check(len(report.get("unformalizedConditions", [])) == 1, f"{fw}: the condition without a proposition is in the report")
        digest = report.get("identity", {}).get("semanticsDigest", {})
        check(digest.get("same") is True and str(digest.get("tool", "")).startswith("sha256:"), f"{fw}: the semantics digest of the project is the one of the tool")
        check(len(report.get("outsidePremises", [])) > 0 and len(report.get("trustBoundary", [])) > 0, f"{fw}: the report lists outside premises and the trust boundary")
        again = r.run("verify", [*r.pipeline(fw, project), "--format", "json"])
        check(again == (code, out, err), f"{fw}: two runs give the same bytes")
        # --out
        target = Path(tmp) / f"report-{fw}"
        code2, out2, err2 = r.run("verify", [*r.pipeline(fw, project), "--format", "json", "--out", target])
        written = target / "flowtract-verify-report.json"
        check(code2 == 0 and written.is_file() and written.read_bytes() == out, f"{fw}: the report written with --out has the bytes of the standard output of a run without it")
        code3, _, _ = r.run("verify", [*r.pipeline(fw, project), "--format", "json", "--out", target])
        check(code3 == 3 and written.read_bytes() == out, f"{fw}: an existing report is not replaced without --overwrite yes (exit {code3})")
        code4, _, _ = r.run("verify", [*r.pipeline(fw, project), "--format", "json", "--out", target, "--overwrite", "yes"])
        check(code4 == 0 and written.read_bytes() == out, f"{fw}: with --overwrite yes the report is written again")
        code5, _, _ = r.run("verify", [*r.pipeline(fw, project), "--out", project])
        check(code5 == 3 and not (project / "flowtract-verify-report.txt").exists(), f"{fw}: nothing is written into the project directory itself (exit {code5})")
        if answers is not None:
            (answers / f"verify-{fw}.json").write_bytes(out)
        # check
        for artifact, args in (("requirement", ["--project", project]), ("requirement", ["--project", project, "--target", VALID_ORDERS]), ("proof", r.pipeline(fw, project))):
            c, o, e = r.run("check", ["--artifact", artifact, *args])
            check(c == 0 and "NO VERIFICATION WAS PERFORMED OR ESTABLISHED" in text(o) + text(e) and not says_established(o, e), f"{fw}: check --artifact {artifact} ends with 0 and says that it is no verification (exit {c})")
        print(f"  {fw}: established, {len(report.get('assumptions', {}).get('needingOutsideConfirmation', []))} assumption(s) needing outside confirmation, "
              f"{len(report.get('outsidePremises', []))} outside premises")


def check_instruct(r, made, tmp):
    print("instruct (work package)")
    for fw in ("dataform", "dbt"):
        for name, project, committed in (("fixture", r.shop / fw / "flowtract", "Shop/Goals.lean"), ("test system", made.project(fw, f"established-{fw}"), "Shop/PipelineTest/Goals.lean")):
            out_dir = Path(tmp) / f"package-{fw}-{name.replace(' ', '-')}"
            args = ["--task", "prove", *r.pipeline(fw, project), "--out", out_dir]
            code, out, err = r.run("instruct", args)
            check(code == 0 and not says_established(out, err) and "NO VERIFICATION WAS PERFORMED OR ESTABLISHED" in text(out) + text(err), f"{fw} {name}: instruct ends with 0 and says that nothing was verified (exit {code}: {text(err)[:300]})")
            module, package, instructions = out_dir / "Goals.lean", out_dir / "flowtract-work-package.json", out_dir / "FLOWTRACT-INSTRUCTIONS.md"
            if not check(module.is_file() and package.is_file() and instructions.is_file(), f"{fw} {name}: the module, the work package and the instructions are written"):
                continue
            check(module.read_bytes() == (r.shop / fw / "flowtract" / committed).read_bytes(), f"{fw} {name}: the generated module is, byte for byte, the committed {committed}")
            try:
                doc = json.loads(package.read_bytes())
            except ValueError:
                doc = {}
            check(doc.get("schema") == "flowtract-work-package/1" and doc.get("usable") is True and doc.get("unavailable") == [], f"{fw} {name}: the work package is usable and names nothing unavailable")
            check("NO VERIFICATION WAS PERFORMED OR ESTABLISHED" in instructions.read_text(encoding="utf-8")[:400], f"{fw} {name}: the instructions begin with the statement that nothing was verified")
            r.outputs.append(([str(a) for a in args], module.read_bytes() + package.read_bytes() + instructions.read_bytes()))
            before = {f.name: f.read_bytes() for f in out_dir.iterdir()}
            # a second run: the work package is not a generated module, so nothing is replaced
            code, _, _ = r.run("instruct", args)
            check(code == 3 and {f.name: f.read_bytes() for f in out_dir.iterdir()} == before, f"{fw} {name}: a second run without --overwrite yes replaces nothing (exit {code})")
            # a generated module alone is replaced; a file of the user's with that name is not
            package.unlink()
            instructions.unlink()
            module.write_bytes(module.read_bytes() + b"-- an older run\n")
            code, _, _ = r.run("instruct", args)
            check(code == 0 and {f.name: f.read_bytes() for f in out_dir.iterdir()} == before, f"{fw} {name}: a generated module of an earlier run is replaced (exit {code})")
            package.unlink()
            instructions.unlink()
            module.write_bytes(b"-- a file of the user\n")
            code, _, _ = r.run("instruct", args)
            check(code == 3 and module.read_bytes() == b"-- a file of the user\n" and not package.exists(), f"{fw} {name}: a file that is not a generated module is not replaced, and nothing else is written (exit {code})")
            code, _, _ = r.run("instruct", [*args, "--overwrite", "yes"])
            check(code == 0 and {f.name: f.read_bytes() for f in out_dir.iterdir()} == before, f"{fw} {name}: with --overwrite yes everything is written again, with the same bytes (exit {code})")


def check_fixture(r):
    print("the fixture project (Shop.systems, Shop.evidence)")
    for fw in ("dataform", "dbt"):
        code, out, err = r.run("verify", [*r.pipeline(fw, r.shop / fw / "flowtract"), "--format", "json"])
        try:
            report = json.loads(out)
        except ValueError:
            report = {}
        check(code in (0, 1) and report.get("exit") == code and report.get("established") is (code == 0), f"{fw}: verify ends with 0 or 1, and the report says established exactly for 0 (exit {code}: {text(err)[:300]})")
        check(text(err).startswith(ESTABLISHED if code == 0 else NOT_ESTABLISHED), f"{fw}: the headline agrees with the exit code")
        results = [p.get("result") for p in report.get("propositions", [])]
        check((code == 0) == (len(results) > 0 and all(x == "proved" for x in results)), f"{fw}: exit 0 exactly when every proposition is reported as proved")
        print(f"  {fw}: exit {code}; propositions: {', '.join(str(x) for x in results)}; conditions without a proposition: {len(report.get('unformalizedConditions', []))}")


def check_cases(r, made):
    print("cases that must not be established (Dataform artifact, the test system)")
    print(f"  {'case':<30} listed observed")
    made.shop = r.shop
    for name, change, expected, more, what in CASES:
        project = made.project("dataform", "case")
        compiled = change(project, made) if change else None
        args = [*r.pipeline("dataform", project, ["--compiled", compiled] if compiled else None), *more]
        observed = []
        for form in ("human", "json"):
            # what a failed build printed is repeated as lake printed it, with the paths lake names
            code, out, err = r.run("verify", [*args, "--format", form], record=name != "does-not-build")
            observed.append(code)
            check(code != 0, f"{name} ({form}): does not end with 0")
            check(code == expected, f"{name} ({form}): ends with {expected} (it ended with {code}: {text(err)[:400]})")
            check(not says_established(out, err), f"{name} ({form}): nothing printed says that the verification is established")
            if code == 1:
                check((text(out) if form == "human" else text(err)).startswith(NOT_ESTABLISHED), f"{name} ({form}): the headline is {NOT_ESTABLISHED}")
        print(f"  {name:<30} {expected:<6} {' '.join(str(c) for c in observed)}   {what}")
    # the copy still verifies when everything is put back: the cases failed for what they changed
    code, out, _ = r.run("verify", r.pipeline("dataform", made.project("dataform", "case")))
    check(code == 0 and text(out).startswith(ESTABLISHED), f"the project of the cases, put back as it was, is established again (exit {code})")


def check_usage(r, made):
    print("command line")
    project = made.project("dataform", "established-dataform")
    for operation, args, expected in (
        ("verify", r.pipeline("dataform", project)[:-2], 2),
        ("verify", [*r.pipeline("dataform", project), "--format", "lean"], 2),
        ("check", r.pipeline("dataform", project), 2),
        ("instruct", r.pipeline("dataform", project), 2),
        ("check", ["--artifact", "requirement", "--project", project, "--out", project / "x"], 2),
        ("instruct", ["--task", "formalize", *r.pipeline("dataform", project)], 4),
        ("verify", r.pipeline("dataform", project.parent / "nothing"), 3),
    ):
        code, out, err = r.run(operation, args)
        check(code == expected and not says_established(out, err), f"{operation} {' '.join(str(a) for a in args[-3:])}: ends with {expected} (it ended with {code}: {text(err)[:200]})")
    toml = project / "flowtract.toml"
    kept = toml.read_text(encoding="utf-8")
    toml.write_text(kept[:kept.index("[verify]")], encoding="utf-8", newline="\n")
    code, out, err = r.run("verify", r.pipeline("dataform", project))
    toml.write_text(kept, encoding="utf-8", newline="\n")
    check(code == 3 and not says_established(out, err), f"a project without a [verify] table ends with 3 (it ended with {code})")


def check_no_local_path(r, places):
    markers = set()
    for p in places:
        s = str(p)
        if len(s) > 3:
            markers |= {s.lower(), s.replace("\\", "/").lower(), s.replace("\\", "\\\\").lower()}
    found = 0
    for typed, out in r.outputs:
        shown = text(out)
        for a in sorted(typed, key=len, reverse=True):
            if len(a) > 3:
                shown = shown.replace(a, "<argument>").replace(a.replace("\\", "\\\\"), "<argument>").replace(a.replace("\\", "/"), "<argument>")
        if any(m in shown.lower() for m in markers):
            found += 1
            if found <= 3:
                at = min(shown.lower().index(m) for m in markers if m in shown.lower())
                print("  an output with a local path:", shown[max(0, at - 200):at + 200])
    check(found == 0, f"no output contains an absolute path of this machine, other than an argument as typed ({found} of {len(r.outputs)} outputs do)")
    print(f"no local path in {len(r.outputs)} outputs: {'yes' if found == 0 else 'NO'}")


def measure(r, made):
    print("measurements (mart.valid_orders, the test system; one run of flowtract-dev verify each, the project already built)")
    for fw in ("dataform", "dbt"):
        runs = [r.measured("verify", r.pipeline(fw, made.project(fw, f"established-{fw}"))) for _ in range(3)]
        check(all(code == 0 for _, _, code in runs), f"{fw}: the measured runs are established")
        peaks = [p for _, p, _ in runs if p]
        print(f"  {fw}: wall time {', '.join(f'{t:.2f}' for t, _, _ in runs)} s; peak resident memory of the flowtract-dev process "
              f"{f'{max(peaks) / 2**20:.0f} MiB' if peaks else 'not measured'} (the programs it starts are not included)")


def main():
    sys.stdout.reconfigure(errors="replace")
    args = sys.argv[1:]
    answers = None
    if len(args) == 7 and args[5] == "--answers":
        answers = Path(args[6])
        answers.mkdir(parents=True, exist_ok=True)
        args = args[:5]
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
    before = fixture_state(shop)
    started = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="flowtract-check-verify-") as tmp:
        made = Made(Path(tmp) / "projects", shop, formal)
        check_established(r, made, answers, tmp)
        check_instruct(r, made, tmp)
        check_fixture(r)
        check_cases(r, made)
        check_usage(r, made)
        measure(r, made)
        check_no_local_path(r, [shop, Path(tmp), Path(tmp).resolve(), Path.home(), r.dev.parent, r.verifier.parent, r.bundle, Path.cwd(), REPO])
    check(fixture_state(shop) == before, "no file of the fixture (artifacts, projects) was changed or added by the runs")
    print(f"{CHECKS} checks, {len(CASES)} cases that must not be established, {r.runs} runs of flowtract-dev, {time.perf_counter() - started:.0f} s")
    if FAILURES:
        print(f"CHECK FAILED ({len(FAILURES)}):")
        for f in FAILURES:
            print("  -", f)
        return 1
    print("CHECK PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
