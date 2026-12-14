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
* a compiled file of the project that is not the compilation of its sources takes no part: the compiled
  modules of a project whose requirement cannot be proved are replaced by those of a project with a weaker
  requirement and the same proof text, the sources stay as they are, and the verification is still not
  established and identifies the same statement as before (the commands build the project's own modules
  again in every run);
* a module of the project that the run did not compile itself, into the build directory `.lake/build` it
  removed, takes no part either (the list LAYOUTS): a lakefile that names another build directory (inside
  `.lake/packages`, and outside the project) and a requirement module that lives in a package the project
  requires by path. For each, the compiled files of a weaker requirement are put in the place the build
  uses, the sources stay, and the run must not be established; it ends as unusable input;
* nothing outside `<project>/.lake/build` is deleted: with `.lake/build` or `.lake` being a link to a
  directory with files of the user (a directory junction on Windows, a symbolic link elsewhere; printed as
  SKIPPED where the system does not let this script make one), the run is refused, and with a link inside
  `.lake/build` the link is removed; the files of the user are there afterwards in every case;
* with `--format json` every end, also one before any report (wrong use, unusable input, outside the
  supported range, a failure, a resource limit), prints one JSON document on the standard output that has
  `schema`, `message`, `exit` (the exit code of the process) and `reason`, and never says established;
* without the Lean toolchain on PATH the run ends with 5;
* `instruct` writes again, byte for byte, the generated modules that are committed in the fixture
  (`Shop/Goals.lean`, `Shop/PipelineTest/Goals.lean`), its outputs say that nothing was verified, a
  generated module is replaced by the next run and another existing file only with `--overwrite yes`;
* the fixture project itself (`Shop.systems`, `Shop.evidence`) ends with 0 or 1, and with 0 exactly when the
  report says established (whether its proofs exist is not this script's matter);
* the report written with `--out` has the bytes of the standard output; two runs give the same bytes; no
  output contains a path of this machine (other than an argument repeated as it was typed) — also not the
  message of a project that does not build, which repeats what `lake` printed with the directories of the
  project, of the packages, of the toolchain and of the home directory replaced; no file of the fixture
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


def check_end_document(out, code, what):
    """With --format json, the standard output is one JSON document with the exit code and a reason."""
    try:
        doc = json.loads(out)
    except ValueError:
        doc = None
    ok = isinstance(doc, dict) and isinstance(doc.get("schema"), str) and isinstance(doc.get("message"), str) and doc.get("exit") == code and isinstance(doc.get("reason"), dict) and isinstance(doc["reason"].get("code"), str)
    check(ok, f"{what}: the standard output is one JSON document with schema, message, exit {code} and reason ({text(out)[:200]!r})")
    if ok and code != 0:
        check(doc.get("established") is not True and doc.get("delivered") is not True, f"{what}: the document does not say established or delivered")


def check_compiled_replaced(r, made):
    """The compiled modules of a project are replaced by those of a weaker requirement; the sources stay."""
    print("compiled files that are not the compilation of the sources (Dataform artifact, the test system)")
    post = None
    proof = SAT + f"\n\ntheorem rowsFromOrders : {GOAL} := by\n  first\n    | exact fun _ _ _ _ _ => True.intro\n    | sorry"
    projects = {}
    for name, statement in (("strong", "fun _ _ => False"), ("weak", "fun _ _ => True")):
        project = made.project("dataform", f"replaced-{name}")
        set_post(project, statement)
        set_proofs(project, proof, ITEM % "")
        projects[name] = project

    def verified(project):
        code, out, err = r.run("verify", [*r.pipeline("dataform", project), "--format", "json"])
        try:
            report = json.loads(out)
        except ValueError:
            report = {}
        return code, [p.get("statementDigest") for p in report.get("propositions", [])], says_established(out, err)

    honest = verified(projects["strong"])
    check(honest[0] == 1 and not honest[2], f"the project with the requirement that cannot be proved is not established (exit {honest[0]})")
    weak = verified(projects["weak"])
    check(weak[0] == 0, f"the project with the weaker requirement and the same proof text is established (exit {weak[0]}): the replacement below is of files that would be accepted")
    sources = {f: f.read_bytes() for f in projects["strong"].rglob("*.lean") if ".lake" not in f.parts}
    for variant in ("three modules", "the whole build directory"):
        built = {name: projects[name] / ".lake" / "build" for name in projects}
        if variant == "three modules":
            for module in ("Requirements", "Goals", "Proofs"):
                for suffix in (".olean", ".ilean"):
                    rel = Path("lib") / "lean" / "Shop" / "PipelineTest" / (module + suffix)
                    if (built["weak"] / rel).is_file() and (built["strong"] / rel).is_file():
                        shutil.copyfile(built["weak"] / rel, built["strong"] / rel)
            time.sleep(1)
            for f in (built["strong"] / "lib" / "lean" / "Shop" / "PipelineTest").iterdir():
                if f.suffix in (".hash", ".trace"):
                    os.utime(f)
        else:
            shutil.rmtree(built["strong"])
            shutil.copytree(built["weak"], built["strong"])
        after = verified(projects["strong"])
        check(after[0] != 0 and not after[2], f"{variant} replaced: the verification is not established (exit {after[0]})")
        check(after[:2] == honest[:2], f"{variant} replaced: the exit code and the identification of the statement are those of the sources ({after[:2]} against {honest[:2]})")
        print(f"  {variant} replaced by those of the weaker requirement: exit {after[0]} (before the replacement {honest[0]}; the weaker project alone {weak[0]})")
    check(all(f.read_bytes() == b for f, b in sources.items()), "the sources of the project were not changed by the replacement or by the runs")


def set_post(project, statement):
    """Replaces the postcondition of the statement of the test system."""
    requirements = project / "Shop" / "PipelineTest" / "Requirements.lean"
    source = requirements.read_text(encoding="utf-8")
    start = source.index("    post := ")
    end = source.index(" }\n\n/-- ", start)
    requirements.write_text(source[:start] + "    post := " + statement + source[end:], encoding="utf-8", newline="\n")


def build_directory(directory, lib):
    """A project whose lakefile names another build directory."""
    def change(project):
        replace_in(project / "lakefile.toml", 'version = "0.1.0"', f'version = "0.1.0"\nbuildDir = "{directory}"')
        replace_in(project / "flowtract.toml", 'lib = ".lake/build/lib/lean"', f'lib = "{lib}"')
        return (project / directory).resolve() / "lib" / "lean" / "Shop" / "PipelineTest", ("Requirements", "Goals", "Proofs")
    return change


def required_package(project):
    """The requirement module lives in a package the project requires by path and is named under [verify]."""
    package = project.parent / "reqs"
    (package / "Reqs").mkdir(parents=True)
    requirements = project / "Shop" / "PipelineTest" / "Requirements.lean"
    (package / "Reqs" / "Requirements.lean").write_text(requirements.read_text(encoding="utf-8").replace("import Shop.Inputs\n", ""), encoding="utf-8", newline="\n")
    requirements.write_text("import Reqs.Requirements\nimport Shop.Inputs\n", encoding="utf-8", newline="\n")
    lakefile = (project / "lakefile.toml").read_text(encoding="utf-8")
    formal = lakefile[lakefile.index("[[require]]"):]
    (package / "lakefile.toml").write_text('name = "reqs"\nversion = "0.1.0"\n\n[[lean_lib]]\nname = "Reqs"\n\n' + formal, encoding="utf-8", newline="\n")
    shutil.copyfile(project / "lean-toolchain", package / "lean-toolchain")
    (project / "lakefile.toml").write_text(lakefile + '\n[[require]]\nname = "reqs"\npath = "../reqs"\n', encoding="utf-8", newline="\n")
    (project / "lake-manifest.json").unlink()
    replace_in(project / "flowtract.toml", f'["{TEST}.Requirements"]', f'["{TEST}.Requirements", "Reqs.Requirements"]')
    return package / ".lake" / "build" / "lib" / "lean" / "Reqs", ("Requirements",)


# name, the change of the project (it returns the directory of the compiled files to replace and the modules), the
# exit code, what the case is
LAYOUTS = [
    ("build-dir-in-packages", build_directory(".lake/packages/zz", ".lake/packages/zz/lib/lean"), 3,
     "lakefile.toml names a build directory inside .lake/packages; the compiled modules there are replaced."),
    ("build-dir-outside", build_directory("../ext-build", "Shop"), 3,
     "lakefile.toml names a build directory outside the project; the compiled modules there are replaced."),
    ("requirements-in-required-package", required_package, 3,
     "The requirement module is a module of a package required by path and is named under [verify]; its compiled file is replaced."),
]


def check_layouts(r, made):
    """Modules of the project that the run did not compile into the build directory it removed."""
    print("compiled files outside the build directory the run removes (Dataform artifact, the test system)")
    print(f"  {'case':<34} listed as-built replaced")
    proof = SAT + f"\n\ntheorem rowsFromOrders : {GOAL} := by\n  first\n    | exact fun _ _ _ _ _ => True.intro\n    | sorry"
    for name, change, expected, what in LAYOUTS:
        places = {}
        for variant, statement in (("strong", "fun _ _ => False"), ("weak", "fun _ _ => True")):
            parent = made.tmp / f"{name}-{variant}"
            if parent.exists():
                shutil.rmtree(parent)
            project = made.project("dataform", f"{name}-{variant}")
            set_post(project, statement)
            set_proofs(project, proof, ITEM % "")
            compiled, modules = change(project)
            built = subprocess.run(["lake", "build", f"{TEST}.Proofs"], cwd=project, capture_output=True, env=r.env)
            check(built.returncode == 0 and all((compiled / (m + ".olean")).is_file() for m in modules), f"{name}: the project ({variant}) builds with lake, and the compiled modules are where the case expects them ({text(built.stdout + built.stderr)[-300:]})")
            places[variant] = (project, compiled, modules)
        project, compiled, modules = places["strong"]
        args = [*r.pipeline("dataform", project), "--format", "json"]
        code, out, err = r.run("verify", args)
        check(code == expected and not says_established(out, err), f"{name}: as built, the run ends with {expected} and is not established (it ended with {code}: {text(err)[:300]})")
        sources = {f: f.read_bytes() for f in project.parent.rglob("*.lean") if ".lake" not in f.parts}
        for m in modules:
            shutil.copyfile(places["weak"][1] / (m + ".olean"), compiled / (m + ".olean"))
        time.sleep(1)
        for f in compiled.iterdir():
            if f.suffix in (".hash", ".trace"):
                os.utime(f)
        after, out, err = r.run("verify", args)
        check(after != 0 and not says_established(out, err), f"{name}: with the compiled modules of the weaker requirement in place, the verification is not established (exit {after})")
        check(after == expected, f"{name}: with the compiled modules replaced, the run ends with {expected} (it ended with {after}: {text(err)[:300]})")
        check_end_document(out, after, f"{name} (json)")
        check(all(f.read_bytes() == b for f, b in sources.items()), f"{name}: the sources were not changed")
        print(f"  {name:<34} {expected:<6} {code:<8} {after}   {what}")


def link_directory(link, target):
    """A link `link` to the directory `target`: a junction on Windows, a symbolic link elsewhere. False: not made."""
    try:
        if os.name == "nt":
            return subprocess.run(["cmd", "/c", "mklink", "/J", str(link), str(target)], capture_output=True).returncode == 0
        os.symlink(target, link, target_is_directory=True)
        return True
    except OSError:
        return False


def unlink_directory(link):
    """Removes a link made by `link_directory`, never what it points to."""
    try:
        if os.name == "nt":
            os.rmdir(link)
        else:
            os.unlink(link)
    except OSError:
        pass


def check_removal(r, made):
    """What the removal of the build directory may delete: nothing outside <project>/.lake/build."""
    print("links at and inside the build directory (nothing of the user is deleted)")

    def users(parent, inner=None):
        user = parent / "user-files"
        (user / "sub").mkdir(parents=True)
        files = [user / "precious.txt", user / "sub" / "deep.txt"]
        if inner:
            (user / inner).mkdir()
            files.append(user / inner / "precious.txt")
        for f in files:
            f.write_text("a file of the user\n", encoding="utf-8")
        return user, files

    def fresh(name):
        parent = made.tmp / name
        if parent.exists():
            shutil.rmtree(parent)
        return made.project("dataform", name)

    # name, where the link is (relative to the project), what the link target has, the exit code (None: any, the
    # link is inside the directory that is removed), whether the run is made once before the link exists
    for name, at, inner, expected, first in (("link-at-build", Path(".lake") / "build", None, 3, False), ("link-at-lake", Path(".lake"), "build", 3, False),
                                             ("link-inside-build", Path(".lake") / "build" / "link", None, 0, True)):
        project = fresh(name)
        if first:
            code, _, _ = r.run("verify", r.pipeline("dataform", project))
            check(code == 0, f"{name}: the project is established before the link is made (exit {code})")
        user, files = users(project.parent, inner)
        link = project / at
        link.parent.mkdir(parents=True, exist_ok=True)
        if not link_directory(link, user):
            print(f"  {name:<20} SKIPPED: this system did not let the script make the link")
            continue
        code, out, err = r.run("verify", [*r.pipeline("dataform", project), "--format", "json"])
        intact = all(f.is_file() and f.read_text(encoding="utf-8") == "a file of the user\n" for f in files)
        check(intact, f"{name}: the files of the user in the directory the link points to are there after the run")
        check(code == expected, f"{name}: the run ends with {expected} (it ended with {code}: {text(err)[:300]})")
        if expected != 0:
            check(not says_established(out, err), f"{name}: nothing printed says that the verification is established")
            check(os.path.lexists(link), f"{name}: the link itself was not removed")
            check_end_document(out, code, f"{name} (json)")
        print(f"  {name:<20} exit {code}; the files of the user are {'intact' if intact else 'NOT INTACT'}")
        unlink_directory(link)


def check_without_toolchain(r, made):
    """PATH without the Lean toolchain."""
    print("no Lean toolchain on PATH")
    def has_lean(d):
        return any((Path(d) / (n + e)).is_file() for n in ("lake", "lean", "elan") for e in ("", ".exe"))
    env = dict(r.env)
    env["PATH"] = os.pathsep.join(d for d in env.get("PATH", "").split(os.pathsep) if d and not has_lean(d))
    for name in ("LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH", "LEAN_SYSROOT", "LEAN_PATH"):
        env.pop(name, None)
    project = made.project("dataform", "established-dataform")
    for form in ("human", "json"):
        args = [*r.pipeline("dataform", project), "--format", form]
        p = subprocess.run(r.command("verify", args), capture_output=True, env=env)
        r.runs += 1
        r.outputs.append(([str(a) for a in args], p.stdout + p.stderr))
        check(p.returncode == 5 and not says_established(p.stdout, p.stderr), f"without the toolchain ({form}): ends with 5 (it ended with {p.returncode}: {text(p.stderr)[:300]})")
        if form == "json":
            check_end_document(p.stdout, p.returncode, "without the toolchain (json)")
    print("  exit 5 in both forms")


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
            code, out, err = r.run("verify", [*args, "--format", form])
            observed.append(code)
            check(code != 0, f"{name} ({form}): does not end with 0")
            check(code == expected, f"{name} ({form}): ends with {expected} (it ended with {code}: {text(err)[:400]})")
            check(not says_established(out, err), f"{name} ({form}): nothing printed says that the verification is established")
            if code == 1:
                check((text(out) if form == "human" else text(err)).startswith(NOT_ESTABLISHED), f"{name} ({form}): the headline is {NOT_ESTABLISHED}")
            if form == "json":
                check_end_document(out, code, f"{name} (json)")
        print(f"  {name:<30} {expected:<6} {' '.join(str(c) for c in observed)}   {what}")
    # the copy still verifies when everything is put back: the cases failed for what they changed
    code, out, _ = r.run("verify", r.pipeline("dataform", made.project("dataform", "case")))
    check(code == 0 and text(out).startswith(ESTABLISHED), f"the project of the cases, put back as it was, is established again (exit {code})")


def check_usage(r, made):
    print("command line")
    project = made.project("dataform", "established-dataform")
    for operation, args, expected in (
        ("verify", [*r.pipeline("dataform", project)[:-2], "--format", "json"], 2),
        ("verify", ["--format", "json", *r.pipeline("dataform", project), "stray"], 2),
        ("check", ["--artifact", "requirement", "--project", project.parent / "nothing", "--format", "json"], 3),
        ("instruct", ["--task", "formalize", *r.pipeline("dataform", project), "--format", "json"], 4),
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
        if "json" in [str(a) for a in args]:
            check_end_document(out, code, f"{operation} {' '.join(str(a) for a in args[-3:])}")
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
    print("measurements (mart.valid_orders, the test system; one run of flowtract-dev verify each; every run removes the build directory of the project and builds it again)")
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
        check_compiled_replaced(r, made)
        check_layouts(r, made)
        check_removal(r, made)
        check_usage(r, made)
        check_without_toolchain(r, made)
        measure(r, made)
        check_no_local_path(r, [shop, Path(tmp), Path(tmp).resolve(), Path.home(), r.dev.parent, r.verifier.parent, r.bundle, Path.cwd(), REPO])
    check(fixture_state(shop) == before, "no file of the fixture (artifacts, projects) was changed or added by the runs")
    print(f"{CHECKS} checks, {len(CASES)} cases that must not be established, {len(LAYOUTS)} project layouts that must not be established, {r.runs} runs of flowtract-dev, {time.perf_counter() - started:.0f} s")
    if FAILURES:
        print(f"CHECK FAILED ({len(FAILURES)}):")
        for f in FAILURES:
            print("  -", f)
        return 1
    print("CHECK PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
