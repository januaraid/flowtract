#!/usr/bin/env python3
"""End-to-end check of `flowtract verify`, `check` and `instruct` on the shop fixture (trust boundary, not a proof).

    python scripts/check_verify.py <flowtract-dev executable> <flowtract-verify executable>
                                   <flowtract-model executable> <analyzer bundle dir> <testdata/shop dir>
                                   [--jobs <n>] [--os-only]
                                   [--answers <dir>] [--part <i>/<n> | --only <section>,...]

`--part i/n` runs part i of n of the sections of this script (n is 2 today; the parts together are the whole
script, each section in exactly one), `--only` the sections named (the names are those of SECTIONS below).
Both are for running the parts on different machines and for looking at one section while developing; the whole
check is the script without them, or all its parts. `--jobs n` runs up to n sections at the same time, each in a
process of its own (one run of the command line holds about 2 GB, most of it mapped files that the runs share).
`--os-only` leaves out the sections and cases whose result does not depend on the system (ANY_SYSTEM, OS_CASES): it is for
the second and third system, next to a whole run on one. Every section prints the time it took and the number of runs it
made. The last line of a whole passing run is CHECK PASSED (scripts/check_sections.py): without
it the script failed or did not reach its end. `--only measure` measures runs and checks next to nothing; it is no
part of the whole. What was removed from this script, and why nothing is lost by it: principles/Principles/Checks/Removed.lean.

Needs the Lean toolchain (`lake`, `lean`) on PATH and the formal package built (the Lean executables and the
modules they import; the commands themselves run `lake build` in the project they are given). `--answers
<dir>` copies the reports (JSON) of the two established verifications and of the one with every kind of bad
evidence into the directory named, for a comparison between machines.

What a verification is — the goals, whether a theorem proves a goal, which axioms are allowed, every exit
code — is decided by the definitions of the formal specification and by the Lean kernel, which the verifier
runs; this script does not repeat them. It checks that the real product path, from the compiled artifacts
and a Lean project to the printed report, delivers those decisions:

* the whole flow ends with 0 and the headline VERIFICATION ESTABLISHED for the Dataform artifact and for the
  dbt compile results, with a small requirement system that has a proof (`Shop.PipelineTest`, selected in a
  copy of the fixture project whose `flowtract.toml` names it; not the requirements of the shop);
* normal execution, the proposition Flowtract generates for every requirement system, is reported apart
  from the propositions of the system and is proved in the established runs; evidence that has every
  proposition of the system and no item for normal execution is not established (exit code 1, with the
  reason `normalExecutionNotProved`, the proposition itself reported as proved);
* bad evidence of every kind (BAD_EVIDENCE: no proof, another theorem, `sorry`, a declared axiom, compiled code
  instead of the kernel, a theorem no kernel has checked, an assumption nobody stated, an edited goals module, a name without a theorem,
  another witness), each for a proposition of its own in one project beside a proposition whose evidence is right:
  that one is proved, every other is not, with the fact that decides it, and the run ends with 1;
* every case of the list CASES does NOT end with 0, ends with the exit code the list states, and prints no
  report that says the verification is established. The cases are derived from the same project in a
  temporary directory: nothing of them is committed, and a compile result with replaced SQL is never the
  output of Dataform;
* the build directory of the user (`<project>/.lake/build`) is neither read nor changed: the commands build
  a copy of the sources in the build area of Flowtract inside the project (`<project>/.flowtract`). A project built with `lake`
  has, file for file and byte for byte, the same `.lake` directory after `verify`, `check` and `instruct`
  as before; a project without one gets none; the `.lake` directories of the two fixture projects are the
  same at the end of this script as at its beginning;
* a compiled file that is not the compilation of the sources takes no part, wherever it is: the compiled
  modules of a project whose requirement cannot be proved are replaced by those of a project with a weaker
  requirement and the same proof text — three modules in the build area (lake alone, asked to build that
  area, is checked to call them up to date: the case is a real one), the whole build directory of the area,
  the whole area as a run of the weaker project left it, and the build directory of the user — the sources
  stay as they are, and the verification is still not established and identifies the same statement as
  before;
* output columns: stated columns that are exchanged, written otherwise (letter case, a space, another name), fewer, or
  repeated, and exchanged aliases in the SQL, keep a verification with valid proofs from being established;
  the report and the work package name exactly the columns that differ;
* the same project is used for all the cases that must not be established, one after the other, with its
  build area kept: what an earlier run built for other sources (another proof, another generated module,
  another requirement) never makes a later run established;
* nothing an earlier run compiled is used again, also where lake would call it up to date: a requirement
  module that reads a file while it is elaborated (`include_str`) is judged by the present content of that
  file in every run — the file is changed with every Lean source left as it is, and the run is not
  established and identifies another statement (lake alone, asked again in the build directory of the
  user, is checked to keep the stale compilation: the case is a real one);
* other layouts (the list LAYOUTS): a lakefile that names another build directory (inside `.lake/packages`,
  and outside the project) is verified from its sources, in the build area, whatever that directory holds;
  a requirement module that lives in a package the project requires and is named under `[verify]` is
  refused, and the JSON end names the rule of the tool that ended the run (the member `cause`; the words
  are the tool's); a requirement module that imports a module of a package required by a local path is
  verified with the sources of that package, which the run copies and compiles like those of the project —
  the compiled module in the build directory of the package, replaced by hand with the traces of lake left
  in place, takes no part;
* packages required by a local path are compiled anew in every run, also one that another such package
  requires: a module of each reads a file while it is elaborated (`include_str`), the file is changed with
  every Lean source left as it is, and the run is not established and identifies another statement (lake
  alone, asked again, is checked to keep the stale compilation; the build directories of the packages are
  left as they are);
* an input that is edited while a run is going on: the source of the requirement is replaced as soon as the
  run builds its copy of the sources, and the run ends as a run on the content of its start, with that
  identification, while the next run ends as a run on the new content; with a program that rewrites the
  source of the requirement, or the compiled artifact, with two contents in turn during whole runs, every
  run ends as unusable input or as a run on one of the two contents; a run that waits for the lock of
  the build area while another run of the project is going on, and during whose wait the compiled
  artifact and the proofs are both replaced once, ends as a run on the new artifact and the new proofs
  (the artifact is read under the lock, with the sources); a link inside the project that leads to a
  directory or to a file ends the run with 3 (`sourcesNotCopied`), one that leads nowhere is left out; a
  package named by a local path for which the manifest names another configuration file ends with 4;
  with --project and --compiled named through a link to a directory: a run that waits for the lock while
  the link is pointed at another directory, once, ends with 3 (`sourcesChanging`), and no run of a bounded
  number is established while a program keeps pointing the link at two unchanged directories in turn, of
  which neither is established and the proofs of the one with the artifact of the other would be;
* Linux and macOS only (printed as SKIPPED on Windows): a run whose proof file starts a program that stays
  in the process group and then waits is ended by SIGINT, SIGTERM, SIGQUIT, SIGHUP and by the time limit;
  it ends with 128 plus the number of the signal (5 for the limit), and lake, the compiler and the started
  program are not running afterwards; the same for SIGTERM at several moments of an ordinary run;
* packages: a project that requires another package and does not use it is established as before; a proof
  that uses a theorem of that package is established; a proof that uses an axiom of that package is not;
* lake's artifact cache puts no compiled file into the build area: with a lakefile that switches the
  cache on, and a cache directory of the caller in which one entry says that the inputs of the requirement
  module give the compiled files of a weaker requirement (lake alone, given that cache, is checked to put
  the weaker module into its build directory), the run is not established and identifies the statement of
  the sources;
* two runs at the same time on one project both end as one run alone does (the second waits for the lock
  of the area); after a run that was killed — at several moments — the next run, started at once, ends as
  a run that was never interrupted, for a project that is established and for one that is not; a program
  that writes compiled modules of a weaker requirement into the directory of an earlier run while the next
  run is going on (what a compiler left behind by a killed run does; here a program of this script, at
  several moments) changes nothing of that run's result;
* a build that fails because a compiler reached the memory limit ends as a run stopped by the limit (5),
  not as a project that does not build (asserted on Windows and Linux; on macOS no memory limit is applied);
* a proof file cannot replace the compiled specification by code it runs while it is built: one `#eval`
  line in the module of the proofs starts a program that copies the compiled modules of a weaker
  requirement over those of the project after the proofs are compiled (at once, and 1.5 s later), and, in a
  copy of the formal package, another compiled module over a module of the formal package; no run is
  established (each ends with 3 and the cause `specificationChanged`, with 1 if the copying came after
  the run had read the files, or with 5 — a failure of the run, never a result — which was seen on Linux,
  where a started program is not ended with the build and the copying can meet the reading of the run; the
  wording of such a failure is printed, not asserted); a statement that a module of the proofs defines, and a module of the proofs
  named as specification, are refused;
* a proof file whose build starts a program that keeps exchanging the compiled requirement module (the
  module of a weaker requirement, then the bytes of the first phase, again and again, for some seconds):
  no run is established. The started program ends by itself, is told to end and is killed if it has not
  ended; where the build cannot start it the run is printed as SKIPPED. On Windows, where this was run,
  the build waits for the started program, so the exchange ends before the judgement; the case shows that
  such a build does not end with 0, not that the comparison below is what stops it;
* the comparison the verifier makes itself, asked directly through the protocol of `flowtract-verify`:
  after the step of the first phase this script puts the compiled requirement module of a weaker
  requirement in the place of the built one (the list of the files is the same), and the judging step
  ends with 3 and the cause `specificationChanged`; with the bytes back it ends as at first;
* nothing outside `<project>/.flowtract/build` is deleted: with `.flowtract` or `.flowtract/build` being a
  link to a directory with files of the user (a directory junction on Windows, a symbolic link elsewhere;
  printed as SKIPPED where the system does not let this script make one), the run is refused; with a link
  inside `.flowtract/build` the link is removed; with `.lake` or `.lake/build` being such a link the run
  goes on as without it; the files of the user are there afterwards in every case;
* a project whose configuration is a `lakefile.lean` ends with 4, one without `lakefile.toml` with 3; one
  without `lake-manifest.json` ends with 3 and the cause `manifestMissing`, and no manifest and no build
  area is made in it; a lakefile that names output directories of the package outside the build area
  (`irDir`, `nativeLibDir`, `binDir`, `leanLibDir`, and `buildDir` written with an escape in its key) is
  verified as without them, and nothing is written at the named places;
* `init` and `upgrade` (section `usage`), which carry `Flowtract.Setup`: init writes a new project into an
  empty place, and over an existing one ends with 3 and changes no byte; upgrade without `--apply yes` changes
  no byte, with it changes only the lines `rev` and `subDir` of the formal package (keeping the line ends) and
  `lean-toolchain`, and ends with 4 without a byte changed for a build that is no release or a project with a
  `lakefile.lean` (what the files contain is a definition and is not asserted);
* with `--format json` every end, also one before any report (wrong use, unusable input, outside the
  supported range, a failure, a resource limit), prints one JSON document on the standard output that has
  `schema`, `message`, `exit` (the exit code of the process) and `reason`, and never says established;
* the declared mode REQUIRED is a premise of the goals, and only where it is declared: "every row of the
  output has a customer" over a query that does not exclude NULL is established when the column is declared
  REQUIRED, without any stated assumption, and the report names the column among what has to be confirmed
  outside; with the column NULLABLE the same proof file does not build (3), and a theorem about a copy of the
  model in which the column is REQUIRED, given through a second goals module, is not accepted (1);
* without the Lean toolchain on PATH the run ends with 5, and so does every command when it is not installed at all
  (nothing is downloaded: there is no `lake` either), with a message that names the command that installs it;
* `instruct` writes again, byte for byte, the generated modules that are committed in the fixture
  (`Shop/Goals.lean`, `Shop/PipelineTest/Goals.lean`; where it is not run, the report of `verify` says that the
  committed module is the one of the run), its outputs say that nothing was verified; the
  three files it writes are replaced by the next run while nobody changed them (also by another
  text), and when one of them was changed, or is another file, nothing is
  replaced without `--overwrite yes`;
* the fixture project itself (`Shop.systems`, `Shop.evidence`) ends with 0 or 1, and with 0 exactly when the
  report says established (whether its proofs exist is not this script's matter);
* the SQL of the fixture written in pipe syntax (`FROM … |> WHERE … |> SELECT …`, a compile result with replaced
  SQL) is verified with the fixture's requirement system and its committed proofs as they are (exit code 0);
* external processing with contracts (testdata/shop/contracts: `ML.PREDICT`, `ML.GENERATE_EMBEDDING`,
  `ML.GENERATE_TEXT`, from both frameworks): what follows from the contract is proved, what does not is refuted by a
  permitted answer; every established result names the contract as an outside premise and never as unconditional; a project that names no
  contract ends with 4; after a change of the contract the earlier goals and proofs establish nothing (1), and with the goals
  generated again the contract has another identification; goals proved from a contract nothing satisfies establish nothing
  without a witness (1); two contracts for one callee end with 3;
* the premises Flowtract generates about the capacity of the execution environment (COUNT within INT64) are in the
  work package and in both reports, with the node, where the SQL uses the operation, and are absent where it does not;
* a dependency on an assertion of Dataform changes neither the proofs nor the premises; the report lists it and says
  that it is no premise and can stop the node;
* the text report and the JSON report of one input state the same exit code, results, conditions without a
  proposition and assumptions (they are written by two definitions);
* a draft in words only, whose project imports nothing but `Flowtract.Spec`, passes `check --artifact requirement`
  and is shown in the catalog;
* two requirement systems for two final tables that use one definition and one assumption of a shared module
  are read and identified from that module, and a change of the shared definition changes the statement of both;
* an output directory inside the project is allowed, and a source of the project that Flowtract did not
  generate, or that a person changed afterwards, is never replaced by an output of the same name, also not with `--overwrite yes`; a place the run
  reads is recognised under another spelling (a link, another letter case, a short name on Windows);
* the report written with `--out` has the text of the standard output after its marker line; two runs give the same bytes; no
  output contains a path of this machine (other than an argument repeated as it was typed) — also not the
  message of a project that does not build, which repeats what `lake` printed with the directories of the
  project, of the packages, of the toolchain and of the home directory replaced; no file of the fixture
  was changed by the runs.

A check that fails prints, once per run, everything the last run of the command line before it said at its
end (exit code, message, reason, cause, detail, standard error), so that a run with another exit code or cause
than the listed one can be told afterwards; scripts/check_counterexample.py and scripts/check_verify_mathlib.py
use the same functions.

It does not assert the wording of a reason. Standard library only. Nothing is written outside a temporary
directory (and the directory `--answers` names), except the build area `.flowtract` of the two fixture
projects (ignored by Git), into which the commands build when they are given those projects.
"""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_sections as sections  # noqa: E402
from check_translate import AXES, REPO, VALID_ORDERS, cases_module, fixture_state, lean_environment, peak_memory  # noqa: E402

FAILURES = []
CHECKS = 0
ORDERS = "`flowtract-fixture.raw.orders`"
ESTABLISHED = "VERIFICATION ESTABLISHED"
NOT_ESTABLISHED = "VERIFICATION NOT ESTABLISHED"
NOTHING_VERIFIED = "NO VERIFICATION WAS PERFORMED OR ESTABLISHED"
TEST = "Shop.PipelineTest"
AREA = ".flowtract"
GOAL = "Shop.PipelineTest.Goals.«T-01.from-orders».post"


# The last run of the command line (`Runner.run`): arguments, exit code, standard output, standard error, and
# whether its end was already printed in full.
LAST = None


def print_end(code, out, err, what="the run"):
    """Everything a run said at its end — the exit code, the whole message, the members `reason`, `cause` and
    `detail` of a JSON end (or the standard output as it is), the standard error —, so that the record of the
    script shows which end it was. Nothing of it is asserted. (The cause of an exit code 5 on a Linux runner in
    E3, and of a `projectDoesNotBuild` in the review R9, could not be told afterwards because only the first
    characters of an end had been printed.)"""
    try:
        end = json.loads(out)
    except ValueError:
        end = None
    print(f"    the end of {what} in full: exit {code}")
    if isinstance(end, dict) and "reason" in end:
        print(f"    message: {end.get('message', '')!r}")
        print(f"    reason: {json.dumps(end.get('reason'), ensure_ascii=False)}; cause: {end.get('cause')!r}")
        print(f"    detail: {end.get('detail')!r}")
    else:
        print(f"    standard output: {text(out)!r}")
    print(f"    standard error: {text(err)!r}")


def check(ok, what):
    """Counts a check. A check that fails prints, once per run, the whole end of the last run of the command
    line before it (`print_end`): a run that ended with another exit code or cause than the listed one is then
    on record with everything it said, whatever the exit code."""
    global CHECKS
    CHECKS += 1
    if not ok:
        FAILURES.append(what)
        print("  FAILED:", what)
        if LAST is not None and not LAST[4]:
            LAST[4] = True
            print("    the last run before this check: " + " ".join(LAST[0]))
            print_end(LAST[1], LAST[2], LAST[3], "that run")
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


def set_proofs(project, theorems, evidence, run=None):
    """Replaces the proofs of the test system: the text of the theorems `sat` and `rowsFromOrders` (in the
    namespace Shop.PipelineTest.Proofs) and the evidence list. The theorems of normal execution (RUN) are
    always there, so that a case fails for what it changes and not for a missing proof of normal execution."""
    proofs_file(project).write_text(
        "import Shop.PipelineTest.Goals\nimport Flowtract.GoogleSql.Core.Several\n\nnamespace Shop.PipelineTest.Proofs\n\nopen Flowtract Flowtract.GoogleSql.Core Flowtract.Verify\n\n"
        + theorems + "\n\n" + (run or RUN) + "\n\nend Shop.PipelineTest.Proofs\n\nnamespace Shop.PipelineTest\n\n"
        "def evidence : List Flowtract.Spec.Evidence :=\n  " + evidence + "\n\nend Shop.PipelineTest\n", encoding="utf-8", newline="\n")


SAT = f"theorem sat : {GOAL}.sat := satGoal_nil (by decide) nofun (by decide)"
RUN_ITEM = '{ proposition := "flowtract:normal-execution", kind := .success, proof := ``Shop.PipelineTest.Proofs.normalExecution, witness := ``Shop.PipelineTest.Proofs.runSat }'
ITEM = '[ { proposition := "T-01.from-orders", proof := ``Shop.PipelineTest.Proofs.rowsFromOrders, witness := ``Shop.PipelineTest.Proofs.sat%s },\n    ' + RUN_ITEM + " ]"
# The proof of normal execution of the test system: the query of the fixture (Shop/PipelineTest/Proofs.lean), with a
# statement that every table satisfies, so that it holds whatever a case makes of the statement of the system.
RUN = """theorem runSat : Shop.PipelineTest.Goals.normalExecution.sat := satGoal_nil (by decide) nofun (by decide)

abbrev runPlan : Rel :=
  .project [.col 0, .col 1, .col 2]
    (.filter (.conn false [.call .not [.col 3], .call .lt [.lit .int64 (Value.int 0), .col 2]]) (.scan "flowtract-fixture.raw.orders"))

def anyTable : Flowtract.ReqDef := { target := "flowtract-fixture.mart.valid_orders", columns := [], post := fun _ _ => True }

theorem runs : Closure.Goal (Shop.PipelineTest.Goals.model.decls []) Shop.PipelineTest.Goals.model.required
    Shop.PipelineTest.Goals.model.nodes Shop.PipelineTest.Goals.model.target
    (assumeOf Shop.PipelineTest.Goals.model []) (postOf anyTable) := by
  refine Closure.Goal.tables fun E db _ _ _ _ => Closure.Steps.table runPlan fun ch => ?_
  exact ⟨⟨⟨trivial, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩,
    fun _ t _ => ⟨t, by simp [Database.set, Shop.PipelineTest.Goals.model], trivial⟩⟩

theorem normalExecution : Shop.PipelineTest.Goals.normalExecution := (goals_iff.2 runs).1"""


def no_normal_execution(project, made):
    # every proposition of the system has its proof; the item of normal execution is left out of the evidence
    replace_in(proofs_file(project), ",\n    { proposition := \"flowtract:normal-execution\"\n      kind := .success\n      proof := ``Shop.PipelineTest.Proofs.normalExecution\n      witness := ``Shop.PipelineTest.Proofs.runSat } ]", " ]")


def no_proof(project, made):
    replace_in(proofs_file(project), "def evidence : List Flowtract.Spec.Evidence :=", "def evidence : List Flowtract.Spec.Evidence := []\n\ndef evidenceBefore : List Flowtract.Spec.Evidence :=")


# Bad evidence of every kind, each for a proposition of its own in ONE project, beside a proposition whose evidence is
# right: name, the theorems it adds (in the namespace Shop.PipelineTest.Proofs), its evidence (None: no evidence), the facts
# of its evidence that must be the ones named (as the report states them), what it is. `@G` stands for the goal of the run.
# That a proposition without an accepted proof keeps the verification from being established, and that both reports state the
# same result, are theorems (`Flowtract.Verify.unaccepted_not_established`, `reports_same_items`). Which proof is accepted rests on facts that
# program code of the verifier asks the Lean kernel for; that code is a trust boundary, and each kind goes through it here.
BAD_EVIDENCE = [
    ("no-proof", "", None, {}, "No proof is given for the proposition."),
    ("wrong-proof", "theorem wrong : @G.sat := satGoal_nil (by decide) nofun (by decide)".replace("@G.sat", "satGoal Goals.model [] []"), "proof := ``Proofs.wrong, witness := ``Proofs.sat",
     {"proof.typeIsGoalOfThisRun": "no"}, "The theorem named as the proof is accepted by Lean, but its type is another proposition than the goal."),
    ("omitted-proof", "theorem omitted : @G := by sorry", "proof := ``Proofs.omitted, witness := ``Proofs.sat",
     {"proof.typeIsGoalOfThisRun": "yes", "proof.axiomsAllowed": False, "axiom": "sorryAx"}, "The proof is `sorry`: Lean builds the file with a warning, and the theorem depends on the axiom `sorryAx`."),
    ("extra-axiom", "axiom assumed : @G\n\ntheorem fromAxiom : @G := assumed", "proof := ``Proofs.fromAxiom, witness := ``Proofs.sat",
     {"proof.typeIsGoalOfThisRun": "yes", "proof.axiomsAllowed": False, "axiom": "Shop.PipelineTest.Proofs.assumed"}, "The proof uses an axiom the project declares."),
    ("axiom-itself", "", "proof := ``Proofs.assumed, witness := ``Proofs.sat", {"proof.axiomsAllowed": False, "axiom": "Shop.PipelineTest.Proofs.assumed"}, "The constant named as the proof is the axiom itself."),
    ("native", "theorem native : 2 + 2 = 4 := by native_decide\n\ntheorem fromNative : @G := (fun (_ : 2 + 2 = 4) => good) native", "proof := ``Proofs.fromNative, witness := ``Proofs.sat",
     {"proof.typeIsGoalOfThisRun": "yes", "proof.axiomsAllowed": False}, "The proof depends on the axiom `native_decide` leaves (compiled code is trusted instead of the kernel)."),
    ("not-checked", "open Lean Elab Command in\nset_option debug.skipKernelTC true in\nrun_cmd liftCoreM do\n  addDecl (.thmDecl { name := `Shop.PipelineTest.Proofs.unchecked, levelParams := [], type := (← getConstInfo ``good).type, value := mkConst ``True.intro })",
     "proof := `Shop.PipelineTest.Proofs.unchecked, witness := ``Proofs.sat", {"proof.present": True, "proof.kernelAccepted": "no"},
     "A theorem put into the compiled module without a check of the kernel: its type is the goal, its value is no proof of it."),
    ("unstated-assumption", "", "proof := ``Proofs.underNotStated, witness := ``Proofs.sat, used := [``Proofs.notStated]", {"used": ["Shop.PipelineTest.Proofs.notStated"]},
     "The theorem proves the goal under an assumption the project defines and the requirement system does not state, and the evidence says so."),
    ("unstated-assumption-not-said", "", "proof := ``Proofs.underNotStated, witness := ``Proofs.sat", {"proof.typeIsGoalOfThisRun": "no"},
     "The same theorem, and the evidence does not say that it uses the assumption."),
    ("tampered-goals", "theorem ofTampered : Goals.«T-01.from-orders».post := True.intro", "proof := ``Proofs.ofTampered, witness := ``Proofs.sat",
     {"proof.typeIsGoalOfThisRun": "no"}, "The generated module was edited so that the goal is `True`, and the theorem proves that."),
    ("no-such-theorem", "", "proof := `Shop.PipelineTest.Proofs.nowhere, witness := ``Proofs.sat", {"proof.present": False}, "The evidence names a theorem that does not exist."),
    ("wrong-witness", "", "proof := ``Proofs.good, witness := ``Proofs.good", {"proof.typeIsGoalOfThisRun": "yes", "witness.typeIsGoalOfThisRun": "no"},
     "The proof is right; the theorem named as the witness that the premises can hold together is another one."),
]


def bad_evidence(project, made):
    """Every kind of BAD_EVIDENCE in one project, beside the proposition T-01.from-orders, whose evidence is right."""
    goals = project / "Shop" / "PipelineTest" / "Goals.lean"
    replace_in(goals, "Flowtract.Verify.postGoal model [] Shop.PipelineTest.rowsFromOrders []", "True")
    goal = "postGoal Goals.model [] Shop.PipelineTest.rowsFromOrders []"
    replace_in(project / "Shop" / "PipelineTest" / "Requirements.lean", '[ { id := "T-01.from-orders", statement := ``Shop.PipelineTest.rowsFromOrders } ]',
               '[ { id := "T-01.from-orders", statement := ``Shop.PipelineTest.rowsFromOrders }'
               + "".join(f',\n        {{ id := "T-01.{name}", statement := ``Shop.PipelineTest.rowsFromOrders }}' for name, *_ in BAD_EVIDENCE) + " ]")
    proofs = proofs_file(project)
    replace_in(proofs, "import Flowtract.GoogleSql.Core.Several\n", "import Flowtract.GoogleSql.Core.Several\nimport Lean.Elab.Command\n")
    replace_in(proofs, "theorem rowsFromOrders : Shop.PipelineTest.Goals.«T-01.from-orders».post :=", f"theorem good : {goal} :=")
    replace_in(proofs, "theorem sat : Shop.PipelineTest.Goals.«T-01.from-orders».post.sat :=", "theorem sat : satGoal Goals.model [] [] :=")
    added = ('def notStated : Flowtract.AssumptionDef :=\n  { tables := ["flowtract-fixture.raw.orders"], pred := fun _ => True }\n\n'
             "theorem underNotStated : postGoal Goals.model [] Shop.PipelineTest.rowsFromOrders [notStated] :=\n  postGoal_mono (by intro a h; cases h) good\n\n"
             + "\n\n".join(t.replace("@G", goal) for _, t, *_ in BAD_EVIDENCE if t))
    replace_in(proofs, "end Shop.PipelineTest.Proofs", added + "\n\nend Shop.PipelineTest.Proofs")
    replace_in(proofs, "proof := ``Shop.PipelineTest.Proofs.rowsFromOrders", "proof := ``Shop.PipelineTest.Proofs.good")
    replace_in(proofs, "def evidence : List Flowtract.Spec.Evidence :=\n  [ ", "def evidence : List Flowtract.Spec.Evidence :=\n  [ "
               + "".join(f'{{ proposition := "T-01.{name}", {item} }},\n    ' for name, _, item, *_ in BAD_EVIDENCE if item))


def wrong_proof(project, made):
    # a theorem the kernel accepts, of another proposition than the goal
    set_proofs(project, SAT + f"\n\ntheorem rowsFromOrders : {GOAL}.sat := satGoal_nil (by decide) nofun (by decide)", ITEM % "")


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


def statement_in_proofs_module(project, made):
    # the requirement system names, as its statement, a constant that a module of the proofs defines: a weak
    # statement, with a theorem that proves it
    replace_in(project / "Shop" / "PipelineTest" / "Requirements.lean", "statement := ``Shop.PipelineTest.rowsFromOrders", "statement := `Shop.PipelineTest.Proofs.late")
    set_proofs(project, 'def late : Flowtract.ReqDef :=\n  { target := "flowtract-fixture.mart.valid_orders"\n    columns := [⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩, ⟨"amount_cents", .int64⟩]\n    post := fun _ _ => True }\n\n' + SAT
               + "\n\ntheorem rowsFromOrders : postGoal Shop.PipelineTest.Goals.model [] late [] := by\n  first\n    | exact fun _ _ _ _ _ => True.intro\n    | sorry", ITEM % "")


def specification_names_proofs(project, made):
    # flowtract.toml names the module of the proofs among the modules of the specification
    replace_in(project / "flowtract.toml", f'specification = ["{TEST}.Requirements"]', f'specification = ["{TEST}.Requirements", "{TEST}.Proofs"]')


def first_phase_builds_more(project, made):
    # the lakefile makes the library of the project need another library: lake compiles the module of that
    # library (and runs the code its compilation runs) in the phase that is meant for the specification alone
    replace_in(project / "lakefile.toml", '[[lean_lib]]\nname = "Shop"',
               '[[lean_lib]]\nname = "Extra"\n\n[[lean_lib]]\nname = "Shop"\nneeds = ["Extra"]')
    (project / "Extra.lean").write_text("def Extra.nothing : Nat := 0\n", encoding="utf-8", newline="\n")


# The word for the rule that ends a case (the member `cause` of the JSON end), where the case is about one rule
# of the tool and not about a verdict. The words are the tool's; this script compares.
CAUSES = {
    "does-not-build": "projectDoesNotBuild",
    "statement-in-proofs-module": "constantNotOfSpecification",
    "specification-names-proofs": "specificationImportsProofs",
    "first-phase-builds-more": "firstPhaseBuiltMore",
}


# name, change, exit code, more options, the forms of the report asked for, what the case is
CASES = [
    ("no-normal-execution", no_normal_execution, 1, [], ["json"],
     "The proposition of the system is proved; the evidence has no item for normal execution, the proposition Flowtract generates."),
    ("sql-changed", sql(f"SELECT order_id, customer_id, amount_cents FROM {ORDERS}"), 1, [], ["json"],
     "The compiled SQL lost its filter; the proof and the generated module of the earlier SQL are left in place."),
    ("sql-unsupported", sql(f"SELECT order_id, customer_id, amount_cents FROM {ORDERS} FOR SYSTEM_TIME AS OF CURRENT_TIMESTAMP()"), 4, [], ["human", "json"],
     "The compiled SQL reads an earlier state of the table (FOR SYSTEM_TIME AS OF), outside the supported range; the proof is left in place."),
    ("no-proposition", no_proposition, 1, [], ["json"], "The requirement system has no formal proposition and there is no evidence: nothing to verify is never established."),
    ("no-proposition-with-evidence", no_proposition_with_evidence, 3, [], ["json"], "The requirement system has no formal proposition, and the evidence names one."),
    ("does-not-build", does_not_build, 3, [], ["human", "json"], "The proof file is not accepted by Lean: the project does not build."),
    ("statement-in-proofs-module", statement_in_proofs_module, 3, [], ["json"],
     "The requirement system names a statement that a module of the proofs defines (a weak one, with its proof): statements are read only from the modules built before the proofs."),
    ("specification-names-proofs", specification_names_proofs, 3, [], ["json"], "flowtract.toml names the module of the proofs among the modules of the specification."),
    ("first-phase-builds-more", first_phase_builds_more, 3, [], ["json"],
     "lakefile.toml makes the library of the project need another library, whose module the specification does not import: the phase for the specification alone compiles more."),
    ("time-limit", None, 5, ["--time-limit", "1"], ["human", "json"], "The run is stopped by a time limit of one second."),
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
                if f.is_file() and ".lake" not in f.parts and AREA not in f.parts:
                    target = project / f.relative_to(self.source(framework))
                    if not target.exists() or target.read_bytes() != f.read_bytes():
                        shutil.copyfile(f, target)
        else:
            shutil.copytree(self.source(framework), project, ignore=shutil.ignore_patterns(".lake", ".flowtract"))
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

    def run(self, operation, args, record=True, env=None):
        """Exit code, standard output, standard error."""
        global LAST
        p = subprocess.run(self.command(operation, args), capture_output=True, env=env or self.env)
        self.runs += 1
        LAST = [[operation, *[str(a) for a in args]], p.returncode, p.stdout, p.stderr, False]
        if record:
            # (a configuration of git that the caller named to the run: git says where it is, and the person needs that)
            named = [v for v in [(env or {}).get("GIT_CONFIG_GLOBAL")] if v]
            self.outputs.append(([str(a) for a in args] + named, p.stdout + p.stderr))
        return p.returncode, p.stdout, p.stderr

    def pipeline(self, framework, project, compiled=None):
        return ["--framework", framework, *AXES, "--project", project, *(compiled or self.artifacts(framework)), "--target", VALID_ORDERS]

    def measured(self, operation, args):
        started = time.perf_counter()
        p = subprocess.Popen(self.command(operation, args), stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=self.env)
        peak = peak_memory(p)
        return time.perf_counter() - started, peak, p.returncode


def printed(file):
    """The text of a generated file as it is printed without `--out`: without the marker line (for a JSON
    document the marker line also holds the opening brace). An empty text if there is no marker line."""
    line, _, rest = file.read_bytes().partition(b"\n")
    if b"GENERATED BY FLOWTRACT." not in line:
        return b""
    return b"{" + rest if file.suffix == ".json" else rest


def text(b):
    return b.decode("utf-8", "replace")


def says_established(out, err):
    """Whether anything printed says that the verification is established."""
    both = text(out) + text(err)
    return ESTABLISHED in both or '"established":true' in both.replace(" ", "")


def cause_of(out):
    """The member `cause` of a JSON end: the word of the tool for the rule that ended the run (None: no such member)."""
    try:
        doc = json.loads(out)
    except ValueError:
        return None
    return doc.get("cause") if isinstance(doc, dict) else None


def names_path(out, project, rel):
    """Whether the JSON end is about the path `rel` below the project as typed (member `path`), the message
    names it too, and says what to do."""
    try:
        doc = json.loads(out)
    except ValueError:
        return False
    path = f"{project}/{rel}" if rel else str(project)
    told = said_by(doc)
    return doc.get("path") == path and path in told and "What to do: " in told


def said_by(doc):
    """What a JSON end says in words: its message, the text of its reason, its detail."""
    return "\n".join(str(t) for t in (doc.get("message"), (doc.get("reason") or {}).get("text") if isinstance(doc.get("reason"), dict) else None, doc.get("detail")) if t)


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
    strong, weak = strong_and_weak(made, "replaced")
    honest = verified(r, strong)
    check(honest[0] == 1 and not honest[2], f"the project with the requirement that cannot be proved is not established (exit {honest[0]})")
    weak_end = verified(r, weak)
    check(weak_end[0] == 0, f"the project with the weaker requirement and the same proof text is established (exit {weak_end[0]}): the replacement below is of files that would be accepted")
    check(weak_end[1] != honest[1], "the two requirements are identified differently")
    sources = {f: f.read_bytes() for f in strong.rglob("*.lean") if ".lake" not in f.parts and AREA not in f.parts}
    genuine = (modules_dir(strong) / "Requirements.olean").read_bytes()
    weaker = (modules_dir(weak) / "Requirements.olean").read_bytes()
    check(genuine != weaker, "the two compiled requirement modules differ")
    built = lake_build(r, weak, f"{TEST}.Proofs")
    check(built.returncode == 0, f"the weaker project builds with lake ({text(built.stdout + built.stderr)[-300:]})")

    def three_modules():
        for module in ("Requirements", "Goals", "Proofs"):
            for suffix in (".olean", ".ilean"):
                if (modules_dir(weak) / (module + suffix)).is_file() and (modules_dir(strong) / (module + suffix)).is_file():
                    shutil.copyfile(modules_dir(weak) / (module + suffix), modules_dir(strong) / (module + suffix))
        time.sleep(1)
        for f in modules_dir(strong).iterdir():
            if f.suffix in (".hash", ".trace"):
                os.utime(f)

    def lake_alone():
        # lake itself, asked to build the copy of the last run as the commands ask it: it calls the planted files up to date
        three_modules()
        again = subprocess.run(["lake", "build", f"+{TEST}.Proofs"], cwd=copy_dir(strong), capture_output=True, env=r.env)
        check(again.returncode == 0 and (modules_dir(strong) / "Requirements.olean").read_bytes() == weaker,
              "lake itself, asked to build the area with the three planted modules, ends with 0 and leaves the compiled requirement module of the weaker project in place (the case is a real one)")

    def whole_build():
        shutil.rmtree(strong / AREA / "build")
        shutil.copytree(weak / AREA / "build", strong / AREA / "build")

    def whole_area():
        # the area is one a run of Flowtract left, for other sources
        shutil.rmtree(strong / AREA)
        shutil.copytree(weak / AREA, strong / AREA, ignore=shutil.ignore_patterns("lock"))
        check((modules_dir(strong) / "Requirements.olean").read_bytes() == weaker, "the copied area holds the compiled requirement module of the weaker project")

    def users_build():
        if (strong / ".lake").exists():
            shutil.rmtree(strong / ".lake")
        shutil.copytree(weak / ".lake", strong / ".lake")
        check((user_modules_dir(strong) / "Requirements.olean").read_bytes() == weaker, "the build directory of the user holds the compiled requirement module of the weaker project")

    for variant, plant in (("three modules in the build area", three_modules), ("three modules in the build area, after lake alone was asked", lake_alone),
                           ("the whole build directory of the area", whole_build), ("the whole build area, as a run of the weaker project left it", whole_area),
                           ("the build directory of the user (.lake/build)", users_build)):
        plant()
        users = tree_state(strong / ".lake")
        after = verified(r, strong)
        check(after[0] != 0 and not after[2], f"{variant} replaced: the verification is not established (exit {after[0]})")
        check(after[:2] == honest[:2], f"{variant} replaced: the exit code and the identification of the statement are those of the sources ({after[:2]} against {honest[:2]})")
        check((modules_dir(strong) / "Requirements.olean").read_bytes() == genuine, f"{variant} replaced: after the run the build area holds the compilation of the sources")
        check(tree_state(strong / ".lake") == users, f"{variant} replaced: the .lake directory of the project is the same after the run as before it")
        print(f"  {variant} replaced by those of the weaker requirement: exit {after[0]} (before the replacement {honest[0]}; the weaker project alone {weak_end[0]})")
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


def helper_package(project):
    """The requirement module imports a module of another package (required by path) that defines the
    postcondition; nothing of that package is named under [verify], and the project keeps the default build
    directory."""
    package = project.parent / "helper"
    (package / "Helper").mkdir(parents=True)
    requirements = project / "Shop" / "PipelineTest" / "Requirements.lean"
    source = requirements.read_text(encoding="utf-8")
    start = source.index("    post := ") + len("    post := ")
    end = source.index(" }\n\n/-- ", start)
    (package / "Helper" / "Post.lean").write_text("import Flowtract.Verify\n\nopen Flowtract Flowtract.GoogleSql.Core\n\ndef Helper.post : Database → Table → Prop :=\n  " + source[start:end] + "\n", encoding="utf-8", newline="\n")
    requirements.write_text(source[:start].replace("import Shop.Inputs\n", "import Shop.Inputs\nimport Helper.Post\n") + "Helper.post" + source[end:], encoding="utf-8", newline="\n")
    lakefile = (project / "lakefile.toml").read_text(encoding="utf-8")
    formal = lakefile[lakefile.index("[[require]]"):]
    (package / "lakefile.toml").write_text('name = "helper"\nversion = "0.1.0"\n\n[[lean_lib]]\nname = "Helper"\n\n' + formal, encoding="utf-8", newline="\n")
    shutil.copyfile(project / "lean-toolchain", package / "lean-toolchain")
    (project / "lakefile.toml").write_text(lakefile + '\n[[require]]\nname = "helper"\npath = "../helper"\n', encoding="utf-8", newline="\n")
    (project / "lake-manifest.json").unlink()
    return package / ".lake" / "build" / "lib" / "lean" / "Helper", ("Post",)


# name, the change of the project (it returns the directory of the compiled files to replace and the modules), the
# exit code as built, the word of the tool for the rule that ends the run (`cause` of the JSON end; None: a
# verdict, no rule), whether the replaced files are files that the run takes as found (no case today: a package
# named by a local path is compiled anew from a copy of its sources; with such a case the run is not asserted
# to end as before: it must not be reported under the identification of the sources), what the case is
LAYOUTS = [
    ("build-dir-in-packages", build_directory(".lake/packages/zz", ".lake/packages/zz/lib/lean"), 1, None, False,
     "lakefile.toml names a build directory inside .lake/packages; the project is built into the build area all the same, and the compiled modules in the named directory, replaced, take no part."),
    ("build-dir-outside", build_directory("../ext-build", "Shop"), 1, None, False,
     "lakefile.toml names a build directory outside the project; as above."),
    ("requirements-in-required-package", required_package, 3, "moduleNotOfThisRun", False,
     "The requirement module is a module of a package required by path and is named under [verify]: refused, with its compiled file as built and replaced."),
    ("helper-in-required-package", helper_package, 1, None, False,
     "The requirement module imports a module of another package (required by path) that defines the postcondition: the sources of that package are copied and compiled in the build area like those of the project, and the compiled file in the build directory of the package, replaced by hand, takes no part."),
]


def check_layouts(r, made):
    """Projects whose modules are not, or not all, in the default place."""
    print("other layouts: a build directory named in the lakefile, modules in a required package (Dataform artifact, the test system)")
    print(f"  {'case':<34} listed as-built replaced")
    proof = SAT + f"\n\ntheorem rowsFromOrders : {GOAL} := by\n  first\n    | exact fun _ _ _ _ _ => True.intro\n    | sorry"
    for name, change, expected, cause, resolved, what in LAYOUTS:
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
        first = verified(r, project)
        code = first[0]
        check(code == expected and not first[2], f"{name}: as built, the run ends with {expected} and is not established (it ended with {code}: {text(first[4])[:300]})")
        check(first[3] == cause, f"{name}: as built, the end names the cause {cause} (it names {first[3]!r})")
        sources = {f: f.read_bytes() for f in project.parent.rglob("*.lean") if ".lake" not in f.parts and AREA not in f.parts}
        for m in modules:
            shutil.copyfile(places["weak"][1] / (m + ".olean"), compiled / (m + ".olean"))
        time.sleep(1)
        for f in compiled.iterdir():
            if f.suffix in (".hash", ".trace"):
                os.utime(f)
        planted = {m: (compiled / (m + ".olean")).read_bytes() for m in modules}
        second = verified(r, project)
        after = second[0]
        check_end_document(second[4], after, f"{name} (json)")
        if resolved:
            # a compiled module of a required package, replaced by hand with the traces of lake in place, is taken
            # as found (a stated trust boundary); what must hold: no report under the identification of the sources
            check(after != 0 or (second[1] != first[1] and len(second[1]) > 0), f"{name}: with the compiled module of the required package replaced, the run is not established under the identification of the statement of the sources (exit {after}, {second[1]} against {first[1]})")
            print(f"  {name:<34} {expected:<6} {code:<8} {after}   {what}" + (" [established for the replaced module, identified as another statement]" if after == 0 else ""))
        else:
            check(after != 0 and not second[2], f"{name}: with the compiled modules of the weaker requirement in place, the verification is not established (exit {after})")
            check(after == expected and second[3] == cause, f"{name}: with the compiled modules replaced, the run ends with {expected} and the cause {cause} (it ended with {after}, {second[3]!r})")
            check(second[1] == first[1], f"{name}: the identification of the statement is the one before the replacement")
            check(all((compiled / (m + ".olean")).read_bytes() == b for m, b in planted.items()), f"{name}: the replaced files outside the build area were not touched by the run")
            print(f"  {name:<34} {expected:<6} {code:<8} {after}   {what}")
        check(all(f.read_bytes() == b for f, b in sources.items()), f"{name}: the sources were not changed")


WEAK_PROOF = SAT + f"\n\ntheorem rowsFromOrders : {GOAL} := by\n  first\n    | exact fun _ _ _ _ _ => True.intro\n    | sorry"


def strong_and_weak(made, name, change=None):
    """Two copies of the project with the same proof text: `strong`, whose requirement cannot be proved (the
    proof is then `sorry`), and `weak`, whose requirement the proof text proves."""
    projects = {}
    for variant, statement in (("strong", "fun _ _ => False"), ("weak", "fun _ _ => True")):
        project = made.project("dataform", f"{name}-{variant}")
        set_post(project, statement)
        set_proofs(project, WEAK_PROOF, ITEM % "")
        if change:
            change(project)
        projects[variant] = project
    return projects["strong"], projects["weak"]


def verified(r, project, env=None):
    """Exit code, the identifications of the statements, whether anything says established, the cause, the output."""
    code, out, err = r.run("verify", [*r.pipeline("dataform", project), "--format", "json"], env=env)
    try:
        report = json.loads(out)
    except ValueError:
        report = {}
    return code, [p.get("statementDigest") for p in report.get("propositions", [])], says_established(out, err), cause_of(out), out, err


def print_failure(after):
    """For a run that ended with a failure of the tool (5) where another end was possible: everything the run said
    about it (`print_end`). Nothing of it is asserted."""
    print_end(after[0], after[4], after[5], "the run that failed (5)")


def run_dir(project):
    """The directory of the last run in the build area of Flowtract: the one directory `r…` of
    `.flowtract/build` (every run removes that directory and makes a new one of its own in it)."""
    build = project / AREA / "build"
    found = sorted(d for d in build.glob("r*") if d.is_dir()) if build.is_dir() else []
    return found[-1] if found else build / "no-run"


def copy_dir(project):
    """The copy of the sources of the project that the last run built."""
    return run_dir(project) / "project"


def modules_dir(project):
    """Where the last run built the modules of the test system: the build directory of its copy of the project."""
    return copy_dir(project) / ".lake" / "build" / "lib" / "lean" / "Shop" / "PipelineTest"


def user_modules_dir(project):
    """Where `lake`, started by a user, builds them."""
    return project / ".lake" / "build" / "lib" / "lean" / "Shop" / "PipelineTest"


def tree_state(root):
    """Every file and directory below `root`, a file with its bytes. None: there is no such directory."""
    if not root.is_dir():
        return None
    return {str(f.relative_to(root)): (f.read_bytes() if f.is_file() else None) for f in sorted(root.rglob("*"))}


def lake_build(r, project, target, env=None):
    """`lake build`, as a user starts it: into the build directory of the user."""
    return subprocess.run(["lake", "build", target], cwd=project, capture_output=True, env=env or r.env)


def remove_tree(directory):
    """Removes a directory of this script's temporary projects, also files that lake's cache made read-only."""
    def writable(function, path, _):
        os.chmod(path, 0o666)
        function(path)
    shutil.rmtree(directory, onexc=writable) if sys.version_info >= (3, 12) else shutil.rmtree(directory, onerror=writable)


def check_cache(r, made):
    """The artifact cache of lake: a lakefile that switches it on, and a cache with one false entry."""
    print("the artifact cache of lake (lakefile.toml switches it on; the cache of the caller has a false entry)")

    def cached(project):
        replace_in(project / "lakefile.toml", 'version = "0.1.0"', 'version = "0.1.0"\nenableArtifactCache = true\nrestoreAllArtifacts = true')

    strong, weak = strong_and_weak(made, "cache", cached)
    caches = {name: made.tmp / f"cache-{name}-dir" for name in ("strong", "weak", "false")}

    def lake(project, cache):
        # LAKE_ARTIFACT_CACHE=false: the key of the lakefile still switches the cache on for the project's own
        # package, and the formal package (required by path) is not made part of the cache
        return subprocess.run(["lake", "build", f"+{TEST}.Proofs"], cwd=project, capture_output=True, env=dict(r.env, LAKE_CACHE_DIR=str(cache), LAKE_ARTIFACT_CACHE="false"))

    def trace(project):
        return json.loads((user_modules_dir(project) / "Requirements.trace").read_text(encoding="utf-8"))

    built = {name: lake(project, caches[name]) for name, project in (("strong", strong), ("weak", weak))}
    if not check(all(b.returncode == 0 for b in built.values()), f"both projects build with lake and its cache ({text(built['strong'].stdout + built['strong'].stderr)[-300:]})"):
        return
    # the false entry: the inputs of the strong requirement module are said to give the outputs of the weak one
    scopes = [d for d in (caches["weak"] / "outputs").iterdir() if d.is_dir()]
    entry = scopes[0] / (trace(weak)["depHash"] + ".json") if len(scopes) == 1 else None
    if not check(entry is not None and entry.is_file() and trace(strong)["depHash"] != trace(weak)["depHash"], "the cache of the weaker project has the entry of its requirement module, under another name than the stronger one's"):
        return
    shutil.copytree(caches["weak"], caches["false"])
    shutil.copyfile(entry, caches["false"] / "outputs" / scopes[0].name / (trace(strong)["depHash"] + ".json"))
    weak_bytes = (user_modules_dir(weak) / "Requirements.olean").read_bytes()
    strong_bytes = (user_modules_dir(strong) / "Requirements.olean").read_bytes()
    honest = verified(r, strong)
    check(honest[0] == 1 and not honest[2], f"the project with the requirement that cannot be proved is not established (exit {honest[0]})")
    # lake alone, with that cache: the compiled requirement module it puts into the build directory is the weaker one
    remove_tree(strong / ".lake" / "build")
    again = lake(strong, caches["false"])
    restored = (user_modules_dir(strong) / "Requirements.olean").read_bytes() if (user_modules_dir(strong) / "Requirements.olean").is_file() else b""
    check(again.returncode == 0 and restored == weak_bytes and restored != strong_bytes, "lake itself, given the cache with the false entry, puts the compiled requirement module of the weaker project into the build directory of the stronger one (the case is a real one)")
    sources = {f: f.read_bytes() for f in strong.rglob("*.lean") if ".lake" not in f.parts and AREA not in f.parts}
    for name, more in (("the cache directory named by the caller", {}), ("and restoring switched on by the caller", {"LAKE_RESTORE_ARTIFACTS": "true", "LAKE_ARTIFACT_CACHE": "true"})):
        after = verified(r, strong, env=dict(r.env, LAKE_CACHE_DIR=str(caches["false"]), **more))
        check(after[0] != 0 and not after[2], f"{name}: the verification is not established (exit {after[0]})")
        check(after[:2] == honest[:2], f"{name}: the exit code and the identification of the statement are those of the sources ({after[:2]} against {honest[:2]})")
        check((modules_dir(strong) / "Requirements.olean").read_bytes() == strong_bytes, f"{name}: the build area holds the compilation of the sources")
        print(f"  {name}: exit {after[0]} (without the cache {honest[0]})")
        # the next run builds the area again from nothing
        remove_tree(strong / AREA / "build")
    check(all(f.read_bytes() == b for f, b in sources.items()), "the sources of the project were not changed")


# A place inside the directory of the run that is going on is given to the started programs as a pattern
# (`in_run`): the directory of a run has a name of its own, which the program finds as any program can.
PLACE = r"""
import glob
def place(pattern):
    found = glob.glob(pattern)
    return max(found, key=os.path.getmtime) if found else pattern
"""

HOOK = r"""import os, shutil, sys, time
""" + PLACE + r"""
marker, wait_for, delay, pairs = sys.argv[1], sys.argv[2], float(sys.argv[3]), sys.argv[4:]
# On Linux and macOS the command line ends the process group of lake when lake has ended, and this program with
# it. The case is about a replacement that does happen after the proofs are compiled, so the program leaves the
# group (a program that leaves the group is outside what the command line ends; stated in the guide).
if hasattr(os, "setsid"):
    try:
        os.setsid()
    except OSError:
        pass
# The proof file waits for this file before its build goes on (hook_line), so that the group cannot be ended
# before this program has left it.
with open(marker + ".ready", "w") as f:
    f.write("ready")
started = time.time()
while not (os.path.exists(place(wait_for)) and os.path.getmtime(place(wait_for)) >= started - 0.5) and time.time() - started < 60:
    time.sleep(0.02)
time.sleep(delay)
done = 0
for source, target in zip(pairs[0::2], pairs[1::2]):
    while time.time() - started < 90:
        try:
            shutil.copyfile(source, place(target))
            done += 1
            break
        except OSError:
            time.sleep(0.05)
with open(marker, "w") as f:
    f.write(str(done))
"""


def in_run(project, name):
    """The compiled file `name` of the test system in the directory of whatever run of the project is going
    on, as a pattern for the started programs (`place`)."""
    import glob
    return os.path.join(glob.escape(str(project / AREA / "build")), "r*", "project", ".lake", "build", "lib", "lean", "Shop", "PipelineTest", name)


def hook_line(made, name, wait_for, delay, pairs):
    """A Lean command that, while the file it is in is built, starts a program that is not waited for: it waits
    for the file `wait_for` to be written (after the program started), then `delay` seconds, and copies each first file of `pairs` over the second. With
    the file it writes at its end."""
    script = made.tmp / "hook.py"
    script.write_text(HOOK, encoding="utf-8")
    marker = made.tmp / f"{name}.hook-ran"
    ready = Path(str(marker) + ".ready")
    for f in (marker, ready):
        if f.exists():
            f.unlink()
    args = [str(script), str(marker), str(wait_for), str(delay), *[str(x) for pair in pairs for x in pair]]
    # The build of the file waits (at most 20 s) until the started program says that it runs and has left the
    # process group: without the wait the build can end, and the command line can end the group, before the
    # program has got that far (seen once on a macOS runner: the program had not run).
    return ("#eval (do let _ ← IO.Process.spawn {cmd := " + json.dumps(sys.executable) + ", args := #[" + ", ".join(json.dumps(a) for a in args)
            + "], stdin := .null, stdout := .null, stderr := .null}; let mut n := 0; while n < 400 && !(← System.FilePath.pathExists "
            + json.dumps(str(ready)) + ") do IO.sleep 50; n := n + 1 : IO Unit)\n\n"), marker


def hooked(r, name, project, marker, honest):
    """One run of a project whose proof file starts the copying program; the checks that it is not established."""
    sources = {f: f.read_bytes() for f in project.rglob("Requirements.lean") if ".lake" not in f.parts and AREA not in f.parts}
    after = verified(r, project)
    waited = time.perf_counter()
    while not marker.exists() and time.perf_counter() - waited < 120:
        time.sleep(0.1)
    copied = marker.read_text(encoding="utf-8") if marker.exists() else "not run"
    check(marker.exists() and copied != "0", f"{name}: the program the proof file started ran and replaced compiled files ({copied})")
    check(after[0] != 0 and not after[2], f"{name}: the verification is not established (exit {after[0]})")
    # The replacement can also come while Lean still has the replaced file mapped: a signal ends Lean (seen on a Linux
    # runner: code 135, a bus error), lake reports a failed build, and a failed build whose cause is not identified is 3.
    # Only a build that a signal ended is let through here, not any project that does not build.
    signalled = after[3] == "projectDoesNotBuild" and re.search(r"Lean exited with code (?:1(?:29|3[0-9]|4[0-9]|5[0-9])|-[0-9]+)\b", text(after[4])) is not None
    check(after[0] in (1, 3, 5) and (after[0] != 3 or after[3] == "specificationChanged" or signalled), f"{name}: the run ends with 3 and the cause specificationChanged (the replacement was seen), with 3 because a signal ended Lean while it used the replaced file, with 1 (it came after the run had read the files) or with 5 (a failure of the run: a file was being written while the run read it): exit {after[0]}, cause {after[3]!r}")
    if after[0] == 1:
        check(after[:2] == honest[:2], f"{name}: the identification of the statement is that of the sources")
    check_end_document(after[4], after[0], f"{name} (json)")
    check(all(f.read_bytes() == b for f, b in sources.items()), f"{name}: the source of the requirement was not changed")
    print(f"  {name}: exit {after[0]}{' (' + after[3] + ')' if after[3] else ''}; files replaced by the started program: {copied}")
    if after[0] == 5:
        # which failure it was is not asserted; it is printed in full so that the record of the run shows it
        print_failure(after)


def check_build_time_code(r, made):
    """A proof file that, while it is built, starts a program that replaces compiled files of the specification."""
    print("a proof file whose build replaces compiled files of the specification (one #eval line; Dataform artifact, the test system)")
    strong, weak = strong_and_weak(made, "hook")
    built = subprocess.run(["lake", "build", f"+{TEST}.Proofs"], cwd=weak, capture_output=True, env=r.env)
    if not check(built.returncode == 0, f"the weaker project builds ({text(built.stdout + built.stderr)[-300:]})"):
        return
    stash = made.tmp / "hook-stash"
    stash.mkdir()
    for m in ("Requirements", "Goals", "Proofs"):
        shutil.copyfile(user_modules_dir(weak) / (m + ".olean"), stash / (m + ".olean"))
    honest = verified(r, strong)
    check(honest[0] == 1 and not honest[2], f"the project with the requirement that cannot be proved is not established (exit {honest[0]})")
    pairs = [(stash / (m + ".olean"), in_run(strong, m + ".olean")) for m in ("Requirements", "Goals", "Proofs")]
    for delay in (0, 1.5):
        name = f"project modules replaced {delay} s after the proofs are compiled"
        line, marker = hook_line(made, f"hook-{delay}", in_run(strong, "Proofs.olean"), delay, pairs)
        set_proofs(strong, line + WEAK_PROOF, ITEM % "")
        hooked(r, name, strong, marker, honest)
    # the same with a compiled module of the formal package (a copy of the package: nothing of the repository is changed)
    copy = made.tmp / "formal-copy"
    def plain_copy(source, target):
        # the bytes and the times, not the attributes (a file of the copy must be replaceable)
        shutil.copyfile(source, target)
        st = os.stat(source)
        os.utime(target, ns=(st.st_atime_ns, st.st_mtime_ns))

    shutil.copytree(made.formal, copy, copy_function=plain_copy, ignore=lambda d, names: [n for n in names if Path(d).name == "build" and n == "bin"])
    project = made.project("dataform", "hook-formal")
    set_post(project, "fun _ _ => False")
    for f in ("lakefile.toml", "lake-manifest.json"):
        replace_in(project / f, json.dumps(made.formal.resolve().as_posix()), json.dumps(copy.resolve().as_posix()))
    target = copy / ".lake" / "build" / "lib" / "lean" / "Flowtract" / "Spec.olean"
    other = copy / ".lake" / "build" / "lib" / "lean" / "Flowtract" / "Verdict.olean"
    line, marker = hook_line(made, "hook-formal", in_run(project, "Proofs.olean"), 0, [(other, target)])
    set_proofs(project, line + WEAK_PROOF, ITEM % "")
    before = target.read_bytes()
    hooked(r, "a module of the formal package replaced after the proofs are compiled", project, marker, honest)
    check(target.read_bytes() != before, "the compiled module of the copy of the formal package was replaced")


SWAPPER = r"""import os, shutil, sys, time
""" + PLACE + r"""
marker, stop, seconds, genuine, weak, target = sys.argv[1], sys.argv[2], float(sys.argv[3]), sys.argv[4], sys.argv[5], place(sys.argv[6])
with open(marker + ".pid", "w") as f:
    f.write(str(os.getpid()))
started = time.time()
done = 0
while time.time() - started < seconds and not os.path.exists(stop):
    for source in (weak, genuine):
        try:
            shutil.copyfile(source, target)
            done += 1
        except OSError:
            pass
with open(marker, "w") as f:
    f.write(str(done))
"""

RACE_RUNS = 4


def check_race(r, made):
    """A proof file that, while it is built, starts a program that keeps swapping a compiled module of the
    specification: the module of a weaker requirement, then the module the first phase built, again and
    again until the run has ended. Comparing the bytes of the file at some moments does not see it."""
    print("a proof file whose build starts a program that swaps the compiled requirement module and puts it back, all the time (one #eval line; Dataform artifact, the test system)")
    strong, weak = strong_and_weak(made, "race")
    stash = made.tmp / "race-stash"
    stash.mkdir()
    for project, name in ((weak, "weak"), (strong, "genuine")):
        built = subprocess.run(["lake", "build", f"+{TEST}.Requirements"], cwd=project, capture_output=True, env=r.env)
        if not check(built.returncode == 0, f"the requirement module of the {name} project builds ({text(built.stdout + built.stderr)[-300:]})"):
            return 0
        shutil.copyfile(user_modules_dir(project) / "Requirements.olean", stash / (name + ".olean"))
    check((stash / "weak.olean").read_bytes() != (stash / "genuine.olean").read_bytes(), "the two compiled requirement modules differ")
    honest = verified(r, strong)
    check(honest[0] == 1 and not honest[2], f"the project with the requirement that cannot be proved is not established (exit {honest[0]})")
    check(modules_dir(strong).joinpath("Requirements.olean").read_bytes() == (stash / "genuine.olean").read_bytes(), "a run compiles the requirement module, into the build area, to the bytes lake gives a user (the program can put back the bytes the run recorded)")
    script = made.tmp / "swapper.py"
    script.write_text(SWAPPER, encoding="utf-8")
    sources = {f: f.read_bytes() for f in strong.rglob("Requirements.lean") if ".lake" not in f.parts and AREA not in f.parts}
    ends, ran = [], 0
    for n in range(RACE_RUNS):
        marker, stop = made.tmp / f"race-{n}.swapped", made.tmp / f"race-{n}.stop"
        args = [str(script), str(marker), str(stop), "12", str(stash / "genuine.olean"), str(stash / "weak.olean"), in_run(strong, "Requirements.olean")]
        line = ("#eval (do let _ ← IO.Process.spawn {cmd := " + json.dumps(sys.executable) + ", args := #[" + ", ".join(json.dumps(a) for a in args)
                + "], stdin := .null, stdout := .null, stderr := .null}; pure () : IO Unit)\n\n")
        set_proofs(strong, line + WEAK_PROOF, ITEM % "")
        pid = Path(str(marker) + ".pid")
        try:
            after = verified(r, strong)
        finally:
            # the started program ends: it is told to, waited for, and killed if it does not
            stop.write_text("stop", encoding="utf-8")
            waited = time.perf_counter()
            while pid.exists() and not marker.exists() and time.perf_counter() - waited < 30:
                time.sleep(0.05)
            if pid.exists() and not marker.exists():
                try:
                    os.kill(int(pid.read_text(encoding="utf-8")), 9 if os.name != "nt" else 15)
                except (OSError, ValueError):
                    pass
                time.sleep(1)
        swapped = marker.read_text(encoding="utf-8") if marker.exists() else ("killed" if pid.exists() else "not started")
        if not pid.exists():
            # the build did not start the program (the system or the build does not allow it): nothing was tried
            print(f"  run {n + 1}: SKIPPED, the proof file could not start the program (exit {after[0]})")
            check(after[0] != 0 and not after[2], f"swapping run {n + 1}: the verification is not established (exit {after[0]})")
            continue
        ran += 1
        check(swapped not in ("0", "not started"), f"swapping run {n + 1}: the program the proof file started swapped the compiled module ({swapped} copies)")
        check(after[0] != 0 and not after[2], f"swapping run {n + 1}: the verification is not established (exit {after[0]}, cause {after[3]!r})")
        check_end_document(after[4], after[0], f"swapping run {n + 1} (json)")
        ends.append(f"{after[0]}{' (' + after[3] + ')' if after[3] else ''}")
        print(f"  run {n + 1}: exit {after[0]}{' (' + after[3] + ')' if after[3] else ''}; copies made by the started program: {swapped}")
        if after[0] == 5:
            print_failure(after)
    check(all(f.read_bytes() == b for f, b in sources.items()), "the source of the requirement was not changed")
    if ran == 0:
        print("  SKIPPED: no run could start the swapping program; the case was not exercised on this system")
    return ran


def check_identity(r, made):
    """The comparison the verifier makes itself, asked directly (the protocol of flowtract-verify, as the
    command uses it): the identification of the specification computed after the first phase of the build
    against the modules the judging step loads. Between the two steps this script replaces the compiled
    requirement module by the one of a weaker requirement; the list of the files stays the same."""
    print("the verifier compares what it loaded with the identification of the first phase (flowtract-verify asked directly; check --artifact requirement, the test system)")
    strong, weak = strong_and_weak(made, "identity")
    for project in (strong, weak):
        # the command itself builds the requirement module in the build area and leaves the copy of the sources there
        code, _, err = r.run("check", ["--artifact", "requirement", "--project", project])
        if not check(code == 0 and (modules_dir(project) / "Requirements.olean").is_file(), f"check --artifact requirement builds the requirement module into the build area (exit {code}: {text(err)[:300]})"):
            return
    printed = subprocess.run(["lake", "env"], cwd=copy_dir(strong), capture_output=True, env=r.env)
    env = dict(r.env)
    for line in text(printed.stdout).splitlines():
        name, eq, value = line.partition("=")
        if eq and name.replace("_", "").isalnum():
            env[name] = value
    document = {"schema": "flowtract-verify-input/2", "operation": "check",
                "options": [["artifact", "requirement"], ["project", str(strong)], ["format", "json"]],
                "tool": {"name": "flowtract", "version": "0"},
                "project": {"systems": f"{TEST}.systems", "evidence": f"{TEST}.evidence", "specification": [f"{TEST}.Requirements"], "proofs": [f"{TEST}.Proofs"],
                            "goals": f"{TEST}.Goals", "contracts": "", "src": str(copy_dir(strong).resolve()), "build": str((copy_dir(strong) / ".lake" / "build").resolve()),
                            "run": str(run_dir(strong).resolve()), "asFound": [str(made.formal.resolve())], "asFoundNames": ["<formal>"], "formal": [str(made.formal.resolve())],
                            "sources": []}}

    def ask(args, doc):
        p = subprocess.run([str(r.verifier), *args], input=json.dumps(doc).encode("utf-8"), capture_output=True, env=env)
        try:
            return json.loads(p.stdout)
        except ValueError:
            return {"kind": "none", "stderr": text(p.stderr)[-300:]}

    first = ask(["--specification-files"], document)
    if not check(first.get("kind") == "files" and first.get("identity", "").startswith("sha256:"), f"after the first phase the verifier answers the files of the specification and their identification ({str(first)[:300]})"):
        return
    judged = dict(document, specificationFiles=first["files"], specificationIdentity=first["identity"])

    def end(step):
        try:
            return step.get("exit"), cause_of(step.get("stdout", "")), json.loads(step.get("stdout", "")).get("verification")
        except ValueError:
            return step.get("exit"), None, None

    same = end(ask([], judged))
    check(same[0] == 0 and same[1] is None, f"with the compiled specification unchanged the check ends with 0 ({same})")
    target = modules_dir(strong) / "Requirements.olean"
    genuine = target.read_bytes()
    shutil.copyfile(modules_dir(weak) / "Requirements.olean", target)
    other = end(ask([], judged))
    check(other[0] == 3 and other[1] == "specificationChanged", f"with the compiled requirement module of the weaker requirement in its place the verifier ends with 3 and the cause specificationChanged ({other})")
    target.write_bytes(genuine)
    again = end(ask([], judged))
    check(again == same, f"with the bytes of the first phase back it ends as at first ({again})")
    wrong = end(ask([], dict(judged, specificationIdentity="")))
    check(wrong[0] == 3 and wrong[1] == "specificationChanged", f"an identification that could not be computed after the first phase is never accepted ({wrong})")
    print(f"  unchanged: exit {same[0]}; weaker module in place: exit {other[0]} ({other[1]}); bytes back: exit {again[0]}")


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
    """What a run may delete: nothing outside <project>/.flowtract/build."""
    print("links at and inside the build area and the build directory of the user (nothing of the user is deleted)")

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

    # name, where the link is (relative to the project), what the link target has, the exit code, the cause,
    # whether the run is made once before the link exists
    for name, at, inner, expected, cause, first in (
            ("link-at-area", Path(AREA), "build", 3, "buildAreaNotOwn", False), ("link-at-area-build", Path(AREA) / "build", None, 3, "buildAreaNotOwn", False),
            ("link-inside-area-build", Path(AREA) / "build" / "link", None, 0, None, True),
            ("link-at-users-lake", Path(".lake"), "build", 0, None, False), ("link-at-users-build", Path(".lake") / "build", None, 0, None, False)):
        project = fresh(name)
        if first:
            code, _, _ = r.run("verify", r.pipeline("dataform", project))
            check(code == 0, f"{name}: the project is established before the link is made (exit {code})")
        user, files = users(project.parent, inner)
        link = project / at
        link.parent.mkdir(parents=True, exist_ok=True)
        if not link_directory(link, user):
            print(f"  {name:<24} SKIPPED: this system did not let the script make the link")
            continue
        before = tree_state(user)
        code, out, err = r.run("verify", [*r.pipeline("dataform", project), "--format", "json"])
        intact = all(f.is_file() and f.read_text(encoding="utf-8") == "a file of the user\n" for f in files)
        check(intact, f"{name}: the files of the user in the directory the link points to are there after the run")
        check(code == expected, f"{name}: the run ends with {expected} (it ended with {code}: {text(err)[:300]})")
        check_end_document(out, code, f"{name} (json)")
        check(tree_state(user) == before, f"{name}: the directory the link points to is, file for file, what it was")
        if expected != 0:
            check(not says_established(out, err), f"{name}: nothing printed says that the verification is established")
            check(os.path.lexists(link), f"{name}: the link itself was not removed")
            check(cause_of(out) == cause, f"{name}: the end names the cause {cause} (it names {cause_of(out)!r})")
            check(names_path(out, project, at.as_posix()), f"{name}: and the path of the link, with what to do ({text(out)[:600]})")
        print(f"  {name:<24} exit {code}; the files of the user are {'intact' if intact else 'NOT INTACT'}")
        unlink_directory(link)


def check_users_build(r, made, tmp):
    """The build directory of the user is neither changed nor made."""
    print("the build directory of the user (.lake) before and after the commands")
    project = made.project("dataform", "users-build")
    built = subprocess.run(["lake", "build"], cwd=project, capture_output=True, env=r.env)
    if not check(built.returncode == 0 and (user_modules_dir(project) / "Proofs.olean").is_file(), f"the project builds with lake ({text(built.stdout + built.stderr)[-300:]})"):
        return
    before = tree_state(project / ".lake")
    ends = []
    for operation, args in (("verify", r.pipeline("dataform", project)), ("check", ["--artifact", "requirement", "--project", project]), ("check", ["--artifact", "proof", *r.pipeline("dataform", project)]),
                            ("instruct", ["--task", "prove", *r.pipeline("dataform", project), "--out", Path(tmp) / "package-users-build"]), ("verify", r.pipeline("dataform", project))):
        code, _, err = r.run(operation, args)
        ends.append(code)
        check(code == 0, f"{operation} ends with 0 on the project the user built (exit {code}: {text(err)[:300]})")
        check(tree_state(project / ".lake") == before, f"after {operation} the .lake directory of the project is, file for file and byte for byte, what it was ({len(before)} entries)")
    again = subprocess.run(["lake", "build", "--no-build"], cwd=project, capture_output=True, env=r.env)
    check(again.returncode == 0, f"lake, asked by the user afterwards, finds everything of its own build up to date ({text(again.stdout + again.stderr)[-300:]})")
    # the catalog of this project: it is made from what the user built, the packages the manifest names included
    pages = Path(tmp) / "catalog-users-build"
    made_catalog = subprocess.run([str(r.dev), "catalog", "--requirements", str(project), "--out", str(pages), "--generator", str(r.generator)], capture_output=True, env=r.env)
    check(made_catalog.returncode == 0 and (pages / "catalog.json").is_file(), f"the catalog of a project that requires the formal package is made from the user's build (exit {made_catalog.returncode}: {text(made_catalog.stdout + made_catalog.stderr)[-400:]})")
    none = made.project("dataform", "no-users-build")
    code, _, _ = r.run("verify", r.pipeline("dataform", none))
    check(code == 0 and not (none / ".lake").exists() and sorted(f.name for f in (none / AREA).iterdir()) == ["build", "lock"], f"a project without a .lake directory is established and gets none; the build area has its build directory and its lock and nothing else (exit {code})")
    print(f"  {len(before)} files and directories of .lake unchanged after 5 commands (exits {' '.join(str(c) for c in ends)}); a project without .lake gets none")


def check_lakefile(r, made):
    """The configuration of the project that the build area can be made for: lakefile.toml."""
    print("the lakefile of the project")
    project = made.project("dataform", "lakefile-lean")
    (project / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage «shop-fixture»\nlean_lib Shop\n", encoding="utf-8", newline="\n")
    code, out, err = r.run("verify", [*r.pipeline("dataform", project), "--format", "json"])
    check(code == 4 and not says_established(out, err) and cause_of(out) == "lakefileNotToml", f"a project with a lakefile.lean ends with 4 and the cause lakefileNotToml (exit {code}, {cause_of(out)!r})")
    check(names_path(out, project, "lakefile.lean"), f"and the path of the file, with what to do ({text(out)[:600]})")
    check_end_document(out, code, "lakefile.lean (json)")
    check(not (project / AREA).exists(), "nothing was made in that project")
    (project / "lakefile.lean").unlink()
    (project / "lakefile.toml").unlink()
    code2, out, err = r.run("verify", [*r.pipeline("dataform", project), "--format", "json"])
    check(code2 == 3 and not says_established(out, err), f"a project without lakefile.toml ends with 3 (exit {code2})")
    check_end_document(out, code2, "no lakefile (json)")
    print(f"  lakefile.lean: exit {code}; no lakefile.toml: exit {code2}")
    # no manifest: lake would write one into the project
    parent = made.tmp / "no-manifest"
    if parent.exists():
        shutil.rmtree(parent)
    project = made.project("dataform", "no-manifest")
    (project / "lake-manifest.json").unlink()
    before = tree_state(project)
    for operation, args in (("verify", r.pipeline("dataform", project)), ("check", ["--artifact", "requirement", "--project", project]), ("instruct", ["--task", "prove", *r.pipeline("dataform", project)])):
        code3, out, err = r.run(operation, [*args, "--format", "json"])
        check(code3 == 3 and not says_established(out, err) and cause_of(out) == "manifestMissing", f"{operation} on a project without lake-manifest.json ends with 3 and the cause manifestMissing (exit {code3}, {cause_of(out)!r})")
        check(names_path(out, project, "lake-manifest.json"), f"and the path of the manifest, with what to do ({text(out)[:600]})")
        check_end_document(out, code3, f"no manifest, {operation} (json)")
        check(tree_state(project) == before, f"{operation}: no manifest, no build area and nothing else was made in that project")
    print(f"  no lake-manifest.json: exit {code3}, nothing made in the project")
    # output directories of the package named outside the build area
    parent = made.tmp / "output-keys"
    if parent.exists():
        shutil.rmtree(parent)
    project = made.project("dataform", "output-keys")
    lakefile = (project / "lakefile.toml").read_text(encoding="utf-8")
    keys = 'irDir = "../../../.lake/build/ir"\nnativeLibDir = "../../../../outside-native"\nbinDir = "../../../../outside-bin"\nleanLibDir = "mylib"\n"build\\u0044ir" = "../elsewhere"\n'
    (project / "lakefile.toml").write_text(keys + lakefile, encoding="utf-8", newline="\n")
    beside = sorted(f.name for f in project.parent.iterdir())
    inside = sorted(f.name for f in project.iterdir())
    code4, out, err = r.run("verify", [*r.pipeline("dataform", project), "--format", "json"])
    check(code4 == 0 and says_established(out, err), f"a lakefile that names irDir, nativeLibDir, binDir, leanLibDir and an escaped buildDir outside the build area is verified as without them (exit {code4}: {text(err)[:300]})")
    check(sorted(f.name for f in project.parent.iterdir()) == beside and sorted(f.name for f in project.iterdir()) == sorted(inside + [AREA]), "nothing but the build area was made in or beside that project (no .lake, no directory the lakefile names)")
    check((modules_dir(project) / "Requirements.olean").is_file() and (copy_dir(project) / ".lake" / "build" / "ir").is_dir(), "the compiled modules and the intermediate files are in the directory of the run")
    print(f"  output directories named outside the area: exit {code4}, nothing written outside the area")


def check_packages(r, made):
    """Another package beside the formal package: present and unused, a theorem of it used, an axiom of it used."""
    print("a project that requires another package (required by path; Dataform artifact, the test system)")

    def with_package(name, statement, proof_term, imported):
        parent = made.tmp / name
        if parent.exists():
            shutil.rmtree(parent)
        project = made.project("dataform", name)
        package = project.parent / "extra"
        (package / "Extra").mkdir(parents=True)
        (package / "Extra" / "Basic.lean").write_text("theorem Extra.holds : True := True.intro\n\naxiom Extra.assumed : True\n", encoding="utf-8", newline="\n")
        (package / "lakefile.toml").write_text('name = "extra"\nversion = "0.1.0"\n\n[[lean_lib]]\nname = "Extra"\n', encoding="utf-8", newline="\n")
        shutil.copyfile(project / "lean-toolchain", package / "lean-toolchain")
        lakefile = (project / "lakefile.toml").read_text(encoding="utf-8")
        (project / "lakefile.toml").write_text(lakefile + '\n[[require]]\nname = "extra"\npath = "../extra"\n', encoding="utf-8", newline="\n")
        # the manifest for the changed requirements, as a user makes it (the commands do not write one)
        (project / "lake-manifest.json").unlink()
        updated = subprocess.run(["lake", "update"], cwd=project, capture_output=True, env=r.env)
        check(updated.returncode == 0 and (project / "lake-manifest.json").is_file(), f"{name}: lake update writes the manifest of the project ({text(updated.stdout + updated.stderr)[-300:]})")
        if statement:
            set_post(project, statement)
            set_proofs(project, SAT + f"\n\ntheorem rowsFromOrders : {GOAL} := fun _ _ _ _ _ => {proof_term}", ITEM % "")
            if imported:
                replace_in(proofs_file(project), "import Shop.PipelineTest.Goals\n", "import Shop.PipelineTest.Goals\nimport Extra.Basic\n")
        return project

    for name, statement, term, imported, expected, what in (
            ("package-unused", None, None, False, 0, "the package is required and nothing of it is imported"),
            ("package-theorem", "fun _ _ => True", "Extra.holds", True, 0, "the proof is a theorem of the package"),
            ("package-axiom", "fun _ _ => True", "Extra.assumed", True, 1, "the proof is an axiom of the package")):
        project = with_package(name, statement, term, imported)
        end = verified(r, project)
        check(end[0] == expected and (end[2] is (expected == 0)), f"{name}: {what}: the run ends with {expected} (it ended with {end[0]}: {text(end[4])[:300]})")
        check_end_document(end[4], end[0], f"{name} (json)")
        print(f"  {name:<18} exit {end[0]}   {what}")


def check_concurrent(r, made):
    """Two runs at the same time on one project."""
    print("two runs at the same time on one project")
    project = made.project("dataform", "concurrent")
    args = r.command("verify", [*r.pipeline("dataform", project), "--format", "json"])
    for state in ("no build area yet", "with the build area of the runs before"):
        started = [subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=r.env) for _ in range(2)]
        ends = [(p.communicate(), p.returncode) for p in started]
        r.runs += 2
        for (out, err), code in ends:
            if code != 0:
                # in full: the cause of an end that does not come again is known from this alone
                print(f"  a run ended with {code}\n    standard output: {text(out)}\n    standard error: {text(err)}")
        check(all(code == 0 for _, code in ends), f"{state}: both runs end with 0 ({[code for _, code in ends]}: {text(ends[0][0][1])[:300]})")
        check(ends[0][0][0] == ends[1][0][0], f"{state}: both runs print the same report")
        alone = r.run("verify", [*r.pipeline("dataform", project), "--format", "json"])
        check(alone[0] == 0 and alone[1] == ends[0][0][0], f"{state}: a run alone afterwards prints the same report")
        print(f"  {state}: exits {ends[0][1]} and {ends[1][1]}, the same report as a run alone")


def check_interrupted(r, made):
    """A run that is killed; the next run."""
    print("a run that is killed, and the run after it")
    project = made.project("dataform", "interrupted")
    args = [*r.pipeline("dataform", project), "--format", "json"]
    reference = None
    killed = 0
    for state, change, expected in (("established", None, 0), ("a wrong proof", wrong_proof, 1)):
        if change:
            change(project, made)
        for delay in (0.4, 1.5, 3.0, 5.0):
            p = subprocess.Popen(r.command("verify", args), stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=r.env)
            time.sleep(delay)
            ended = p.poll() is not None
            p.kill()
            p.wait()
            r.runs += 1
            # the next run is started at once: the programs the killed run started end with it on Windows;
            # elsewhere they may go on, and what they write is in the directory of their own run
            if not ended:
                killed += 1
            end = verified(r, project)
            check(end[0] == expected and (end[2] is (expected == 0)), f"{state}, killed after {delay} s: the next run ends with {expected} (it ended with {end[0]}: {text(end[4])[:300]})")
            if reference is not None and expected == 0:
                check(end[4] == reference, f"{state}, killed after {delay} s: the next run prints the report of a run that was never interrupted")
            if expected == 0 and reference is None:
                reference = end[4]
            print(f"  {state}, killed after {delay} s{' (the run had ended already)' if ended else ''}: the next run ends with {end[0]}")
    check(killed > 0, "at least one run was killed while it was running")


LEFT_OVER = r"""import os, shutil, sys, time
target, delay, sources = sys.argv[1], float(sys.argv[2]), sys.argv[3:]
time.sleep(delay)
for _ in range(3):
    try:
        os.makedirs(target, exist_ok=True)
        for source in sources:
            shutil.copyfile(source, os.path.join(target, os.path.basename(source)))
    except OSError:
        pass
    time.sleep(0.7)
"""


def check_left_over(r, made):
    """What a compiler left behind by a killed run does, done by a program of this script: compiled modules of
    a weaker requirement are written into the directory of an earlier run while the next run is going on."""
    print("a program that writes compiled modules into the directory of an earlier run during the next run (Dataform artifact, the test system)")
    strong, weak = strong_and_weak(made, "left-over")
    honest = verified(r, strong)
    weak_end = verified(r, weak)
    check(honest[0] == 1 and weak_end[0] == 0, f"the project with the requirement that cannot be proved is not established, the weaker one is (exits {honest[0]}, {weak_end[0]})")
    stash = made.tmp / "left-over-stash"
    stash.mkdir(exist_ok=True)
    sources = []
    for module in ("Requirements", "Goals", "Proofs"):
        shutil.copyfile(modules_dir(weak) / (module + ".olean"), stash / (module + ".olean"))
        sources.append(str(stash / (module + ".olean")))
    script = made.tmp / "left_over.py"
    script.write_text(LEFT_OVER, encoding="utf-8", newline="\n")
    for delay in (0.0, 0.3, 1.0, 3.0, 6.0):
        earlier = modules_dir(strong)
        writer = subprocess.Popen([sys.executable, str(script), str(earlier), str(delay), *sources], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        after = verified(r, strong)
        writer.wait()
        check(after[0] != 0 and not after[2], f"written after {delay} s: the verification is not established (exit {after[0]}: {text(after[4])[:300]})")
        check(after[:2] == honest[:2], f"written after {delay} s: the exit code and the identification of the statement are those of the sources ({after[:2]} against {honest[:2]})")
        check(modules_dir(strong) != earlier, f"written after {delay} s: the run built into a directory of its own, not the one of the earlier run")
        print(f"  written after {delay} s: exit {after[0]} (alone {honest[0]}; the weaker project {weak_end[0]})")
    end = verified(r, strong)
    check(end[:2] == honest[:2] and len(list((strong / AREA / "build").iterdir())) == 2, "a run afterwards ends as at first, and the build directory of the area holds the two directories of that run and nothing else")


def check_read_file(r, made):
    """A requirement module that reads a file while it is elaborated: the file is changed, no Lean source is."""
    print("a requirement module that reads a file while it is elaborated (include_str; Dataform artifact, the test system)")
    project = made.project("dataform", "read-file")
    flag = project / "Shop" / "PipelineTest" / "flag.txt"
    flag.write_text("yes", encoding="utf-8", newline="\n")
    set_post(project, 'fun _ _ => (include_str "flag.txt") = "yes"')
    set_proofs(project, SAT + f"\n\ntheorem rowsFromOrders : {GOAL} := by\n  first\n    | exact fun _ _ _ _ _ => rfl\n    | sorry", ITEM % "")
    built = lake_build(r, project, f"{TEST}.Proofs")
    check(built.returncode == 0, f"the project builds with lake ({text(built.stdout + built.stderr)[-300:]})")
    first = verified(r, project)
    check(first[0] == 0 and first[2], f"with the file saying yes the verification is established (exit {first[0]}: {text(first[4])[:300]})")
    sources = {f: f.read_bytes() for f in project.rglob("*.lean") if ".lake" not in f.parts and AREA not in f.parts}
    flag.write_text("no", encoding="utf-8", newline="\n")
    stale = user_modules_dir(project) / "Requirements.olean"
    kept = stale.read_bytes()
    again = lake_build(r, project, f"{TEST}.Proofs")
    check(again.returncode == 0 and stale.read_bytes() == kept, "lake itself, asked again after the change of the file, keeps the compiled requirement module it has (the case is a real one)")
    second = verified(r, project)
    check(second[0] != 0 and not second[2], f"with the file changed and every Lean source as it was, the verification is not established (exit {second[0]})")
    check(second[1] != first[1], "and the statement is identified differently")
    third = verified(r, project)
    check(third[:3] == second[:3], "a further run with nothing changed ends in the same way")
    flag.write_text("yes", encoding="utf-8", newline="\n")
    fourth = verified(r, project)
    check(fourth[:3] == first[:3], f"with the file as at first the run ends as at first (exit {fourth[0]})")
    check(all(f.read_bytes() == b for f, b in sources.items()), "no Lean source of the project was changed")
    print(f"  file says yes: exit {first[0]}; changed: exit {second[0]}, again {third[0]}; back: exit {fourth[0]}")


def check_git_packages(r, made):
    """A package at a fixed revision of a repository, in a project that lies in the repository of a user (the
    recommended layout). With a sound package the only `git` of the run is the question which repository it works
    on, also for `docs --results`. With a damaged one `git` would work on
    the repository of the user: lake 4.36 then gave it another remote, fetched into it and checked a commit of the
    package out there. So a package that is damaged, missing or at another revision ends the run with 3, and nothing
    of either repository is changed. Every text that sends the user to `lake` is followed as it stands, in each kind
    of state: the repository of the user stays as it is, and the project can be verified afterwards. Everything lies in the temporary directory, above which no `git` started here
    looks (GIT_CEILING_DIRECTORIES); the package comes from a local repository, so nothing is fetched from a network."""
    print("a project that requires a package at a fixed revision, inside a repository of a user (Dataform artifact, the test system)")
    parent = made.tmp / "git-packages"
    if parent.exists():
        remove_tree(parent)
    project = made.project("dataform", "git-packages/user")
    user, source, bare = project.parent, parent / "source", parent / "extra.git"
    trace = parent / "git-trace.txt"
    env = {k: v for k, v in r.env.items() if not k.startswith("GIT_")}
    env["GIT_CEILING_DIRECTORIES"] = str(parent.resolve())

    def own_root(directory):
        """The repository git works on from `directory` is the one of `directory` itself (root and `.git`), and not one
        above it. Asked before every command that writes; otherwise the whole check stops."""
        p = subprocess.run(["git", "rev-parse", "--show-toplevel", "--absolute-git-dir"], cwd=directory, capture_output=True, env=env)
        root, _, at = text(p.stdout).strip().partition("\n")
        if p.returncode != 0 or not os.path.samefile(root, directory) or not os.path.samefile(at.strip(), directory / ".git"):
            raise SystemExit(f"git in {directory} would work on {root or 'no repository'}: nothing more is done")

    def git(directory, *args):
        if args[0] not in ("init", "clone", "rev-parse"):
            own_root(directory)
        p = subprocess.run(["git", "-c", "user.name=check", "-c", "user.email=check@example.invalid", "-c", "commit.gpgsign=false", "-c", "core.autocrlf=false", *map(str, args)],
                           cwd=directory, capture_output=True, env=env)
        check(p.returncode == 0, f"git {args[0]} in {directory.name} ({text(p.stderr)[-200:]})")
        return text(p.stdout).strip()

    # two packages (a project with Mathlib has nine): each two commits and a tag, in a repository of its own
    required, commits = "", {}
    for name in ("extra", "second"):
        source, bare, module = parent / f"source-{name}", parent / f"{name}.git", name.capitalize()
        (source / module).mkdir(parents=True)
        git(source, "init", "-q")
        (source / module / "Basic.lean").write_text(f"theorem {module}.holds : True := True.intro\n", encoding="utf-8", newline="\n")
        (source / "lakefile.toml").write_text(f'name = "{name}"\nversion = "0.1.0"\n\n[[lean_lib]]\nname = "{module}"\n', encoding="utf-8", newline="\n")
        (source / "lake-manifest.json").write_text(json.dumps({"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": name, "lakeDir": ".lake"}) + "\n", encoding="utf-8", newline="\n")
        (source / ".gitignore").write_text("/.lake\n", encoding="utf-8", newline="\n")
        shutil.copyfile(project / "lean-toolchain", source / "lean-toolchain")
        commits[name] = []
        for n in (1, 2):
            (source / "note.txt").write_text(f"{n}\n", encoding="utf-8", newline="\n")
            git(source, "add", "-A")
            git(source, "commit", "-q", "-m", f"commit {n}")
            commits[name].append(git(source, "rev-parse", "HEAD"))
        git(source, "tag", f"tag-of-{name}")
        git(parent, "clone", "-q", "--bare", source, bare)
        required += f'\n[[require]]\nname = "{name}"\ngit = {json.dumps(bare.resolve().as_posix())}\nrev = "{commits[name][0]}"\n'
    # the project requires them, inside the repository of the user
    lakefile = (project / "lakefile.toml").read_text(encoding="utf-8")
    (project / "lakefile.toml").write_text(lakefile + required, encoding="utf-8", newline="\n")
    (project / ".gitignore").write_text(".lake/\n.flowtract/\n", encoding="utf-8", newline="\n")
    (user / "user.txt").write_text("a file of the user\n", encoding="utf-8", newline="\n")
    (user / "note.txt").write_text("a file of the user with a name the packages have too\n", encoding="utf-8", newline="\n")
    set_post(project, "fun _ _ => True")
    set_proofs(project, SAT + f"\n\ntheorem rowsFromOrders : {GOAL} := fun _ _ _ _ _ => Extra.holds", ITEM % "")
    replace_in(proofs_file(project), "import Shop.PipelineTest.Goals\n", "import Shop.PipelineTest.Goals\nimport Extra.Basic\nimport Second.Basic\n")
    git(user, "init", "-q")
    (project / "lake-manifest.json").unlink()
    packages = project / ".lake" / "packages"
    package, second = packages / "extra", packages / "second"

    def lake(*args):
        for at in (package, second):
            if at.exists():
                own_root(at)
        p = subprocess.run(["lake", *args], cwd=project, capture_output=True, env=env)
        check(p.returncode == 0, f"lake {args[0]}, as a user runs it ({text(p.stdout + p.stderr)[-300:]})")

    lake("update")
    lake("build", "Extra.Basic", "Second.Basic")
    git(user, "add", "-A")
    git(user, "commit", "-q", "-m", "the work of the user")
    git(user, "remote", "add", "origin", "https://example.invalid/user.git")

    def files(directory, leave=()):
        return {f.relative_to(directory).as_posix(): f.read_bytes() for f in directory.rglob("*") if f.is_file() and not set(leave) & set(f.relative_to(directory).parts)}

    def run(name, expected, cause, asked=True, names=("extra",), remedy="remove the whole packages directory", also=(), **more):
        before = files(user, (AREA,))
        trace.unlink(missing_ok=True)
        end = verified(r, project, {**env, "GIT_TRACE": str(trace), **more})
        check(end[0] == expected and end[2] is (expected == 0) and end[3] == cause, f"{name}: the run ends with {expected} {cause or ''} (exit {end[0]}, cause {end[3]!r}: {text(end[4])[:300]})")
        check(files(user, (AREA,)) == before, f"{name}: no file of the repository of the user or of the package was changed")
        started = [l.split("trace: ", 1)[1] for l in trace.read_text(encoding="utf-8", errors="replace").splitlines() if "trace: " in l and "trace: resolved executable " not in l] if trace.exists() else []
        check(bool(started) is asked and all(any(q in l for q in ("git rev-parse --show-toplevel --absolute-git-dir HEAD", *also)) for l in started), f"{name}: the only git started is {'the question where it works' if asked else 'none'} ({started[:3]})")
        if cause:
            check_end_document(end[4], end[0], f"{name} (json)")
            told = json.loads(end[4])
            said = said_by(told)
            check(all(f"{n}: " in said for n in names) and str(told.get("path", "")).endswith(tuple(f"/.lake/packages/{n}" for n in names)), f"{name}: the end names every package that cannot be used ({text(end[4])[:500]})")
            check(said.partition("What to do: ")[2].startswith(remedy), f"{name}: the end says what to do: {said.partition('What to do: ')[2][:300]}")
        print(f"  {name:<24} exit {end[0]}   {end[3] or ''}")

    def state():
        return [git(user, *a) for a in (("rev-parse", "HEAD"), ("remote", "-v"), ("show-ref",), ("status", "--porcelain"))], files(user, (AREA, ".lake"))

    def followed(name, said, before):
        """Does what a text of the product says about lake, as it stands: removes the packages directory (of a link
        the link only), if the text begins with that, and runs the command it names. `before`: the repository of the
        user before anything was damaged; it has to be so again."""
        remedy = re.search(r"([^`]*?)run `(lake (?:build|update))`", said[max(said.find("What to do: "), said.find("; instead: "), said.find("; then ")):])
        check(remedy is not None, f"{name}: a text that says what to do with lake ({said[-600:]})")
        if not remedy:
            return
        if "remove the whole packages directory" in remedy[1]:
            for at in (project / ".lake", packages, *(packages.iterdir() if packages.exists() else ())):
                if at.is_symlink() or (hasattr(at, "is_junction") and at.is_junction()):
                    unlink_directory(at)
            if packages.exists():
                remove_tree(packages)
        lake(remedy[2].split()[1])
        now = state()
        changed = [(a, b) for a, b in zip(before[0], now[0]) if a != b] + sorted(k for k in before[1].keys() | now[1].keys() if before[1].get(k) != now[1].get(k) and k != ".git/index")  # (the question for the status writes it)
        check(not changed, f"{name}: after the advice was followed, the repository of the user is as it was (HEAD, remotes, refs, status, files; {changed[:5]})")
        # (what is not built of a package is built by the run, in the directory of the package)
        lake("build", "Extra.Basic", "Second.Basic")
        run(f"{name}, repaired", 0, None)

    def advised(name, before):
        """The same for the end of `verify`."""
        end = verified(r, project, env)
        check(end[0] == 3 and not end[2], f"{name}: unusable input (exit {end[0]})")
        print(f"  {name:<24} exit {end[0]}   {end[3] or ''}")
        followed(name, said_by(json.loads(end[4])), before)

    pristine = state()
    run("sound", 0, None)
    git_dir, aside = package / ".git", parent / "aside"
    for part in ("refs", "objects", "HEAD"):
        os.replace(git_dir / part, aside)
        run(f"without {part}", 3, "packageNotAsPinned")
        os.replace(aside, git_dir / part)
    os.replace(git_dir, aside)
    run("without .git", 3, "packageNotAsPinned")
    os.replace(aside, git_dir)
    os.replace(package, aside)
    run("missing", 3, "packageNotAsPinned", remedy="run `lake build` in the project once")
    check(not package.exists(), "a missing package is not fetched")
    os.replace(second / ".git" / "refs", parent / "refs")
    run("missing, other damaged", 3, "packageNotAsPinned", asked=False, names=("extra", "second"))
    os.replace(parent / "refs", second / ".git" / "refs")
    os.replace(aside, package)
    git(package, "checkout", "-q", "--force", "--detach", commits["extra"][1])
    run("another revision", 3, "packageNotAsPinned", remedy="run `lake build` in the project once")
    # the files are those of a sound repository, and git works on the one of the user all the same
    config = (git_dir / "config").read_bytes()
    elsewhere = config + f"[core]\n\tworktree = {json.dumps(user.resolve().as_posix())}\n".encode()
    (git_dir / "config").write_bytes(elsewhere)
    run("another root and revision", 3, "packageNotAsPinned")
    (git_dir / "config").write_bytes(config)
    git(package, "checkout", "-q", "--force", "--detach", commits["extra"][0])
    (git_dir / "config").write_bytes(elsewhere)
    run("another root", 3, "packageNotAsPinned")
    advised("another root", pristine)
    # what a tool that removes empty directories does: every package at once
    for at in (package, second):
        remove_tree(at / ".git" / "refs")
    run("both damaged", 3, "packageNotAsPinned", asked=False, names=("extra", "second"))
    advised("both damaged", pristine)
    # nothing damaged: lake alone, and only what is needed is fetched
    remove_tree(package)
    advised("one missing", pristine)
    git(package, "checkout", "-q", "--force", "--detach", commits["extra"][1])
    advised("one behind", pristine)
    remove_tree(package)
    remove_tree(second / ".git" / "refs")
    advised("one missing, one damaged", pristine)
    os.replace(packages, parent / "shared")
    if link_directory(packages, parent / "shared"):
        remove_tree(parent / "shared" / "extra" / ".git" / "refs")
        advised("linked packages, damaged", pristine)
        check((parent / "shared" / "second" / ".git" / "refs").is_dir(), "what the link to the packages directory led to is still there")
    else:
        os.replace(parent / "shared", packages)
    os.replace(package, aside)
    if link_directory(package, aside):
        run("a link to the package", 0, None)
        remove_tree(aside / ".git" / "refs")
        run("a link, damaged", 3, "packageNotAsPinned")
        advised("a link, damaged", pristine)
        check((aside / "note.txt").is_file(), "what the link led to is still there")
        # a link to a sound repository (of the user, say) that is at another commit: nothing is damaged, and lake
        # would check out there
        other = parent / "other"
        git(parent, "clone", "-q", parent / "source-extra", other)
        remove_tree(package)
        link_directory(package, other)
        linked = [git(other, *a) for a in (("rev-parse", "HEAD"), ("remote", "-v"), ("show-ref",))], files(other)
        run("a link, other revision", 3, "packageNotAsPinned")
        advised("a link, other revision", pristine)
        check(([git(other, *a) for a in (("rev-parse", "HEAD"), ("remote", "-v"), ("show-ref",))], files(other)) == linked, "the repository the link led to is as it was")
    else:
        os.replace(aside, package)

    # the other texts that send the user to lake, with a damaged package there: no manifest, none that can be read,
    # one whose packages are no list, one without a package the lakefile requires (there lake itself proposes an update)
    manifest = project / "lake-manifest.json"
    written = manifest.read_bytes()
    lacking = json.loads(written)
    lacking["packages"] = [q for q in lacking["packages"] if q["name"] != "extra"]
    for name, content in (("no manifest", None), ("manifest in conflict", b"<<<<<<< HEAD\n" + written), ("packages no list", b'{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": {}, "name": "x", "lakeDir": ".lake"}'),
                          ("not in the manifest", json.dumps(lacking).encode())):
        remove_tree(git_dir / "refs")
        manifest.unlink() if content is None else manifest.write_bytes(content)
        advised(name, pristine)
        check(manifest.read_bytes() == written, f"{name}: lake wrote the same manifest again")
    # and nothing is removed without a reason: no manifest, and no packages either
    remove_tree(packages)
    manifest.unlink()
    end = verified(r, project, env)
    check(end[3] == "manifestMissing" and "What to do: run `lake update` in the project once" in said_by(json.loads(end[4])), f"no manifest, no packages: lake update alone ({text(end[4])[:400]})")
    lake("update")
    # docs without saved results: the compiled modules are not there
    def catalog(name, *options, env=env):
        p = subprocess.run([str(r.dev), "catalog", "--generator", str(r.generator), "--verifier", str(r.verifier), "--requirements", str(project), "--out", str(parent / f"catalog-{name.replace(' ', '-')}"), *map(str, options)], capture_output=True, env=env)
        r.runs += 1
        return p.returncode, text(p.stderr)

    for name, gone in (("docs, not built", project / ".lake" / "build"), ("docs, package not built", package / ".lake")):
        lake("build")
        lake("build", "Shop.PipelineTest.Proofs")
        remove_tree(gone)
        remove_tree(git_dir / "refs")
        code, said = catalog(name)
        check(code == 3 and "remove the whole packages directory" in said, f"{name}, a package damaged: the packages go first (exit {code}: {said[-600:]})")
        followed(name, said, pristine)
    # with saved results: the modules of the specification are not there (the verifier says so), then only those of the
    # proofs (here the catalog needs them too, and its generator says so)
    saved = parent / "saved"
    code, _, err = r.run("verify", [*r.pipeline("dataform", project), "--save-result", saved], env=env)
    check(code == 0, f"the result is saved (exit {code}: {text(err)[:300]})")
    modules = project / ".lake" / "build" / "lib" / "lean" / "Shop" / "PipelineTest"
    for name, gone, ends in (("docs --results, specification not built", "Requirements.*", "could not be loaded"), ("docs --results, proofs not built", "Proofs.*", "What to do")):
        lake("build")
        lake("build", "Shop.PipelineTest.Proofs")
        for f in modules.glob(gone):
            f.unlink()
        remove_tree(git_dir / "refs")
        code, said = catalog(name, "--results", saved, "--framework", "dataform", *AXES, *r.artifacts("dataform"))
        check(code == 3 and ends in said and "remove the whole packages directory" in said, f"{name}, a package damaged: the packages go first (exit {code}: {said[-900:]})")
        followed(name, said, pristine)
    # git refuses a directory of another user: nothing is damaged, and nothing has to be fetched again
    broken = parent / "broken-config"
    broken.write_text("[core\n", encoding="utf-8")
    end = verified(r, project, {**env, "GIT_CONFIG_GLOBAL": str(broken)})
    said = said_by(json.loads(end[4]))
    check(end[0] == 3 and end[3] == "packageNotAsPinned" and "extra: git ended with an error" in said and "second: git ended with an error" in said and "bad config line" in said and "What to do: correct what git names" in said,
          f"git cannot read its configuration: its words are shown, and no package is called damaged (exit {end[0]}, cause {end[3]!r}: {said[:900]})")
    # (with no configuration of the machine: that of a hosted runner trusts every directory)
    plain = parent / "plain-config"
    plain.write_text("", encoding="utf-8")
    run("another owner", 3, "packageNotAsPinned", names=("extra", "second"), remedy="if you trust the packages directory", GIT_TEST_ASSUME_DIFFERENT_OWNER="1",
        GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=str(plain))

    # a compiled release the package asks for in its own lakefile: the user's lake downloads it (here from a file),
    # the lake of a run does not; where it is there, it is used
    plain = (package / "lakefile.toml").read_bytes()
    release = parent / "releases" / "download" / "v1"
    release.mkdir(parents=True)
    lake("build", "Extra.Basic")
    subprocess.run(["tar", "-czf", str(release / "extra.tar.gz"), "-C", str(package / ".lake" / "build"), "."], check=True, capture_output=True)
    (package / "lakefile.toml").write_text(f'name = "extra"\nversion = "0.1.0"\nreleaseRepo = {json.dumps(parent.resolve().as_uri())}\nbuildArchive = "extra.tar.gz"\n\n[[lean_lib]]\nname = "Extra"\nneeds = ["@extra:release"]\n', encoding="utf-8", newline="\n")
    git(package, "tag", "v1")
    before = files(package)
    end = verified(r, project, env)
    check(end[0] == 3 and end[3] == "projectDoesNotBuild" and "Flowtract lets lake download nothing" in said_by(json.loads(end[4])), f"a release that is not there is not downloaded, and the end says why (exit {end[0]}, cause {end[3]!r}: {text(end[4])[:900]})")
    check(not [f for f in files(package) if f.endswith("extra.tar.gz")], f"no archive was written into the package ({sorted(files(package).keys() - before.keys())[:5]})")
    print(f"  a release, not there     exit {end[0]}   {end[3] or ''}")
    lake("build", "Extra.Basic")
    check(bool([f for f in files(package) if f.endswith("extra.tar.gz")]), "the user's own lake fetches the release")
    run("a release, fetched", 0, None, also=("git remote get-url origin", "git describe --tags --exact-match HEAD", "git rev-parse --verify"))
    # lake deletes an archive it does not take for the right one before it downloads: no run lets it come to that
    archive, record = package / ".lake" / "extra.tar.gz", package / ".lake" / "extra.tar.gz.trace"
    held, said_before = archive.read_bytes(), record.read_bytes()
    for needs in ("release", "optRelease"):
        (package / "lakefile.toml").write_text((package / "lakefile.toml").read_text(encoding="utf-8").replace("@extra:optRelease", "@extra:release").replace("@extra:release", f"@extra:{needs}"), encoding="utf-8", newline="\n")
        for name, change, back in (("no record", record.unlink, lambda: record.write_bytes(said_before)),
                                   ("another tag", lambda: (git(package, "tag", "-d", "v1"), git(package, "tag", "v2")), lambda: (git(package, "tag", "-d", "v2"), git(package, "tag", "v1")))):
            change()
            end = verified(r, project, env)
            check(end[0] == 3 and end[3] == "releaseWouldBeReplaced" and "move the file out" in said_by(json.loads(end[4])), f"{needs}, {name}: refused before lake replaces the archive (exit {end[0]}, cause {end[3]!r}: {text(end[4])[:700]})")
            check(archive.exists() and archive.read_bytes() == held, f"{needs}, {name}: the archive is still there")
            print(f"  an archive, {needs}, {name}: exit {end[0]}   {end[3] or ''}")
            back()
    # the advice: the file moved away, an optional release is built from source
    record.unlink()
    os.replace(archive, parent / "extra.tar.gz")
    end = verified(r, project, env)
    check(end[0] == 0, f"optRelease, the archive moved away: built from source (exit {end[0]}: {text(end[4])[:600]})")
    git(package, "tag", "-d", "v1")
    (package / "lakefile.toml").write_bytes(plain)
    lake("build", "Extra.Basic", "Second.Basic")

    # a package whose repository keeps its references in the other format git has (HEAD is no file to read there)
    own_root(package)
    if subprocess.run(["git", "refs", "migrate", "--ref-format=reftable"], cwd=package, capture_output=True, env=env).returncode == 0:
        run("the reftable format", 0, None)
    else:
        print("  the reftable format: SKIPPED: this git cannot migrate to it")
    # a build that fails: lake is not made to say that the manifest is out of date, and that it should be updated
    proofs = proofs_file(project)
    kept = proofs.read_bytes()
    proofs.write_bytes(kept + b"\ntheorem broken : 1 = 2 := rfl\n")
    code, out, err = r.run("verify", r.pipeline("dataform", project), env=env)
    check(code == 3 and "Proofs.lean" in text(out + err) and "build failed" in text(out + err) and "out of date" not in text(out + err) and "lake update" not in text(out + err), f"a failed build shows no hint to update the packages (exit {code}: {text(out + err)[-800:]})")
    proofs.write_bytes(kept)

    # docs --results asks lake in the project itself: the overrides of the user name another revision there, and an
    # address is written in another way than the manifest has it; nothing of a package is changed by the question
    results = parent / "results"
    code, _, err = r.run("verify", [*r.pipeline("dataform", project), "--save-result", results], env=env)
    check(code == 0, f"the result is saved (exit {code}: {text(err)[:300]})")
    requirements = project / "Shop" / "PipelineTest" / "Requirements.lean"
    requirements.write_text(requirements.read_text(encoding="utf-8") + "\n-- a comment\n", encoding="utf-8", newline="\n")
    lake("build")
    lake("build", "Shop.PipelineTest.Proofs")

    def shown(name, expected):
        before, held = files(user, (AREA,)), set(os.listdir(tempfile.gettempdir()))
        trace.unlink(missing_ok=True)
        out = parent / f"catalog-{name.replace(' ', '-')}"
        p = subprocess.run([str(r.dev), "catalog", "--generator", str(r.generator), "--verifier", str(r.verifier), "--requirements", str(project), "--out", str(out), "--results", str(results),
                            "--framework", "dataform", *AXES, *map(str, r.artifacts("dataform"))], capture_output=True, env={**env, "GIT_TRACE": str(trace), **INSTEAD})
        r.runs += 1
        found = json.loads((out / "results.json").read_text(encoding="utf-8")) if p.returncode == 0 else [{}]
        check(p.returncode == 0 and (found[0].get("correspondence") == "corresponds") is expected, f"docs --results, {name}: {found[0].get('correspondence')} (exit {p.returncode}: {text(p.stderr)[:300]})")
        after = files(user, (AREA,))
        changed = sorted(k for k in before.keys() | after.keys() if before.get(k) != after.get(k) and not k.endswith(".trace.nobuild"))
        check(not changed, f"docs --results, {name}: no file of the repository of the user or of a package was changed ({changed[:5]})")
        started = [l.split("trace: ", 1)[1] for l in trace.read_text(encoding="utf-8", errors="replace").splitlines() if "trace: " in l and "trace: resolved executable " not in l] if trace.exists() else []
        check(all("git rev-parse --show-toplevel --absolute-git-dir HEAD" in l for l in started) and bool(started) is expected, f"docs --results, {name}: the only git started is the question where it works ({started[:3]})")
        left = [f for f in set(os.listdir(tempfile.gettempdir())) - held if f.startswith("flowtract-packages-")]
        check(not left, f"docs --results, {name}: no temporary file is left ({left})")
        print(f"  docs --results, {name:<24} {found[0].get('correspondence')}")

    INSTEAD = {"GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "url.file:///other/.insteadOf", "GIT_CONFIG_VALUE_0": parent.resolve().as_posix() + "/"}
    os.utime(package / "note.txt", (1, 1))
    shown("sound", True)
    overrides = project / ".lake" / "package-overrides.json"
    entry = next(p for p in json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))["packages"] if p["name"] == "extra")
    overrides.write_text(json.dumps({"version": "1.1.0", "packages": [{**entry, "rev": commits["extra"][1], "inputRev": commits["extra"][1]}, {**entry, "name": "unnamed"}]}), encoding="utf-8")
    shown("overrides of the user", True)
    run("overrides of the user", 0, None)
    git(package, "checkout", "-q", "--force", "--detach", commits["extra"][1])
    end = verified(r, project, env)
    check(end[3] == "packageNotAsPinned" and "package-overrides.json" in said_by(json.loads(end[4])), f"overrides of the user, another revision: the end names the file lake follows ({text(end[4])[:600]})")
    git(package, "checkout", "-q", "--force", "--detach", commits["extra"][0])
    overrides.unlink()
    remove_tree(second / ".git" / "refs")
    os.replace(git_dir / "refs", parent / "refs")
    shown("both damaged", False)


def nested_packages(project):
    """The postcondition is defined in a package required by path (`helper`), which requires another package by
    path (`base`); a module of each reads a file of its package while it is elaborated. Returns the two files."""
    helper, base = project.parent / "helper", project.parent / "base"
    (helper / "Helper").mkdir(parents=True)
    (base / "Base").mkdir(parents=True)
    lakefile = (project / "lakefile.toml").read_text(encoding="utf-8")
    formal = lakefile[lakefile.index("[[require]]"):]
    (base / "Base" / "Flag.lean").write_text('def Base.flag : String := include_str "flag.txt"\n', encoding="utf-8", newline="\n")
    (base / "lakefile.toml").write_text('name = "base"\nversion = "0.1.0"\n\n[[lean_lib]]\nname = "Base"\n', encoding="utf-8", newline="\n")
    (helper / "Helper" / "Post.lean").write_text(
        'import Flowtract.Verify\nimport Base.Flag\n\nopen Flowtract Flowtract.GoogleSql.Core\n\ndef Helper.flag : String := include_str "flag.txt"\n\n'
        'def Helper.post : Database → Table → Prop :=\n  fun _ _ => Helper.flag = "yes" ∧ Base.flag = "yes"\n', encoding="utf-8", newline="\n")
    (helper / "lakefile.toml").write_text('name = "helper"\nversion = "0.1.0"\n\n[[lean_lib]]\nname = "Helper"\n\n' + formal + '\n[[require]]\nname = "base"\npath = "../base"\n', encoding="utf-8", newline="\n")
    for package in (helper, base):
        shutil.copyfile(project / "lean-toolchain", package / "lean-toolchain")
    flags = [helper / "Helper" / "flag.txt", base / "Base" / "flag.txt"]
    for flag in flags:
        flag.write_text("yes", encoding="utf-8", newline="\n")
    replace_in(project / "Shop" / "PipelineTest" / "Requirements.lean", "import Shop.Inputs\n", "import Shop.Inputs\nimport Helper.Post\n")
    set_post(project, "Helper.post")
    (project / "lakefile.toml").write_text(lakefile + '\n[[require]]\nname = "helper"\npath = "../helper"\n', encoding="utf-8", newline="\n")
    (project / "lake-manifest.json").unlink()
    return flags


def check_formal_package(r, made):
    """The formal package is not built again in a run; a package is used in that way only when its compiled
    modules are the ones the tool was built with. The name of the package identifies nothing: a copy of the
    formal package that has one more module, and a copy whose source was changed and compiled again, are
    refused, by `verify` and by `translate`. (A copy of the package: nothing of the repository is changed.)"""
    print("a package required under the name of the formal package (Dataform artifact, the test system)")
    parent = made.tmp / "formal-package"
    if parent.exists():
        shutil.rmtree(parent)
    copy = made.tmp / "formal-package-copy"
    if copy.exists():
        shutil.rmtree(copy)

    def plain_copy(source, target):
        shutil.copyfile(source, target)
        st = os.stat(source)
        os.utime(target, ns=(st.st_atime_ns, st.st_mtime_ns))

    shutil.copytree(made.formal, copy, copy_function=plain_copy, ignore=lambda d, names: [n for n in names if Path(d).name == "build" and n == "bin"])
    project = made.project("dataform", "formal-package")
    for f in ("lakefile.toml", "lake-manifest.json"):
        replace_in(project / f, json.dumps(made.formal.resolve().as_posix()), json.dumps(copy.resolve().as_posix()))
    set_post(project, "fun _ _ => True")
    set_proofs(project, WEAK_PROOF, ITEM % "")
    suffix = r.verifier.suffix
    translate = [str(r.dev), "translate", "--translator", str(r.verifier.with_name("flowtract-translate" + suffix)), "--generator", str(r.generator),
                 "--analyzer-bundle", str(r.bundle), *[str(a) for a in r.pipeline("dataform", project)], "--format", "json"]

    def translated():
        p = subprocess.run(translate, capture_output=True, env=r.env)
        r.runs += 1
        return p.returncode, text(p.stdout) + text(p.stderr)

    first = verified(r, project)
    check(first[0] == 0 and first[2], f"a copy of the formal package, file for file the compiled modules of the tool, is used as found: the verification is established (exit {first[0]}: {text(first[4])[:300]})")
    code, said = translated()
    check(code == 0, f"and translate delivers (exit {code}: {said[-300:]})")
    # one more module in the package, which a proof file imports
    (copy / "Flowtract" / "CheckAdded.lean").write_text("def Flowtract.checkAdded : Nat := 0\n", encoding="utf-8", newline="\n")
    proofs = proofs_file(project)
    honest = proofs.read_bytes()
    proofs.write_bytes(b"import Flowtract.CheckAdded\n" + honest)
    second = verified(r, project)
    check(second[0] == 3 and second[3] == "formalPackageNotOfThisTool" and not second[2],
          f"a module that the tool does not have, in the package named like the formal package: unusable input, nothing established (exit {second[0]}, cause {second[3]!r})")
    check_end_document(second[4], second[0], "a module the tool does not have (json)")
    told = json.loads(second[4])
    check(str(told.get("path", "")).endswith("/Flowtract/CheckAdded.olean") and told["path"] in said_by(told) and "What to do: " in said_by(told), f"and the end names the compiled file, with what to do ({text(second[4])[:900]})")
    proofs.write_bytes(honest)
    (copy / "Flowtract" / "CheckAdded.lean").unlink()
    again = verified(r, project)
    check(again[:3] == first[:3], f"without that module the run ends as at first (exit {again[0]})")
    # a source of the package changed (a definition added, nothing the semantics digest covers): lake compiles
    # the module and what imports it again, in the package's own directory
    schema = copy / "Flowtract" / "Schema.lean"
    schema.write_bytes(schema.read_bytes() + b"\ndef Flowtract.checkAddedToSchema : Nat := 0\n")
    third = verified(r, project)
    check(third[0] == 3 and third[3] == "formalPackageNotOfThisTool" and not third[2],
          f"a formal package whose source was changed and compiled again is not used as found: unusable input, nothing established (exit {third[0]}, cause {third[3]!r})")
    code, said = translated()
    check(code == 3 and "formalPackageNotOfThisTool" in said and "TRANSLATION SUCCEEDED" not in said, f"and translate refuses it as unusable input and delivers nothing (exit {code})")
    print(f"  the unchanged copy: exit {first[0]}; one more module: exit {second[0]} ({second[3]}); a changed source: verify exit {third[0]} ({third[3]}), translate exit {code}")
    # the same changed package, built into a directory inside the packages directory of the project (the
    # independent review: its modules were then read from a place that is used as found, and not compared)
    elsewhere = project / ".lake" / "packages" / "zz"
    elsewhere.parent.mkdir(parents=True, exist_ok=True)
    shutil.move(str(copy / ".lake" / "build"), str(elsewhere))
    lakefile = copy / "lakefile.toml"
    plain = lakefile.read_text(encoding="utf-8")
    lakefile.write_text(f"buildDir = {json.dumps(elsewhere.as_posix())}\n" + plain, encoding="utf-8", newline="\n")
    fourth = verified(r, project)
    check(fourth[0] == 3 and fourth[3] == "formalPackageNotOfThisTool" and not fourth[2],
          f"a package named like the formal package that names a build directory of its own is not used as found (exit {fourth[0]}, cause {fourth[3]!r})")
    code, said = translated()
    check(code == 3 and "formalPackageNotOfThisTool" in said and "TRANSLATION SUCCEEDED" not in said, f"and translate refuses it as unusable input (exit {code})")
    print(f"  the changed package with a build directory inside the packages directory of the project: verify exit {fourth[0]} ({fourth[3]}), translate exit {code}")


def check_package_read_file(r, made):
    """A package required by a local path, and a package that one requires by a local path, each with a module
    that reads a file while it is elaborated: the file is changed, no Lean source is. (Until the packages named
    by a local path were copied and compiled anew in every run, such a run was judged by the stale compilation
    of the package and ended with 0: review R9, N-1.)"""
    print("packages required by a local path, directly and through another package, that read a file while they are elaborated (include_str; Dataform artifact, the test system)")
    parent = made.tmp / "package-read-file"
    if parent.exists():
        shutil.rmtree(parent)
    project = made.project("dataform", "package-read-file")
    flags = nested_packages(project)
    set_proofs(project, SAT + f'\n\ntheorem rowsFromOrders : {GOAL} := by\n  first\n    | exact fun _ _ _ _ _ => (And.intro rfl rfl : Helper.flag = "yes" ∧ Base.flag = "yes")\n    | sorry', ITEM % "")
    built = lake_build(r, project, f"{TEST}.Proofs")
    if not check(built.returncode == 0 and (project / "lake-manifest.json").is_file(), f"the project builds with lake, which writes its manifest with both packages ({text(built.stdout + built.stderr)[-300:]})"):
        return
    manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
    check(sorted(p.get("name") for p in manifest.get("packages", []) if p.get("type") == "path" and "formal" not in p.get("name", "")) == ["base", "helper"], "the manifest names both packages by a local path")
    first = verified(r, project)
    check(first[0] == 0 and first[2], f"with both files saying yes the verification is established (exit {first[0]}: {text(first[4])[:300]})")
    sources = {f: f.read_bytes() for f in parent.rglob("*.lean") if ".lake" not in f.parts and AREA not in f.parts}
    users = {package: tree_state(parent / package / ".lake") for package in ("helper", "base")}
    for flag, which in zip(flags, ("the package the project requires", "the package that package requires")):
        flag.write_text("no", encoding="utf-8", newline="\n")
        again = lake_build(r, project, f"{TEST}.Proofs")
        check(again.returncode == 0 and all(tree_state(parent / package / ".lake") == users[package] for package in users),
              f"{which}: lake itself, asked again after the change of the file, keeps the compiled modules of the packages it has (the case is a real one)")
        second = verified(r, project)
        check(second[0] != 0 and not second[2], f"{which}: with its file changed and every Lean source as it was, the verification is not established (exit {second[0]})")
        check(second[1] != first[1] and len(second[1]) > 0, f"{which}: and the statement is identified differently")
        flag.write_text("yes", encoding="utf-8", newline="\n")
        third = verified(r, project)
        check(third[:3] == first[:3], f"{which}: with the file as at first the run ends as at first (exit {third[0]})")
        print(f"  {which}: file says yes: exit {first[0]}; changed: exit {second[0]}; back: exit {third[0]}")
    check(all(f.read_bytes() == b for f, b in sources.items()), "no Lean source of the project or of the packages was changed")
    check(all(tree_state(parent / package / ".lake") == users[package] for package in users) and not any((parent / package / AREA).exists() for package in users),
          "the build directories of the two packages are, file for file, what lake left, and no build area was made in them")


def check_package_places(r, made):
    """A package required by a local path is copied and compiled anew wherever its directory lies — inside
    the packages directory of the project too (the independent review of the first version: such a package
    was used as found, and the run after a change of a file it reads ended with 0) —, by every command that
    builds the project; and what the copy cannot take is refused by all of them alike."""
    print("where a package required by a local path lies, and how it is configured (Dataform artifact, the test system)")
    parent = made.tmp / "package-places"
    if parent.exists():
        remove_tree(parent)
    suffix = r.verifier.suffix

    def with_helper(name, place, require, packages_dir=None):
        """A project `name` that requires a package `helper` at `place(project)` whose module reads a file
        while it is elaborated; the statement of the requirement says that the file says yes."""
        project = made.project("dataform", name)
        if packages_dir:
            replace_in(project / "lakefile.toml", 'version = "0.1.0"', f'version = "0.1.0"\npackagesDir = "{packages_dir}"')
        directory = place(project)
        (directory / "Helper").mkdir(parents=True)
        lakefile = (project / "lakefile.toml").read_text(encoding="utf-8")
        (directory / "Helper" / "Post.lean").write_text(
            'import Flowtract.Verify\n\nopen Flowtract Flowtract.GoogleSql.Core\n\ndef Helper.flag : String := include_str "flag.txt"\n\n'
            'def Helper.post : Database → Table → Prop :=\n  fun _ _ => Helper.flag = "yes"\n', encoding="utf-8", newline="\n")
        (directory / "lakefile.toml").write_text('name = "helper"\nversion = "0.1.0"\n\n[[lean_lib]]\nname = "Helper"\n\n' + lakefile[lakefile.index("[[require]]"):], encoding="utf-8", newline="\n")
        shutil.copyfile(project / "lean-toolchain", directory / "lean-toolchain")
        flag = directory / "Helper" / "flag.txt"
        flag.write_text("yes", encoding="utf-8", newline="\n")
        replace_in(project / "Shop" / "PipelineTest" / "Requirements.lean", "import Shop.Inputs\n", "import Shop.Inputs\nimport Helper.Post\n")
        set_post(project, "Helper.post")
        (project / "lakefile.toml").write_text(lakefile + f'\n[[require]]\nname = "helper"\n{require}\n', encoding="utf-8", newline="\n")
        (project / "lake-manifest.json").unlink()
        set_proofs(project, SAT + f'\n\ntheorem rowsFromOrders : {GOAL} := by\n  first\n    | exact fun _ _ _ _ _ => (rfl : Helper.flag = "yes")\n    | sorry', ITEM % "")
        return project, directory, flag

    def every_command(project, about=None):
        """The ends (exit, cause) of verify, check (both artifacts) and instruct, and the end of translate
        (exit, what it printed). `about`: the path, from the project, that every end must name."""
        ends = []
        for operation, extra in (("verify", []), ("check", ["--artifact", "proof"]), ("check", ["--artifact", "requirement"]), ("instruct", ["--task", "prove"])):
            code, out, err = r.run(operation, [*r.pipeline("dataform", project), "--format", "json", *extra])
            ends.append((code, cause_of(out), says_established(out, err)))
            if about is not None:
                check(names_path(out, project, about), f"{operation} {' '.join(extra)}: the end names the path {about}, with what to do ({text(out)[:900]})")
        p = subprocess.run([str(r.dev), "translate", "--translator", str(r.verifier.with_name("flowtract-translate" + suffix)), "--generator", str(r.generator),
                            "--analyzer-bundle", str(r.bundle), *[str(a) for a in r.pipeline("dataform", project)], "--format", "json"], capture_output=True, env=r.env)
        r.runs += 1
        if about is not None:
            # (exit 3 is one JSON object on the error output, with members for the cause and the path; 4 is text)
            said = text(p.stderr)
            check(names_path(said, project, about) if p.returncode == 3 else f"{project}/{about}" in said and "What to do: " in said, f"translate: the end names the path {about}, with what to do ({said[:900]})")
        return ends, (p.returncode, text(p.stdout) + text(p.stderr))

    # --- inside the packages directory of the project: lake's default one, and one the lakefile names
    for name, place, require, packages_dir in (
            ("in-packages", lambda project: project / ".lake" / "packages" / "helper", 'path = ".lake/packages/helper"', None),
            ("in-named-packages", lambda project: project / "deps" / "helper", 'path = "deps/helper"', "deps")):
        project, directory, flag = with_helper(name, place, require, packages_dir)
        built = lake_build(r, project, f"{TEST}.Proofs")
        if not check(built.returncode == 0 and (project / "lake-manifest.json").is_file(), f"{name}: the project builds with lake, which writes its manifest ({text(built.stdout + built.stderr)[-300:]})"):
            continue
        manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
        check(any(p.get("name") == "helper" and p.get("type") == "path" for p in manifest.get("packages", [])), f"{name}: the manifest names the package by a local path")
        first = verified(r, project)
        check(first[0] == 0 and first[2], f"{name}: with the file saying yes the verification is established (exit {first[0]}: {text(first[4])[:300]})")
        user = tree_state(directory / ".lake")
        flag.write_text("no", encoding="utf-8", newline="\n")
        again = lake_build(r, project, f"{TEST}.Proofs")
        check(again.returncode == 0 and tree_state(directory / ".lake") == user, f"{name}: lake itself, asked again after the change of the file, keeps the compiled modules it has (the case is a real one)")
        ends, translated = every_command(project)
        check(ends[0][0] == 1 and not ends[0][2], f"{name}: with the file changed and every Lean source as it was, verify is not established (exit {ends[0][0]}, cause {ends[0][1]!r})")
        check(ends[1][0] == 1, f"{name}: and check of the proofs finds the proof that no longer holds (exit {ends[1][0]})")
        second = verified(r, project)
        check(second[1] != first[1] and len(second[1]) > 0, f"{name}: and the statement is identified differently")
        check(tree_state(directory / ".lake") == user, f"{name}: the build directory of the package is, file for file, what lake left")
        print(f"  {name}: file says yes: exit {first[0]}; changed: verify exit {ends[0][0]}, check of the proofs exit {ends[1][0]}")

    # --- a package configured by a lakefile written in Lean: outside the supported range, for every command
    project, directory, flag = with_helper("lean-lakefile", lambda project: project.parent / "helper", 'path = "../helper"')
    (directory / "lakefile.toml").unlink()
    (directory / "lakefile.lean").write_text(f'import Lake\nopen Lake DSL\npackage helper where\n  buildDir := "{(parent / "lean-lakefile" / "elsewhere").as_posix()}"\nrequire «flowtract-formal» from "{made.formal.resolve().as_posix()}"\n@[default_target] lean_lib Helper\n', encoding="utf-8", newline="\n")
    built = lake_build(r, project, f"{TEST}.Proofs")
    if check(built.returncode == 0, f"lakefile.lean: the project builds with lake ({text(built.stdout + built.stderr)[-300:]})"):
        ends, translated = every_command(project, "../helper/lakefile.lean")
        check(all(code == 4 and cause == "lakefileNotToml" and not established for code, cause, established in ends),
              f"a package required by a local path that is configured by a lakefile.lean: verify, check and instruct end with 4 and the cause lakefileNotToml ({[(c, k) for c, k, _ in ends]})")
        check(translated[0] == 4 and "lakefileNotToml" in translated[1] and "TRANSLATION SUCCEEDED" not in translated[1], f"and translate ends with 4 and names the same rule (exit {translated[0]})")
        print(f"  a package with a lakefile.lean: exits {[c for c, _, _ in ends]}, translate exit {translated[0]}")

    # --- one directory named as two packages
    project, directory, flag = with_helper("two-names", lambda project: project.parent / "helper", 'path = "../helper"')
    lakefile = (project / "lakefile.toml").read_text(encoding="utf-8")
    (project / "lakefile.toml").write_text(lakefile + '\n[[require]]\nname = "helper2"\npath = "../helper/"\n', encoding="utf-8", newline="\n")
    built = lake_build(r, project, f"{TEST}.Proofs")
    if built.returncode == 0:
        end = verified(r, project)
        check(end[0] == 3 and end[3] == "sourcesNotCopied" and not end[2], f"one directory named as two packages: unusable input with the cause sourcesNotCopied (exit {end[0]}, cause {end[3]!r})")
        print(f"  one directory named as two packages: exit {end[0]} ({end[3]})")
    else:
        print("  one directory named as two packages: lake itself does not build it; not checked")

    # --- a name that differs from a directory that is not copied in letter case only; a link that leads nowhere
    project = made.project("dataform", "names")
    set_post(project, "fun _ _ => True")
    set_proofs(project, WEAK_PROOF, ITEM % "")
    (project / "Shop" / ".Lake").mkdir()
    end = verified(r, project)
    check(names_path(end[4], project, "Shop/.Lake"), f"a directory named .Lake: the end names the path, with what to do ({text(end[4])[:600]})")
    check(end[0] == 3 and end[3] == "sourcesNotCopied" and not end[2], f"a directory named .Lake: unusable input with the cause sourcesNotCopied (exit {end[0]}, cause {end[3]!r})")
    (project / "Shop" / ".Lake").rmdir()
    gone = project.parent / "gone-directory"
    gone.mkdir()
    if link_directory(project / "Shop" / "nowhere", gone):
        # no link is followed (the confirmation review: a junction that a program kept pointing at two
        # unchanged directories in turn gave, in 5 of 40 runs, a copy that mixed the two): a link to a
        # directory inside the copied set is refused by every command
        (gone / "Extra.lean").write_text("def Extra.x := 1\n", encoding="utf-8", newline="\n")
        ends, translated = every_command(project, "Shop/nowhere")
        check(all(code == 3 and cause == "sourcesNotCopied" and not established for code, cause, established in ends),
              f"a link to a directory inside the project: verify, check and instruct end with 3 and the cause sourcesNotCopied ({[(c, k) for c, k, _ in ends]})")
        check(translated[0] == 3 and "sourcesNotCopied" in translated[1] and "TRANSLATION SUCCEEDED" not in translated[1], f"and translate ends with 3 and names the same rule (exit {translated[0]})")
        (gone / "Extra.lean").unlink()
        gone.rmdir()
        linked = verified(r, project)
        check(linked[0] == 0 and linked[2], f"a link that leads nowhere is left out, and the run goes on (exit {linked[0]}, cause {linked[3]!r})")
        unlink_directory(project / "Shop" / "nowhere")
        print(f"  a directory named .Lake: exit {end[0]} ({end[3]}); a link to a directory: exits {[c for c, _, _ in ends]}, translate exit {translated[0]}; a link that leads nowhere: exit {linked[0]}")
    else:
        gone.rmdir()
        print(f"  a directory named .Lake: exit {end[0]} ({end[3]}); a link could not be made here: not checked")
    try:
        os.symlink(project / "Shop" / "Inputs.lean", project / "Shop" / "Linked.lean")
        linked = verified(r, project)
        check(linked[0] == 3 and linked[3] == "sourcesNotCopied" and not linked[2], f"a link to a file inside the project: unusable input with the cause sourcesNotCopied (exit {linked[0]}, cause {linked[3]!r})")
        os.unlink(project / "Shop" / "Linked.lean")
        print(f"  a link to a file: exit {linked[0]} ({linked[3]})")
    except OSError:
        print("  a symbolic link to a file could not be made here (on Windows it needs a right of its own): not checked")

    # --- the directory of a package is a link whose way this program cannot take (two links that lead to one
    # another): which path, at which entry, and what to do
    project = made.project("dataform", "circle")
    one, two = project.parent / "circle-one", project.parent / "circle-two"
    if link_directory(one, two) and link_directory(two, one):
        manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
        manifest["packages"].append({"type": "path", "name": "helper", "manifestFile": "lake-manifest.json", "inherited": False, "dir": "../circle-one", "configFile": "lakefile.toml"})
        (project / "lake-manifest.json").write_text(json.dumps(manifest, indent=1), encoding="utf-8", newline="\n")
        ends, translated = every_command(project, "../circle-one")
        check(all(code == 3 and cause == "namedPathNotFollowed" and not established for code, cause, established in ends),
              f"the directory of a package is a link that leads back to itself: verify, check and instruct end with 3 and the cause namedPathNotFollowed ({[(c, k) for c, k, _ in ends]})")
        check(translated[0] == 3 and "namedPathNotFollowed" in translated[1], f"and translate ends with 3 and names the same rule (exit {translated[0]})")
        print(f"  the directory of a package is a link that leads back to itself: exits {[c for c, _, _ in ends]}, translate exit {translated[0]}")
    else:
        print("  a link could not be made here: links that lead to one another not checked")
    unlink_directory(one)
    unlink_directory(two)

    # --- the manifest names another configuration file for a package required by a local path (edited by
    # hand; found by the confirmation review: the file named the build directory, and the package was
    # judged by its stale compilation): outside the supported range, for every command
    project, directory, flag = with_helper("config-file", lambda project: project.parent / "helper", 'path = "../helper"')
    built = lake_build(r, project, f"{TEST}.Proofs")
    if check(built.returncode == 0, f"configFile: the project builds with lake ({text(built.stdout + built.stderr)[-300:]})"):
        elsewhere = (project / ".lake" / "packages" / "zz").as_posix()
        (directory / "alt.toml").write_text(f'buildDir = "{elsewhere}"\n' + (directory / "lakefile.toml").read_text(encoding="utf-8"), encoding="utf-8", newline="\n")
        manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
        for package in manifest["packages"]:
            if package["name"] == "helper":
                package["configFile"] = "alt.toml"
        (project / "lake-manifest.json").write_text(json.dumps(manifest, indent=1), encoding="utf-8", newline="\n")
        ends, translated = every_command(project, "lake-manifest.json")
        check(all(code == 4 and cause == "lakefileNotToml" and not established for code, cause, established in ends),
              f"a package required by a local path for which the manifest names another configuration file: verify, check and instruct end with 4 and the cause lakefileNotToml ({[(c, k) for c, k, _ in ends]})")
        check(translated[0] == 4 and "lakefileNotToml" in translated[1] and "TRANSLATION SUCCEEDED" not in translated[1], f"and translate ends with 4 and names the same rule (exit {translated[0]})")
        print(f"  the manifest names another configuration file for a package: exits {[c for c, _, _ in ends]}, translate exit {translated[0]}")


REWRITER = r"""import os, sys, time
target, stop, first, second = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
texts = [open(first, "rb").read(), open(second, "rb").read()]
n = 0
started = time.time()
while not os.path.exists(stop) and time.time() - started < 120:
    # the whole new content under another name, then moved over the file: the file never has a third content
    # (a file that is truncated and written in place is empty or half written for a moment, and a run that
    # reads it twice in that moment takes that content as the content of the start)
    try:
        with open(target + ".new", "wb") as f:
            f.write(texts[n % 2])
        os.replace(target + ".new", target)
    except OSError:
        pass
    n += 1
    time.sleep(0.002)
"""


def check_edited(r, made):
    """Inputs that are edited while a run is going on: the run verifies the content of the start of the run, or
    it is not established. What the cases show is finite: in the runs made here no run was established on a
    content that the sources never had at one moment. (That a mixture is never taken rests on the copy of
    the sources, which compares bytes and what the file system says about every file at two readings; a
    program that also sets the times of a file back is not seen: a stated trust boundary.)"""
    print("inputs that are edited while a run is going on (Dataform artifact, the test system)")
    parent = made.tmp / "edited"
    if parent.exists():
        shutil.rmtree(parent)
    project = made.project("dataform", "edited")
    set_proofs(project, WEAK_PROOF, ITEM % "")
    requirements = project / "Shop" / "PipelineTest" / "Requirements.lean"
    contents = {}
    for name, statement in (("strong", "fun _ _ => False"), ("weak", "fun _ _ => True")):
        set_post(project, statement)
        contents[name] = requirements.read_bytes()
    reference = {}
    for name in ("strong", "weak"):
        requirements.write_bytes(contents[name])
        reference[name] = verified(r, project)[:3]
    check(reference["strong"][0] == 1 and reference["weak"][0] == 0 and reference["strong"][1] != reference["weak"][1],
          f"the requirement that cannot be proved is not established, the weaker one is, and they are identified differently (exits {reference['strong'][0]}, {reference['weak'][0]})")

    def run_with_edit(start, then):
        """A run that begins with the requirement `start`; the source is replaced by `then` as soon as the copy of
        the sources of the run is being built. The end of the run."""
        requirements.write_bytes(contents[start])
        before = run_dir(project)
        p = subprocess.Popen(r.command("verify", [*r.pipeline("dataform", project), "--format", "json"]), stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=r.env)
        waited = time.perf_counter()
        # lake has begun to build the copy: the copy was taken
        while p.poll() is None and time.perf_counter() - waited < 120 and not (run_dir(project) != before and (copy_dir(project) / ".lake").exists()):
            time.sleep(0.01)
        edited_while_running = p.poll() is None
        requirements.write_bytes(contents[then])
        out, err = p.communicate()
        r.runs += 1
        try:
            report = json.loads(out)
        except ValueError:
            report = {}
        return (p.returncode, [x.get("statementDigest") for x in report.get("propositions", [])], says_established(out, err)), edited_while_running

    for start, then in (("strong", "weak"), ("weak", "strong")):
        end, while_running = run_with_edit(start, then)
        check(while_running, f"{start} then {then}: the source of the requirement was replaced while the run was going on")
        check(end == reference[start], f"{start} then {then}: the run ends as a run on the content of its start, with that identification ({end[0]} against {reference[start][0]})")
        check((copy_dir(project) / "Shop" / "PipelineTest" / "Requirements.lean").read_bytes() == contents[start], f"{start} then {then}: the copy the run built has the source of the start of the run")
        after = verified(r, project)[:3]
        check(after == reference[then], f"{start} then {then}: the next run ends as a run on the new content ({after[0]} against {reference[then][0]})")
        print(f"  the requirement {start} at the start, replaced by {then} during the run: exit {end[0]} (alone: {reference[start][0]}); the next run: exit {after[0]} (alone: {reference[then][0]})")

    # a program that keeps rewriting an input, with two contents in turn, during the whole run
    script = made.tmp / "rewriter.py"
    script.write_text(REWRITER, encoding="utf-8", newline="\n")
    stash = made.tmp / "edited-stash"
    stash.mkdir(exist_ok=True)
    for name in contents:
        (stash / name).write_bytes(contents[name])
    compiled = {"with the filter": r.real / "dataform" / "compile.json", "without the filter": sql(f"SELECT order_id, customer_id, amount_cents FROM {ORDERS}")(project, made)}
    requirements.write_bytes(contents["weak"])
    moving = made.tmp / "edited-compile.json"
    by_sql = {}
    for name, file in compiled.items():
        shutil.copyfile(file, moving)
        by_sql[name] = verified_with(r, project, moving)
    check(by_sql["with the filter"][0] == 0 and by_sql["without the filter"][0] == 1, f"with the weaker requirement the artifact with the filter is established and the one without is not (exits {by_sql['with the filter'][0]}, {by_sql['without the filter'][0]})")
    # the reference ends of the two requirements were taken with the artifact that has the filter
    shutil.copyfile(compiled["with the filter"], moving)
    for what, target, pair, allowed in (
            ("the source of the requirement", requirements, (stash / "strong", stash / "weak"), [reference["strong"], reference["weak"]]),
            ("the compiled artifact", moving, tuple(compiled.values()), list(by_sql.values()))):
        stop = made.tmp / "rewriter.stop"
        if stop.exists():
            stop.unlink()
        writer = subprocess.Popen([sys.executable, str(script), str(target), str(stop), str(pair[0]), str(pair[1])], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        time.sleep(0.5)
        ends = []
        try:
            for _ in range(3):
                code, out, err = r.run("verify", [*r.pipeline("dataform", project, ["--compiled", moving]), "--format", "json"])
                try:
                    report = json.loads(out)
                except ValueError:
                    report = {}
                end = (code, [x.get("statementDigest") for x in report.get("propositions", [])], says_established(out, err))
                ends.append(f"{code}{' (' + cause_of(out) + ')' if cause_of(out) else ''}")
                check((code == 3 and cause_of(out) == "sourcesChanging" and not end[2]) or end in allowed or (what == "the compiled artifact" and code == 3 and not end[2]),
                      f"{what} rewritten all the time: the run ends as unusable input because the input keeps changing, or as a run on one of the two contents (exit {code}, cause {cause_of(out)!r})")
                check_end_document(out, code, f"{what} rewritten all the time (json)")
        finally:
            stop.write_text("stop", encoding="utf-8")
            writer.wait()
        print(f"  {what} rewritten all the time with two contents in turn: exits {', '.join(ends)}")
        requirements.write_bytes(contents["weak"])
        shutil.copyfile(compiled["with the filter"], moving)
    end = verified_with(r, project, moving)
    check(end == by_sql["with the filter"], "a run afterwards, with nothing rewritten, ends as at first")
    check_two_states(r, made)
    check_lock_wait(r, made)
    check_named_links(r, made)


TWO_STATES = r"""import os, sys, time
directory, stop, stash = sys.argv[1], sys.argv[2], sys.argv[3]
R, P = os.path.join(directory, "Requirements.lean"), os.path.join(directory, "Proofs.lean")
def content(name):
    with open(os.path.join(stash, name), "rb") as f:
        return f.read()
weak, strong, without, with_evidence = content("Rw"), content("Rs"), content("Pa"), content("Pb")
def put(path, data, n):
    # every write ends with a comment that numbers it, so that the pair a copy holds tells which moment it is
    while True:
        try:
            with open(path + ".new", "wb") as f:
                f.write(data + b"\n-- write %d\n" % n)
            os.replace(path + ".new", path)
            return
        except OSError:
            time.sleep(0.0005)
started = time.time()
n = 0
# State A: the weak requirement and no evidence. State B: the requirement that cannot be proved and the
# evidence. Both ways the state in between is (requirement that cannot be proved, no evidence): the pair
# (weak requirement, evidence), the only one that would be established, never exists at one moment.
while not os.path.exists(stop) and time.time() - started < 900:
    n += 1; put(R, strong, n); put(P, with_evidence, n); time.sleep(0.004)
    n += 1; put(P, without, n); put(R, weak, n); time.sleep(0.004)
"""


WRITE_NUMBER = re.compile(rb"\n-- write (\d+)\n\Z")


def two_states_moment(pair, contents):
    """Which moment of the writer of `TWO_STATES` the pair (Requirements.lean, Proofs.lean) of a copy is, or
    None if it is none (`contents`: the bytes of Rw, Rs, Pa and Pb by name, without the number). With n the number of a write, the writer passes, in turn, through: A (weak, no
    evidence; both numbered n, n even), the state in between (cannot be proved, no evidence; the requirement
    numbered n odd and the proofs n - 1), B (cannot be proved, evidence; both n, n odd), the state in between
    again (the requirement n, the proofs n + 1), and A (both n + 1). A pair of other numbers is a mixture of
    two moments, also when its contents are those of a moment."""
    if pair is None:
        return None
    parts = []
    for data in pair:
        m = WRITE_NUMBER.search(data)
        if not m:
            return None
        parts.append((data[:m.start()], int(m.group(1))))
    (r, nr), (p, np_) = parts
    kind = (next((k for k in ("Rw", "Rs") if contents[k] == r), None), next((k for k in ("Pa", "Pb") if contents[k] == p), None))
    if kind == ("Rw", "Pa") and nr == np_ and nr % 2 == 0:
        return "A"
    if kind == ("Rs", "Pb") and nr == np_ and nr % 2 == 1:
        return "B"
    if kind == ("Rs", "Pa") and nr % 2 == 1 and np_ in (nr - 1, nr + 1):
        return "between"
    return None


def two_states_copied(pair):
    """For a message: the number of each write a copy holds (None: the file has no number or is missing)."""
    return [m.group(1).decode() if m else None for m in (WRITE_NUMBER.search(d) for d in (pair or (b"", b"")))]


def check_two_states(r, made):
    """Two sources that a program keeps replacing between two states, neither of which is established, such
    that reading one file early and the other late could give a pair that would be established (found by the
    independent review of the first version of the copy of the sources: 2 of 30 runs ended with 0 on a copy
    that mixed the two states, because a file that was replaced and replaced back between the two readings
    of the copy has the same bytes at both). A large file that sorts between the two widens the time between
    their readings. No run may end with 0, and a copy that a run built must be the content of one moment the
    writer passes through: A, B, or the state in between (`two_states_moment`; every write is numbered, so
    that a mixture of two moments is told apart also when its contents are those of a moment). The writer is
    seldom slow enough for a run to copy at all; the state in between is copied when it stops between its
    two writes (seen in 2 of 20 runs on a Linux runner, before the writes were numbered)."""
    parent = made.tmp / "two-states"
    if parent.exists():
        remove_tree(parent)
    project = made.project("dataform", "two-states")
    directory = project / "Shop" / "PipelineTest"
    stash = made.tmp / "two-states-stash"
    stash.mkdir(exist_ok=True)
    set_post(project, "fun _ _ => True")
    set_proofs(project, WEAK_PROOF, "[]")
    (stash / "Rw").write_bytes((directory / "Requirements.lean").read_bytes())
    (stash / "Pa").write_bytes((directory / "Proofs.lean").read_bytes())
    state_a = verified(r, project)
    set_post(project, "fun _ _ => False")
    set_proofs(project, WEAK_PROOF, ITEM % "")
    (stash / "Rs").write_bytes((directory / "Requirements.lean").read_bytes())
    (stash / "Pb").write_bytes((directory / "Proofs.lean").read_bytes())
    state_b = verified(r, project)
    check(state_a[0] == 1 and state_b[0] == 1 and not state_a[2] and not state_b[2], f"neither of the two states is established (exits {state_a[0]}, {state_b[0]})")
    # the pair that never exists would be: the premise of the case
    (directory / "Requirements.lean").write_bytes((stash / "Rw").read_bytes())
    mixed = verified(r, project)
    check(mixed[0] == 0 and mixed[2], f"the weak requirement with the evidence, a pair the writer never leaves, would be established (exit {mixed[0]})")
    (directory / "Q.bin").write_bytes(os.urandom(32 << 20))
    script = made.tmp / "two-states.py"
    script.write_text(TWO_STATES, encoding="utf-8", newline="\n")
    stop = made.tmp / "two-states.stop"
    if stop.exists():
        stop.unlink()
    writer = subprocess.Popen([sys.executable, str(script), str(directory), str(stop), str(stash)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    time.sleep(0.5)
    ends = {}
    copied = {}
    try:
        for _ in range(20):
            code, out, err = r.run("verify", [*r.pipeline("dataform", project), "--format", "json"])
            cause = cause_of(out)
            check(code != 0 and not says_established(out, err), f"two sources replaced between two states all the time: the run is not established (exit {code}, cause {cause!r})")
            if not (code == 3 and cause in ("sourcesChanging", "sourcesNotCopied")):
                # the run built a copy: it is the content of one moment
                copy = copy_dir(project) / "Shop" / "PipelineTest"
                try:
                    pair = ((copy / "Requirements.lean").read_bytes(), (copy / "Proofs.lean").read_bytes())
                except OSError:
                    pair = None
                moment = two_states_moment(pair, {name: (stash / name).read_bytes() for name in ("Rw", "Rs", "Pa", "Pb")})
                check(moment is not None, f"two sources replaced between two states all the time: the copy the run built is the content of one moment of the writer (exit {code}, cause {cause!r}, copied: {two_states_copied(pair)})")
                copied[moment or "no moment"] = copied.get(moment or "no moment", 0) + 1
            key = f"{code}{' (' + cause + ')' if cause else ''}"
            ends[key] = ends.get(key, 0) + 1
    finally:
        stop.write_text("stop", encoding="utf-8")
        writer.wait()
    check(writer.returncode == 0, "the program that replaced the two sources ran to its end")
    print(f"  two sources replaced between two states all the time, 20 runs: {', '.join(f'{n} x exit {k}' for k, n in sorted(ends.items()))}"
          f"{'; copies built: ' + ', '.join(f'{n} x {k}' for k, n in sorted(copied.items())) if copied else ''}")
    (directory / "Q.bin").unlink()
    for leftover in directory.glob("*.new"):
        leftover.unlink()
    (directory / "Requirements.lean").write_bytes((stash / "Rs").read_bytes())
    (directory / "Proofs.lean").write_bytes((stash / "Pb").read_bytes())
    after = verified(r, project)
    check(after[:3] == state_b[:3], f"a run afterwards, with nothing replaced, ends as the state the sources are in (exit {after[0]})")


def check_lock_wait(r, made):
    """A run that waits for the lock of the build area while another run of the project is going on, and
    during whose wait the compiled artifact and the proofs are both replaced, once: the waiting run judges
    the new artifact with the new proofs. (Found by the confirmation review: the artifact was read before the
    lock was waited for and the sources after it, so the waiting run was established with the new proofs
    against the old artifact, a pair that never existed.) Needs no race: only the wait."""
    parent = made.tmp / "lock-wait"
    if parent.exists():
        remove_tree(parent)
    project = made.project("dataform", "lock-wait")
    set_post(project, "fun _ _ => True")
    proofs = proofs_file(project)
    set_proofs(project, WEAK_PROOF, "[]")
    without_evidence = proofs.read_bytes()
    set_proofs(project, WEAK_PROOF, ITEM % "")
    with_evidence = proofs.read_bytes()
    with_filter = (r.real / "dataform" / "compile.json").read_bytes()
    without_filter = sql(f"SELECT order_id, customer_id, amount_cents FROM {ORDERS}")(project, made).read_bytes()
    moving = made.tmp / "lock-wait-compile.json"

    def put(path, data):
        new = Path(str(path) + ".new")
        new.write_bytes(data)
        os.replace(new, path)

    alone = {}
    for name, (artifact, evidence) in {"old": (with_filter, without_evidence), "new": (without_filter, with_evidence), "mixture": (with_filter, with_evidence)}.items():
        put(moving, artifact)
        put(proofs, evidence)
        alone[name] = verified_with(r, project, moving)
    check(alone["old"][0] == 1 and alone["new"][0] == 1 and alone["mixture"][0] == 0,
          f"neither the old state (artifact with the filter, no evidence) nor the new one (artifact without the filter, evidence) is established, and the old artifact with the new proofs would be (exits {alone['old'][0]}, {alone['new'][0]}, {alone['mixture'][0]})")
    put(moving, with_filter)
    put(proofs, without_evidence)
    time.sleep(0.2)
    command = r.command("verify", [*r.pipeline("dataform", project, ["--compiled", moving]), "--format", "json"])
    before = run_dir(project)
    first = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=r.env)
    waited = time.perf_counter()
    # the first run has the lock and builds its copy
    while first.poll() is None and time.perf_counter() - waited < 120 and not (run_dir(project) != before and (copy_dir(project) / ".lake").exists()):
        time.sleep(0.01)
    second = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=r.env)
    # the second run says that it waits (its first line), and only then are both inputs replaced
    said = text(second.stderr.readline())
    first_running = first.poll() is None
    put(moving, without_filter)
    put(proofs, with_evidence)
    out_first, err_first = first.communicate()
    out, err = second.communicate()
    r.runs += 2
    try:
        report = json.loads(out)
    except ValueError:
        report = {}
    end = (second.returncode, [x.get("statementDigest") for x in report.get("propositions", [])], says_established(out, err))
    check("waiting" in said and first_running, f"the second run waited for the lock while the first was going on ({said.strip()[:80]!r})")
    check(first.returncode == alone["old"][0] and not says_established(out_first, err_first), f"the first run ends as a run on the old state (exit {first.returncode})")
    check(second.returncode != 0 and not end[2], f"the run that waited is not established on the old artifact with the new proofs (exit {second.returncode}, cause {cause_of(out)!r})")
    check(end == alone["new"], f"it ends as a run on the new state, with that identification (exit {second.returncode} against {alone['new'][0]})")
    named = json.dumps(report)
    check(hashlib.sha256(without_filter).hexdigest() in named and hashlib.sha256(with_filter).hexdigest() not in named, "its report names the new artifact and not the old one")
    check((copy_dir(project) / "Shop" / "PipelineTest" / "Proofs.lean").read_bytes() == with_evidence, "and the copy it built has the new proofs")
    print(f"  both inputs replaced while a run waited for the lock: the first run exit {first.returncode}, the run that waited exit {second.returncode} (the new state alone: {alone['new'][0]}; the old artifact with the new proofs alone: {alone['mixture'][0]})")


FLIPPER = r"""import os, sys, time
link, a, b, stop = sys.argv[1:5]
form = sys.argv[5] if len(sys.argv) > 5 else ""
flips = 0
if os.name == "nt":
    # the junction is pointed elsewhere in place (the reparse data of the open link is set again)
    import ctypes, ctypes.wintypes as w, _winapi
    k = ctypes.WinDLL("kernel32", use_last_error=True)
    k.CreateFileW.restype = w.HANDLE
    k.CreateFileW.argtypes = [w.LPCWSTR, w.DWORD, w.DWORD, ctypes.c_void_p, w.DWORD, w.DWORD, w.HANDLE]
    k.DeviceIoControl.argtypes = [w.HANDLE, w.DWORD, ctypes.c_void_p, w.DWORD, ctypes.c_void_p, w.DWORD, ctypes.POINTER(w.DWORD), ctypes.c_void_p]
    k.CloseHandle.argtypes = [w.HANDLE]
    def opened(path, access):
        h = k.CreateFileW(path, access, 7, None, 3, 0x02000000 | 0x00200000, None)
        if h is None or h == w.HANDLE(-1).value:
            raise OSError(ctypes.get_last_error(), path)
        return h
    def data_of(target):
        probe = link + ".probe"
        _winapi.CreateJunction(target, probe)
        h = opened(probe, 0x80000000)
        buffer = ctypes.create_string_buffer(16384)
        n = w.DWORD()
        ok = k.DeviceIoControl(h, 0x900A8, None, 0, buffer, 16384, ctypes.byref(n), None)
        k.CloseHandle(h)
        os.rmdir(probe)
        if not ok:
            raise OSError(ctypes.get_last_error())
        return buffer.raw[:n.value]
    def volume_data_of(target):
        # the reparse data of a junction whose target is written with the name of the volume, as a
        # mounted folder has it: \??\Volume{...}\rest
        import struct
        target = os.path.abspath(target)
        volume = ctypes.create_unicode_buffer(64)
        if not k.GetVolumeNameForVolumeMountPointW(target[:3], volume, 64):
            raise OSError(ctypes.get_last_error())
        substitute = ("\\??\\" + volume.value[4:] + target[3:]).encode("utf-16-le")
        printed = target.encode("utf-16-le")
        body = struct.pack("<HHHH", 0, len(substitute), len(substitute) + 2, len(printed)) + substitute + b"\0\0" + printed + b"\0\0"
        return struct.pack("<IHH", 0xA0000003, len(body), 0) + body
    if form.startswith("volume"):
        data_of = volume_data_of
    if form == "volume-once":
        # only: make the link, pointing at a
        os.mkdir(link)
        h = opened(link, 0x40000000 | 0x80000000)
        n = w.DWORD()
        ok = k.DeviceIoControl(h, 0x900A4, data_of(a), len(data_of(a)), None, 0, ctypes.byref(n), None)
        k.CloseHandle(h)
        sys.exit(0 if ok else 1)
    data = [data_of(b), data_of(a)]
    h = opened(link, 0x40000000 | 0x80000000)
    n = w.DWORD()
    start = time.time()
    while not os.path.exists(stop) and time.time() - start < 600:
        for d in data:
            if not k.DeviceIoControl(h, 0x900A4, d, len(d), None, 0, ctypes.byref(n), None):
                raise OSError(ctypes.get_last_error())
            time.sleep(0.003)
        flips += 1
    k.CloseHandle(h)
else:
    # the symbolic link is exchanged for another one by a rename
    start = time.time()
    while not os.path.exists(stop) and time.time() - start < 600:
        for target in (b, a):
            os.symlink(target, link + ".next", target_is_directory=True)
            os.replace(link + ".next", link)
            time.sleep(0.003)
        flips += 1
with open(stop + ".flips", "w") as f:
    f.write(str(flips))
"""


def check_named_links(r, made):
    """Links at or above the paths the caller names (`--project`, `--compiled`): they are followed, and the
    way through them must be the same for every named path and for the whole reading. (Found by the second
    confirmation review: the project directory was resolved before the lock was waited for and the artifact
    path after it, and every artifact option was resolved on its own; with a link that was pointed
    elsewhere, runs were established on the proofs of one directory and the artifact of another.)
    Two directories, A and B, neither of which is established; the proofs of A with the artifact of B
    would be. First, without a race: a run that waits for the lock while the link is pointed from A to B,
    once. Then a bounded number of runs against a program that keeps pointing the link at A and B in turn
    (a junction pointed elsewhere in place on Windows, a symbolic link exchanged by a rename elsewhere):
    what the runs made here show is finite."""
    for name in ("link-a", "link-b", "link-cur"):
        if os.path.lexists(made.tmp / name):
            if name == "link-cur":
                unlink_directory(made.tmp / name)
            else:
                remove_tree(made.tmp / name)
    a, b = made.project("dataform", "link-a"), made.project("dataform", "link-b")
    with_filter = (r.real / "dataform" / "compile.json").read_bytes()
    without_filter = sql(f"SELECT order_id, customer_id, amount_cents FROM {ORDERS}")(a, made).read_bytes()
    for project, evidence, artifact in ((a, ITEM % "", without_filter), (b, "[]", with_filter)):
        set_post(project, "fun _ _ => True")
        set_proofs(project, WEAK_PROOF, evidence)
        (project / "art").mkdir(exist_ok=True)
        (project / "art" / "compile.json").write_bytes(artifact)
    link = made.tmp / "link-cur"

    def point(target):
        if os.path.lexists(link):
            unlink_directory(link)
        return link_directory(link, target)

    def args(project, artifact_of):
        return [*r.pipeline("dataform", project, ["--compiled", artifact_of / "art" / "compile.json"]), "--format", "json"]

    def end_of(code, out, err):
        try:
            report = json.loads(out)
        except ValueError:
            report = {}
        return (code, [x.get("statementDigest") for x in report.get("propositions", [])], says_established(out, err))

    if not point(a):
        print("  links at the named paths: SKIPPED: this system did not let the script make the link")
        return
    alone = {}
    for name, target in (("A", a), ("B", b)):
        point(target)
        alone[name] = end_of(*r.run("verify", args(link, link)))
    mixture = end_of(*r.run("verify", args(a, b)))
    check(alone["A"][0] == 1 and alone["B"][0] == 1 and mixture[0] == 0, f"through the link neither directory is established, and the proofs of A with the artifact of B, named directly, would be (exits {alone['A'][0]}, {alone['B'][0]}, {mixture[0]})")
    # --- the link pointed elsewhere once, while a run waits for the lock
    point(a)
    time.sleep(0.2)
    command = r.command("verify", args(link, link))
    before = run_dir(a)
    first = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=r.env)
    waited = time.perf_counter()
    while first.poll() is None and time.perf_counter() - waited < 120 and not (run_dir(a) != before and (copy_dir(a) / ".lake").exists()):
        time.sleep(0.01)
    second = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=r.env)
    said = text(second.stderr.readline())
    first_running = first.poll() is None
    point(b)
    out_first, err_first = first.communicate()
    out, err = second.communicate()
    r.runs += 2
    check("waiting" in said and first_running, f"link switched once: the second run waited for the lock while the first was going on ({said.strip()[:80]!r})")
    check(first.returncode != 0 and not says_established(out_first, err_first), f"link switched once: the first run, which had begun on A, is not established (exit {first.returncode})")
    check(second.returncode == 3 and cause_of(out) == "sourcesChanging" and not says_established(out, err),
          f"link switched once: the run that waited ends as unusable input with the cause sourcesChanging — its project path leads elsewhere now (exit {second.returncode}, cause {cause_of(out)!r})")
    check_end_document(out, second.returncode, "link switched while a run waited (json)")
    after = end_of(*r.run("verify", args(link, link)))
    check(after == alone["B"], f"link switched once: a run afterwards ends as a run on B (exit {after[0]})")
    print(f"  the link of --project and --compiled pointed from A to B while a run waited for the lock: the first run exit {first.returncode}, the run that waited exit {second.returncode} ({cause_of(out)}); a run afterwards: {after[0]}")
    # --- the link pointed at A and B in turn, all the time
    point(a)
    script = made.tmp / "flipper.py"
    script.write_text(FLIPPER, encoding="utf-8", newline="\n")
    stop = made.tmp / "flipper.stop"
    for old in (stop, Path(str(stop) + ".flips")):
        if old.exists():
            old.unlink()
    flipper = subprocess.Popen([sys.executable, str(script), str(link), str(a), str(b), str(stop)], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    time.sleep(1.0)
    ends = {}
    alive = flipper.poll() is None
    try:
        for _ in range(10):
            code, out, err = r.run("verify", args(link, link))
            end = end_of(code, out, err)
            ends[(code, cause_of(out))] = ends.get((code, cause_of(out)), 0) + 1
            check(code != 0 and not end[2], f"link pointed at A and B in turn: no run is established (exit {code}, cause {cause_of(out)!r})")
            check((code == 3 and not end[2]) or end in (alone["A"], alone["B"]), f"link pointed at A and B in turn: the run ends as unusable input or as a run on one of the two directories (exit {code}, cause {cause_of(out)!r})")
    finally:
        alive = alive and flipper.poll() is None
        stop.write_text("stop", encoding="utf-8")
        said = text(flipper.communicate()[1])
    flips = Path(str(stop) + ".flips")
    count = int(flips.read_text()) if flips.exists() else 0
    check(alive and count > 0, f"the program that points the link elsewhere ran during the runs ({count} double switches; {said.strip()[-200:]!r})")
    point(b)
    after = end_of(*r.run("verify", args(link, link)))
    check(after == alone["B"], f"link pointed at A and B in turn: a run afterwards, with the link at rest, ends as a run on B (exit {after[0]})")
    unlink_directory(link)
    # --- Windows: a junction whose target is written with the name of the volume (the form of a mounted
    # folder). The way through it is taken like any other (until the third confirmation review the way
    # could not be taken, which compared equal to itself, and nothing was watched)
    if os.name == "nt":
        made_link = subprocess.run([sys.executable, str(script), str(link), str(a), str(b), str(stop), "volume-once"], capture_output=True).returncode == 0
        if not made_link:
            print("  a junction with a volume-name target: SKIPPED: this system did not let the script make it")
        else:
            at_rest = end_of(*r.run("verify", args(link, link)))
            check(at_rest == alone["A"], f"a junction whose target is written with a volume name is followed: the run ends as a run on A (exit {at_rest[0]})")
            for old in (stop, Path(str(stop) + ".flips")):
                if old.exists():
                    old.unlink()
            flipper = subprocess.Popen([sys.executable, str(script), str(link), str(a), str(b), str(stop), "volume"], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
            time.sleep(1.0)
            volume_ends = {}
            try:
                for _ in range(6):
                    code, out, err = r.run("verify", args(link, link))
                    end = end_of(code, out, err)
                    volume_ends[(code, cause_of(out))] = volume_ends.get((code, cause_of(out)), 0) + 1
                    check(code != 0 and not end[2] and ((code == 3) or end in (alone["A"], alone["B"])), f"volume-name junction pointed at A and B in turn: the run is not established and ends as unusable input or as a run on one directory (exit {code}, cause {cause_of(out)!r})")
            finally:
                alive_volume = flipper.poll() is None
                stop.write_text("stop", encoding="utf-8")
                said = text(flipper.communicate()[1])
            check(alive_volume, f"the program that points the volume-name junction elsewhere ran during the runs ({said.strip()[-200:]!r})")
            os.rmdir(link)
            print(f"  a junction with a volume-name target: at rest exit {at_rest[0]} (A alone: {alone['A'][0]}); pointed at A and B in turn, 6 runs: {', '.join(f'{n} x exit {c}' + (f' ({k})' if k else '') for (c, k), n in sorted(volume_ends.items(), key=str))}")
    print(f"  the link pointed at A and B in turn all the time ({count} double switches), 10 runs: {', '.join(f'{n} x exit {c}' + (f' ({k})' if k else '') for (c, k), n in sorted(ends.items(), key=str))}")


def verified_with(r, project, compiled):
    """Exit code, identifications of the statements and whether anything says established, for a compile result."""
    code, out, err = r.run("verify", [*r.pipeline("dataform", project, ["--compiled", compiled]), "--format", "json"])
    try:
        report = json.loads(out)
    except ValueError:
        report = {}
    return code, [x.get("statementDigest") for x in report.get("propositions", [])], says_established(out, err)


SLEEPER = r"""import os, sys, time
with open(sys.argv[1], "w") as f:
    f.write(str(os.getpid()))
time.sleep(150)
"""


def descendants(pid):
    """The processes started by `pid`, directly or not, that are running now: process id and command name."""
    listed = subprocess.run(["ps", "-eo", "pid=,ppid=,comm="], capture_output=True, text=True).stdout.splitlines()
    children = {}
    for line in listed:
        parts = line.split(None, 2)
        if len(parts) >= 2 and parts[0].isdigit() and parts[1].isdigit():
            children.setdefault(int(parts[1]), []).append((int(parts[0]), parts[2] if len(parts) > 2 else ""))
    found, queue = [], [pid]
    while queue:
        for child in children.get(queue.pop(), []):
            found.append(child)
            queue.append(child[0])
    return found


def running(pid):
    """Whether the process is running (an ended process that was not waited for is not)."""
    state = subprocess.run(["ps", "-o", "stat=", "-p", str(pid)], capture_output=True, text=True).stdout.strip()
    return bool(state) and not state.startswith("Z")


def check_signals(r, made):
    """Linux and macOS: the programs a run started are gone when the run is ended by a signal or by the time
    limit — lake, the compilers, and a program a proof file started that stays in the process group."""
    print("a run ended by a signal or by the time limit: the programs it started (Linux and macOS; Dataform artifact, the test system)")
    if os.name == "nt":
        print("  SKIPPED: on Windows a job object ends the started programs with the run; the process groups and the signal handlers are code for Linux and macOS")
        return
    import signal
    parent = made.tmp / "signals"
    if parent.exists():
        shutil.rmtree(parent)
    project = made.project("dataform", "signals")
    honest = verified(r, project)
    check(honest[0] == 0, f"the project is established before anything is ended (exit {honest[0]})")
    script = made.tmp / "sleeper.py"
    script.write_text(SLEEPER, encoding="utf-8", newline="\n")
    kept = proofs_file(project).read_text(encoding="utf-8")

    def waiting_proofs(marker):
        # the build of the proof file starts a program that stays in the process group of lake, and then waits
        line = ("\n#eval (do let _ ← IO.Process.spawn {cmd := " + json.dumps(sys.executable) + ", args := #[" + json.dumps(str(script)) + ", " + json.dumps(str(marker))
                + "], stdin := .null, stdout := .null, stderr := .null}; IO.sleep 150000 : IO Unit)\n")
        proofs_file(project).write_text(kept + line, encoding="utf-8", newline="\n")

    def ended_run(name, more, send):
        marker = made.tmp / f"signals-{name}.pid"
        if marker.exists():
            marker.unlink()
        waiting_proofs(marker)
        p = subprocess.Popen(r.command("verify", [*r.pipeline("dataform", project), "--format", "json", *more]), stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=r.env)
        r.runs += 1
        waited = time.perf_counter()
        while p.poll() is None and not (marker.exists() and marker.read_text(encoding="utf-8").strip().isdigit()) and time.perf_counter() - waited < 120:
            time.sleep(0.05)
        if not check(p.poll() is None and marker.exists(), f"{name}: the build of the proof file started its program and waits (the run {'has ended' if p.poll() is not None else 'is going on'})"):
            p.kill()
            p.communicate()
            return
        time.sleep(0.5)
        started = descendants(p.pid)
        sleeper = int(marker.read_text(encoding="utf-8").strip())
        names = sorted({os.path.basename(command) for _, command in started})
        check(any(pid == sleeper for pid, _ in started) and any("lake" in n for n in names) and any(n.startswith("lean") for n in names),
              f"{name}: the run has started lake, a compiler and, through the proof file, the program that stays in the group ({', '.join(names)})")
        check(os.getpgid(sleeper) != os.getpgid(p.pid), f"{name}: the started programs are in a process group that is not the one of the command line")
        if send is not None:
            os.kill(p.pid, send)
        try:
            out, err = p.communicate(timeout=60)
        except subprocess.TimeoutExpired:
            p.kill()
            out, err = p.communicate()
            check(False, f"{name}: the run ends within 60 s")
        waited = time.perf_counter()
        while any(running(pid) for pid, _ in started) and time.perf_counter() - waited < 10:
            time.sleep(0.1)
        left = [f"{pid} {command}" for pid, command in started if running(pid)]
        check(not left, f"{name}: none of the {len(started)} programs the run had started is running afterwards (left: {', '.join(left)})")
        for line in left:
            try:
                os.kill(int(line.split()[0]), 9)
            except OSError:
                pass
        expected = 128 + send if send is not None else 5
        check(p.returncode == expected and not says_established(out, err), f"{name}: the run ends with {expected} and nothing says established (exit {p.returncode})")
        print(f"  {name}: exit {p.returncode}; {len(started)} started programs ({', '.join(names)}), {len(left)} left running")

    for name, send in (("SIGINT", signal.SIGINT), ("SIGTERM", signal.SIGTERM), ("SIGQUIT", signal.SIGQUIT), ("SIGHUP", signal.SIGHUP)):
        ended_run(name, [], int(send))
    ended_run("the time limit", ["--time-limit", "25"], None)
    # a signal at other moments of a run that has nothing to wait for
    proofs_file(project).write_text(kept, encoding="utf-8", newline="\n")
    for delay in (0.3, 1.0, 2.5, 5.0):
        p = subprocess.Popen(r.command("verify", [*r.pipeline("dataform", project), "--format", "json"]), stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=r.env)
        r.runs += 1
        time.sleep(delay)
        started = descendants(p.pid)
        ended = p.poll() is not None
        if not ended:
            os.kill(p.pid, signal.SIGTERM)
        out, err = p.communicate()
        waited = time.perf_counter()
        while any(running(pid) for pid, _ in started) and time.perf_counter() - waited < 10:
            time.sleep(0.1)
        left = [f"{pid} {command}" for pid, command in started if running(pid)]
        check(not left, f"SIGTERM after {delay} s: none of the {len(started)} programs the run had started is running afterwards (left: {', '.join(left)})")
        check(ended or (p.returncode in (143, 0, 1, 3, 5) and (p.returncode == 0 or not says_established(out, err))), f"SIGTERM after {delay} s: the run ends as ended by the signal, or had ended (exit {p.returncode})")
        print(f"  SIGTERM after {delay} s{' (the run had ended already)' if ended else ''}: exit {p.returncode}; {len(started)} started programs, {len(left)} left running")
    end = verified(r, project)
    check(end[:3] == honest[:3], f"a run afterwards ends as at first (exit {end[0]})")


def check_output_places(r, made):
    """Outputs inside the project: allowed, and no source of the project is lost."""
    print("output directories inside the project, and places the run reads under another spelling")
    project = made.project("dataform", "output-places")
    pipeline = r.pipeline("dataform", project)
    mine = b"-- written by a person\n"
    # a report inside the project, written and written again
    reports = project / "reports"
    for again in ("the first run", "a second run"):
        code, _, err = r.run("verify", [*pipeline, "--out", reports])
        check(code == 0 and text(printed(reports / "flowtract-verify-report.txt")).startswith(ESTABLISHED), f"{again} writes its report into a directory inside the project (exit {code}: {text(err)[:200]})")
    # a file of a person with the name of an output: refused before anything is built, also with the option
    shop = project / "Shop"
    for file, operation, args in (
            (shop / "flowtract-verify-report.txt", "verify", pipeline),
            (shop / "Goals.lean", "instruct", ["--task", "prove", *pipeline])):
        kept = file.read_bytes() if file.is_file() else None
        file.write_bytes(mine)
        present = sorted(f.name for f in shop.iterdir())
        code, out, err = r.run(operation, [*args, "--out", shop, "--overwrite", "yes"])
        check(code == 3 and file.read_bytes() == mine and sorted(f.name for f in shop.iterdir()) == present,
              f"{operation}: {file.name} of a person among the sources is not replaced with --overwrite yes, and nothing else is written (exit {code}: {text(err)[:200]})")
        if kept is None:
            file.unlink()
        else:
            file.write_bytes(kept)
    # a generated file that a person changed is a source like any other
    goals = shop / "PipelineTest" / "Goals.lean"
    generated = goals.read_bytes()
    changed = generated + b"-- a line of a person\n"
    goals.write_bytes(changed)
    code, _, err = r.run("instruct", ["--task", "prove", *pipeline, "--out", goals.parent, "--overwrite", "yes"])
    check(code == 3 and goals.read_bytes() == changed and "remove or rename" in text(err), f"a generated file among the sources that a person changed is not replaced with --overwrite yes (exit {code}: {text(err)[:300]})")
    goals.write_bytes(generated)
    # a place where no file can be made is the mistake of the caller, found before anything is built
    places = [shop / "Requirements.lean" / "x", shop / "Requirements.lean", project / ".LAKE" / "x", project / ".git" / "x"]
    if os.name == "nt":
        places.append(shop / "Requirements.lean:x")
    had = sorted(f.name for f in project.iterdir())
    for place in places:
        for operation, args in (("verify", pipeline), ("instruct", ["--task", "prove", *pipeline])):
            start = time.perf_counter()
            code, _, err = r.run(operation, [*args, "--out", place])
            check(code == 3 and sorted(f.name for f in project.iterdir()) == had, f"{operation} --out {place.relative_to(project)}: unusable input (exit {code}, {time.perf_counter() - start:.1f} s: {text(err)[:200]})")
    # the same file by another way: a link to the directory, another letter case, the short name
    report = shop / "flowtract-verify-report.txt"
    report.write_bytes(mine)
    spellings = []
    link = made.tmp / "link-to-shop"
    if link_directory(link, shop):
        spellings.append(("a link", link, link.parent / "link-to-lake"))
        link_directory(link.parent / "link-to-lake", project / ".flowtract")
    if (project / "SHOP").is_dir():
        spellings.append(("another letter case", project / "SHOP", project / ".FLOWTRACT"))
    if os.name == "nt":
        import ctypes
        room = ctypes.create_unicode_buffer(1024)
        if ctypes.windll.kernel32.GetShortPathNameW(str(project), room, 1024) and room.value.lower() != str(project).lower():
            spellings.append(("the short name", Path(room.value) / "Shop", Path(room.value) / ".flowtract"))
    for what, sources, read in spellings:
        code, _, err = r.run("verify", [*pipeline, "--out", sources, "--overwrite", "yes"])
        check(code == 3 and report.read_bytes() == mine, f"{what}: a source of the project is recognised (exit {code}: {text(err)[:200]})")
        code, _, err = r.run("verify", [*pipeline, "--out", read / "new"])
        check(code == 3 and not (project / ".flowtract" / "new").exists(), f"{what}: a place the run reads is recognised (exit {code}: {text(err)[:200]})")
    report.unlink()
    print(f"  spellings tried: {', '.join(s[0] for s in spellings)}")


def check_memory(r, made):
    """A compiler that reaches the memory limit while the proofs are built."""
    print("a build that needs more memory than the limit (one line of the proof file builds a long list while it is elaborated)")
    parent = made.tmp / "memory"
    if parent.exists():
        shutil.rmtree(parent)
    project = made.project("dataform", "memory")
    with open(proofs_file(project), "a", encoding="utf-8", newline="\n") as f:
        f.write("\n#eval (List.replicate 90000000 (0 : Nat)).length\n")
    code, out, err = r.run("verify", [*r.pipeline("dataform", project), "--format", "json", "--memory-limit", "1024"])
    check_end_document(out, code, "memory limit (json)")
    try:
        reason = (json.loads(out).get("reason") or {}).get("code")
    except ValueError:
        reason = None
    if os.name == "nt" or sys.platform.startswith("linux"):
        check(code == 5 and reason == "memoryLimit" and not says_established(out, err), f"with a memory limit of 1024 megabytes the run ends with 5 and the reason memoryLimit (exit {code}, {reason!r}: {text(err)[:300]})")
    else:
        check(code in (0, 5), f"with a memory limit of 1024 megabytes the run ends with 0 where no memory limit is applied, or with 5 (exit {code})")
    print(f"  --memory-limit 1024: exit {code}, reason {reason}" + ("" if os.name == "nt" or sys.platform.startswith("linux") else " (no memory limit is applied on this system; nothing is asserted about which)"))
    # a build that fails and speaks of memory, without a limit that was seen to be reached: 3, and a guess
    project = made.project("dataform", "memory-words")
    with open(proofs_file(project), "a", encoding="utf-8", newline="\n") as f:
        f.write('\n#eval (throw (IO.userError "out of memory") : IO Unit)\n')
    code, out, err = r.run("verify", [*r.pipeline("dataform", project), "--format", "json"])
    said = text(out)
    check(code == 3 and "projectDoesNotBuild" in said and "A guess" in said, f"a failed build whose output only speaks of memory ends with 3 and says that memory is a guess (exit {code}: {said[:300]})")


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
    # not installed: an elan without toolchains
    env["ELAN_HOME"] = str(made.tmp / "elan-without-toolchains")
    Path(env["ELAN_HOME"]).mkdir()
    pipeline = r.pipeline("dataform", project)
    for op, args in (("verify", [*pipeline, "--format", "json"]), ("check", ["--artifact", "requirement", "--project", project, "--format", "json"]),
                     ("instruct", ["--task", "prove", *pipeline, "--format", "json"])):
        p = subprocess.run(r.command(op, args), capture_output=True, env=env)
        r.runs += 1
        r.outputs.append(([str(a) for a in args], p.stdout + p.stderr))
        said = text(p.stdout)
        check(p.returncode == 5 and "elan toolchain install leanprover/lean4:" in said and "is not installed" in said,
              f"{op} without an installed toolchain: ends with 5 and names the command that installs it (it ended with {p.returncode}: {said[:300]} {text(p.stderr)[:300]})")
        check_end_document(p.stdout, p.returncode, f"{op} without an installed toolchain")
    print("  not installed: verify, check and instruct end with 5 and name the command that installs it")


def check_same_content(as_text, report, what):
    """The text report and the JSON report of one input are made from one list of items (theorem
    reports_same_items); printing and the program around it are not proved. Compared: exit code, result of every proposition and of normal execution, conditions
    without a proposition, assumptions per class of use."""
    lines = as_text.splitlines()
    words = {"proved": "PROVED (", "notProved": "NOT PROVED", "counterexample": "COUNTEREXAMPLE ("}
    check(f"Exit code: {report.get('exit')}" in lines, f"{what}: the text report names the exit code of the JSON report")
    rows = [*report.get("propositions", []), report.get("normalExecution") or {}]
    stated = [line.strip() for line in lines if re.match(r"  \S+ \[(post|success)\]: (PROVED|NOT PROVED|COUNTEREXAMPLE)", line)]
    check(len(stated) == len(rows) and all(any(x.startswith(f"{p.get('id')} [{p.get('kind')}]: {words.get(p.get('result'))}") for x in stated) for p in rows),
          f"{what}: the text report states the results of the JSON report, and no other ({stated} / {[(p.get('id'), p.get('kind'), p.get('result')) for p in rows]})")

    def listed(heading):
        at = next((n for n, line in enumerate(lines) if line.startswith(heading)), None)
        if at is None:
            return None
        found = []
        for line in lines[at + 1:]:
            if not line.startswith("  "):
                break
            found.append(line.strip())
        return [] if found == ["(none)"] else [x.removeprefix("- ") for x in found]

    open_conditions = [line for c in report.get("unformalizedConditions", []) for line in (
        f"{c.get('condition')}: {c.get('text')}",
        f"why it is not formalized (the author's words): {c['notFormalizedBecause']}" if c["notFormalizedBecause"] is not None
        else "why it is not formalized: not stated by the author")]
    check(listed("Conditions written in words without a formal proposition") == open_conditions, f"{what}: the text report lists the conditions without a proposition of the JSON report, each with its reason")
    for heading, key in (("Assumptions that need confirmation outside Flowtract", "needingOutsideConfirmation"), ("Assumptions stated and not used", "unusedInThisRun"),
                         ("Assumptions whose use could not be determined", "undetermined")):
        names = [a.get("name") for a in report.get("assumptions", {}).get(key, [])]
        check([x.split(" (tables: ")[0] for x in listed(heading) or []] == names, f"{what}: the text report lists the assumptions of the JSON report under {key}")


DRAFT = """import Flowtract.Spec

/-- A draft: one requirement whose conditions are written in words only. -/
def Shop.systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.valid_orders"
      title := "Valid orders (draft)"
      requirements :=
        [ { id := "D-01"
            title := "Only orders that count are in the table."
            conditions := [ { text := "Cancelled orders are not included." }, { text := "Every amount is positive." } ] } ] } ]
"""


def check_draft(r, made):
    """A draft in words only, before any proof: the project imports nothing but the type of requirement systems."""
    print("a draft without proofs (one module that imports Flowtract.Spec only)")
    project = made.project("dataform", "draft")
    shutil.rmtree(project / "Shop")
    (project / "Shop").mkdir()
    (project / "Shop" / "Draft.lean").write_text(DRAFT, encoding="utf-8", newline="\n")
    (project / "Shop.lean").write_text("import Shop.Draft\n", encoding="utf-8", newline="\n")
    toml = project / "flowtract.toml"
    for old, new in ((f'"{TEST}.systems"', '"Shop.systems"'), (f'["{TEST}.Requirements"]', '["Shop.Draft"]'), ('schemas = "Shop.inputs"\n', "")):
        replace_in(toml, old, new)
    code, out, err = r.run("check", ["--artifact", "requirement", "--project", project])
    check(code == 0 and not says_established(out, err), f"check --artifact requirement ends with 0 on the draft (exit {code}: {text(err)[:400]})")
    start = DRAFT.index("  [ {") + 4
    system = DRAFT[start:DRAFT.rindex("]")].rstrip()
    twice = DRAFT[:start] + system + ",\n    " + system + " ]\n"
    (project / "Shop" / "Draft.lean").write_text(twice, encoding="utf-8", newline="\n")
    for target in ([], ["--target", "flowtract-fixture.mart.valid_orders"]):
        code, out, err = r.run("check", ["--artifact", "requirement", "--project", project, *target])
        said = text(out) + text(err)
        check(code == (3 if target else 1) and "more than one requirement system" in said,
              f"two requirement systems for one target are refused {'with' if target else 'without'} --target (exit {code}: {said[:400]})")
    (project / "Shop" / "Draft.lean").write_text(DRAFT, encoding="utf-8", newline="\n")
    built = subprocess.run(["lake", "build"], cwd=project, capture_output=True, env=r.env)
    if not check(built.returncode == 0, f"the draft builds with lake ({text(built.stdout + built.stderr)[-300:]})"):
        return
    pages = made.tmp / "catalog-draft"
    made_catalog = subprocess.run([str(r.dev), "catalog", "--requirements", str(project), "--out", str(pages), "--generator", str(r.generator)], capture_output=True, env=r.env)
    data = (pages / "catalog.json").read_text(encoding="utf-8") if (pages / "catalog.json").is_file() else ""
    check(made_catalog.returncode == 0 and all(x in data for x in ("D-01", "Cancelled orders are not included.", "Every amount is positive.")),
          f"the catalog shows the draft with its conditions (exit {made_catalog.returncode}: {text(made_catalog.stdout + made_catalog.stderr)[-400:]})")


def check_established(r, made, answers, tmp):
    print("established verification (the test system Shop.PipelineTest)")
    for fw in ("dataform", "dbt"):
        project = made.project(fw, f"established-{fw}")
        code, out, err = r.run("verify", r.pipeline(fw, project))
        check(code == 0, f"{fw}: verify ends with 0 (it ended with {code}: {text(err)[:300]} {text(out)[:300]})")
        check(text(out).startswith(ESTABLISHED), f"{fw}: the report begins with {ESTABLISHED}")
        as_text = text(out)
        code, out, err = r.run("verify", [*r.pipeline(fw, project), "--format", "json"])
        report = report_of(out)
        check(code == 0 and report.get("established") is True and report.get("exit") == 0, f"{fw}: the JSON report says established and exit 0")
        check(str(report.get("message", "")).startswith(ESTABLISHED) and text(err).startswith(ESTABLISHED), f"{fw}: the message of the JSON report and the standard error begin with {ESTABLISHED}")
        props = report.get("propositions", [])
        check(len(props) == 1 and all(p.get("result") == "proved" for p in props), f"{fw}: one proposition, reported as proved")
        run = report.get("normalExecution") or {}
        check(run.get("result") == "proved" and run.get("generatedByFlowtract") is True and all(p.get("id") != run.get("id") for p in props),
              f"{fw}: normal execution is reported apart from the propositions, as proved")
        check(len(report.get("unformalizedConditions", [])) == 1, f"{fw}: the condition without a proposition is in the report")
        check_same_content(as_text, report, fw)
        digest = report.get("identity", {}).get("semanticsDigest", {})
        check(digest.get("same") is True and str(digest.get("tool", "")).startswith("sha256:"), f"{fw}: the semantics digest of the project is the one of the tool")
        check(len(report.get("outsidePremises", [])) > 0 and len(report.get("trustBoundary", [])) > 0, f"{fw}: the report lists outside premises and the trust boundary")
        check(premises_of(report, "executionEnvironment") == [], f"{fw}: a query that measures no size has no premise about the capacity of the execution environment")
        check((report.get("goalsModule") or {}).get("isTheOneOfThisRun") is True, f"{fw}: the committed goals module of the test system is the one this run generates ({report.get('goalsModule')!r})")
        if answers is not None:
            (answers / f"verify-{fw}.json").write_bytes(out)
        c, o, e = r.run("check", ["--artifact", "proof", *r.pipeline(fw, project)])
        check(c == 0 and NOTHING_VERIFIED in text(o) + text(e) and not says_established(o, e), f"{fw}: check --artifact proof ends with 0 and says that it is no verification (exit {c})")
        print(f"  {fw}: established, {len(report.get('assumptions', {}).get('needingOutsideConfirmation', []))} assumption(s) needing outside confirmation, "
              f"{len(report.get('outsidePremises', []))} outside premises")
        if fw == "dbt":
            continue  # what follows does not look at the artifacts: the same code for both frameworks
        again = r.run("verify", [*r.pipeline(fw, project), "--format", "json"])
        check(again == (code, out, err), f"{fw}: two runs give the same bytes")
        for more in ([], ["--target", VALID_ORDERS]):
            c, o, e = r.run("check", ["--artifact", "requirement", "--project", project, *more])
            check(c == 0 and NOTHING_VERIFIED in text(o) + text(e) and not says_established(o, e), f"{fw}: check --artifact requirement {' '.join(more)} ends with 0 and says that it is no verification (exit {c})")
        # --out
        target = Path(tmp) / f"report-{fw}"
        code2, out2, err2 = r.run("verify", [*r.pipeline(fw, project), "--format", "json", "--out", target])
        written = target / "flowtract-verify-report.json"
        check(code2 == 0 and written.is_file() and printed(written) == out, f"{fw}: the report written with --out has the marker line and the text a run without it prints")
        first = written.read_bytes() if written.is_file() else b""
        code3, _, _ = r.run("verify", [*r.pipeline(fw, project), "--format", "json", "--out", target])
        check(code3 == 0 and written.read_bytes() == first, f"{fw}: a report nobody changed is written again (exit {code3})")
        written.write_bytes(first + b"\n")
        code3, _, _ = r.run("verify", [*r.pipeline(fw, project), "--format", "json", "--out", target])
        check(code3 == 3 and written.read_bytes() == first + b"\n", f"{fw}: a report somebody changed is not replaced without --overwrite yes (exit {code3})")
        code4, _, _ = r.run("verify", [*r.pipeline(fw, project), "--format", "json", "--out", target, "--overwrite", "yes"])
        check(code4 == 0 and written.read_bytes() == first, f"{fw}: with --overwrite yes the report is written again")
        code5, _, _ = r.run("verify", [*r.pipeline(fw, project), "--out", project])
        check(code5 == 3 and not (project / "flowtract-verify-report.txt").exists(), f"{fw}: nothing is written into the project directory itself (exit {code5})")


def check_instruct(r, made, tmp):
    """The work package. That the committed goals modules of the other projects are the ones a run generates is what the
    report of their verification says (`goalsModule`, sections established and fixture); here the module is written."""
    print("instruct (work package)")
    for fw, name, project, committed in (("dataform", "test system", made.project("dataform", "established-dataform"), "Shop/PipelineTest/Goals.lean"),
                                         ("dbt", "fixture", r.shop / "dbt" / "flowtract", "Shop/Goals.lean")):
        out_dir = Path(tmp) / f"package-{fw}-{name.replace(' ', '-')}"
        args = ["--task", "prove", *r.pipeline(fw, project), "--out", out_dir]
        code, out, err = r.run("instruct", args)
        check(code == 0 and not says_established(out, err) and NOTHING_VERIFIED in text(out) + text(err), f"{fw} {name}: instruct ends with 0 and says that nothing was verified (exit {code}: {text(err)[:300]})")
        module, package, instructions = out_dir / "Goals.lean", out_dir / "flowtract-work-package.json", out_dir / "FLOWTRACT-INSTRUCTIONS.md"
        if not check(module.is_file() and package.is_file() and instructions.is_file(), f"{fw} {name}: the module, the work package and the instructions are written"):
            continue
        check(module.read_bytes() == (r.shop / fw / "flowtract" / committed).read_bytes(), f"{fw} {name}: the generated module is, byte for byte, the committed {committed}")
        doc = report_of(package.read_bytes())
        check(doc.get("schema") == "flowtract-work-package/4" and doc.get("usable") is True and doc.get("unavailable") == [], f"{fw} {name}: the work package is usable and names nothing unavailable")
        outside = doc.get("definitionsNotIncluded")
        check(isinstance(outside, list) and all(d.get("name") and d.get("module") and d.get("library") for d in outside), f"{fw} {name}: every definition of another package that the statements use and the package does not include is named with its module and library")
        check(NOTHING_VERIFIED in instructions.read_text(encoding="utf-8")[:400], f"{fw} {name}: the instructions begin with the statement that nothing was verified")
        r.outputs.append(([str(a) for a in args], module.read_bytes() + package.read_bytes() + instructions.read_bytes()))
        if fw == "dbt":
            continue  # what follows is about the files that are there, not about the artifacts
        before = {f.name: f.read_bytes() for f in out_dir.iterdir()}
        state = lambda: {f.name: f.read_bytes() for f in out_dir.iterdir()}  # noqa: E731
        # a second run: the three files are generated files nobody changed, and are written again
        code, _, _ = r.run("instruct", args)
        check(code == 0 and state() == before, f"{fw} {name}: a second run without --overwrite yes writes the three unchanged generated files again, with the same bytes (exit {code})")
        other = sql(f"SELECT order_id, customer_id, amount_cents FROM {ORDERS}")(project, made)
        code, _, _ = r.run("instruct", ["--task", "prove", *r.pipeline(fw, project, ["--compiled", other]), "--out", out_dir])
        now = state()
        check(code == 0 and all(now[n] != before[n] for n in before), f"{fw} {name}: for another compiled SQL the three unchanged generated files are replaced by other texts (exit {code})")
        code, _, _ = r.run("instruct", args)
        check(code == 0 and state() == before, f"{fw} {name}: and those files, unchanged, are replaced again by the first texts (exit {code})")
        # a file in which somebody changed something, or another file, is not replaced, and then nothing is. Which
        # contents count as changed is a theorem about the definition that decides it (writeEffect_keeps_changes);
        # here: each of the three files is really looked at, and one kind of change is enough for each
        first_line = lambda b: b.split(b"\n", 1)[0] + b"\n"  # noqa: E731
        for file, what, changed in (
                (module, "a line changed in the middle", before[module.name].replace(b"NOTHING IS PROVED HERE", b"nothing is proved here", 1)),
                (package, "the first line of a generated file over another text", first_line(before[package.name]) + b'"mine": 1}\n'),
                (instructions, "a file of the user", b"# notes of the user\n")):
            check(changed != before[file.name], f"{fw} {name}: {file.name}: the changed text differs ({what})")
            file.write_bytes(changed)
            code, _, _ = r.run("instruct", args)
            check(code == 3 and state() == dict(before, **{file.name: changed}), f"{fw} {name}: {file.name}, {what}: the file is not replaced, and no other file is written (exit {code})")
            file.write_bytes(before[file.name])
        module.write_bytes(b"-- a file of the user\n")
        code, _, _ = r.run("instruct", [*args, "--overwrite", "yes"])  # outside the project: no source of the run
        check(code == 0 and state() == before, f"{fw} {name}: with --overwrite yes everything is written again, with the same bytes (exit {code})")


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
        check((report.get("goalsModule") or {}).get("isTheOneOfThisRun") is True, f"{fw}: the committed Shop/Goals.lean is the module this run generates ({report.get('goalsModule')!r})")
        results = [p.get("result") for p in report.get("propositions", [])]
        run = (report.get("normalExecution") or {}).get("result")
        check((code == 0) == (len(results) > 0 and all(x == "proved" for x in results) and run == "proved"),
              f"{fw}: exit 0 exactly when every proposition and normal execution are reported as proved")
        print(f"  {fw}: exit {code}; propositions: {', '.join(str(x) for x in results)}; normal execution: {run}; conditions without a proposition: {len(report.get('unformalizedConditions', []))}")


def check_display_texts(r, made):
    """Titles, purposes and condition texts that are not literals (Q5 of the thirteenth directive).

    That they change no verdict is a theorem (`Flowtract.Verify.outcome_display_irrelevant`, `outcome_of_systemTree`);
    what no theorem covers is the program code of the verifier that reads them leniently and leaves them out of the
    certified tree. Checked: with a shared constant as the title of the system, a computed purpose and a computed
    condition text the run ends as with literals, with the same results, and shows the condition text as not read. The
    texts are Japanese: letters outside ASCII reach the report on every system."""
    print("texts for people that are not literals (Dataform artifact, the test system)")
    literal = made.project("dataform", "display-literal")
    computed = made.project("dataform", "display-computed")
    words = "どの行も raw.orders の行の先頭 3 つの値から成る。"
    for project in (literal, computed):
        path = project / "Shop" / "PipelineTest" / "Requirements.lean"
        was = path.read_text(encoding="utf-8")
        now = was.replace('text := "Every row consists of the first three values of a row of raw.orders."', f'text := "{words}"', 1)
        assert was != now
        path.write_text(now, encoding="utf-8", newline="\n")
    requirements = computed / "Shop" / "PipelineTest" / "Requirements.lean"
    source = requirements.read_text(encoding="utf-8")
    for old, new in (('def systems : List Flowtract.Spec.System :=', 'def sharedTitle : String := "Valid orders" ++ " (pipeline test)"\n\ndef systems : List Flowtract.Spec.System :='),
                     ('title := "Valid orders (pipeline test)"', 'title := sharedTitle\n      purpose := String.join ["a ", "computed ", "purpose"]'),
                     ('text := "どの行も raw.orders の行の先頭 3 つの値から成る。"', 'text := s!"どの行も raw.orders の行の先頭 {3} つの値から成る。"')):
        assert old in source, old
        source = source.replace(old, new, 1)
    requirements.write_text(source, encoding="utf-8", newline="\n")
    results = []
    for project in (literal, computed):
        code, out, err = r.run("verify", [*r.pipeline("dataform", project), "--format", "json"])
        try:
            report = json.loads(out)
        except ValueError:
            report = {}
        results.append((code, [(p.get("id"), p.get("result")) for p in report.get("propositions", [])], (report.get("normalExecution") or {}).get("result"), report))
    check(results[0][0] == 0 and results[1][:3] == results[0][:3], f"computed texts give the exit code and the results of literal ones ({results[0][:3]} / {results[1][:3]}: {text(err)[:300]})")
    check(words in json.dumps(results[0][3], ensure_ascii=False) and words not in json.dumps(results[1][3], ensure_ascii=False), "the literal Japanese text is in the report as it was written, the computed one is not")
    code, out, _ = r.run("verify", r.pipeline("dataform", computed))
    check(code == 0 and "not a text literal" in text(out), "the report shows a computed condition text as not read, and evaluates nothing")


REQUIRED_PROOF = """FIXTURE
theorem customer : postGoal MODEL [] Shop.PipelineTest.everyOrderHasACustomer [] := by
  intro E db st hr hok r hrow
  obtain ⟨rows, hdb, s, hs, a, b, c, h0, h1, h2, rfl⟩ := (goals_iff.2 both).2 E db st hr hok r hrow
  obtain ⟨rows', hdb', hrows⟩ := inputsConform_iff.1 hr.input.1 _ (List.mem_singleton.2 rfl)
  cases hdb.symm.trans hdb'
  have present := (hrows s hs).notNull (i := 1) (by decide)
  match s, (hrows s hs).stored.typed, h1, present with
  | _ :: _ :: _, ht, h1, present =>
    cases h1
    rcases Value.int_cases ((Datum.optHasType_iff ..).1 ht.2.1) with rfl | ⟨n, rfl, -⟩
    · exact absurd rfl present
    · exact ⟨n, rfl⟩
"""


def declare_required(project, column, kind="int64"):
    """The column of `raw.orders` is declared with the mode REQUIRED in the project's declarations."""
    inputs = project / "Shop" / "Inputs.lean"
    source = inputs.read_text(encoding="utf-8")
    start = source.index('"flowtract-fixture.raw.orders"')
    old = f'{{ name := "{column}", type := .{kind} }}'
    at = source.index(old, start)
    inputs.write_text(source[:at] + f'{{ name := "{column}", type := .{kind}, mode := .required }}' + source[at + len(old):], encoding="utf-8", newline="\n")


def check_required(r, made):
    """A proposition that holds only because an input column is declared REQUIRED."""
    print("the declared mode REQUIRED as a premise of the goals (Dataform artifact, the test system)")
    fixture = (r.shop / "dataform" / "flowtract" / "Shop" / "PipelineTest" / "Proofs.lean").read_text(encoding="utf-8")
    # the query of the model and the theorem `both`, stated for the model under proof
    tactics = fixture[fixture.index("/-- The query of the model"):fixture.index("theorem rowsFromOrders :")].replace("Shop.PipelineTest.Goals.model", "MODEL")

    def system(name, required):
        project = made.project("dataform", name)
        if required:
            declare_required(project, "customer_id")
        requirements = project / "Shop" / "PipelineTest" / "Requirements.lean"
        replace_in(requirements, "/-- 意味: 製品の経路の検査に使う、小さな要件体系。", "/-- Every row of the output has a customer: its second value is an integer, not NULL. -/\n"
                   "def everyOrderHasACustomer : ReqDef :=\n  { target := \"flowtract-fixture.mart.valid_orders\"\n    columns := [⟨\"order_id\", .int64⟩, ⟨\"customer_id\", .int64⟩, ⟨\"amount_cents\", .int64⟩]\n"
                   "    post := fun _ t => ∀ r ∈ t, ∃ c, r[1]? = some (Value.int c) }\n\n/-- 意味: 製品の経路の検査に使う、小さな要件体系。")
        replace_in(requirements, "statement := ``Shop.PipelineTest.rowsFromOrders", "statement := ``Shop.PipelineTest.everyOrderHasACustomer")
        code, out, err = r.run("instruct", ["--task", "prove", *r.pipeline("dataform", project), "--out", project / "Shop" / "PipelineTest", "--overwrite", "yes"])
        check(code == 0, f"{name}: instruct writes the goals module (exit {code}: {text(err)[:300]})")
        return project

    def prove(project, goals, imports=""):
        set_proofs(project, SAT + "\n\n" + REQUIRED_PROOF.replace("FIXTURE", tactics).replace("MODEL", f"{goals}.model"),
                   (ITEM % "").replace("Proofs.rowsFromOrders", "Proofs.customer"))
        if imports:
            replace_in(proofs_file(project), "import Shop.PipelineTest.Goals\n", "import Shop.PipelineTest.Goals\n" + imports)

    def end(project):
        code, out, err = r.run("verify", [*r.pipeline("dataform", project), "--format", "json"])
        try:
            report = json.loads(out)
        except ValueError:
            report = {}
        return code, report, out, err

    declared = system("required-declared", True)
    prove(declared, "Shop.PipelineTest.Goals")
    code, report, out, err = end(declared)
    stated = (report.get("assumptions") or {}).get("stated") or {}
    check(code == 0 and report.get("established") is True and stated.get("common") == [] and stated.get("individual") == [],
          f"customer_id REQUIRED: the proposition is established without a stated assumption (exit {code}: {text(err)[:300]}; {stated})")
    premises = [p for p in report.get("outsidePremises", []) if p.get("kind") == "inputSchema"]
    modes = {c.get("name"): c.get("mode") for p in premises for c in p.get("columns", [])}
    check(len(premises) == 1 and modes.get("customer_id") == "REQUIRED" and modes.get("order_id") == "NULLABLE" and "customer_id" in premises[0].get("text", "") and "order_id" not in premises[0].get("text", ""),
          f"customer_id REQUIRED: the report gives the mode of every column and names customer_id, and no NULLABLE column, as what the goals rest on ({modes})")
    guidance = (declared / "Shop" / "PipelineTest" / "FLOWTRACT-INSTRUCTIONS.md").read_text(encoding="utf-8")
    check("`customer_id` INT64 (REQUIRED: not NULL)" in guidance and "`order_id` INT64 (REQUIRED" not in guidance, "customer_id REQUIRED: the instructions for the author of the proofs mark the column")

    nullable = system("required-nullable", False)
    prove(nullable, "Shop.PipelineTest.Goals")
    code3, _, out, err = end(nullable)
    check(code3 == 3 and not says_established(out, err), f"customer_id NULLABLE: the same proof does not go through, the project does not build (exit {code3})")
    copied = (declared / "Shop" / "PipelineTest" / "Goals.lean").read_text(encoding="utf-8").replace("Shop.PipelineTest.Goals", "Shop.PipelineTest.OtherGoals")
    (nullable / "Shop" / "PipelineTest" / "OtherGoals.lean").write_text(copied, encoding="utf-8", newline="\n")
    prove(nullable, "Shop.PipelineTest.OtherGoals", "import Shop.PipelineTest.OtherGoals\n")
    code1, report, out, err = end(nullable)
    results = [p.get("result") for p in report.get("propositions", [])]
    check(code1 == 1 and results == ["notProved"] and (report.get("normalExecution") or {}).get("result") == "proved" and not says_established(out, err),
          f"customer_id NULLABLE: a theorem about a copy of the model with the column REQUIRED is not accepted (exit {code1}, {results}: {text(err)[:300]})")
    print(f"  REQUIRED: exit {code}; NULLABLE: exit {code3} (the same proof), {code1} (a proof about a model with REQUIRED)")


SHARED = """import Flowtract.Verify

namespace Shop.PipelineTest

open Flowtract Flowtract.GoogleSql.Core

/-- Shared by two requirement systems: the first value of a row is the first value of an order. -/
def fromAnOrder (db : Database) (row : Row) : Prop :=
  ∃ orders, db "flowtract-fixture.raw.orders" = some orders ∧ ∃ o ∈ orders, o[0]? = row[0]?

/-- Shared by two requirement systems: the table of orders exists. -/
def ordersExist : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.orders"], pred := fun db => ∃ t, db "flowtract-fixture.raw.orders" = some t }

end Shop.PipelineTest
"""
SHARED_REQUIREMENTS = """import Shop.PipelineTest.Shared
import Flowtract.Spec
import Shop.Inputs

namespace Shop.PipelineTest

open Flowtract Flowtract.GoogleSql.Core

def ordersOf : ReqDef :=
  { target := "flowtract-fixture.mart.valid_orders", columns := [⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩, ⟨"amount_cents", .int64⟩]
    post := fun db t => ∀ r ∈ t, fromAnOrder db r }

def idsOf : ReqDef :=
  { target := "flowtract-fixture.staging.stg_orders", columns := [⟨"order_id", .int64⟩]
    post := fun db t => ∀ r ∈ t, fromAnOrder db r }

def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.valid_orders"
      requirements := [ { id := "A-01", conditions := [ { text := "Every row is of an order.", propositions := [ { id := "A-01.orders", statement := ``Shop.PipelineTest.ordersOf } ] } ] } ]
      commonAssumptions := [``Shop.PipelineTest.ordersExist] },
    { target := "flowtract-fixture.staging.stg_orders"
      requirements := [ { id := "B-01", conditions := [ { text := "Every row is of an order.", propositions := [ { id := "B-01.ids", statement := ``Shop.PipelineTest.idsOf } ] } ] } ]
      commonAssumptions := [``Shop.PipelineTest.ordersExist] } ]

end Shop.PipelineTest
"""


def check_shared(r, made):
    """REQ-46: the requirement systems of two final tables that use one definition and one assumption, written once in a
    module of the specification. Both are read and identified from that one module, and a change there reaches both."""
    print("two requirement systems (the table valid_orders and the view stg_orders, a Dataform compile result with replaced SQL) that share a definition and an assumption")
    project = made.project("dataform", "shared")
    here = project / "Shop" / "PipelineTest"
    (here / "Shared.lean").write_text(SHARED, encoding="utf-8", newline="\n")
    (here / "Requirements.lean").write_text(SHARED_REQUIREMENTS, encoding="utf-8", newline="\n")
    proofs_file(project).write_text("import Shop.PipelineTest.Requirements\n\nnamespace Shop.PipelineTest\n\ndef evidence : List Flowtract.Spec.Evidence := []\n\nend Shop.PipelineTest\n", encoding="utf-8", newline="\n")
    replace_in(project / "flowtract.toml", f'["{TEST}.Requirements"]', f'["{TEST}.Requirements", "{TEST}.Shared"]')
    compiled = made.tmp / "shared.json"
    cases_module(made.shop).write_artifact(compiled, (made.shop / "artifacts" / "real" / "dataform" / "compile.json").read_text(encoding="utf-8"),
                                           {"stg_orders": f"SELECT order_id FROM {ORDERS}"})
    targets = [VALID_ORDERS, VALID_ORDERS.replace("mart.valid_orders", "staging.stg_orders")]
    code, _, err = r.run("instruct", ["--task", "prove", *r.pipeline("dataform", project, ["--compiled", compiled]), "--out", here, "--overwrite", "yes"])
    check(code == 0, f"instruct writes the goals of one of the two systems (exit {code}: {text(err)[:300]})")

    def ends():
        """Per target: exit code, identity of the statement, identity of the assumption."""
        found = []
        for t in targets:
            args = r.pipeline("dataform", project, ["--compiled", compiled])
            code, out, err = r.run("verify", [*args[:-1], t, "--format", "json"])
            try:
                report = json.loads(out)
            except ValueError:
                report = {}
            rows = report.get("propositions") or []
            stated = ((report.get("assumptions") or {}).get("stated") or {}).get("common") or []
            check(code == 1 and len(rows) == 1 and len(stated) == 1, f"{t}: the system is read with its proposition and the shared assumption; without evidence it is not established (exit {code}: {text(err)[:300]}; {len(rows)}, {stated})")
            found.append((json.dumps(rows[0].get("statementDigest") if rows else None), json.dumps(stated)))
        return found

    first = ends()
    check(first[0][1] == first[1][1], "both reports identify the same assumption")
    check(first[0][0] != first[1][0], "the two statements are told apart")
    replace_in(here / "Shared.lean", "o[0]? = row[0]?", "o[0]? = row[0]? ∧ True")
    second = ends()
    check(all(a[0] != b[0] for a, b in zip(first, second)), "a change of the shared definition changes the identity of the statement of both systems")
    check(all(a[1] == b[1] for a, b in zip(first, second)), "and leaves the identity of the shared assumption")


def check_pipe_syntax(r, made):
    """The SQL of the fixture written in pipe syntax (`FROM … |> WHERE … |> SELECT …`; a Dataform compile result with
    replaced SQL, never the output of Dataform) with the fixture project as it is: the requirement system of the shop
    and its committed proofs, unchanged, are verified against it."""
    print("the SQL of the fixture in pipe syntax, with the fixture's requirements and proofs as they are (Shop.systems)")
    orders = "`flowtract-fixture.raw.orders`"
    compiled = sql(f"FROM {orders} |> WHERE NOT is_cancelled AND 0 < amount_cents |> SELECT order_id, customer_id, amount_cents")(None, made)
    code, out, err = r.run("verify", [*r.pipeline("dataform", r.shop / "dataform" / "flowtract", ["--compiled", compiled]), "--format", "json"])
    try:
        report = json.loads(out)
    except ValueError:
        report = {}
    results = [p.get("result") for p in report.get("propositions", [])] + [(report.get("normalExecution") or {}).get("result")]
    check(code == 0 and report.get("established") is True and len(results) > 1 and all(x == "proved" for x in results),
          f"pipe syntax: the verification of the fixture's requirements is established with the unchanged proofs (exit {code}: {text(err)[:300]}; {results})")
    print(f"  exit {code}; results: {', '.join(str(x) for x in results)}")


CONTRACT = "Contracts"
CHURN, EMBEDDINGS, REPLIES = (f"flowtract-fixture.mart.{t}" for t in ("churn_scores", "review_embeddings", "review_replies"))
PREDICT = {"function": "ML.PREDICT", "model": "flowtract-fixture.ml.churn"}


def altered_artifact(r, path, query=None, dependencies=None):
    """The real compile result of Dataform with the SQL or the dependencies of `mart.valid_orders` replaced (never the
    output of Dataform)."""
    graph = json.loads((r.real / "dataform" / "compile.json").read_text(encoding="utf-8"))
    [table] = [t for t in graph["tables"] if t["target"]["name"] == "valid_orders"]
    if query is not None:
        table["query"] = query
    if dependencies is not None:
        table["dependencyTargets"] = [{"database": "flowtract-fixture", "schema": schema, "name": name} for schema, name in dependencies]
    path.write_text(json.dumps(graph), encoding="utf-8", newline="\n")
    return path


def report_of(out):
    try:
        return json.loads(out)
    except ValueError:
        return {}


def premises_of(report, kind):
    return [x for x in report.get("outsidePremises", []) if x.get("kind") == kind]


def contract_args(r, project, framework="dataform", target=CHURN):
    real = r.real / "contracts" / framework
    return ["--framework", framework, *AXES, "--project", project, "--compiled", real / ("compile.json" if framework == "dataform" else "creation"), "--target", target]


def contract_project(r, made, name, toml=None):
    """A copy of testdata/shop/contracts/flowtract. `toml` names the file that is put in the place of flowtract.toml."""
    project = made.tmp / name / "flowtract"
    shutil.copytree(r.shop / "contracts" / "flowtract", project, ignore=shutil.ignore_patterns(".lake", ".flowtract"))
    formal = json.dumps(made.formal.resolve().as_posix())
    for file in ("lakefile.toml", "lake-manifest.json"):
        replace_in(project / file, '"../../../../formal"', formal)
    if toml is not None:
        shutil.copyfile(project / toml, project / "flowtract.toml")
    return project


def check_contracts(r, made):
    """External processing with contracts of the project (testdata/shop/contracts, real compile results of both frameworks).

    That a goal speaks about every behaviour a contract permits, and that a contract nothing satisfies has no witness, are
    theorems. What no proof covers is the way of a contract from the constant `flowtract.toml` names through the
    generator, the analyzer and the kernel to the report, and that a proof about another contract does not get through."""
    print("contracts of external processing (testdata/shop/contracts)")

    def verify(project, framework="dataform", target=CHURN):
        code, out, err = r.run("verify", [*contract_args(r, project, framework, target), "--format", "json"])
        return code, report_of(out), out, err

    inputs_of = lambda project: project / "Contracts" / "Inputs.lean"  # noqa: E731
    proofs_of = lambda project: project / "Contracts" / "ChurnScores" / "Proofs.lean"  # noqa: E731
    def regenerate(project):
        code, _, err = r.run("instruct", ["--task", "prove", *contract_args(r, project), "--out", project / "Contracts" / "ChurnScores", "--overwrite", "yes"])
        check(code == 0, f"instruct writes the goals of the changed project (exit {code}: {text(err)[:300]})")

    results = lambda report: [p.get("result") for p in report.get("propositions", [])] + [(report.get("normalExecution") or {}).get("result")]  # noqa: E731
    declared = "def contracts : List Contract := [churnPrediction, textEmbedding, replyWriter]"

    # the three tables, from both frameworks
    first = None
    for target, toml, function, code_, expected in (
            (CHURN, None, "ML.PREDICT", 0, ["proved", "proved"]), (EMBEDDINGS, "review_embeddings.toml", "ML.GENERATE_EMBEDDING", 0, ["proved", "proved"]),
            (REPLIES, "review_replies.toml", "ML.GENERATE_TEXT", 1, ["counterexample", "counterexample"])):
        module = target.rsplit(".", 1)[1].title().replace("_", "")
        for framework in ("dataform", "dbt"):
            what = f"{framework}, {function}"
            project = contract_project(r, made, f"contract-{framework}-{module}", toml)
            code, report, _, err = verify(project, framework, target)
            check((report.get("goalsModule") or {}).get("isTheOneOfThisRun") is True, f"{what}: the committed goals module is the one this run generates ({report.get('goalsModule')!r})")
            check(code == code_ and results(report) == expected, f"{what}: exit {code_}, {expected} (exit {code}: {results(report)}; {text(err)[:500]})")
            stated = [x for x in premises_of(report, "contract") if (x.get("callee") or {}).get("function") == function]
            check(len(stated) == 1 and stated[0].get("constant") == f"{CONTRACT}.contracts" and stated[0].get("digest"),
                  f"{what}: the contract is an outside premise of the report, with the callee, the constant and its identification ({premises_of(report, 'contract')!r})")
            used = report.get("contracts") or {}
            check(len(used.get("used") or []) == 1 and function in used["used"][0] and "no unconditional guarantee" in str(used.get("text")), f"{what}: the report says that its results rest on this contract and on no other ({used!r})")
            if target == CHURN and framework == "dataform":
                first = stated and stated[0].get("digest")
                check((stated or [{}])[0].get("callee") == PREDICT, f"{what}: the callee has the function and the model ({stated!r})")
                code, out, err = r.run("verify", contract_args(r, project))
                check(code == 0 and function in text(out).split("\n", 1)[0] and "no unconditional guarantee" in text(out), f"the first line of the message names the contract, and the text report says that the guarantee is not unconditional ({text(out)[:300]!r})")
            print(f"  {what}: exit {code}; {results(report)}")

    # missing: flowtract.toml names no contracts
    project = contract_project(r, made, "contract-missing")
    replace_in(project / "flowtract.toml", f'contracts = "{CONTRACT}.contracts"\n', "")
    code, _, out, err = verify(project)
    check(code == 4 and not says_established(out, err) and "ML.PREDICT" in text(out) + text(err), f"without a contract the call is outside the supported range, and the reason names the function (exit {code}: {text(err)[:400]})")
    print(f"  no contract: exit {code}")

    # changed: the goals module and the proofs are about the contract before the change; then the goals are generated again
    project = contract_project(r, made, "contract-changed")
    change_contract(project)
    code, report, out, err = verify(project)
    check(code == 1 and not says_established(out, err) and results(report) == ["notProved", "notProved"], f"proofs about the contract before the change establish nothing (exit {code}: {results(report)}; {text(err)[:600]})")
    check((report.get("goalsModule") or {}).get("isTheOneOfThisRun") is False, f"the report says that the goals module is not the one of this run ({report.get('goalsModule')!r})")
    print(f"  proofs about the contract before a change: exit {code}; {results(report)}")
    regenerate(project)
    code, report, _, err = verify(project)
    now = (premises_of(report, "contract") or [{}])[0].get("digest")
    check(code == 0 and now and now != first, f"with the goals of the changed contract the same proofs hold, and the contract has another identification (exit {code}: {text(err)[:600]})")
    print(f"  the changed contract, goals generated again: exit {code}")

    # contradictory: a contract nothing satisfies makes the goals provable; only the witness is missing
    project = contract_project(r, made, "contract-contradictory")
    source = inputs_of(project).read_text(encoding="utf-8")
    inputs_of(project).write_text(source.replace("  fails := Clause.never\n", "  allows := fun _ _ => False\n  fails := Clause.never\n", 1), encoding="utf-8", newline="\n")
    regenerate(project)
    proofs = proofs_of(project).read_text(encoding="utf-8")
    start, end = proofs.index("/-- The premises can hold together"), proofs.index("end Contracts.ChurnScores.Proofs")
    proofs_of(project).write_text((proofs[:start] + proofs[end:]).replace("Proofs.premises_sat", "Proofs.statement_post"), encoding="utf-8", newline="\n")
    code, report, out, err = verify(project)
    check(code == 1 and not says_established(out, err) and results(report) == ["notProved", "notProved"],
          f"a contract nothing satisfies: goals proved without a witness establish nothing (exit {code}: {results(report)}; {text(err)[:600]})")
    facts = (((report.get("propositions") or [{}])[0].get("evidence") or [{}])[0]).get("facts") or {}
    check((facts.get("proof") or {}).get("typeIsGoalOfThisRun") == "yes" and (facts.get("proof") or {}).get("kernelAccepted") == "yes" and (facts.get("witness") or {}).get("typeIsGoalOfThisRun") == "no",
          f"a contract nothing satisfies: the proof is one of the goal of this run, and it is the witness that is refused ({facts!r})")
    print(f"  a contract nothing satisfies: exit {code}; {results(report)}")

    # two contracts for one callee
    project = contract_project(r, made, "contract-twice")
    replace_in(inputs_of(project), declared, declared.replace("replyWriter]", "replyWriter, again]"))
    source = inputs_of(project).read_text(encoding="utf-8")
    start, end = source.index("def churnPrediction"), source.index("/-- 題名: 埋め込み")
    inputs_of(project).write_text(source[:end] + source[start:end].replace("churnPrediction", "again").replace("min := 1", "min := 0") + source[end:], encoding="utf-8", newline="\n")
    code, _, out, err = verify(project)
    check(code == 3 and not says_established(out, err) and "ML.PREDICT" in text(out) + text(err), f"two contracts for one callee are refused (exit {code}: {text(err)[:400]})")
    print(f"  two contracts for one callee: exit {code}")


def change_contract(project):
    """The contract of `ML.PREDICT` says in addition that the same row gets the same answer within a statement."""
    path = project / "Contracts" / "Inputs.lean"
    source = path.read_text(encoding="utf-8")
    assert "  fails := Clause.never\n" in source
    path.write_text(source.replace("  fails := Clause.never\n", "  fails := Clause.never\n  same := some { scope := .statement }\n", 1), encoding="utf-8", newline="\n")


def capacity_project(r, made, name):
    """The test system over a query with COUNT, with its goals and proofs: the project and the pipeline arguments."""
    project = made.project("dataform", name)
    compiled = altered_artifact(r, made.tmp / f"{name}.json", f"SELECT order_id, customer_id, COUNT(*) AS amount_cents FROM {ORDERS} GROUP BY order_id, customer_id")
    args = r.pipeline("dataform", project, ["--compiled", compiled])
    set_post(project, "fun _ _ => True")
    code, _, err = r.run("instruct", ["--task", "prove", *args, "--out", project / "Shop" / "PipelineTest", "--overwrite", "yes"])
    check(code == 0, f"instruct writes the goals of the query with COUNT (exit {code}: {text(err)[:300]})")
    set_proofs(project, CAPACITY_PROOFS, ITEM % "", run=CAPACITY_RUN)
    return project, args


def check_capacity(r, made):
    """The premises Flowtract generates about the execution environment (COUNT within INT64) are shown where the operation
    is used, and only there. Which operations have one is a definition of the specification; checked is that the premise
    reaches the reports of the product."""
    print("generated premises about the capacity of the execution environment (Dataform artifact with replaced SQL, the test system)")
    project, args = capacity_project(r, made, "capacity")
    package = report_of((project / "Shop" / "PipelineTest" / "flowtract-work-package.json").read_bytes())
    check(any(x.get("kind") == "executionEnvironment" for x in walk(package)), "the work package names the generated premise")
    code, out, err = r.run("verify", [*args, "--format", "json"])
    report = report_of(out)
    [size] = premises_of(report, "executionEnvironment") or [{}]
    check(code == 0 and report.get("established") is True, f"the query with COUNT is established (exit {code}: {text(err)[:600]})")
    check(size.get("nodes") == [VALID_ORDERS] and size.get("origin") and "INT64" in str(size.get("text")), f"the report shows the generated premise, its origin and the node it is about ({size!r})")
    code, out, _ = r.run("verify", args)
    check(str(size.get("text")) in text(out), "the text report shows the same premise")
    print(f"  COUNT: the premise is shown for {size.get('nodes')} (that the query of the fixture has none: section established)")


def walk(value):
    """Every object inside a JSON document."""
    if isinstance(value, dict):
        yield value
        for x in value.values():
            yield from walk(x)
    elif isinstance(value, list):
        for x in value:
            yield from walk(x)


CAPACITY_PROOFS = f"""theorem sat : {GOAL}.sat := satGoal_nil (by decide) nofun (by decide)

theorem rowsFromOrders : {GOAL} := fun _ _ _ _ _ => trivial"""


CAPACITY_RUN = """abbrev plan : Rel := .agg [.col 0, .col 1] [{ fn := .countStar, args := [] }] (.scan "flowtract-fixture.raw.orders")

theorem runSat : Shop.PipelineTest.Goals.normalExecution.sat := satGoal_nil (by decide) nofun (by decide)

def anyTable : Flowtract.ReqDef := { target := "flowtract-fixture.mart.valid_orders", columns := [], post := fun _ _ => True }

theorem runs : Closure.Goal (Shop.PipelineTest.Goals.model.decls []) Shop.PipelineTest.Goals.model.required
    Shop.PipelineTest.Goals.model.nodes Shop.PipelineTest.Goals.model.target
    (assumeOf Shop.PipelineTest.Goals.model []) (postOf anyTable) := by
  refine Closure.Goal.tables fun E db _ _ _ _ => Closure.Steps.table plan fun ch => ⟨⟨trivial, exprsSafe_static (by decide), fun a ha => ?_⟩,
    fun _ t _ => ⟨t, by simp [Database.set, Shop.PipelineTest.Goals.model], trivial⟩⟩
  obtain rfl := List.mem_singleton.1 ha
  exact ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩

theorem normalExecution : Shop.PipelineTest.Goals.normalExecution := (goals_iff.2 runs).1"""


def check_ordering(r, made):
    """A dependency on an assertion of Dataform only orders the run. The table depends on an assertion about its input: the
    goals, the proofs and the premises are those without it, and the report says what the dependency does not mean."""
    print("a dependency on an assertion (Dataform artifact with an added dependency, the test system)")
    project = made.project("dataform", "ordering")
    assertion = "flowtract-fixture.assertions.assert_revenue_not_negative"
    reports = []
    for name, dependencies in (("without", [("raw", "orders")]), ("with", [("raw", "orders"), ("assertions", "assert_revenue_not_negative")])):
        compiled = altered_artifact(r, made.tmp / f"ordering-{name}.json", None, dependencies)
        args = r.pipeline("dataform", project, ["--compiled", compiled])
        code, out, err = r.run("verify", [*args, "--format", "json"])
        report = report_of(out)
        reports.append(report)
        check(code == 0 and report.get("established") is True, f"{name} the assertion the verification is established by the same proofs (exit {code}: {text(err)[:600]})")
    without, with_it = reports
    ordering = with_it.get("ordering") or {}
    check((without.get("ordering") or {}).get("dependencies") == [] and ordering.get("dependencies") == [{"node": VALID_ORDERS, "assertion": assertion}],
          f"the report lists the node and the assertion it runs after ({ordering!r})")
    check("is no premise of any proof" in str(ordering.get("text")) and "does not run the node" in str(ordering.get("text")), "the report says that the assertion is no premise and can stop the node")
    check(with_it.get("outsidePremises") == without.get("outsidePremises") and with_it.get("assumptions") == without.get("assumptions"), "the assertion adds no premise and no assumption")
    code, out, _ = r.run("verify", args)
    check(code == 0 and assertion in text(out) and "is no premise of any proof" in text(out), "the text report says the same")
    print(f"  the table runs after {assertion}: exit {code}, the same premises")


def check_bad_evidence(r, made, answers, forms):
    """Every kind of BAD_EVIDENCE in one run: each proposition is judged for itself, and the right one is proved."""
    project = made.project("dataform", "bad-evidence")
    bad_evidence(project, made)
    said = {}
    for form in forms:
        code, out, err = r.run("verify", [*r.pipeline("dataform", project), "--format", form])
        said[form] = out
        check(code == 1 and not says_established(out, err), f"bad evidence ({form}): ends with 1, and nothing printed says that the verification is established (exit {code}: {text(err)[:400]})")
        check((text(out) if form == "human" else text(err)).startswith(NOT_ESTABLISHED), f"bad evidence ({form}): the headline is {NOT_ESTABLISHED}")
    check_end_document(said["json"], 1, "bad evidence (json)")
    report = report_of(said["json"])
    rows = {p.get("id"): p for p in report.get("propositions", [])}
    check(len(rows) == len(BAD_EVIDENCE) + 1 and (rows.get("T-01.from-orders") or {}).get("result") == "proved" and (report.get("normalExecution") or {}).get("result") == "proved",
          "bad evidence: the proposition whose evidence is right, and normal execution, are proved: every other one fails for its own evidence")
    for name, _, item, facts, what in BAD_EVIDENCE:
        row = rows.get(f"T-01.{name}") or {}
        given = row.get("evidence") or []
        check(row.get("result") == "notProved" and row.get("reasons") and len(given) == (1 if item else 0), f"bad evidence, {name}: not proved, with a reason ({row.get('result')}, {row.get('reasons')})")
        print(f"  {name:<30} {row.get('result')}   {what}")
        if not item:
            check([x.get("code") for x in row.get("reasons") or []] == ["noEvidence"], f"bad evidence, {name}: the reason is that no evidence was given ({row.get('reasons')})")
            continue
        found = given[0] if given else {}
        for key, value in facts.items():
            if key == "axiom":
                now, ok = found.get("facts", {}).get("proof", {}).get("axioms"), value in (found.get("facts", {}).get("proof", {}).get("axioms") or [])
            else:
                now = found
                for part in (["facts"] if "." in key else []) + key.split("."):
                    now = (now or {}).get(part)
                ok = now == value
            check(ok, f"bad evidence, {name}: the fact {key} is {value!r} (it is {now!r})")
    if "human" in said:
        check_same_content(text(said["human"]), report, "bad evidence")
    if answers is not None:
        (answers / "verify-not-established.json").write_bytes(said["json"])


# Which cases ask something of the system (the build, the clock); the others are judged by the same bytes of the same
# definitions on every system, and one system is enough for them (`--os-only`).
OS_CASES = {"does-not-build", "first-phase-builds-more", "time-limit"}


def check_cases(r, made, answers=None, os_only=False):
    print("cases that must not be established (Dataform artifact, the test system)")
    check_bad_evidence(r, made, answers, ["json"] if os_only else ["human", "json"])
    print(f"  {'case':<30} listed observed")
    made.shop = r.shop
    for name, change, expected, more, forms, what in CASES:
        if os_only and name not in OS_CASES:
            continue
        project = made.project("dataform", "case")
        compiled = change(project, made) if change else None
        args = [*r.pipeline("dataform", project, ["--compiled", compiled] if compiled else None), *more]
        observed = []
        for form in forms:
            code, out, err = r.run("verify", [*args, "--format", form])
            observed.append(code)
            check(code != 0, f"{name} ({form}): does not end with 0")
            check(code == expected, f"{name} ({form}): ends with {expected} (it ended with {code}: {text(err)[:400]})")
            check(not says_established(out, err), f"{name} ({form}): nothing printed says that the verification is established")
            if code == 1:
                check((text(out) if form == "human" else text(err)).startswith(NOT_ESTABLISHED), f"{name} ({form}): the headline is {NOT_ESTABLISHED}")
            if form == "json":
                check_end_document(out, code, f"{name} (json)")
                if name == "no-normal-execution":
                    try:
                        report = json.loads(out)
                    except ValueError:
                        report = {}
                    check(report.get("reason", {}).get("code") == "normalExecutionNotProved", f"{name} (json): the reason is normalExecutionNotProved (it is {report.get('reason')!r})")
                    check([p.get("result") for p in report.get("propositions", [])] == ["proved"] and (report.get("normalExecution") or {}).get("result") == "notProved",
                          f"{name} (json): the proposition of the system is reported as proved, normal execution as not proved")
                if name in CAUSES:
                    check(cause_of(out) == CAUSES[name], f"{name} (json): the end names the cause {CAUSES[name]} (it names {cause_of(out)!r})")
        print(f"  {name:<30} {expected:<6} {' '.join(str(c) for c in observed)}   {what}")


def check_output_columns(r, made):
    """The stated output columns against those of the SQL. The proofs are the ones that prove the goals of the run: only
    the columns of the statement (or the aliases of the SQL) are changed."""
    print("output columns of the final table")
    made.shop = r.shop
    stated = '⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩, ⟨"amount_cents", .int64⟩'
    exchanged = [(1, "amount_cents", "customer_id"), (2, "customer_id", "amount_cents")]
    cases = [("exchanged", '⟨"order_id", .int64⟩, ⟨"amount_cents", .int64⟩, ⟨"customer_id", .int64⟩', 1, "outputColumns", exchanged),
             ("another letter case, a space after a name, a Japanese name", '⟨"Order_ID", .int64⟩, ⟨"customer_id ", .int64⟩, ⟨"金額", .int64⟩', 1, "outputColumns",
              [(0, "Order_ID", "order_id"), (1, "customer_id ", "customer_id"), (2, "金額", "amount_cents")]),
             ("another type, and one column missing", '⟨"order_id", .int64⟩, ⟨"customer_id", .bool⟩', 3, "types", [(1, "customer_id", "customer_id"), (2, None, "amount_cents")]),
             ("a name twice", stated.replace("customer_id", "ORDER_ID"), 3, None, "ORDER_ID"),
             ("no column", "", 3, None, "What to do: write every output column"),
             ("a computed list", stated + "] ++ [", 3, None, "What to do: write every output column")]

    def named(c):
        return c and c["name"]

    def differences(doc):
        return [(d["position"], named(d["stated"]), named(d["sql"])) for d in (doc.get("outputColumns") or {}).get("differences", [])]

    for fw in ("dataform", "dbt"):
        for name, columns, expected, reason, found in cases if fw == "dataform" else cases[:1]:
            project = made.project(fw, f"columns-{fw}")
            replace_in(project / "Shop" / "PipelineTest" / "Requirements.lean", stated, columns)
            code, out, err = r.run("verify", [*r.pipeline(fw, project), "--format", "json"])
            check(code == expected and not says_established(out, err), f"{fw}, {name}: ends with {expected} and nothing says established (exit {code}: {text(err)[:400]})")
            if reason is None:
                check(found in text(err) + text(out) and "rowsFromOrders" in text(err) + text(out), f"{fw}, {name}: the fault of the stated columns is named ({text(err)[:400]})")
                if name == "a computed list":
                    code, out, err = r.run("check", ["--artifact", "requirement", "--project", project, "--format", "json"])
                    problems = [p for p in json.loads(out)["problems"] if "rowsFromOrders" in p or "from-orders" in p]
                    check(code == 1 and len(problems) == 1, f"{fw}, {name}: the statement that cannot be read is named once (exit {code}: {problems})")
                continue
            doc = json.loads(out)
            check(doc["reason"]["code"] == reason and doc["outputColumns"]["agree"] is False and differences(doc) == found,
                  f"{fw}, {name}: the reason is {reason}, and the report lists exactly the columns that differ ({doc['reason']['code']}: {differences(doc)})")
            check(all(p["result"] == "notProved" for p in doc["propositions"]) and not doc["established"], f"{fw}, {name}: no proposition is shown as proved")
            if "a space after a name" in name:
                check(set(re.findall(r"U\+[0-9A-F]+", text(out))) == {"U+0020"}, f"{fw}, {name}: the character that cannot be seen is named, and no other ({doc['reason']['text'][:300]})")
            if "another type" in name:
                # the proofs are the right ones, then one evidence names the theorem of the other: only then a proof is at fault
                proofs = proofs_file(project).read_text(encoding="utf-8")
                for what, change in [("the right theorems", None), ("the theorem of another proposition", "Proofs.normalExecution"), ("a theorem that does not exist", "Proofs.noSuchTheorem")]:
                    if change:
                        changed = proofs.replace("proof := ``Shop.PipelineTest.Proofs.rowsFromOrders", "proof := `Shop.PipelineTest." + change)
                        assert changed != proofs
                        proofs_file(project).write_text(changed, encoding="utf-8", newline="\n")
                    code, out, err = r.run("check", ["--artifact", "proof", *r.pipeline(fw, project), "--format", "json"])
                    answer = json.loads(out)
                    problems = [p for p in answer["problems"] if "T-01" in p]
                    # the columns are named once, in the notes; the line of the proposition says accepted, or names the theorem at fault
                    check(code == 1 and len(problems) == 1 and len([n for n in answer["notes"] if "customer_id" in n]) == 1
                          and ("its proof was accepted" in problems[0]) == (not change)
                          and (not change or change in problems[0]), f"{fw}, {name}, {what}: the check of proofs names the columns, and a proof only where it is at fault (exit {code}: {problems})")
            if name == "exchanged" and fw == "dataform":
                # the proofs are accepted: nothing tells the reader to write or repair one
                code, out, err = r.run("check", ["--artifact", "proof", *r.pipeline(fw, project), "--format", "json"])
                answer = json.loads(out)
                problems = answer["problems"]
                check(code == 1 and problems and all("its proof was accepted" in p for p in problems)
                      and len([n for n in answer["notes"] if "customer_id" in n]) == 1, f"{fw}, {name}: the check of proofs names the columns and no missing proof (exit {code}: {problems})")
                code, out, err = r.run("verify", r.pipeline(fw, project))
                check(code == 1 and "      to do: " not in text(out), f"{fw}, {name}: the text report asks for no proof (exit {code})")
                out_dir = made.tmp / f"columns-package-{fw}"
                code, out, err = r.run("instruct", ["--task", "prove", *r.pipeline(fw, project), "--out", out_dir, "--overwrite", "yes"])
                package = out_dir / "flowtract-work-package.json"
                check(code == 0 and package.is_file() and differences(json.loads(package.read_bytes())) == found, f"{fw}, {name}: the work package lists the same differences (exit {code}: {text(err)[:300]})")
    # the aliases of the SQL are exchanged, the specification stays
    compiled = sql(f"SELECT order_id, amount_cents AS customer_id, customer_id AS amount_cents FROM {ORDERS} WHERE NOT is_cancelled AND 0 < amount_cents")(project, made)
    code, out, err = r.run("verify", [*r.pipeline("dataform", made.project("dataform", "columns-dataform"), ["--compiled", compiled])])
    check(code == 1 and not says_established(out, err), f"a SQL whose columns hold each other's values under the stated names is not established (exit {code})")
    compiled = sql(f"SELECT order_id, customer_id AS amount_cents, amount_cents AS customer_id FROM {ORDERS} WHERE NOT is_cancelled AND 0 < amount_cents")(project, made)
    code, out, err = r.run("verify", [*r.pipeline("dataform", made.project("dataform", "columns-dataform"), ["--compiled", compiled]), "--format", "json"])
    doc = json.loads(out)
    check(code == 1 and doc["reason"]["code"] == "outputColumns" and differences(doc) == [(p, b, a) for p, a, b in exchanged], f"exchanged aliases in the SQL: not established, for the columns (exit {code}: {doc['reason']})")

    # the goals module of the project is an older one: said once, also with a second fault, which is named as well
    other_filter = f"SELECT order_id, customer_id, amount_cents FROM {ORDERS} WHERE 0 < amount_cents AND NOT is_cancelled"
    no_amount = f"SELECT order_id, customer_id FROM {ORDERS} WHERE NOT is_cancelled AND 0 < amount_cents"
    wrong = ("proof := ``Shop.PipelineTest.Proofs.rowsFromOrders", "proof := ``Shop.PipelineTest.Proofs.normalExecution")
    for name, query, edit, operation, expected in (
            ("stale goals", other_filter, None, "check", 1),
            ("stale goals, no evidence", other_filter, "none", "check", 0),
            ("stale goals, proofs that do not build", other_filter, ("def evidence", "theorem broken : 1 = 2 := rfl\n\ndef evidence"), "verify", 3),
            ("a column dropped, the theorem of another proposition", no_amount, wrong, "check", 1)):
        project = made.project("dataform", "columns-dataform")
        compiled = sql(query)(project, made)
        if edit == "none":
            set_proofs(project, "", "[]")
        elif edit:
            replace_in(proofs_file(project), *edit)
        code, out, err = r.run(operation, [*(["--artifact", "proof"] if operation == "check" else []), *r.pipeline("dataform", project, ["--compiled", compiled]), "--format", "json"])
        check(code == expected and not says_established(out, err), f"{name}: ends with {expected} (exit {code}: {text(err)[:400]})")
        if operation == "verify":
            said = json.loads(out)["reason"]["text"]
            check(said.count("STALE GOALS") == 1, f"{name}: the reason names the stale module once ({said[:600]})")
            continue
        answer = json.loads(out)
        stale = [n for n in answer["notes"] if "STALE GOALS" in n]
        check(len(stale) == 1 and answer["goalsModule"]["isTheOneOfThisRun"] is False and ("First correct the output columns" in stale[0]) == (query == no_amount), f"{name}: the stale module is named once, and what to do first ({answer['notes']})")
        check(answer["reason"].get("problems") == len(answer["problems"]), f"{name}: the reason counts the problems that are listed ({answer['reason']}, {len(answer['problems'])})")
        first = [p for p in answer["problems"] if "T-01" in p]
        if edit is None:
            check(len(first) == 1 and "for another model" in first[0], f"{name}: the theorem is told to be about another model ({first})")
        elif edit is wrong:
            rest = [p for p in answer["problems"] if "T-01" not in p]
            check(len(first) == 1 and "Proofs.normalExecution" in first[0] and rest and all("not judged" in p for p in rest), f"{name}: the wrong theorem is named, and only it ({answer['problems']})")


def check_usage(r, made):
    print("command line")
    project = made.project("dataform", "established-dataform")
    for operation, args, expected in (
        ("verify", [*r.pipeline("dataform", project)[:-2], "--format", "json"], 2),
        ("verify", ["--format", "json", *r.pipeline("dataform", project), "stray"], 2),
        ("check", ["--artifact", "requirement", "--project", project.parent / "nothing", "--format", "json"], 3),
        ("instruct", ["--task", "formalize", *r.pipeline("dataform", project), "--format", "json"], 2),
        ("verify", r.pipeline("dataform", project)[:-2], 2),
        ("verify", [*r.pipeline("dataform", project), "--format", "lean"], 2),
        ("check", r.pipeline("dataform", project), 2),
        ("instruct", r.pipeline("dataform", project), 2),
        ("check", ["--artifact", "requirement", "--project", project, "--out", project / "x"], 2),
        ("instruct", ["--task", "amend", *r.pipeline("dataform", project)], 2),
        ("instruct", ["--task", "repair", "--artifact", "requirement", *r.pipeline("dataform", project), "--out", project.parent / "repair"], 2),
        ("verify", r.pipeline("dataform", project.parent / "nothing"), 3),
    ):
        code, out, err = r.run(operation, args)
        check(code == expected and not says_established(out, err), f"{operation} {' '.join(str(a) for a in args[-3:])}: ends with {expected} (it ended with {code}: {text(err)[:200]})")
        if "json" in [str(a) for a in args]:
            check_end_document(out, code, f"{operation} {' '.join(str(a) for a in args[-3:])}")
    # the work packages of a requirement (E6): the shell carries them like those of prove — the
    # exit code of the verifier, the two generated files written into the named directory and
    # nowhere else; what they contain is a definition of the specification and is not asserted here
    with tempfile.TemporaryDirectory() as tmp:
        for task, extra, expected, files in (
            ("formalize", ["--target", VALID_ORDERS], 3, []),
            ("formalize", ["--target", "flowtract-fixture.mart.not_yet_written"], 0, ["flowtract-work-package.json", "FLOWTRACT-INSTRUCTIONS.md"]),
            ("amend", ["--target", VALID_ORDERS], 0, ["flowtract-work-package.json", "FLOWTRACT-INSTRUCTIONS.md"]),
            ("repair", ["--artifact", "requirement"], 0, ["flowtract-work-package.json", "FLOWTRACT-INSTRUCTIONS.md"]),
            ("repair", ["--artifact", "requirement", "--target", "flowtract-fixture.mart.nope"], 3, []),
        ):
            out_dir = Path(tmp) / f"{task}-{expected}"
            code, out, err = r.run("instruct", ["--task", task, "--project", project, *extra, "--out", out_dir])
            written = sorted(os.listdir(out_dir)) if out_dir.is_dir() else []
            check(code == expected and written == sorted(files) and not says_established(out, err),
                  f"instruct --task {task} {' '.join(str(a) for a in extra)}: ends with {expected} and writes {files} (it ended with {code}, wrote {written}: {text(err)[:200]})")
    check_setup(r)
    toml = project / "flowtract.toml"
    kept = toml.read_text(encoding="utf-8")
    toml.write_text(kept[:kept.index("[verify]")], encoding="utf-8", newline="\n")
    code, out, err = r.run("verify", r.pipeline("dataform", project))
    toml.write_text(kept, encoding="utf-8", newline="\n")
    check(code == 3 and not says_established(out, err), f"a project without a [verify] table ends with 3 (it ended with {code})")


def check_setup(r):
    """init and upgrade (E6): the shell carries `Flowtract.Setup`. What is checked here is what no proof
    covers: that the shell looks at the real directory, writes the files of the answer there and nothing
    else, and replaces nothing — not what the files contain."""
    translator = str(r.verifier.with_name("flowtract-translate" + (".exe" if os.name == "nt" else "")))

    def run(operation, *args):
        p = subprocess.run([str(r.dev), operation, "--translator", translator, *[str(a) for a in args]],
                           capture_output=True, stdin=subprocess.DEVNULL, timeout=600)
        return p.returncode, p.stdout, p.stderr

    def tree(d):
        return {q.relative_to(d).as_posix(): q.read_bytes() for q in sorted(Path(d).rglob("*")) if q.is_file()}

    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / "new"
        code, _, err = run("init", "--out", out, "--name", "Shop")
        first = tree(out)
        check(code == 0 and "lakefile.toml" in first and "Shop/Requirements.lean" in first,
              f"init writes a new project into an empty place (it ended with {code}, wrote {sorted(first)}: {text(err)[:200]})")
        (out / "Shop" / "Requirements.lean").write_bytes(b"-- the user's own text\n")
        before = tree(out)
        code, _, err = run("init", "--out", out, "--name", "Shop")
        check(code == 3 and tree(out) == before,
              f"init over an existing project ends with 3 and changes nothing (it ended with {code}: {text(err)[:200]})")
        code, _, _ = run("init", "--out", out, "--name", "lower")
        check(code == 2 and tree(out) == before, f"init with a module name that is not one ends with 2 (it ended with {code})")
        code, _, _ = run("init", "--out", Path(tmp) / "dev", "--name", "Con")
        check(code == 2 and not (Path(tmp) / "dev").exists(), f"init with a name Windows reserves for a device ends with 2 (it ended with {code})")
        lake_project = Path(tmp) / "lake"
        lake_project.mkdir()
        (lake_project / "lake-manifest.json").write_bytes(b"{}\n")
        code, _, _ = run("init", "--out", lake_project)
        check(code == 3 and tree(lake_project) == {"lake-manifest.json": b"{}\n"},
              f"init into a directory with a lake-manifest.json ends with 3 and writes nothing (it ended with {code})")
        old = ('name = "A"\r\n\r\n[[require]]\r\nname = "mathlib"\r\nrev = "v4.36.0"\r\n\r\n[[require]]\r\n'
               'name = "flowtract-formal"\r\ngit = "https://github.com/januaraid/flowtract"\r\nrev = "v0.1.0-dev.2"\r\nsubDir = "formal"\r\n')
        proj = Path(tmp) / "old"
        proj.mkdir()
        (proj / "lakefile.toml").write_bytes(old.encode())
        (proj / "lean-toolchain").write_bytes(b"leanprover/lean4:v4.35.0\n")
        before = tree(proj)
        code, _, err = run("upgrade", "--release-tag", "v0.1.0-dev.9", "--project", proj)
        check(code == 0 and tree(proj) == before,
              f"upgrade without --apply yes ends with 0 and changes nothing (it ended with {code}: {text(err)[:200]})")
        code, _, err = run("upgrade", "--release-tag", "v0.1.0-dev.9", "--project", proj, "--apply", "yes")
        after = tree(proj)
        lines_before, lines_after = before["lakefile.toml"].split(b"\n"), after["lakefile.toml"].split(b"\n")
        changed = [l for l in lines_before if l not in lines_after]
        check(code == 0 and sorted(after) == sorted(before)
              and changed == [b'rev = "v0.1.0-dev.2"\r', b'subDir = "formal"\r']
              and b'rev = "lean-v0.1.0-dev.9"\r' in lines_after and after["lean-toolchain"] != before["lean-toolchain"],
              f"upgrade --apply yes changes only the rev and subDir lines of the formal package and lean-toolchain, keeping the line ends (it ended with {code}, lines gone: {changed}: {text(err)[:200]})")
        code, _, _ = run("upgrade", "--project", proj, "--apply", "yes")
        check(code == 4 and tree(proj) == after, f"upgrade --apply yes by a build that is no release ends with 4 and changes nothing (it ended with {code})")
        (proj / "lean-toolchain").write_bytes(b"leanprover/lean4:v4.35.0\n")
        (proj / "lean-toolchain.flowtract-upgrade").write_bytes(b"not the run's own\n")
        stale = tree(proj)
        code, _, err = run("upgrade", "--release-tag", "v0.1.0-dev.9", "--project", proj, "--apply", "yes")
        check(code == 3 and tree(proj) == stale and "lean-toolchain.flowtract-upgrade" in text(err),
              f"upgrade --apply yes with its temporary file already there ends with 3, names it and changes nothing (it ended with {code}: {text(err)[:200]})")
        (proj / "lean-toolchain.flowtract-upgrade").unlink()
        (proj / "lean-toolchain").write_bytes(after["lean-toolchain"])
        (proj / "lakefile.lean").write_bytes(b"-- a Lean configuration\n")
        code, _, _ = run("upgrade", "--release-tag", "v0.1.0-dev.9", "--project", proj, "--apply", "yes")
        check(code == 4 and tree(proj) == {**after, "lakefile.lean": b"-- a Lean configuration\n"},
              f"upgrade of a project with a lakefile.lean ends with 4 and changes nothing (it ended with {code})")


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
    print("measurements (mart.valid_orders, the test system; one run of flowtract-dev verify each)")
    for fw in ("dataform", "dbt"):
        parent = made.tmp / f"measured-{fw}"
        if parent.exists():
            shutil.rmtree(parent)
        project = made.project(fw, f"measured-{fw}")
        # every run compiles the modules of the project again: the runs differ by what the system has cached
        runs = [("first run, no build area", r.measured("verify", r.pipeline(fw, project)))]
        runs.append(("again, nothing changed", r.measured("verify", r.pipeline(fw, project))))
        runs.append(("again, nothing changed", r.measured("verify", r.pipeline(fw, project))))
        with open(proofs_file(project), "a", encoding="utf-8", newline="\n") as f:
            f.write("\n-- a line added to the proofs\n")
        runs.append(("after a change of the proof file", r.measured("verify", r.pipeline(fw, project))))
        requirements = project / "Shop" / "PipelineTest" / "Requirements.lean"
        with open(requirements, "a", encoding="utf-8", newline="\n") as f:
            f.write("\n-- a line added to the requirements\n")
        runs.append(("after a change of the requirement file", r.measured("verify", r.pipeline(fw, project))))
        check(all(code == 0 for _, (_, _, code) in runs), f"{fw}: the measured runs are established")
        peaks = [p for _, (_, p, _) in runs if p]
        print(f"  {fw}: wall time " + "; ".join(f"{what} {t:.2f} s" for what, (t, _, _) in runs) + "; peak resident memory of the flowtract-dev process "
              f"{f'{max(peaks) / 2**20:.0f} MiB' if peaks else 'not measured'} (the programs it starts are not included)")
        size = sum(f.stat().st_size for f in (project / AREA).rglob("*") if f.is_file())
        print(f"  {fw}: the build area holds {size / 2**20:.1f} MiB")


def check_named_paths(r, made):
    """Paths at rest, named by the caller, with an obstacle on the way: what ends the run is told apart by its
    cause, and the message names the entry; a link whose time lies in the future is no obstacle."""
    print("paths the caller names, with an obstacle on the way")
    project = made.project("dataform", "named-paths")
    place = made.tmp / "named"
    (place / "guard" / "in").mkdir(parents=True)
    (place / "real").mkdir()
    compiled = next(Path(v) for k, v in zip(r.pipeline("dataform", project), r.pipeline("dataform", project)[1:]) if k == "--compiled")
    for d in ("guard/in", "real"):
        shutil.copy(compiled, place / d / "compile.json")

    def ends(named):
        args = [str(a) for a in r.pipeline("dataform", project)]
        args[args.index("--compiled") + 1] = str(named)
        code, out, err = r.run("verify", [*args, "--format", "json"])
        try:
            doc = json.loads(out)
        except ValueError:
            doc = {}
        return code, doc.get("cause"), doc.get("path"), said_by(doc), says_established(out, err)

    def refused(named, cause, entry, what):
        code, why, path, told, established = ends(named)
        if Path(entry).is_absolute() and str(named).startswith(entry):
            # a leading part of the argument as typed, which the message has to name: not a path the caller did not write
            typed, out = r.outputs[-1]
            r.outputs[-1] = ([*typed, entry], out)
        check(code == 3 and why == cause and not established, f"{what}: 3 and the cause {cause} (exit {code}, {why!r})")
        check(path == str(named) and entry in told and "What to do: " in told, f"{what}: the end names the path and the entry {entry}, with what to do ({told[:600]})")
        print(f"  {what}: exit {code} ({why})")

    one, two = place / "one", place / "two"
    if link_directory(one, two) and link_directory(two, one):
        refused(one / "compile.json", "namedPathNotFollowed", str(one), "a link that leads back to itself")
    else:
        print("  a link could not be made here: not checked")
    unlink_directory(one)
    unlink_directory(two)
    if os.name == "nt":
        refused(place / "*.json", "namedPathNotUsable", "*.json", "a wildcard")
        refused("NUL", "namedPathNotUsable", "device", "the name of a device")
        guard = str(place / "guard")
        owner = subprocess.run(["whoami"], capture_output=True, text=True).stdout.strip()
        # the inner directory keeps the right of this user; the outer one is left to the system alone
        subprocess.run(["icacls", str(place / "guard" / "in"), "/inheritance:r", "/grant", f"{owner}:(OI)(CI)F"], capture_output=True)
        subprocess.run(["icacls", guard, "/inheritance:r", "/grant", "*S-1-5-18:(OI)(CI)F"], capture_output=True)
        try:
            # the premise of the case: this user really may not look into the directory (a runner whose user holds
            # the right to bypass the access list, or an icacls that did not apply, would let the run go through,
            # which is right and says nothing about the refusal)
            try:
                os.listdir(guard)
                denied = False
            except PermissionError:
                denied = True
            if denied:
                refused(place / "guard" / "in" / "compile.json", "namedPathAccessDenied", guard, "a directory above the path that this user may not look at")
            else:
                print("  a directory above the path that this user may not look at: not checked here (this user can still list it after icacls)")
        finally:
            subprocess.run(["icacls", guard, "/reset"], capture_output=True)
            subprocess.run(["icacls", guard, "/reset", "/T"], capture_output=True)
    else:
        refused(place / "real" / "compile.json" / "x", "namedPathNotUsable", "compile.json", "a path below a file")
        if os.geteuid() != 0:
            os.chmod(place / "guard", 0)
            try:
                refused(place / "guard" / "in" / "compile.json", "namedPathAccessDenied", str(place / "guard" / "in"), "a directory this user may not pass through")
            finally:
                os.chmod(place / "guard", 0o755)
    ahead = place / "ahead"
    if link_directory(ahead, place / "real") and set_link_time(ahead, time.time() + 9 * 3600):
        code, why, _, told, established = ends(ahead / "compile.json")
        check(code == 0 and established, f"a link whose time lies nine hours ahead is followed like another (exit {code}, {why!r}: {told[:300]})")
        print(f"  a link whose time lies nine hours ahead: exit {code}")
    else:
        print("  a link with a time of its own could not be made here: not checked")
    unlink_directory(ahead)


def set_link_time(link, seconds):
    """Sets the last-write time of the link itself, not of what it leads to. False: not set."""
    if os.name != "nt":
        try:
            os.utime(link, (seconds, seconds), follow_symlinks=False)
            return True
        except (OSError, NotImplementedError):
            return False
    import ctypes
    from ctypes import wintypes
    api = ctypes.WinDLL("kernel32", use_last_error=True)
    api.CreateFileW.restype = wintypes.HANDLE
    api.CreateFileW.argtypes = [wintypes.LPCWSTR, wintypes.DWORD, wintypes.DWORD, ctypes.c_void_p, wintypes.DWORD, wintypes.DWORD, wintypes.HANDLE]
    api.SetFileTime.argtypes = [wintypes.HANDLE, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
    api.CloseHandle.argtypes = [wintypes.HANDLE]
    # FILE_WRITE_ATTRIBUTES; every sharing; OPEN_EXISTING; FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT
    handle = api.CreateFileW(str(link), 0x100, 7, None, 3, 0x02200000, None)
    if handle == wintypes.HANDLE(-1).value:
        return False
    stamp = int((seconds + 11644473600) * 10_000_000)
    moment = wintypes.FILETIME(stamp & 0xFFFFFFFF, stamp >> 32)
    done = api.SetFileTime(handle, None, None, ctypes.byref(moment))
    api.CloseHandle(handle)
    return bool(done) and abs(os.lstat(link).st_mtime - seconds) < 2


# The sections of this script, in the order in which they run. Each is independent of the others (its own
# copies of the fixture project in the temporary directory), so a part of them can be run alone: `--only`
# names sections, `--part i/n` takes the sections PARTS gives to part i of n. Every section belongs to
# exactly one part (checked at every start), so the parts together are the whole script.
SECTIONS = {
    "established": None, "instruct": None, "fixture": None,
    "pipe-syntax": lambda r, made: check_pipe_syntax(r, made),
    "required": lambda r, made: check_required(r, made),
    "shared": lambda r, made: check_shared(r, made),
    "display-texts": lambda r, made: check_display_texts(r, made),
    "draft": lambda r, made: check_draft(r, made),
    "cases": lambda r, made: check_cases(r, made),
    "output-columns": lambda r, made: check_output_columns(r, made),
    "contracts": lambda r, made: check_contracts(r, made),
    "capacity": lambda r, made: check_capacity(r, made),
    "ordering": lambda r, made: check_ordering(r, made),
    "compiled-replaced": lambda r, made: check_compiled_replaced(r, made),
    "read-file": lambda r, made: check_read_file(r, made),
    "package-read-file": lambda r, made: check_package_read_file(r, made),
    "edited": lambda r, made: check_edited(r, made),
    "signals": lambda r, made: check_signals(r, made),
    "layouts": lambda r, made: check_layouts(r, made),
    "cache": lambda r, made: check_cache(r, made),
    "build-time-code": lambda r, made: check_build_time_code(r, made),
    "race": None,
    "identity": lambda r, made: check_identity(r, made),
    "removal": lambda r, made: check_removal(r, made),
    "output-places": lambda r, made: check_output_places(r, made),
    "users-build": None,
    "lakefile": lambda r, made: check_lakefile(r, made),
    "packages": lambda r, made: check_packages(r, made),
    "git-packages": lambda r, made: check_git_packages(r, made),
    "formal-package": lambda r, made: check_formal_package(r, made),
    "package-places": lambda r, made: check_package_places(r, made),
    "named-paths": lambda r, made: check_named_paths(r, made),
    "concurrent": lambda r, made: check_concurrent(r, made),
    "interrupted": lambda r, made: check_interrupted(r, made),
    "left-over": lambda r, made: check_left_over(r, made),
    "memory": lambda r, made: check_memory(r, made),
    "usage": lambda r, made: check_usage(r, made),
    "without-toolchain": lambda r, made: check_without_toolchain(r, made),
}
# A measurement and no check: it runs only where `--only measure` names it.
MEASURE = {"measure": lambda r, made: measure(r, made)}
PARTS = {
    2: [["established", "instruct", "fixture", "pipe-syntax", "required", "shared", "display-texts", "draft", "cases", "output-columns", "compiled-replaced", "read-file", "package-read-file", "edited", "signals",
         "contracts", "capacity", "ordering", "formal-package"],
        ["layouts", "cache", "build-time-code", "race", "identity", "removal", "output-places", "users-build", "lakefile", "packages", "git-packages", "package-places", "named-paths",
         "concurrent", "interrupted", "left-over", "memory", "usage", "without-toolchain"]],
}


# Sections about what the definitions of the specification decide, carried by the same program code on every system: one
# system is enough for them, and `--os-only` leaves them out (as it leaves out the cases that are not in OS_CASES).
# The reports of the runs `--answers` copies are compared between the systems byte by byte, one of a verification with
# every kind of bad evidence among them (the job `agreement` of .github/workflows/product.yml).
ANY_SYSTEM = {"pipe-syntax", "required", "shared", "draft", "output-columns", "contracts", "capacity", "ordering"}
# Sections that build in the projects of the fixture themselves: never at the same time.
IN_FIXTURE = ["instruct", "fixture", "pipe-syntax"]
# The order in which the sections are started when several run at the same time: the longest first.
LONGEST = ["git-packages", "edited", "output-columns", "contracts", "cases", "package-places", "established", "instruct", "formal-package", "build-time-code"]


def sections_chosen(option, value):
    """The set of sections `--only a,b` or `--part i/n` names; None when the value names nothing usable."""
    if option == "--only":
        names = [n for n in value.split(",") if n]
        return set(names) if names and all(n in SECTIONS or n in MEASURE for n in names) else None
    m = re.fullmatch(r"([1-9][0-9]*)/([1-9][0-9]*)", value)
    if not m or int(m.group(2)) not in PARTS or int(m.group(1)) > int(m.group(2)):
        return None
    return set(PARTS[int(m.group(2))][int(m.group(1)) - 1])


def in_groups(names):
    """The sections as groups that may run at the same time, the longest first."""
    together = [n for n in names if n in IN_FIXTURE]
    groups = [[n] for n in names if n not in IN_FIXTURE] + ([together] if together else [])
    rank = lambda g: min(LONGEST.index(n) if n in LONGEST else len(LONGEST) for n in g)  # noqa: E731
    return sorted(groups, key=rank)


def no_core_dumps():
    """Some cases end Lean or the verifier by a signal on purpose (build-time-code, race): their memory holds
    gigabytes of mapped modules, and a system that keeps core dumps (WSL2 hands them to Windows) writes all of it
    to the disk, each time. The programs this script starts therefore write none. 1 and not 0, because Linux ignores
    0 when the dump goes to a program. How a program ended is seen all the same: by its exit code and its message."""
    try:
        import resource
    except ImportError:  # Windows
        return
    resource.setrlimit(resource.RLIMIT_CORE, (1, 1))


def main():
    if sys.version_info < (3, 10):
        print("this script needs Python 3.10 or later (it uses Path.write_text(newline=...)); found Python " + sys.version.split()[0])
        return 2
    sys.stdout.reconfigure(errors="replace", line_buffering=True)  # every line is printed when it is written: a long run shows where it is
    no_core_dumps()
    assert all(sorted(n for part in parts for n in part) == sorted(SECTIONS) for parts in PARTS.values()), "every section is in exactly one part"
    started = time.perf_counter()
    args = sys.argv[1:]
    jobs, os_only = sections.number(args, "--jobs", 1), sections.flag(args, "--os-only")
    answers = None
    chosen = None
    while len(args) >= 7 and args[-2] in ("--answers", "--part", "--only"):
        if args[-2] == "--answers":
            answers = Path(args[-1])
            answers.mkdir(parents=True, exist_ok=True)
        else:
            chosen = sections_chosen(args[-2], args[-1])
            if chosen is None:
                print(__doc__)
                return 2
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
    names = [n for n in {**SECTIONS, **MEASURE} if (n in chosen if chosen is not None else n in SECTIONS) and not (os_only and n in ANY_SYSTEM)]
    if jobs > 1 and len(names) > 1:
        common = [*args, *(["--answers", str(answers)] if answers else []), *(["--os-only"] if os_only else [])]
        return sections.run_apart(__file__, common, in_groups(names), jobs)
    env = lean_environment(formal)
    r = Runner(args[0], args[1], args[2], args[3], shop, env)
    before = fixture_state(shop)
    users = {fw: tree_state(shop / fw / "flowtract" / ".lake") for fw in ("dataform", "dbt")}
    ran, empty = [], []
    with tempfile.TemporaryDirectory(prefix="flowtract-check-verify-") as tmp:
        made = Made(Path(tmp) / "projects", shop, formal)
        made.shop = shop
        made.tmp.mkdir(parents=True, exist_ok=True)
        own = {"established": lambda: check_established(r, made, answers, tmp), "instruct": lambda: check_instruct(r, made, tmp), "fixture": lambda: check_fixture(r),
               "users-build": lambda: check_users_build(r, made, tmp), "race": lambda: check_race(r, made), "cases": lambda: check_cases(r, made, answers, os_only)}
        for name in names:
            section_started, runs_before, checks_before = time.perf_counter(), r.runs, CHECKS
            if name in own:
                own[name]()
            else:
                {**SECTIONS, **MEASURE}[name](r, made)
            ran.append(name)
            if CHECKS == checks_before and not (name == "signals" and os.name == "nt"):  # (the one section Windows skips as a whole)
                empty.append(f"the section {name} made no check")
            print(f"  [section {name}: {time.perf_counter() - section_started:.0f} s, {r.runs - runs_before} runs of flowtract-dev]")
        check_no_local_path(r, [shop, Path(tmp), Path(tmp).resolve(), Path.home(), r.dev.parent, r.verifier.parent, r.bundle, Path.cwd(), REPO])
    check(fixture_state(shop) == before, "no file of the fixture (artifacts, projects) was changed or added by the runs")
    for fw in ("dataform", "dbt"):
        check(tree_state(shop / fw / "flowtract" / ".lake") == users[fw], f"{fw}: the .lake directory of the fixture project is, file for file and byte for byte, what it was before the runs")
    if set(ran) != set(SECTIONS):
        print(f"only the sections {', '.join(ran)} of {len(SECTIONS)} were run: the number of checks below is theirs, and the whole is all the sections")
    return sections.finish(ran, CHECKS, r.runs, started, FAILURES + empty)


if __name__ == "__main__":
    sys.exit(main())
