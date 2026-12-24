import Flowtract
import Principles.Checks.Table

/-!
# Principles.Checks.Removed — what was taken out of the checks, and what stands in its place

One entry for each kind of check that was removed, merged or restricted to some systems: the theorems
that guarantee what it looked at, the checks that still look at what no theorem reaches, and the
reason. A theorem that no longer exists breaks the build. That a theorem really covers what a
removed check looked at is no part of this: people and reviewers read it (docs/check-inventory.md).
-/

namespace Principles.Checks

def removed : List Removed := [
  { what := "check_verify, cases: a verify run of its own for each of 12 kinds of bad evidence (wrong proof, omitted proof, own assumption without proof in two forms, native code, unstated assumption stated or not, edited goals, missing theorem, wrong witness, no proof), each in two output forms"
    provedBy := [``Flowtract.Verify.unaccepted_not_established, ``Flowtract.Verify.established_every_proposition]
    checkedBy := ["verify"]
    reason := "Merged, not dropped: every kind still goes through the build, the kernel and the report. That one accepted item cannot carry the others is the theorem. Still looked at: check_verify, cases: BAD_EVIDENCE, one project with 13 propositions, one per kind and one that is proved; the reason of each is read from the one report. A kind was added: a theorem put into the compiled module without a check of the kernel." },
  { what := "check_verify and check_counterexample: a second run of the same request only to compare the text form with the JSON form, where nothing about the text is asserted"
    provedBy := [``Flowtract.Verify.reports_same_items, ``Flowtract.Verify.result_forms_agree, ``Flowtract.Verify.reportJson_exit]
    checkedBy := ["verify", "counterexample"]
    reason := "Both forms are made from the same report by the same definitions; the connection (option, printing, exit code) is seen on every class of end. Still looked at: Both forms are run and compared in check_verify: established, bad evidence, sql-unsupported, does-not-build, time-limit; in check_counterexample: the committed counterexample, scene1, scene3, scene4, scene6, scene9, scene10." },
  { what := "check_verify, cases: after the bad cases the right proof was put back and verified again"
    provedBy := []
    checkedBy := ["verify"]
    reason := "Every case has a project of its own, so there is nothing to put back; that an earlier run leaves nothing behind is what left-over and edited check. Still looked at: check_verify, left-over (after an interrupted run) and edited (put back after a change); the proved proposition beside the bad ones in BAD_EVIDENCE." },
  { what := "check_verify, cases: the listed case of a renamed output column; output-columns: separate runs for another name, letter case, a space in the name, Japanese name, another type and a missing column"
    provedBy := [``Flowtract.mem_columnDifferences, ``Flowtract.columnDifferences_nil_iff, ``Flowtract.columns_differences_listed, ``Flowtract.established_columns]
    checkedBy := ["verify"]
    reason := "Merged: the differences are listed per position, so that one report shows them all. Still looked at: check_verify, output-columns: two runs with several differences each, every one looked for in the report; dbt once." },
  { what := "check_verify, instruct: seven kinds of changed generated files with a run each, the whole for Dataform, for dbt and for the fixture"
    provedBy := [``Flowtract.Effects.writeEffect_keeps_changes, ``Flowtract.Effects.unchanged_generated, ``Flowtract.Effects.writeEffect_input]
    checkedBy := ["verify"]
    reason := "Whether a file may be replaced is decided by one function of its content; that the shell asks it and obeys is seen on the kinds that are kept. Still looked at: check_verify, instruct: one kind of change for each of the three files (a line in the middle, another text under a generated first line, a file of the user) and --overwrite on the Dataform test system; the dbt fixture once with the committed Goals.lean as expectation." },
  { what := "check_verify, established: for dbt again --out with its refusals, the comparison of two equal runs and check --artifact requirement"
    provedBy := []
    checkedBy := ["verify"]
    reason := "Where an output is written and whether two runs agree does not depend on the framework: the framework is read by flowtract-read before. Still looked at: The same for Dataform; dbt: a verify in JSON whose report is compared between the systems." },
  { what := "check_verify, contracts: six instruct runs that wrote Goals.lean to compare it with the committed one"
    provedBy := []
    checkedBy := ["verify"]
    reason := "verify makes the goals again in every run and compares them; the separate run repeated that. Still looked at: check_verify, contracts: the member goalsModule of the report of verify, which says whether the module of the project is the one of this run; instruct itself: section instruct and one contract after a change." },
  { what := "check_verify, capacity: a run to see that a query without COUNT gets no premise about the capacity"
    provedBy := []
    checkedBy := ["verify"]
    reason := "The same fact is read from a report that is made anyway. Still looked at: check_verify, established: the reports of the test system have no such premise." },
  { what := "check_verify, measure: ten measured runs as a part of the check"
    provedBy := []
    checkedBy := ["verify"]
    reason := "A measurement is no check. Still looked at: --only measure; the times of all sections are printed and stand in the summary." },
  { what := "check_counterexample, scene1: the two candidates verified one after the other, each alone"
    provedBy := []
    checkedBy := ["counterexample"]
    reason := "Merged: every confirmed candidate has a row of its own. Still looked at: check_counterexample, scene1: one run with both candidates, each looked for in the report." },
  { what := "check_counterexample, scene4: a run in which the violated condition stands alone"
    provedBy := []
    checkedBy := ["counterexample"]
    reason := "Repeated the same confirmation with the same SQL. Still looked at: check_counterexample, scene4: the run with both conditions; scene2: a violated condition alone." },
  { what := "check_counterexample, scene10: two projects with refused candidates"
    provedBy := [``Flowtract.Verify.unconfirmed_not_counterexample]
    checkedBy := ["counterexample"]
    reason := "Merged. An item that is not confirmed never becomes a counterexample, whatever stands beside it. Still looked at: check_counterexample, scene10: one project with three candidates, the reason of each read from the report." },
  { what := "check_counterexample, committed: for dbt the runs for the text form, instruct and check"
    provedBy := []
    checkedBy := ["counterexample"]
    reason := "The candidate is checked against the translation, which is the same for both frameworks (check_translate compares them). Still looked at: The same for Dataform; dbt: one verify in JSON with goalsModule." },
  { what := "check_saved_results: for dbt a run without --save-result and a second run that saves"
    provedBy := []
    checkedBy := ["saved-results"]
    reason := "Neither depends on the framework. Still looked at: The same for Dataform; dbt: one run that saves, whose document is read back by docs." },
  { what := "check_saved_results, refusals: three of the altered documents whose first line was computed again (another notice, another headline, another trust statement)"
    provedBy := [``Flowtract.Verify.Saved.read_accepted, ``Flowtract.Verify.Saved.consistent_expected]
    checkedBy := ["saved-results"]
    reason := "All of them are refused by one comparison of the document with what its own content implies; which members it covers is the theorem. Still looked at: check_saved_results, refusals: a changed text, another format, an exit code that contradicts the rest, other SQL, another path of a source, no conditions, a member more, a key twice, no JSON, an earlier format, two files about one target." },
  { what := "check_translate, valid-orders: for dbt the eleven runs about the place of the output (--out, --overwrite, places the run reads)"
    provedBy := [``Flowtract.Effects.writeEffect_keeps_changes, ``Flowtract.Effects.writeEffect_input]
    checkedBy := ["translate"]
    reason := "Where a translation is written does not depend on the framework. Still looked at: check_translate, valid-orders: the same for Dataform." },
  { what := "check_translate, cases: the first of the two runs that compare a failure of the tool with itself"
    provedBy := []
    checkedBy := ["translate"]
    reason := "The case had been run already. Still looked at: The run of the listed case is the first one; one more run is compared with it." },
  { what := "check_translate: ten measured runs as a part of the check"
    provedBy := []
    checkedBy := ["translate"]
    reason := "A measurement is no check. Still looked at: --measure-runs <n>." },
  { what := "check_assess: on GitHub Actions a run of translate for every table and view of both projects"
    provedBy := []
    checkedBy := ["translate", "assess"]
    reason := "The same launches in two scripts of one job. Still looked at: check_translate, cases: the same runs of the same job, whose exit codes check_assess reads (--translated); without the option check_assess makes them itself." },
  { what := "Windows and macOS on GitHub Actions: the sections and cases that check_verify, check_counterexample and check_saved_results leave out with --os-only"
    provedBy := []
    checkedBy := ["verify", "counterexample", "saved-results", "translate"]
    reason := "What they look at is decided by definitions of the specification that are compiled from the same source for every system and get the same input; the interpretation of SQL is compared case by case (translate-cases.json). Still looked at: Linux on GitHub Actions and every developer machine run them; on every system: files, links, processes, limits, line ends, the build area, git packages, interruption, and the reports whose bytes the job agreement compares (among them the one with every kind of bad evidence, confirmed counterexamples and saved results)." } ]

/-- 題名: 除いた検査のどれにも、理由と、代わりになる定理か、残っている検査が書かれている -/
theorem removed_are_accounted : (removed.all (·.accounted table)) = true := by decide +kernel

end Principles.Checks
