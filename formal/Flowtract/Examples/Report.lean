import Flowtract.Examples.EndToEnd
import Flowtract.Report

/-!
# Flowtract.Examples.Report — the verification report of the end-to-end example

The report of `Flowtract.Examples.EndToEnd` (`mart.sales` holds the amount of every order,
if every order has an amount), in three situations:

* `released` — the release passes. One proposition is proved; the approved assumption is
  confirmed on the release snapshot; the row-count test may be omitted, a test whose
  meaning is not registered remains; what is not guaranteed is listed.
* `noDataCheck` — the same proof, but no check of the assumption on the snapshot. The
  proposition is still reported as **proved**; the assumption is reported as **not
  checked**; the release does not pass and no test may be omitted. Proof and data check
  are separate results.
* `notApproved` — the same proof, but no human has approved the requirement. The
  proposition is still reported as **proved**; the approval is reported as **not
  approved**; the proof gate does not pass. Proof and approval are separate results.
* `noEvidence` — no proof was presented. The proposition is reported as "no evidence" —
  not as refuted and not as unknown — and the failed gate condition is named.
-/

namespace Flowtract.Examples.ReportExample

open Flowtract Flowtract.Sql Flowtract.Examples.EndToEnd

-- The decisions below compare the wording of the source text; the default limit of the
-- elaborator is too low for strings of this length.
set_option maxRecDepth 100000

/-- A test whose meaning is not in the test registry. -/
def freshnessTest : TestSpec :=
  { name := "mart.sales is fresh", requirement := "ORDERS-PRESERVED", property := "test:freshness" }

def released : Report := mkReport c .release rel [rowCountTest, freshnessTest]

theorem released_passes :
    released.decision = true ∧ released.failed = [] ∧ released.recordBlockers = [] := by decide

/-- The proposition: proved, with the assumption it is proved under and the evidence. -/
theorem released_obligations :
    released.obligations =
      [{ key := ("ORDERS-PRESERVED", .post), statement := "req:mart.sales:orders-preserved"
         assumptions := [aNN], conclusion := .proved
         attempts := [{ verdict := .proved, kernelChecked := true
                        observation := .proof true true true .witnessed .witnessed
                        binding := ⟨[("lean", "4.36.0"), ("flowtract", "0.7")], "req:1"⟩
                        provenanceCurrent := true
                        artifact := .proof "proof:orders-preserved" [aNN] }] }] := by decide

/-- The approval state and the four aspects of the proof gate, each on its own. -/
theorem released_aspects :
    released.approval = ⟨[], true, .approved⟩ ∧
    [Aspect.approval, .consistency, .provenance, .proof].map released.aspect =
      [true, true, true, true] ∧
    released.observedViolations = [] := by decide

/-- The data check of the assumption — a separate result. -/
theorem released_assumptions :
    released.assumptions = [⟨aNN, false, .confirmed⟩] ∧ released.openAssumptions = [] := by decide

/-- Tests: one may be omitted, one remains, with the reason. -/
theorem released_tests :
    released.tests = [⟨rowCountTest, true, []⟩, ⟨freshnessTest, false, [.unregistered]⟩] ∧
      released.remainingTests = [freshnessTest] := by decide

/-- Support: both nodes are inside the formalized fragment. The function table shows, per
function, the level shown to users, the scope of the semantics over the registered
signatures and the state of the completeness claim. Every registered signature has full
semantics, yet **no function is shown as fully supported**: no completeness claim has been
reviewed against the official reference. Nothing is shown as implemented by the
product. -/
theorem released_support :
    released.closure = .supported ∧
    released.nodes = [⟨"stg.orders", "sql:stg", .supported⟩, ⟨"mart.sales", "sql:mart", .supported⟩] ∧
    released.functions.map (fun x => (x.fn, x.level, x.registered, x.completeness)) =
      [("$add", .partialDomain, .full, .incomplete),
       ("$equal", .partialDomain, .full, .incomplete),
       ("$less", .partialDomain, .full, .incomplete),
       ("$not", .partialDomain, .full, .declaredUnreviewed),
       ("$is_null", .partialDomain, .full, .declaredUnreviewed),
       ("ABS", .partialDomain, .full, .incomplete),
       ("$and", .partialDomain, .full, .declaredUnreviewed),
       ("$or", .partialDomain, .full, .declaredUnreviewed)] ∧
    released.functions.all (fun x => !x.implemented && !x.implProved) = true ∧
    released.signatures.all (fun x => !x.implemented) = true := by decide

/-- Full verification: no preservation obligation, nothing inherited, no counterexample.
What is not guaranteed is listed. -/
theorem released_limits :
    released.preservation = .notRequired ∧ released.inheritance = [] ∧
    released.refutations = [] ∧
    released.notGuaranteed =
      [.excluded c3 "reason:currency-not-in-data", .excluded c4 "reason:decided-in-Q1",
       .successNotCovered ("ORDERS-PRESERVED", .post)] := by decide

/-! ### The same proof without a data check -/

def noDataCheck : Report := mkReport c .release { rel with checks := [] } [rowCountTest]

theorem proved_but_not_released :
    noDataCheck.decision = false ∧ noDataCheck.proofGate = true ∧
    noDataCheck.obligations.map (·.conclusion) = [.proved] ∧
    noDataCheck.releaseConditions =
      [(.proofGate, true), (.snapshot, true), (.assumptionsConfirmed, false), (.policy, true)] ∧
    noDataCheck.assumptions = [⟨aNN, false, .noCheck⟩] ∧
    noDataCheck.openAssumptions = [aNN] ∧
    noDataCheck.tests = [⟨rowCountTest, false, [.releaseGateNotPassed]⟩] ∧
    noDataCheck.remainingTests = [rowCountTest] := by decide

/-! ### The same proof without approval -/

def notApproved : Report :=
  mkReport c .proof { rel with proof := { req with history := [] } } []

theorem proved_but_not_approved :
    notApproved.decision = false ∧
    notApproved.obligations.map (·.conclusion) = [.proved] ∧
    notApproved.approval = ⟨[], true, .notApproved⟩ ∧
    [Aspect.approval, .consistency, .provenance, .proof].map notApproved.aspect =
      [false, true, true, true] ∧
    notApproved.failed = [.approval] := by decide

/-! ### No proof presented -/

def noEvidence : Report :=
  mkReport c .proof { rel with proof := { req with evidence := [] } } []

theorem not_attempted :
    noEvidence.decision = false ∧ noEvidence.failed = [.obligations] ∧
    noEvidence.obligations.map (fun x => (x.conclusion, x.attempts)) = [(.noEvidence, [])] ∧
    noEvidence.refutations = [] := by decide

/-! ### An explanation next to the report -/

def note : ReportNote := ⟨.ai "review-model", released, "explanation:release-summary"⟩

/-- The note is shown with the report it was written for, and as stale with another. -/
theorem note_bound :
    (present c .release rel [rowCountTest, freshnessTest] [note]).notes.length = 1 ∧
    (present c .release { rel with checks := [] } [rowCountTest] [note]).stale.length = 1 ∧
    (present c .release { rel with checks := [] } [rowCountTest] [note]).notes.length = 0 := by
  decide

end Flowtract.Examples.ReportExample
