import Flowtract.Examples.EndToEnd
import Flowtract.Examples.Fixtures
import Flowtract.Report

/-!
# Flowtract.Examples.Report — the verification report of the end-to-end example

The report of `Flowtract.Examples.EndToEnd` (`mart.sales` holds the amount of every order,
if every order has an amount), in three situations:

* `established` — the verification is established. One proposition is proved; the stated
  assumption it is proved under is listed (whether it holds on the data is to be
  confirmed outside); the condition without a formal proposition is listed as not
  formalized and changes nothing; what is not guaranteed is listed. Exit class: success.
* `noEvidence` — no proof was presented. The proposition is reported as not proved with
  the reason "no evidence" — not as refuted and not as unknown — and the failed condition
  is named. Exit class: not established.
* `foreignEvidence` — the proof presented was produced against another specification
  text. The input is unusable: this is not reported as a lack of proof.

And the report of the equivalence verification of `Flowtract.Examples.Fixtures`
(`equivalence`): it names both versions and the observed columns, and without a
preservation proof it is not established.
-/

namespace Flowtract.Examples.ReportExample

open Flowtract Flowtract.Sql Flowtract.Examples Flowtract.Examples.EndToEnd

-- The decisions below unfold whole reports; the default limit of the elaborator is too
-- low for them.
set_option maxRecDepth 100000

def established : Report := mkReport c req

theorem established_passes :
    established.established = true ∧ established.failed = [] := by decide

/-- The proposition: proved, with the assumption it is proved under and the evidence. -/
theorem established_obligations :
    established.obligations =
      [{ key := ("ORDERS-PRESERVED", .post), statement := "req:mart.sales:orders-preserved"
         assumptions := [aNN], result := .proved, reasons := []
         attempts := [{ verdict := .proved, kernelChecked := true
                        observation := .proof true true true .witnessed .witnessed
                        binding := ⟨[("lean", "4.36.0"), ("flowtract", "0.7")], "spec:1"⟩
                        provenanceCurrent := true
                        artifact := .proof "proof:orders-preserved" [aNN] }] }] := by decide

/-- The stated assumption is listed; the report says nothing about the data. The
condition without a formal proposition is listed as it is written, and the verification
is established all the same: exit class success. -/
theorem established_assumptions :
    established.assumptions = [aNN] ∧
    established.unformalized = ["売上金額の通貨は円である"] ∧
    established.exitClass = .success := by decide

/-- Support: both nodes are inside the formalized fragment. The function table shows, per
function, the level shown to users, the scope of the semantics over the registered
signatures and the state of the completeness claim. Every registered signature has full
semantics, yet **no function is shown as fully supported**: no completeness claim has been
reviewed against the official reference. Nothing is shown as implemented by the
product. -/
theorem established_support :
    established.closure = .supported ∧
    established.nodes = [⟨"stg.orders", "sql:stg", .supported⟩, ⟨"mart.sales", "sql:mart", .supported⟩] ∧
    established.functions.map (fun x => (x.fn, x.level, x.registered, x.completeness)) =
      [("$add", .partialDomain, .full, .incomplete),
       ("$equal", .partialDomain, .full, .incomplete),
       ("$less", .partialDomain, .full, .incomplete),
       ("$not", .partialDomain, .full, .declaredUnreviewed),
       ("$is_null", .partialDomain, .full, .declaredUnreviewed),
       ("ABS", .partialDomain, .full, .incomplete),
       ("$and", .partialDomain, .full, .declaredUnreviewed),
       ("$or", .partialDomain, .full, .declaredUnreviewed)] ∧
    established.functions.all (fun x => !x.implemented && !x.implProved) = true ∧
    established.signatures.all (fun x => !x.implemented) = true := by decide

/-- No counterexample. What is not guaranteed is listed. -/
theorem established_limits :
    established.refutations = [] ∧
    established.notGuaranteed = [.successNotCovered ("ORDERS-PRESERVED", .post)] := by decide

/-! ### No proof presented -/

def noEvidence : Report := mkReport c { req with evidence := [] }

theorem not_attempted :
    noEvidence.established = false ∧ noEvidence.failed = [.obligations] ∧
    noEvidence.obligations.map (fun x => (x.result, x.reasons, x.attempts)) =
      [(.notProved, [.noEvidence], [])] ∧
    noEvidence.refutations = [] ∧ noEvidence.exitClass = .notEstablished := by decide

/-! ### Evidence of another specification text -/

def foreignEvidence : Report :=
  mkReport c { req with
    evidence := [{ ev with binding := { ev.binding with specDigest := "spec:0" } }] }

/-- The proof itself is accepted for the generated goal, but it does not belong to this
run: the input is unusable, which is a different exit class from a missing proof. -/
theorem foreign_evidence_unusable :
    foreignEvidence.failed = [.bindings] ∧ foreignEvidence.exitClass = .unusableInput ∧
    foreignEvidence.obligations.map (fun x => (x.result, x.attempts.map (·.provenanceCurrent))) =
      [(.proved, [false])] := by decide

/-! ### The report of an equivalence verification -/

def equivalence : EquivReport := mkEquivReport c₀ equiv₀

/-- The equivalence report is established; it names the old and the new version, the
observed columns and the stated assumptions (to be confirmed outside). -/
theorem equivalence_established :
    equivalence.established = true ∧ equivalence.exitClass = .success ∧
    equivalence.old = old₀ ∧ equivalence.new = impl₀.version ∧
    equivalence.observedColumns = some [0] ∧
    equivalence.assumptions = equivSpec₀.assumptions ∧
    equivalence.attempts.map (·.verdict) = [.proved] := by decide

/-- Without a preservation proof the equivalence is not established: the only failed
condition is the proof, and the exit class is "not established". -/
theorem equivalence_without_proof :
    (mkEquivReport c₀ { equiv₀ with evidence := [] }).failed = [.preservation] ∧
    (mkEquivReport c₀ { equiv₀ with evidence := [] }).exitClass = .notEstablished := by decide

end Flowtract.Examples.ReportExample
