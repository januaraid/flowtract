import Flowtract.Examples.EndToEnd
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
-/

namespace Flowtract.Examples.ReportExample

open Flowtract Flowtract.Examples Flowtract.Examples.EndToEnd

-- The decisions below unfold whole reports; the default limit of the elaborator is too
-- low for them.
set_option maxRecDepth 100000

def established : Report := mkReport c req

theorem established_passes :
    established.established = true ∧ established.failed = [] := by decide

/-- The proposition: proved, with the assumption it is proved under, the evidence, and the
assumption the accepted proof uses, which is about an input other than the target. -/
theorem established_obligations :
    established.obligations =
      [{ key := ("ORDERS-PRESERVED", .post), statement := "req:mart.sales:orders-preserved"
         assumptions := [aNN], result := .proved, reasons := []
         attempts := [{ verdict := .proved, kernelChecked := true
                        observation := .proof true true true .witnessed .witnessed
                        binding := ⟨[("lean", "4.36.0"), ("flowtract", "0.7")], "spec:1"⟩
                        provenanceCurrent := true
                        artifact := .proof "proof:orders-preserved" [aNN] }]
         used := [⟨aNN, some .otherInputs, some .author⟩], coverage := none }] := by decide

/-- 題名: 例: 毎回作り直す通常のテーブルの報告書には、更新前の状態についての文ごとのまとめが無い

The target is an ordinary table, rebuilt at every run: there is no state before the run,
so the rows carry no coverage of pre-run states and the report has no summary per
statement. -/
theorem established_no_prestate_notion : established.statementCoverage = [] := by decide

/-- 題名: 例: 成立した報告書は、前提を宣言したテーブルと「外部確認が必要」とともに挙げ、形式命題の無い条件を書かれたとおりに挙げる

The stated assumption is listed with the table it declares and its use: the accepted
proof has it as a hypothesis, so it needs confirmation outside; the report says nothing
about the data. The condition without a formal proposition is listed as it is written, and
the verification is established all the same: exit class success. -/
theorem established_assumptions :
    established.assumptions = [aNN] ∧
    established.assumptionRows =
      [⟨aNN, ["raw.orders"], some .otherInputs, some .author, .needsConfirmation⟩] ∧
    established.unformalized = ["売上金額の通貨は円である"] ∧
    established.exitClass = .success := by decide

/-- 題名: 例: 検証が成立した報告では、依存閉包のどのノードも対応範囲内である

Support: both nodes are inside the supported range. -/
theorem established_support :
    established.closure = .supported ∧
    established.nodes = [⟨"stg.orders", "sql:stg", .supported, none, []⟩, ⟨"mart.sales", "sql:mart", .supported, none, []⟩] := by
  decide

/-- No counterexample. -/
theorem established_limits : established.refutations = [] := by decide

/-! ### No proof presented -/

def noEvidence : Report := mkReport c { req with evidence := [] }

/-- 題名: 例: 証拠の無い依頼の報告書は成立せず、命題は理由「証拠なし」で未証明、終了の大分類は「成立しない」 -/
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

end Flowtract.Examples.ReportExample
