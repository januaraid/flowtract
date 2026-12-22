import Flowtract.Verify.Counterexample
import Flowtract.GoogleSql.Core.Cases.ChurnScore

/-!
# Flowtract.Examples.Counterexamples — representative counterexamples

* `overflow_refutes` — an overflow in the select list, on a row the filter drops: the run fails in the
  model, and the place of the error is confirmed with it. The failure rests on an early evaluation
  (`overflow_only_early`), and the data say so.
* `null_score_refutes` — a prediction under a contract that permits a NULL score: the counterexample
  names the answer it assumes of the function.
-/

namespace Flowtract.Examples.Counterexamples

open Flowtract.Verify Flowtract.GoogleSql.Core
open Flowtract.GoogleSql.Core.Cases.ChurnScore (predict)

/-! ## An overflow on a row the filter drops -/

/-- `SELECT x + 1 FROM raw.t WHERE keep` -/
def guarded : Model where
  target := "mart.t"
  inputs := [⟨"raw.t", [⟨"x", .int64, .required, [], none⟩, ⟨"keep", .bool, .required, [], none⟩]⟩]
  nodes := [("mart.t", .table (.project [.call .add [.col 0, .lit .int64 (Value.int 1)]] (.filter (.col 1) (.scan "raw.t"))) [.int64])]

def largest : Counterexample where
  inputs := [("raw.t", [[Value.int 9223372036854775807, Value.bool false]])]
  shown := .failure .overflow
  cause := some ⟨"mart.t", ⟨[], some 0, [], [some (Value.int 9223372036854775807), some (Value.bool false)], .overflow⟩⟩
  reference := .early

theorem overflow_refutes : runRefutes guarded [] [] largest :=
  runRefutes_of plainWorld (fun _ => {}) rfl (by decide) (conforms_nil rfl) nofun (by same_run)

/-- The claim that the evaluation in the written order fails too is refuted: that run succeeds, without a row. -/
theorem overflow_only_early : (guarded.written plainWorld largest.db fun _ => {}).ok = true ∧
    (guarded.written plainWorld largest.db fun _ => {}).rows = [] := by decide

/-! ## An answer the contract permits -/

/-- 意味: スコアの範囲だけを約束し、NULL を許す契約。失敗はしない。 -/
def weak : GoogleSql.Core.Contract where
  callee := predict
  form := .rowwise [.int64] [("score", .float64)]
  inputs := ["customer_id"]
  rows := { min := 1, max := some 1 }
  fails := Clause.never

def scores : Model where
  target := "mart.scores"
  inputs := [⟨"raw.customers", [⟨"customer_id", .int64, .required, [], none⟩]⟩]
  contracts := [{ index := 0, callee := predict, form := weak.form, inputs := weak.inputs, consts := [], rows := weak.rows, same := none, digest := "" }]
  nodes := [("mart.scores", .table (.rowwise predict [] [0] 1 (.scan "raw.customers")) [.int64, .float64])]

/-- どの行にも、スコアがある。 -/
def everyScore : ReqDef := ⟨"mart.scores", [⟨"customer_id", .int64⟩, ⟨"score", .float64⟩], fun _ t => ∀ r ∈ t, r[1]? ≠ some none⟩

def noScore : Counterexample where
  inputs := [("raw.customers", [[Value.int 1]])]
  answers := [⟨"mart.scores", [0, 1], predict, [], [[Value.int 1]], some [[none]]⟩]
  shown := .success [[Value.int 1, none]]

theorem null_score_refutes : postRefutes scores [weak] everyScore [] noScore := by
  refine postRefutes_of ⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => .ok [[none]]⟩ (fun _ => {}) rfl (by decide) ?_ nofun (by same_run)
    (by intro h; exact h _ (List.mem_singleton.2 rfl) rfl)
  have ok : ∀ a, weak.Permits a (.ok [[none]]) := fun a => by
    refine ⟨⟨?_, by simp [weak, RowCount.has]⟩, trivial⟩
    intro r hr; cases List.mem_singleton.1 hr; decide
  refine Counterexample.world_conforms ?_ ?_
  · intro n c hc
    cases List.mem_singleton.1 (show c ∈ [weak] from hc)
    exact ⟨fun _ a _ => ok a, nofun⟩
  · intro x hx c hc _
    cases List.mem_singleton.1 hx
    cases List.mem_singleton.1 (show c ∈ [weak] from hc)
    exact ⟨rfl, fun _ => ok _⟩

end Flowtract.Examples.Counterexamples
