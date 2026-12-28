import Flowtract.Verify.Counterexample
import Flowtract.GoogleSql.Core.Cases.ChurnScore
import Flowtract.GoogleSql.Tree.Convert

/-!
# Flowtract.Examples.Counterexamples — representative counterexamples

* `overflow_refutes` — an overflow in the select list, on a row the filter drops: the run fails in the
  model, and the place of the error is confirmed with it. The failure rests on an early evaluation
  (`overflow_only_early`), and the data say so.
* `beside_refutes`, `guarded_in_not_written` — a pipeline with a subquery inside an expression: a division that fails in
  the evaluation as written is confirmed so, one that only the operand of a guarded `IN` meets is not.
* `kept_row_refutes`, `dropped_row_not_written` — a division that fails on a kept row beside an overflow possible on a dropped row
  only: the division is the error of the evaluation as written, the overflow is not.
* `null_score_refutes` — a prediction under a contract that permits a NULL score: the counterexample
  names the answer it assumes of the function.
* `renamed_refutes` — a requirement that `UPPER` breaks: the counterexample states the values of two functions Flowtract does
  not fix, one that rests on its arguments and one that belongs to a node.
-/

namespace Flowtract.Examples.Counterexamples

open Flowtract.Verify Flowtract.GoogleSql.Core
open Flowtract.GoogleSql.Core.Cases.ChurnScore (predict)

/-! ## An overflow on a row the filter drops -/

/-- `SELECT x + 1 FROM raw.t WHERE keep` -/
def guarded : Model where
  target := "mart.t"
  inputs := [⟨"raw.t", [⟨"x", .int64, .required, [], none, false⟩, ⟨"keep", .bool, .required, [], none, false⟩], .never, false⟩]
  nodes := [("mart.t", .table (.project [.call .add [.col 0, .lit .int64 (Value.int 1)]] (.filter (.col 1) (.scan "raw.t"))) [.int64])]

def largest : Counterexample where
  inputs := [("raw.t", [[Value.int 9223372036854775807, Value.bool false]])]
  shown := .failure .overflow
  cause := some ⟨"mart.t", ⟨[], some 0, [], [some (Value.int 9223372036854775807), some (Value.bool false)], .overflow⟩⟩
  reference := .early

theorem overflow_refutes : runRefutes guarded [] [] largest :=
  runRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel) (conforms_nil rfl) nofun (by same_run)

/-- The claim that the evaluation in the written order fails too is refuted: that run succeeds, without a row. -/
theorem overflow_only_early : (guarded.written plainWorld largest.db fun _ => {}).ok = true ∧
    (guarded.written plainWorld largest.db fun _ => {}).rows = [] := by decide

/-! ## A failure beside a subquery, and one inside -/

def ten : Expr := .lit .int64 (Value.int 10)

/-- 意味: `raw.t` の列 `x` を読んで `mart.t` を作る、1 つのノードのモデル。 -/
def readsX (q : Rel) (t : SqlType) : Model where
  target := "mart.t"
  inputs := [⟨"raw.t", [⟨"x", .int64, .required, [], none, false⟩], .never, false⟩]
  nodes := [("mart.t", .table q [t])]

/-- `SELECT DIV(10, x) FROM raw.t WHERE x IN (SELECT x FROM raw.t)` -/
def beside : Model := readsX (.project [.call .div [ten, .col 0]] (.filter (.col 2) (.apply .scalar 2
  (GoogleSql.Tree.inSub 1 (.scan "raw.t")) (.project [.col 0, .col 0] (.scan "raw.t"))))) .int64

/-- `SELECT IF(x = 0, FALSE, DIV(10, x) IN (SELECT x FROM raw.t)) FROM raw.t` -/
def guardedIn : Model := readsX (.project [.ite (.call .eq [.col 0, .lit .int64 (Value.int 0)]) (.lit .bool (Value.bool false)) (.col 2)]
  (.apply .scalar 2 (GoogleSql.Tree.inSub 1 (.scan "raw.t")) (.project [.col 0, .call .div [ten, .col 0]] (.scan "raw.t")))) .bool

/-- 意味: `x` が 0 の行 1 つで、0 による除算が起こる、というデータ。 -/
def zero (r : Reference) : Counterexample where
  inputs := [("raw.t", [[Value.int 0]])]
  shown := .failure .divByZero
  reference := r

theorem beside_refutes : runRefutes beside [] [] (zero .written) :=
  runRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel) (conforms_nil rfl) nofun (by same_run)

theorem guarded_in_refutes : runRefutes guardedIn [] [] (zero .early) :=
  runRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel) (conforms_nil rfl) nofun (by same_run)

/-- The division that `IF` guards fails beside the row, so the data cannot say that the evaluation as written fails. -/
theorem guarded_in_not_written : ¬ (zero .written).WrittenShows guardedIn plainWorld fun _ => {} := by decide

/-! ## Two errors, of which only one is met in the written order -/

/-- `SELECT DIV(10, x) + (9223372036854775807 + y) FROM raw.t WHERE y = 0` -/
def twoErrors : Model where
  target := "mart.t"
  inputs := [⟨"raw.t", [⟨"x", .int64, .required, [], none, false⟩, ⟨"y", .int64, .required, [], none, false⟩], .never, false⟩]
  nodes := [("mart.t", .table (.project [.call .add [.call .div [ten, .col 0], .call .add [.lit .int64 (Value.int 9223372036854775807), .col 1]]]
    (.filter (.call .eq [.col 1, .lit .int64 (Value.int 0)]) (.scan "raw.t"))) [.int64])]

/-- 意味: 残る行 `(0, 0)` と、WHERE が除く行 `(3, 1)` で、エラー `e` が起こる、というデータ。 -/
def twoRows (e : Err) (r : Reference) (c : Option NodeCause := none) : Counterexample where
  inputs := [("raw.t", [[Value.int 0, Value.int 0], [Value.int 3, Value.int 1]])]
  shown := .failure e
  cause := c
  reference := r

/-- The division fails on the kept row. The evaluation as written has this one reason, with its place. -/
def division : NodeCause := ⟨"mart.t", ⟨[], some 0, [0], [some (Value.int 0), some (Value.int 0)], .divByZero⟩⟩

theorem kept_row_refutes : runRefutes twoErrors [] [] (twoRows .divByZero .written (some division)) :=
  runRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel) (conforms_nil rfl) nofun (by same_run)

theorem dropped_row_refutes : runRefutes twoErrors [] [] (twoRows .overflow .early) :=
  runRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel) (conforms_nil rfl) nofun (by same_run)

/-- The overflow needs the dropped row, so the data cannot say that the evaluation as written shows it, although that evaluation
fails as well. -/
theorem dropped_row_not_written : (twoErrors.written plainWorld (twoRows .overflow .written).db fun _ => {}).ok = false ∧
    ¬ (twoRows .overflow .written).WrittenShows twoErrors plainWorld fun _ => {} := by decide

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
  inputs := [⟨"raw.customers", [⟨"customer_id", .int64, .required, [], none, false⟩], .never, false⟩]
  contracts := [{ index := 0, callee := predict, form := weak.form, inputs := weak.inputs, consts := [], rows := weak.rows, same := none, digest := "" }]
  nodes := [("mart.scores", .table (.rowwise predict [] [0] 1 (.scan "raw.customers")) [.int64, .float64])]

/-- どの行にも、スコアがある。 -/
def everyScore : ReqDef := ⟨"mart.scores", [⟨"customer_id", .int64⟩, ⟨"score", .float64⟩], fun _ t => ∀ r ∈ t, r[1]? ≠ some none⟩

def noScore : Counterexample where
  inputs := [("raw.customers", [[Value.int 1]])]
  answers := [⟨"mart.scores", [0, 1], predict, [], [[Value.int 1]], some [[none]]⟩]
  shown := .success [[Value.int 1, none]]

theorem null_score_refutes : postRefutes scores [weak] everyScore [] noScore := by
  refine postRefutes_of ⟨fun _ => .ofDay 0 (by decide), .plain, fun _ _ _ => .ok [[none]], fun _ => .plain⟩ (fun _ => {}) rfl (by decide +kernel) ?_ nofun (by same_run)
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

/-! ## Values of functions Flowtract does not fix -/

/-- `SELECT UPPER(name), SESSION_USER() FROM raw.t` -/
def users : Model where
  target := "mart.t"
  inputs := [⟨"raw.t", [⟨"name", .string, .required, [], none, false⟩], .never, false⟩]
  nodes := [("mart.t", .table (.project [.call (.builtin (.text .upper)) [.col 0], .call (.builtin (.other .sessionUser)) []] (.scan "raw.t"))
    [.string, .string])]

/-- どの名前も、入力に在るとおりに出力される。 -/
def sameNames : ReqDef := ⟨"mart.t", [⟨"name", .string⟩, ⟨"made_by", .string⟩], fun db t => ∀ r ∈ t, ∃ rows, db "raw.t" = some rows ∧ ∃ s ∈ rows, r[0]? = s[0]?⟩

/-- The name `é` becomes `É`. `UPPER` rests on its argument alone; the user of the run belongs to the node. -/
def renamed : Counterexample where
  inputs := [("raw.t", [[Value.str "é"]])]
  builtins := [⟨.text .upper, [Value.str "é"], .ok (Value.str "É"), none⟩,
               ⟨.other .sessionUser, [], .ok (Value.str "batch@example.com"), some "mart.t"⟩]
  shown := .success [[Value.str "É", Value.str "batch@example.com"]]
  note := "a name is written in capital letters"

theorem renamed_refutes : postRefutes users [] sameNames [] renamed := by
  refine postRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel) (conforms_nil rfl) nofun (by same_run) ?_
  intro h
  obtain ⟨_, e, s, hs, q⟩ := h _ (List.mem_singleton.2 rfl)
  cases e
  cases List.mem_singleton.1 hs
  exact absurd q (by decide)

end Flowtract.Examples.Counterexamples
