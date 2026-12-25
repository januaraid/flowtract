import ShopMath.Goals
import Flowtract.GoogleSql.Core.Several
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# ShopMath.Proofs — proofs that use Mathlib, and the evidence

The goals are the definitions of the generated module `ShopMath.Goals`
(`flowtract instruct --task prove`).

Where Mathlib is used: the statement `ShopMath.amountsAtLeastOne` is written with
`Set.Ici`, and its proof uses `Set.mem_Ici`; the proof of `ShopMath.totalAtLeastCount`
uses the theorem `List.length_nsmul_le_sum` of Mathlib (a list all of whose elements are
at least `n` has a sum of at least its length times `n`) and `nsmul_one`.

The first part (the definitions `qualifies`, `outputOf`, `expectedRows` and the namespace
`ProofAux`) is that of the proofs of the fixture project (`Shop.Proofs` and
`Shop.Requirements` of testdata/shop/dataform/flowtract), repeated here so that the
example stands alone: every table the query may return is a permutation of
`expectedRows orders`. Here these definitions are part of the proofs, not of the
requirement system.
-/

namespace ShopMath

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

/-- The name of the external input table of orders.

意味: 注文の外部入力テーブルの名前。 -/
def ordersTable : String := "flowtract-fixture.raw.orders"

/-- Whether an order row qualifies: it is not cancelled (`is_cancelled` is FALSE, not
NULL) and its amount is a number greater than zero (not NULL).

意味: 注文の行が「有効」かどうか。取消でなく（`is_cancelled` が FALSE。NULL は有効としない）、
金額（`amount_cents`）が NULL でない正の数である。

例: `[1, 10, 500, FALSE]` は有効。`[2, 10, 500, TRUE]`、`[3, 10, 0, FALSE]`、
`[4, 10, NULL, FALSE]`、`[5, 10, 500, NULL]` は有効でない。 -/
def qualifies (order : Row) : Bool :=
  match order[2]?, order[3]? with
  | some (some (Datum.int amount)), some (some (Datum.bool false)) => decide (0 < amount)
  | _, _ => false

/-- The row of the final table for an order row: its first three values (`order_id`,
`customer_id`, `amount_cents`).

意味: 注文の行から作られる、最終テーブルの行。先頭の 3 つの値（注文番号、顧客番号、金額）。

例: `[1, 10, 500, FALSE]` からは `[1, 10, 500]`。 -/
def outputOf (order : Row) : Row := order.take 3

/-- The rows the final table is required to hold, for a table of orders: the output row of
every qualifying order, once per order row.

意味: 注文のテーブルに対して、最終テーブルが持つべき行の全体。有効な注文の行それぞれについて、
その出力の行を 1 つずつ。

例: 注文が `[1, 10, 500, FALSE]`、`[2, 10, 500, TRUE]` なら、`[1, 10, 500]` の 1 行。 -/
def expectedRows (orders : Table) : Table := (orders.filter qualifies).map outputOf

namespace ProofAux

/-- The WHERE condition of the model, as the list of the parts AND joins: `NOT is_cancelled`, `0 < amount_cents`. -/
abbrev keeps : Expr := .conn false [.call .not [.col 3], .call .lt [.lit .int64 (Value.int 0), .col 2]]

/-- The query of the model as the core runs it. -/
abbrev plan : Rel := .project [.col 0, .col 1, .col 2] (.filter keeps (.scan "flowtract-fixture.raw.orders"))

/-- **The condition keeps exactly the qualifying orders.** -/
theorem keeps_eq (env : Env) (a b c d : Value) (rest : Row) (hc : c.HasType .int64) (hd : d.HasType .bool) :
    (keeps.eval env (Row.full []) (Row.full (a :: b :: c :: d :: rest))).val.isTrue = qualifies (a :: b :: c :: d :: rest) := by
  rcases Value.int_cases hc with rfl | ⟨n, rfl, -⟩ <;> rcases Value.bool_cases hd with rfl | ⟨_ | _, rfl⟩ <;>
    first
    | rfl
    | (by_cases hn : 0 < n <;>
        simp [Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, Fn.app, strict1, strict2, Flowtract.GoogleSql.Core.cmp, ltD,
          EDen.conn, EDen.is, Value.isBoolish, Value.isTrue, Value.int, qualifies, hn])

/-- **What the query makes of rows of the declared types**: the expected rows. -/
theorem rows_eq (env : Env) (rows : Table)
    (typed : ∀ r ∈ rows, r.Typed [.int64, .int64, .int64, .bool, .timestamp, .timestamp]) :
    (rows.filter fun r => (keeps.eval env (Row.full []) r.full).val.isTrue).map
      (rowOf (exprsOf env (Row.full []) [.col 0, .col 1, .col 2])) = expectedRows rows := by
  have shape : ∀ r ∈ rows, ∃ a b c d rest, r = a :: b :: c :: d :: rest ∧ c.HasType .int64 ∧ d.HasType .bool := by
    intro r hr
    match r, typed r hr with
    | a :: b :: c :: d :: rest, ht =>
      simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at ht
      exact ⟨a, b, c, d, rest, rfl, ht.2.2.1, ht.2.2.2.1⟩
  rw [expectedRows, List.filter_congr fun r hr => ?_]
  · refine List.map_congr_left fun r hr => ?_
    obtain ⟨a, b, c, d, rest, rfl, -, -⟩ := shape r (List.mem_filter.1 hr).1
    rfl
  · obtain ⟨a, b, c, d, rest, rfl, hc, hd⟩ := shape r hr
    exact keeps_eq env a b c d rest hc hd

/-- Normal execution and the statement `s`, as one proposition (`goals_iff`). -/
abbrev Both (s : ReqDef) : Prop :=
  Closure.Goal (ShopMath.Goals.model.decls []) ShopMath.Goals.model.required ShopMath.Goals.model.nodes ShopMath.Goals.model.target
    (assumeOf ShopMath.Goals.model []) (postOf s)

/-- **Normal execution and any statement that every permutation of the expected rows satisfies.** -/
theorem table_goal (s : ReqDef)
    (h : ∀ [RunMoment] db orders t, db ordersTable = some orders → (expectedRows orders).Perm t → s.post db t) : Both s := by
  refine Closure.Goal.tables fun E db _ _ _ ha => ?_
  obtain ⟨orders, ho, hrows⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_singleton.2 rfl)
  replace ho : db "flowtract-fixture.raw.orders" = some orders := ho
  refine Closure.Steps.table plan fun ch => ?_
  refine ⟨⟨⟨trivial, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩,
    fun he t ht => ⟨t, by simp [Database.set, ShopMath.Goals.model], ?_⟩⟩
  refine @h (_) db orders t ho ?_
  obtain ⟨he, h1⟩ := Rel.project_rows (o := []) he
  rw [h1, (Rel.filter_rows (o := []) he).2] at ht
  rw [rows_eq _ _ fun r hr => (hrows r ((Rel.scan_rows ho).mem_iff.1 hr)).stored.typed] at ht
  exact (((Rel.scan_rows ho).symm.filter _).map _).trans ht

end ProofAux

/-- Every row of a permutation of the expected rows has a positive number as its amount. -/
theorem amount_pos {orders t : Table} (hperm : (expectedRows orders).Perm t) : ∀ row ∈ t, 1 ≤ amountOf row := by
  intro row hrow
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (hperm.mem_iff.2 hrow)
  have hq := (List.mem_filter.1 hr).2
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> try (simp [qualifies] at hq)
  split at hq
  · rename_i amount h2 h3
    have h2 : (outputOf (a :: b :: c :: d :: rest))[2]? = some (Value.int amount) := h2
    have hq : 0 < amount := by simpa using hq
    simp only [amountOf, h2, Value.int]
    omega
  · cases hq

/-- Normal execution and M-01.at-least-one. -/
theorem atLeastOne_goal : ProofAux.Both amountsAtLeastOne :=
  ProofAux.table_goal amountsAtLeastOne fun _ _ _ _ hperm row hrow => Set.mem_Ici.2 (amount_pos hperm row hrow)

/-- Proof of M-01.at-least-one. -/
theorem atLeastOne_post : ShopMath.Goals.«M-01.at-least-one».post := (goals_iff.2 atLeastOne_goal).2

/-- Proof of M-02.total, with `List.length_nsmul_le_sum` of Mathlib. -/
theorem total_post : ShopMath.Goals.«M-02.total».post := by
  refine (goals_iff.2 <| ProofAux.table_goal totalAtLeastCount fun _ _ t _ hperm => ?_).2
  show (t.length : Int) ≤ (t.map amountOf).sum
  have h := List.length_nsmul_le_sum (t.map amountOf) 1 (by
    intro x hx
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hx
    exact amount_pos hperm row hrow)
  simpa using h

/-- Proof of normal execution: nothing in the query can fail on rows of the declared types. -/
theorem normalExecution_run : ShopMath.Goals.normalExecution := (goals_iff.2 atLeastOne_goal).1

/-- The premises can hold together, for an orders table that has a row. No assumption is stated. -/
theorem premises_sat : satShown ShopMath.Goals.model [] [] .filled := by
  refine satShown_of_input (by decide) nofun (by decide)
    (fun n => if n = "flowtract-fixture.raw.orders" then
      some [[Value.int 1, Value.int 10, Value.int 500, Value.bool false, some (.timestamp 0), some (.timestamp 0)]] else none)
    ⟨inputsConform_iff.2 fun t ht => ?_, nofun⟩ (by unfold AllFilled ShopMath.Goals.model; decide)
  obtain rfl := List.mem_singleton.1 ht
  exact ⟨_, rfl, by decide⟩

/-- 意味: 要件体系 `ShopMath.systems` の証拠の一覧。 -/
def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "M-01.at-least-one", proof := `ShopMath.atLeastOne_post,
      witness := `ShopMath.premises_sat },
    { proposition := "M-02.total", proof := `ShopMath.total_post,
      witness := `ShopMath.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success,
      proof := `ShopMath.normalExecution_run, witness := `ShopMath.premises_sat } ]

end ShopMath
