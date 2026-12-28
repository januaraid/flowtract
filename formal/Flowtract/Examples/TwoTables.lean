import Flowtract.Verify.Counterexample
import Flowtract.GoogleSql.Core.Several

/-!
# Flowtract.Examples.TwoTables — a worked verification of two tables

A complete example for authors of proofs, of the ordinary shape of a project: a staging table
read by the final table, with a sum in the select list and an assumption that bounds it. All
names are fictional.

```
demo.staging.orders:  SELECT order_id, price, fee FROM demo.raw.orders WHERE NOT is_test
demo.mart.orders:     SELECT order_id, price + fee FROM demo.staging.orders WHERE 0 < price
```

What it shows, in the order a proof is written:

1. what each query keeps and makes of one row (`staging_row`, `mart_row`);
2. both goals at once, table by table (`Closure.Goal.tables`): per table, the expressions that can
   fail are safe on every row the query reads — also on the rows its condition drops —, and what is
   known of its rows is used for the next table (`goal`);
3. the two generated goals from it (`goals_iff`): `runs`, `fromRealOrders_holds`;
4. that the assumption can hold, with a concrete input that has rows (`satisfiable`).

In a project the model is not written by hand: it is the constant `model` of the generated goals
module. Nothing depends on this module.
-/

namespace Flowtract.Examples.TwoTables

open Flowtract Flowtract.Verify Flowtract.GoogleSql.Core

/-- The condition of `demo.staging.orders`. -/
abbrev real : Expr := .call .not [.col 3]
/-- `price + fee` of a row of the staging table. -/
abbrev total : Expr := .call .add [.col 1, .col 2]
/-- The condition of `demo.mart.orders`. -/
abbrev priced : Expr := .call .lt [.lit .int64 (Value.int 0), .col 1]

abbrev staging : Rel := .project [.col 0, .col 1, .col 2] (.filter real (.scan "demo.raw.orders"))
abbrev mart : Rel := .project [.col 0, total] (.filter priced (.scan "demo.staging.orders"))

/-- The queries with their conditions in place, as the core runs them: `Rel.push` makes every condition a
list of the parts that AND joins. In a project: `#eval (Views.plan [] staging).push []`. -/
abbrev stagingPlan : Rel := .project [.col 0, .col 1, .col 2] (.filter (.conn false [real]) (.scan "demo.raw.orders"))
abbrev martPlan : Rel := .project [.col 0, total] (.filter (.conn false [priced]) (.scan "demo.staging.orders"))

/-- The formal model (in a project: `model` of the generated goals module). -/
def model : Model where
  target := "demo.mart.orders"
  inputs := [⟨"demo.raw.orders", [⟨"order_id", .int64, .required, [], none, false⟩, ⟨"price", .int64, .nullable, [], none, false⟩,
    ⟨"fee", .int64, .nullable, [], none, false⟩, ⟨"is_test", .bool, .nullable, [], none, false⟩], .never, false⟩]
  nodes := [("demo.staging.orders", .table staging [.int64, .int64, .int64]), ("demo.mart.orders", .table mart [.int64, .int64])]

/-- 題名: 最終テーブルのどの行にも、同じ番号の、試験用でない注文の記録がある -/
def fromRealOrders : ReqDef :=
  { target := "demo.mart.orders"
    columns := [⟨"order_id", .int64⟩, ⟨"total", .int64⟩]
    post := fun db out =>
      ∃ orders, db "demo.raw.orders" = some orders ∧
        ∀ row ∈ out, ∃ order ∈ orders, order[3]? = some (Value.bool false) ∧ row[0]? = order[0]? }

/-- 意味: 値が、NULL か、0 以上 100,000 以下の整数であること。 -/
def Small (v : Value) : Prop := ∀ n : Int, v = Value.int n → 0 ≤ n ∧ n ≤ 100000

/-- 題名: 注文の記録の価格と手数料は、どちらも NULL か、0 以上 100,000 以下である -/
def amountsInRange : AssumptionDef :=
  { tables := ["demo.raw.orders"]
    pred := fun db => ∀ orders, db "demo.raw.orders" = some orders → ∀ order ∈ orders,
      ∀ v, order[1]? = some v ∨ order[2]? = some v → Small v }

/-! ## One row of each query -/

/-- 題名: 途中の表に残るのは、試験用でない（FALSE の）記録だけである -/
theorem staging_row {env : Env} {a b c d : Value} (hd : d.HasType .bool)
    (h : ((Expr.conn false [real]).eval env (Row.full []) (Row.full [a, b, c, d])).val.isTrue = true) : d = Value.bool false := by
  rcases Value.bool_cases hd with rfl | ⟨_ | _, rfl⟩
  · exact absurd h (by simp [Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, Fn.app, strict1, EDen.conn, EDen.is, Value.isBoolish, Value.isTrue])
  · rfl
  · exact absurd h (by simp [Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, Fn.app, strict1, EDen.conn, EDen.is, Value.isBoolish, Value.isTrue])

/-- 題名: 価格と手数料が前提の範囲にあれば、その和は INT64 に収まり、失敗しない -/
theorem total_safe {env : Env} {a b c : Value} (hb : b.HasType .int64) (hc : c.HasType .int64) (h1 : Small b) (h2 : Small c) :
    (total.eval env (Row.full []) (Row.full [a, b, c])).errs = [] := by
  rcases Value.int_cases hb with rfl | ⟨x, rfl, -⟩
  · rcases c with _ | _ <;> rfl
  rcases Value.int_cases hc with rfl | ⟨y, rfl, -⟩
  · rfl
  -- what is left is arithmetic: the sum of two amounts in the range is an INT64
  have hx := h1 x rfl
  have hy := h2 y rfl
  have hr : InInt64 (x + y) := by simp only [InInt64, int64Min, int64Max]; omega
  simp [Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, Fn.app, arith, strict2, int64?, hr]

/-! ## Both goals, table by table -/

/-- 題名: 例のパイプラインは、価格と手数料が前提の範囲にあれば、必ず正常に終わり、どの行も試験用でない注文に由来する -/
theorem goal : Closure.Goal (model.decls []) model.required model.nodes model.target
    (assumeOf model [amountsInRange]) (postOf fromRealOrders) := by
  refine Closure.Goal.tables fun E db _ _ _ ha => ?_
  -- the input table exists, its rows have the declared types, and the assumption holds
  obtain ⟨orders, ho, hrows⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_singleton.2 rfl)
  have hrange := ha.1.2 _ (List.mem_singleton.2 rfl) (by simp [amountsInRange, ho]) orders (by simpa [restrictTo, amountsInRange] using ho)
  have typed : ∀ r ∈ orders, r.Typed [.int64, .int64, .int64, .bool] := fun r hr => (hrows r hr).stored.typed
  -- the staging table: nothing in its query can fail
  refine Closure.Steps.table stagingPlan fun ch => ?_
  refine ⟨⟨⟨trivial, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩, fun he s hs => ?_⟩
  obtain ⟨he, h1⟩ := Rel.project_rows (o := []) he
  -- a row of the staging table comes from an order
  have origin : ∀ r ∈ s, ∃ a b c, r = [a, b, c] ∧ [a, b, c, Value.bool false] ∈ orders := by
    intro r hr
    have hr := hs.mem_iff.2 hr
    rw [h1, (Rel.filter_rows (o := []) he).2] at hr
    obtain ⟨o, hm, rfl⟩ := List.mem_map.1 hr
    obtain ⟨hm, hk⟩ := List.mem_filter.1 hm
    have hm := (Rel.scan_rows ho).mem_iff.1 hm
    match o, typed o hm with
    | [a, b, c, d], ht =>
      simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at ht
      cases staging_row ht.2.2.2.1 hk
      exact ⟨a, b, c, rfl, hm⟩
  clear h1 he hs
  -- the final table: the sum is safe on every row of the staging table
  refine Closure.Steps.table martPlan fun ch => ?_
  refine ⟨⟨⟨trivial, exprsSafe_static (by decide)⟩, ?_⟩, fun he t ht => ⟨t, by simp [Database.set, model], orders, ho, fun row hr => ?_⟩⟩
  · intro e hem hst c hc
    rcases List.mem_cons.1 hem with rfl | hem
    · exact absurd hst (by decide)
    obtain rfl := List.mem_singleton.1 hem
    obtain ⟨r, hr, rfl⟩ := Rel.scan_reach (t := s) (by simp [Database.set]) (Rel.filter_reach hc)
    obtain ⟨a, b, c, rfl, hm⟩ := origin r hr
    have ht := typed _ hm
    simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at ht
    rw [total_safe ht.2.1 ht.2.2.1 (hrange _ hm b (.inl rfl)) (hrange _ hm c (.inr rfl))]
    exact nofun
  · obtain ⟨he, h1⟩ := Rel.project_rows (o := []) he
    have hr := ht.mem_iff.2 hr
    rw [h1, (Rel.filter_rows (o := []) he).2] at hr
    obtain ⟨r, hm, rfl⟩ := List.mem_map.1 hr
    have hm := (Rel.scan_rows (t := s) (by simp [Database.set])).mem_iff.1 (List.mem_filter.1 hm).1
    obtain ⟨a, b, c, rfl, hin⟩ := origin r hm
    exact ⟨[a, b, c, Value.bool false], hin, rfl, rfl⟩

/-- 題名: 例のパイプラインは、価格と手数料が前提の範囲にあれば、必ず正常に終わる -/
theorem runs : runGoal model [] [amountsInRange] := (goals_iff.2 goal).1

/-- 題名: 例の要件（どの行も、試験用でない注文の記録に由来する）が成り立つ -/
theorem fromRealOrders_holds : postGoal model [] fromRealOrders [amountsInRange] := (goals_iff.2 goal).2

/-! ## The assumption can hold -/

/-- One order. -/
def order : Row := [Value.int 1, Value.int 200, Value.int 50, Value.bool false]

/-- 題名: 例の前提（価格と手数料の範囲）を満たし、宣言に合う、行のある入力がある

One concrete input with a row: the theorem says `.filled`, and the report then says that the assumptions
hold together for tables that have rows. -/
theorem satisfiable : satShown model [] [amountsInRange] .filled := by
  refine satShown_of_input (by decide) nofun (by decide) (fun n => if n = "demo.raw.orders" then some [order] else none)
    ⟨inputsConform_iff.2 fun t ht => ?_, fun a ha => ?_⟩ (by unfold AllFilled model; decide)
  · obtain rfl := List.mem_singleton.1 ht
    exact ⟨[order], rfl, by decide⟩
  · obtain rfl := List.mem_singleton.1 ha
    intro _ orders ho r hr v h n hv
    simp [amountsInRange, restrictTo] at ho
    subst ho
    obtain rfl := List.mem_singleton.1 hr
    subst hv
    simp [order, Value.int] at h
    omega

end Flowtract.Examples.TwoTables
