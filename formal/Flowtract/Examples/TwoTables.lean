import Flowtract.Verify.Counterexample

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
2. a postcondition over both tables: `postGoal_tables`, `TablesPost`, `srcSem_mem` (`fromRealOrders`);
3. normal execution over both tables: `runGoal_tables`, `TablesRun`, `srcSem_total`, and
   `Expr.safe_add_cols` with the bounds of the assumption (`runs`);
4. the two theorems about the assumption: it can hold (`satisfiable`), with a concrete input.

In a project the model is not written by hand: it is the constant `model` of the generated goals
module, and `queries` is copied from it. Nothing depends on this module.
-/

namespace Flowtract.Examples.TwoTables

open Flowtract Flowtract.GoogleSql Flowtract.Verify

/-- `price + fee` of a row of the staging table. -/
abbrev total : Expr := .call ⟨"$add", false⟩ ⟨[.int64, .int64], .int64⟩ [.col 1, .col 2]

/-- The query of `demo.staging.orders`. -/
abbrev staging : Query :=
  { source := "demo.raw.orders"
    select := [.col 0, .col 1, .col 2]
    filter := .call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [.col 3] }

/-- The query of `demo.mart.orders`. -/
abbrev mart : Query :=
  { source := "demo.staging.orders"
    select := [.col 0, total]
    filter := .call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [.lit .int64 (Value.int 0), .col 1] }

/-- The nodes with their queries, in the order of the model. -/
abbrev queries : List (String × Query) :=
  [("demo.staging.orders", staging), ("demo.mart.orders", mart)]

/-- The formal model (in a project: `model` of the generated goals module). -/
def model : Model :=
  { target := "demo.mart.orders"
    inputs := [
      { table := "demo.raw.orders"
        columns := [
          { name := "order_id", type := .int64, mode := .required },
          { name := "price", type := .int64 },
          { name := "fee", type := .int64 },
          { name := "is_test", type := .bool }] }]
    nodes := [
      ("demo.staging.orders", .table (Flowtract.Pipeline.NodeProgram.table staging)),
      ("demo.mart.orders", .table (Flowtract.Pipeline.NodeProgram.table mart))] }

/-- 題名: 注文の表のどの行にも、同じ番号の、試験用でない注文の記録がある -/
def fromRealOrders : ReqDef :=
  { target := "demo.mart.orders"
    columns := [⟨"order_id", .int64⟩, ⟨"total", .int64⟩]
    post := fun db out =>
      ∃ orders, db "demo.raw.orders" = some orders ∧
        ∀ row ∈ out, ∃ order ∈ orders, order[3]? = some (Value.bool false) ∧ row[0]? = order[0]? }

/-- 題名: 注文の記録の価格と手数料は、どちらも NULL か、0 以上 100,000 以下である -/
def amountsInRange : AssumptionDef :=
  { tables := ["demo.raw.orders"]
    pred := fun db =>
      ∀ orders, db "demo.raw.orders" = some orders → ∀ order ∈ orders, ∀ amount : Int,
        (order[1]? = some (Value.int amount) ∨ order[2]? = some (Value.int amount)) →
          0 ≤ amount ∧ amount ≤ 100000 }

/-! ## One row of each query -/

/-- 題名: 途中の表に残る行は、試験用でない（FALSE の）記録で、その先頭の 3 列がそのまま残る -/
theorem staging_row {ctx : Ctx} {r out : Row} (h : staging.RowSem (coreEnv ctx) r (some out)) :
    r[3]? = some (Value.bool false) ∧ out = r.take 3 := by
  obtain ⟨v, hf, hv, hsel⟩ := Query.rowSem_some.1 h
  have hv : v = Value.bool true := by
    rcases v with _ | ⟨_ | _⟩ | _ <;> simp_all [Value.asBool, Value.bool]
  subst hv
  refine ⟨?_, ((Expr.semAll_cols_range _ _ 3 out).1 hsel).2⟩
  obtain ⟨ra, hra, hap⟩ := (Expr.sem_call1 _ _ _ _ _ _).1 hf
  rw [Expr.sem_col] at hra
  rcases (core_not ctx ra _).1 hap with ⟨w, rfl, hw⟩ | ⟨e, _, he⟩
  · rw [strict1_notD_true hw.symm] at hra
    exact colResult_ok.1 hra.symm
  · cases he

/-- 題名: 最終テーブルの行の番号は、元になった途中の表の行の番号である -/
theorem mart_row {ctx : Ctx} {r out : Row} (h : mart.RowSem (coreEnv ctx) r (some out)) :
    out[0]? = r[0]? := by
  obtain ⟨_, _, _, hsel⟩ := Query.rowSem_some.1 h
  obtain ⟨x, rest, hx, hrest, heq⟩ := (Expr.semAll_cons _ _ _ _ _).1 hsel
  obtain ⟨y, _, rfl⟩ := (Expr.semAll_one _ _ _ _).1 hrest
  rw [Expr.sem_col] at hx
  rcases out with _ | ⟨o, _ | ⟨p, _ | _⟩⟩ <;> simp [okAll] at heq
  exact (colResult_ok.1 (hx.symm.trans heq.1.symm)).symm

/-! ## The postcondition -/

/-- 題名: 例の要件（どの行も、試験用でない注文の記録に由来する）が成り立つ -/
theorem fromRealOrders_holds : postGoal model fromRealOrders [] := by
  refine (postGoal_tables _ queries rfl _ _).2 ?_
  intro ctx db _hadm
  simp only [TablesPost]
  -- `h₁`: the staging query returned `s`; `h₂`: the final query returned `t` on the database that holds `s`
  intro s h₁ t h₂ t' ht'
  obtain rfl : t = t' := by simpa [Pipeline.setTable, model] using ht'
  obtain ⟨orders, _, hdb, _, _⟩ := (srcSem_success ⟨rfl, rfl⟩ _ _).1 h₁
  refine ⟨orders, hdb, fun row hrow => ?_⟩
  -- from a row of the final table to a row of the staging table, and from there to the input
  obtain ⟨s', hs', r, hr, hsem₂⟩ := srcSem_mem ⟨rfl, rfl⟩ h₂ hrow
  obtain rfl : s = s' := by simpa [Pipeline.setTable] using hs'
  obtain ⟨orders', ho', order, horder, hsem₁⟩ := srcSem_mem ⟨rfl, rfl⟩ h₁ hr
  obtain rfl : orders = orders' := by simpa using hdb.symm.trans ho'
  obtain ⟨hreal, rfl⟩ := staging_row hsem₁
  exact ⟨order, horder, hreal, by rw [mart_row hsem₂]; simp⟩

/-! ## Normal execution -/

/-- 題名: 例のパイプラインは、価格と手数料が 0 以上 100,000 以下（または NULL）なら、必ず正常に終わる -/
theorem runs : runGoal model [amountsInRange] := by
  refine runGoal_tables _ queries rfl _ ?_
  intro ctx db hadm
  -- the input table exists, its rows conform to the declared schema, and the assumption holds
  obtain ⟨orders, hdb, hrows⟩ := (inputsConform_iff _ db).1 hadm.1 _ (List.mem_singleton.2 rfl)
  have hdb : db "demo.raw.orders" = some orders := hdb
  have hrange := (hadm.2 _ (List.mem_singleton.2 rfl)).2 orders
    (by simpa [restrictTo, amountsInRange] using hdb)
  simp only [TablesRun]
  refine ⟨srcSem_total ⟨rfl, rfl⟩ hdb fun r hr => ?_, fun s h₁ =>
    ⟨srcSem_total (rows := s) ⟨rfl, rfl⟩ (by simp [Pipeline.setTable]) fun out hout => ?_,
      fun t _ => ⟨t, by simp [Pipeline.setTable, model]⟩⟩⟩
  · -- the staging query on a row of the input
    have hs := (hrows r hr).typed
    exact Query.row_total (Expr.safe_not (Expr.safe_col_of_schema hs rfl))
      (Expr.safeAll_cons (t := .int64) (Expr.safe_col_of_schema hs rfl)
        (Expr.safeAll_cons (t := .int64) (Expr.safe_col_of_schema hs rfl)
          (Expr.safeAll_cons (t := .int64) (Expr.safe_col_of_schema hs rfl) (Expr.safeAll_nil _ _))))
  · -- the final query on a row of the staging table, which is the beginning of a row of the input
    obtain ⟨orders', ho', r, hr, hsem⟩ := srcSem_mem ⟨rfl, rfl⟩ h₁ hout
    obtain rfl : orders = orders' := by simpa using hdb.symm.trans ho'
    obtain ⟨_, rfl⟩ := staging_row hsem
    have hs := (hrows r hr).typed
    obtain ⟨v0, h0, t0⟩ := hs 0 .int64 rfl
    obtain ⟨v1, h1, t1⟩ := hs 1 .int64 rfl
    obtain ⟨v2, h2, t2⟩ := hs 2 .int64 rfl
    have g0 : (r.take 3)[0]? = some v0 := by simpa using h0
    have g1 : (r.take 3)[1]? = some v1 := by simpa using h1
    have g2 : (r.take 3)[2]? = some v2 := by simpa using h2
    refine Query.row_total
      (Expr.safe_less_int (Expr.safe_lit (v := Value.int 0) (by decide)) (Expr.safe_col g1 t1))
      (Expr.safeAll_cons (t := .int64) (Expr.safe_col g0 t0)
        (Expr.safeAll_cons (t := .int64) (Expr.safe_add_cols g1 g2 t1 t2 ?_) (Expr.safeAll_nil _ _)))
    -- what is left is arithmetic: the sum of two amounts in the range is an INT64
    rintro x y rfl rfl
    have hx := hrange r hr x (Or.inl h1)
    have hy := hrange r hr y (Or.inr h2)
    simp only [InInt64, int64Min, int64Max]
    omega

/-! ## The assumption can hold -/

/-- 題名: 例の前提（価格と手数料の範囲）を満たし、宣言に合う入力がある

One concrete input: one order. An empty table would do here; an assumption that asks for a row
needs one. -/
theorem satisfiable : satGoal model [amountsInRange] := by
  let order : Row := [Value.int 1, Value.int 200, Value.int 50, Value.bool false]
  refine ⟨fun n => if n = "demo.raw.orders" then some [order] else none, ?_, ?_⟩
  · refine (inputsConform_iff _ _).2 fun t ht => ?_
    obtain rfl := List.mem_singleton.1 ht
    refine ⟨[order], rfl, fun r hr => ?_⟩
    obtain rfl := List.mem_singleton.1 hr
    exact inputRowB_sound (by decide)
  · intro a ha
    obtain rfl := List.mem_singleton.1 ha
    refine ⟨by simp [amountsInRange], ?_⟩
    intro orders ho r hr amount h
    simp [amountsInRange, restrictTo] at ho
    subst ho
    obtain rfl := List.mem_singleton.1 hr
    simp [order, Value.int] at h
    omega

end Flowtract.Examples.TwoTables
