import Flowtract.Verify
import Flowtract.Spec
import Day.Inputs
namespace Day
open Flowtract Flowtract.GoogleSql.Core
def Full (t : Table) : Prop := ∀ r ∈ t, ∃ n m : Int, r = [Value.int n, Value.int m]
/-- 意味: 注文には番号と金額がある。 -/
def ordersFull : AssumptionDef :=
  { tables := ["demo-shop.raw.orders"], pred := fun db => ∀ t, db "demo-shop.raw.orders" = some t → Full t }
/-- 意味: 前までの実行が残した行には番号と金額がある。 -/
def beforeFull : AssumptionDef :=
  { tables := ["demo-shop.mart.a (before)"], pred := fun db => ∀ t, db "demo-shop.mart.a (before)" = some t → Full t }
/-- 題名: 最終テーブルのどの行にも、番号と金額がある -/
def allFull : ReqDef :=
  { target := "demo-shop.mart.final", columns := [⟨"order_id", .int64⟩, ⟨"amount", .int64⟩], post := fun _ t => Full t }
def systems : List Flowtract.Spec.System :=
  [ { target := "demo-shop.mart.final"
      title := "Final"
      commonAssumptions := [``Day.ordersFull, ``Day.beforeFull]
      requirements := [
        { id := "D-01"
          title := "Every row has an amount."
          conditions := [
            { text := "Every row has an amount."
              propositions := [ { id := "D-01.full", statement := ``Day.allFull } ] } ] } ] } ]
end Day
