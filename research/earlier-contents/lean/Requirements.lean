import Flowtract.Verify
import Flowtract.Spec
import Day.Inputs
namespace Day
open Flowtract Flowtract.GoogleSql.Core
def HasId (t : Table) : Prop := ∀ r ∈ t, ∃ n : Int, r[0]? = some (Value.int n)
/-- 意味: 注文には番号がある。 -/
def ordersHaveId : AssumptionDef :=
  { tables := ["demo-shop.raw.orders"], pred := fun db => ∀ t, db "demo-shop.raw.orders" = some t → HasId t }
/-- 意味: 前までの実行が残した行には番号がある。 -/
def beforeHaveId : AssumptionDef :=
  { tables := ["demo-shop.mart.final (before)"], pred := fun db => ∀ t, db "demo-shop.mart.final (before)" = some t → HasId t }
/-- 題名: 最終テーブルのどの行にも番号がある -/
def allHaveId : ReqDef :=
  { target := "demo-shop.mart.final", columns := [⟨"order_id", .int64⟩, ⟨"amount", .int64⟩], post := fun _ t => HasId t }
def systems : List Flowtract.Spec.System :=
  [ { target := "demo-shop.mart.final"
      title := "Final"
      commonAssumptions := [``Day.ordersHaveId, ``Day.beforeHaveId]
      requirements := [
        { id := "D-01"
          title := "Every row has a number."
          conditions := [
            { text := "Every row has a number."
              propositions := [ { id := "D-01.id", statement := ``Day.allHaveId } ] } ] } ] } ]
end Day
