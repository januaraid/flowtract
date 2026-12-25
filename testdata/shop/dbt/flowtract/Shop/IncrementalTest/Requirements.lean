import Flowtract.Verify
import Flowtract.Spec
import Shop.Inputs

/-!
# Shop.IncrementalTest.Requirements — a small requirement system for an incremental table

**Not the requirements of the shop.** Two statements about `mart.orders_current`, which is created once and afterwards updated by a
MERGE on `order_id`. What has to hold before a run is an assumption about the table itself; that the first run
establishes it is part of the same goals.
-/

namespace Shop.IncrementalTest

open Flowtract Flowtract.GoogleSql.Core

/-- 意味: どの行にも、注文番号（先頭の列）があり、同じ注文番号の行が 2 つ無いこと。 -/
def Keyed (t : Table) : Prop := (∀ r ∈ t, ∃ n : Int, r[0]? = some (Value.int n)) ∧ (t.map (·[0]?)).Nodup

/-- 意味: 注文の元データでは、どの行にも注文番号があり、重複しない。 -/
def ordersKeyed : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.orders"]
    pred := fun db => ∀ t, db "flowtract-fixture.raw.orders" = some t → Keyed t }

/-- 意味: 更新前の `mart.orders_current` では、どの行にも注文番号があり、重複しない。 -/
def currentKeyed : AssumptionDef :=
  { tables := ["flowtract-fixture.mart.orders_current"]
    pred := fun db => ∀ t, db "flowtract-fixture.mart.orders_current" = some t → Keyed t }

/-- 題名: 最終テーブルのどの行にも注文番号があり、同じ注文番号の行は 2 つ無い

意味: 実行の後の `mart.orders_current` のどの行にも注文番号があり、重複しない。 -/
def outputKeyed : ReqDef :=
  { target := "flowtract-fixture.mart.orders_current"
    columns := [⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩, ⟨"amount_cents", .int64⟩, ⟨"is_cancelled", .bool⟩, ⟨"updated_at", .timestamp⟩]
    post := fun _ t => Keyed t }

/-- 意味: 増分更新のテーブルについての、小さな要件体系。 -/
def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.orders_current"
      title := "Current orders (incremental test)"
      commonAssumptions := [``Shop.IncrementalTest.ordersKeyed, ``Shop.IncrementalTest.currentKeyed]
      requirements :=
        [ { id := "I-01"
            title := "Every order occurs once."
            conditions :=
              [ { text := "Every row has an order number, and no two rows have the same."
                  propositions := [ { id := "I-01.keyed", statement := ``Shop.IncrementalTest.outputKeyed } ] } ] } ] } ]

end Shop.IncrementalTest
