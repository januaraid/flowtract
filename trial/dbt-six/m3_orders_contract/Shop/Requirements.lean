import Flowtract.Verify
import Flowtract.Spec
import Flowtract.Verify.Cases
import Shop.Inputs

namespace Shop

open Flowtract Flowtract.GoogleSql.Core

/-- 意味: 最終テーブルの行に求める性質。 -/
def Good (t : Table) : Prop := (∀ r ∈ t, ∃ n : Int, r[0]? = some (Value.int n)) ∧ (t.map (·[0]?)).Nodup

/-- 題名: 実行の前の表も、同じ性質を満たす -/
def goodBefore : AssumptionDef := Flowtract.Verify.stateSatisfies "flowtract-fixture.staging_mart.m3_orders_contract" Good

/-- 題名: 実行の後の表は、求める性質を満たす -/
def goodAfter : ReqDef :=
  { target := "flowtract-fixture.staging_mart.m3_orders_contract"
    columns := [⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩, ⟨"status", .string⟩, ⟨"amount", .numeric⟩, ⟨"updated_at", .timestamp⟩]
    post := fun _ t => Good t }

def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.staging_mart.m3_orders_contract"
      title := "m3_orders_contract"
      commonAssumptions := [``Shop.goodBefore]
      requirements :=
        [ { id := "R-01"
            title := "The rows are good."
            conditions :=
              [ { text := "The rows are good."
                  propositions := [ { id := "R-01.good", statement := ``Shop.goodAfter } ] } ] } ] } ]

end Shop
