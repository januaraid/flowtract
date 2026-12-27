import Flowtract.Verify
import Flowtract.Spec
import Flowtract.Verify.Cases
import Shop.Inputs

namespace Shop

open Flowtract Flowtract.GoogleSql.Core

/-- 意味: 最終テーブルの行に求める性質。 -/
def Good (t : Table) : Prop := (∀ r ∈ t, ∃ (c : Int) (d : Int), r[0]? = some (Value.int c) ∧ r[1]? = some (some (.date d)) ∧ 0 ≤ d) ∧ (t.map fun r => (r[0]?, r[1]?)).Nodup

/-- 題名: 実行の前の表も、同じ性質を満たす -/
def goodBefore : AssumptionDef := Flowtract.Verify.stateSatisfies "flowtract-fixture.staging_mart.m2_customer_days" Good

/-- 題名: 元データの注文の時刻は、どれも 1970 年以後 -/
def ordersRecent : AssumptionDef := Flowtract.Verify.stateSatisfies "flowtract-fixture.raw.orders" fun t =>
  ∀ r ∈ t, ∀ z, r[4]? = some (some (.timestamp z)) → 0 ≤ z

/-- 題名: 実行の後の表は、求める性質を満たす -/
def goodAfter : ReqDef :=
  { target := "flowtract-fixture.staging_mart.m2_customer_days"
    columns := [⟨"customer_id", .int64⟩, ⟨"order_date", .date⟩, ⟨"orders", .int64⟩, ⟨"largest", .numeric⟩]
    post := fun _ t => Good t }

def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.staging_mart.m2_customer_days"
      title := "m2_customer_days"
      commonAssumptions := [``Shop.ordersRecent, ``Shop.goodBefore]
      requirements :=
        [ { id := "R-01"
            title := "The rows are good."
            conditions :=
              [ { text := "The rows are good."
                  propositions := [ { id := "R-01.good", statement := ``Shop.goodAfter } ] } ] } ] } ]

end Shop
