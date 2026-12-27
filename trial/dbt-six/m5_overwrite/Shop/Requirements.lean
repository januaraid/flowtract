import Flowtract.Verify
import Flowtract.Spec
import Flowtract.Verify.Cases
import Shop.Inputs

namespace Shop

open Flowtract Flowtract.GoogleSql.Core

/-- 意味: 最終テーブルの行に求める性質。 -/
def Good (t : Table) : Prop := ∀ r ∈ t, ∃ q : Int, r[3]? = some (some (.numeric q)) ∧ 0 ≤ q

/-- 題名: 実行の前の表も、同じ性質を満たす -/
def goodBefore : AssumptionDef := Flowtract.Verify.stateSatisfies "flowtract-fixture.staging_mart.m5_overwrite" Good

/-- 題名: 実行の後の表は、求める性質を満たす -/
def goodAfter : ReqDef :=
  { target := "flowtract-fixture.staging_mart.m5_overwrite"
    columns := [⟨"order_id", .int64⟩, ⟨"order_date", .date⟩, ⟨"status", .string⟩, ⟨"amount", .numeric⟩]
    post := fun _ t => Good t }

def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.staging_mart.m5_overwrite"
      title := "m5_overwrite"
      commonAssumptions := [``Shop.goodBefore]
      requirements :=
        [ { id := "R-01"
            title := "The rows are good."
            conditions :=
              [ { text := "The rows are good."
                  propositions := [ { id := "R-01.good", statement := ``Shop.goodAfter } ] } ] } ] } ]

end Shop
