import Flowtract.Verify
import Flowtract.Verify.Cases
import Flowtract.Spec
import Shop.Inputs

namespace Shop

open Flowtract Flowtract.GoogleSql.Core

/-- 意味: どの行にも注文番号があり、同じ注文の行が 2 つ無いこと。 -/
def OneEach (t : Table) : Prop := (∀ r ∈ t, r[0]? ≠ some none) ∧ (t.map (·[0]?)).Nodup

/-- 題名: 実行の前の表のどの行にも注文番号があり、同じ注文の行は 2 つ無い -/
def keyedBefore : AssumptionDef := Flowtract.Verify.stateSatisfies "flowtract-fixture.mart.order_state" OneEach

/-- 題名: 実行の後の表のどの行にも注文番号があり、同じ注文の行は 2 つ無い -/
def keyedAfter : ReqDef :=
  { target := "flowtract-fixture.mart.order_state"
    columns := [⟨"order_id", .int64⟩, ⟨"status", .string⟩, ⟨"amount_cents", .int64⟩]
    post := fun _ output => OneEach output }

def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.order_state"
      title := "注文の状態の表"
      purpose := "注文の状態の表を、毎日の実行の後で、確かめずに使えるようにする。"
      commonAssumptions := [``Shop.keyedBefore]
      requirements :=
        [ { id := "S-01"
            title := "注文の状態の表は、実行の後で正しい。"
            conditions :=
              [ { text := "どの行にも注文番号があり、同じ注文の行は、2 つ無い。"
                  propositions := [ { id := "S-01.one-row", statement := ``Shop.keyedAfter } ]
                  description := { scene := some { who := "表を使う担当者", situation := "毎日の実行の後で表を引く", wants := "誤った行が無いことを確かめる" } } } ] } ] } ]

end Shop
