import Flowtract.Verify
import Flowtract.Verify.Cases
import Flowtract.Spec
import Flowtract.Verify.Reads
import Shop.Inputs

namespace Shop

open Flowtract Flowtract.GoogleSql.Core

/-- 意味: 作り直す 3 日の 1 つ（2026-12-01 から 2026-12-03）であること。 -/
def IsDay (d : Value) : Prop := d = some (.date 20788) ∨ d = some (.date 20789) ∨ d = some (.date 20790)

/-- 題名: スクリプトの実行中に、注文の表は変わらない -/
def ordersKept : AssumptionDef := Flowtract.Verify.unchanged "flowtract-fixture.raw.orders"
  [ "flowtract-fixture.raw.orders@flowtract-fixture.mart.daily_sales/flowtract-fixture.mart.daily_sales(1/3)",
    "flowtract-fixture.raw.orders@flowtract-fixture.mart.daily_sales/flowtract-fixture.mart.daily_sales(2/3)",
    "flowtract-fixture.raw.orders@flowtract-fixture.mart.daily_sales/flowtract-fixture.mart.daily_sales(3/3)" ]

/-- 題名: 作り直した 3 日のどの日の行も、元データのその日の注文と、重複の数まで一致する -/
def daysMatch : ReqDef :=
  { target := "flowtract-fixture.mart.daily_sales"
    columns := [⟨"ordered_on", .date⟩, ⟨"order_id", .int64⟩, ⟨"amount_cents", .int64⟩]
    post := fun db output => ∀ orders, db "flowtract-fixture.raw.orders" = some orders → ∀ d, IsDay d →
      (output.filter fun r => decide (r[0]? = some d)).Perm
        ((orders.filter fun o => decide (o[3]? = some d)).map fun o => [o[3]?.getD none, o[0]?.getD none, o[2]?.getD none]) }

def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.daily_sales"
      title := "日ごとの売上の表"
      purpose := "日ごとの売上の表を、毎日の実行の後で、確かめずに使えるようにする。"
      commonAssumptions := [``Shop.ordersKept]
      requirements :=
        [ { id := "S-01"
            title := "日ごとの売上の表は、実行の後で正しい。"
            conditions :=
              [ { text := "作り直した 3 日のどの日の行も、元データのその日の注文と、ちょうど一致する。"
                  propositions := [ { id := "S-01.days-match", statement := ``Shop.daysMatch } ]
                  description := { scene := some { who := "表を使う担当者", situation := "毎日の実行の後で表を引く", wants := "誤った行が無いことを確かめる" } } } ] } ] } ]

end Shop
