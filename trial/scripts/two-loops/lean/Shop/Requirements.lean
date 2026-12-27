import Flowtract.Verify
import Flowtract.Verify.Cases
import Flowtract.Spec
import Flowtract.Verify.Reads
import Shop.Inputs

namespace Shop

open Flowtract Flowtract.GoogleSql.Core

/-- 意味: 注文 `o` に、印 `m` を付けてよいこと。`large` は 10000 以上の金額、ほかは注文の状態そのもの。 -/
def Marks (o : Row) (m : Value) : Prop :=
  (m = some (.str "large") ∧ ∃ n : Int, o[2]? = some (some (.int n)) ∧ 10000 ≤ n) ∨ (m ≠ none ∧ o[1]? = some m)

/-- 題名: スクリプトの実行中に、注文の表は変わらない -/
def ordersKept : AssumptionDef := Flowtract.Verify.unchanged "flowtract-fixture.raw.orders"
  [ "flowtract-fixture.raw.orders@flowtract-fixture.mart.marks/flowtract-fixture.mart.marks(1/4)",
    "flowtract-fixture.raw.orders@flowtract-fixture.mart.marks/flowtract-fixture.mart.marks(2/4)",
    "flowtract-fixture.raw.orders@flowtract-fixture.mart.marks/flowtract-fixture.mart.marks(3/4)",
    "flowtract-fixture.raw.orders@flowtract-fixture.mart.marks/flowtract-fixture.mart.marks(4/4)" ]

/-- 題名: 印の表のどの行も、元データの注文の番号と、その注文に付けてよい印を持つ -/
def marksRight : ReqDef :=
  { target := "flowtract-fixture.mart.marks"
    columns := [⟨"order_id", .int64⟩, ⟨"mark", .string⟩]
    post := fun db output => ∀ orders, db "flowtract-fixture.raw.orders" = some orders →
      ∀ r ∈ output, ∃ o ∈ orders, r[0]? = o[0]? ∧ ∃ m, r[1]? = some m ∧ Marks o m }

def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.marks"
      title := "注文の印の表"
      purpose := "注文の印の表を、毎日の実行の後で、確かめずに使えるようにする。"
      commonAssumptions := [``Shop.ordersKept]
      requirements :=
        [ { id := "S-01"
            title := "注文の印の表は、実行の後で正しい。"
            conditions :=
              [ { text := "どの行も、元データの注文の番号と、その注文に付けてよい印を持つ。"
                  propositions := [ { id := "S-01.marks-right", statement := ``Shop.marksRight } ]
                  description := { scene := some { who := "表を使う担当者", situation := "毎日の実行の後で表を引く", wants := "誤った行が無いことを確かめる" } } } ] } ] } ]

end Shop
