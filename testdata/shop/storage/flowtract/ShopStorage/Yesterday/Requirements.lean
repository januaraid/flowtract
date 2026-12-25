import Flowtract.Verify
import Flowtract.Spec
import ShopStorage.Inputs

/-! # ShopStorage.Yesterday.Requirements — `mart.orders_yesterday` reads a table as it was one day before -/

namespace ShopStorage.Yesterday

open Flowtract Flowtract.GoogleSql.Core

/-- 題名: 出力は、過去の時点の注文と、1 行ずつ対応する

意味: `mart.orders_yesterday` は、過去の時点の `raw.orders` の行のそれぞれについて、注文番号と金額の行を、1 つずつ持ち、ほかの行を持たない。どの時点かは、SQL が決め、
宣言 `raw.orders@past` には書かれていない。 -/
def rows : ReqDef :=
  { target := "flowtract-fixture.mart.orders_yesterday"
    columns := [⟨"order_id", .int64⟩, ⟨"amount", .int64⟩]
    post := fun db t => ∃ rows, db "flowtract-fixture.raw.orders@past" = some rows ∧ t.Perm (rows.map fun s => [(s[0]?).getD none, (s[1]?).getD none]) }

def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.orders_yesterday"
      title := "Exactly the orders of the earlier point in time."
      requirements :=
        [ { id := "O-01"
            title := "Exactly the orders of the earlier point in time."
            conditions :=
              [ { text := "Exactly the orders of the earlier point in time."
                  propositions := [ { id := "O-01.rows", statement := ``ShopStorage.Yesterday.rows } ]
                  description := {
                    scene := some {
                      who := "An analyst who compares two days"
                      situation := "The orders changed since yesterday"
                      wants := "To see the orders as they were" } } } ] } ] } ]

end ShopStorage.Yesterday
