import Flowtract.Verify
import Flowtract.Spec
import Shop.Inputs

/-!
# Shop.PipelineTest.Requirements — a small requirement system for testing the product path

**Not the requirements of the shop.** One weak statement about `mart.valid_orders` with a
proof (`Shop.PipelineTest.Proofs`), used by the checks of this repository
(`scripts/check_verify.py`) to run `flowtract instruct`, `flowtract check` and
`flowtract verify` from the compiled artifacts to an established verification, and to
derive the cases that must not be established. The requirement system of the fixture is
`Shop.Requirements`; its proofs are written from the work package and are not part of
this test.
-/

namespace Shop.PipelineTest

open Flowtract Flowtract.GoogleSql.Core

/-- **Every row of `mart.valid_orders` consists of the first three values of a row of
`raw.orders`.**

意味: 最終テーブルのどの行も、注文のテーブルのある行の、先頭の 3 つの値からなる。

例: 注文に `[1, 10, 500, FALSE]` があれば、行 `[1, 10, 500]` は満たす。 -/
def rowsFromOrders : ReqDef :=
  { target := "flowtract-fixture.mart.valid_orders"
    columns := [⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩, ⟨"amount_cents", .int64⟩]
    post := fun db t => ∀ r ∈ t, ∃ rows, db "flowtract-fixture.raw.orders" = some rows ∧
      ∃ s ∈ rows, ∃ a b c, s[0]? = some a ∧ s[1]? = some b ∧ s[2]? = some c ∧ r = [a, b, c] }

/-- 意味: 製品の経路の検査に使う、小さな要件体系。命題は 1 つ、命題の無い条件が 1 つ。 -/
def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.valid_orders"
      title := "Valid orders (pipeline test)"
      requirements :=
        [ { id := "T-01"
            title := "Every valid order is an order of the source."
            conditions :=
              [ { text := "Every row consists of the first three values of a row of raw.orders."
                  propositions :=
                    [ { id := "T-01.from-orders", statement := ``Shop.PipelineTest.rowsFromOrders } ]
                  description := {
                    scene := some {
                      who := "An analyst who checks an order of the final table"
                      situation := "The final table shows an order the analyst does not recognise"
                      wants := "To find the order in the source table by its three values" } } },
                { text := "Cancelled orders are not included. (Not formalized in this test system.)"
                  description := {
                    scene := some {
                      who := "An analyst who sums the amounts of the final table"
                      situation := "Orders are cancelled after they were placed, and the source keeps them"
                      wants := "To sum the table without looking for cancelled orders" } } } ] } ] } ]

end Shop.PipelineTest
