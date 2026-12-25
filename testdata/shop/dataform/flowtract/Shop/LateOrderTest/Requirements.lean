import Shop.IncrementalTest.Requirements

/-!
# Shop.LateOrderTest.Requirements — two statements the incremental table does not satisfy

**Not the requirements of the shop.** Both are about `mart.orders_current`, under the assumptions of `Shop.IncrementalTest`, and both are
violated on purpose:

* every order of the source is in the table. The first run establishes it; a later run does not, because the SQL reads only orders that were
  updated after the newest one in the table;
* no cancelled order is in the table. The SQL never excludes one, so the statement is simply not what the table is.
-/

namespace Shop.LateOrderTest

open Flowtract Flowtract.GoogleSql.Core

/-- 題名: 元データのどの注文も、最終テーブルに在る

意味: 注文の元データのどの行についても、同じ注文番号（先頭の列）の行が、実行の後の `mart.orders_current` に在る。 -/
def everyOrder : ReqDef :=
  { target := "flowtract-fixture.mart.orders_current"
    columns := [⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩, ⟨"amount_cents", .int64⟩, ⟨"is_cancelled", .bool⟩, ⟨"updated_at", .timestamp⟩]
    post := fun db t => ∀ orders, db "flowtract-fixture.raw.orders" = some orders → ∀ r ∈ orders, ∃ r' ∈ t, r'[0]? = r[0]? }

/-- 題名: 取り消された注文は、最終テーブルに無い

意味: 実行の後の `mart.orders_current` に、`is_cancelled`（4 番目の列）が TRUE の行が無い。 -/
def noneCancelled : ReqDef :=
  { target := "flowtract-fixture.mart.orders_current"
    columns := [⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩, ⟨"amount_cents", .int64⟩, ⟨"is_cancelled", .bool⟩, ⟨"updated_at", .timestamp⟩]
    post := fun _ t => ∀ r ∈ t, r[3]? ≠ some (Value.bool true) }

/-- 意味: 成り立たない文だけの、小さな要件体系。 -/
def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.orders_current"
      title := "Current orders (statements that do not hold)"
      commonAssumptions := [``Shop.IncrementalTest.ordersKeyed, ``Shop.IncrementalTest.currentKeyed]
      requirements :=
        [ { id := "L-01"
            title := "The table has the orders of the source."
            conditions :=
              [ { text := "Every order of the source is in the table."
                  propositions := [ { id := "L-01.every", statement := ``Shop.LateOrderTest.everyOrder } ] },
                { text := "No cancelled order is in the table."
                  propositions := [ { id := "L-01.none-cancelled", statement := ``Shop.LateOrderTest.noneCancelled } ] } ] } ] } ]

end Shop.LateOrderTest
