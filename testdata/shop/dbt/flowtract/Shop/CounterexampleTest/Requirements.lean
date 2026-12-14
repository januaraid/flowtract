import Flowtract.Verify
import Flowtract.Spec
import Shop.Requirements

/-!
# Shop.CounterexampleTest.Requirements — a small requirement system for testing counterexamples

**Not the requirements of the shop.** Two statements about `mart.valid_orders` that the
checks of this repository (`scripts/check_counterexample.py`) use to run the checking of
counterexamples through the product path:

* `amountsAtLeastHundred` is **deliberately not satisfied** by the SQL of the fixture (an
  order of 1 cent is a valid order), so that a true counterexample against the real
  compiled artifacts exists and can be committed (`Shop.CounterexampleTest.Proofs`);
* the proposition `X-02.positive` states the requirement of the shop that every amount is
  positive under a **stated assumption** about the input (`noZeroAmountOrders`), so that a
  candidate whose input does not satisfy a stated assumption can be shown to be refused.

Everything is fictional; there is no real data or business behind it.
-/

namespace Shop.CounterexampleTest

open Flowtract Flowtract.Sql

/-- **Every amount in the final table is at least 100.** Not a requirement of the shop, and
not satisfied by its SQL.

意味: 最終テーブルのどの行も、3 列目（金額）が 100 以上の数である。店の要件ではなく、フィクスチャの SQL は
これを満たさない（反例の検査のために、わざと置いた文）。

例: 行 `[1, 10, 500]` は満たす。`[7, 3, 1]` があれば満たさない。 -/
def amountsAtLeastHundred : ReqDef :=
  { target := "flowtract-fixture.mart.valid_orders"
    columns := [.int64, .int64, .int64]
    post := fun _ output =>
      ∀ row ∈ output, ∃ amount : Int, row[2]? = some (Value.int amount) ∧ 100 ≤ amount }

/-- **No order has the amount 0.** An assumption about the input table of orders.

意味: 注文のテーブルが在り、金額（3 列目）が 0 の行が無い、という入力についての前提。

例: 注文が `[1, 10, 500, FALSE]`、`[2, 10, -5, FALSE]` なら成り立つ。`[3, 10, 0, FALSE]` があれば
成り立たない。 -/
def noZeroAmountOrders : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.orders"]
    pred := fun db => ∃ orders, db Shop.ordersTable = some orders ∧
      ∀ order ∈ orders, order[2]? ≠ some (Value.int 0) }

/-- 意味: 反例の検査に使う、小さな要件体系。命題は 2 つ。2 つめは、入力についての前提を 1 つ明示する。 -/
def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.valid_orders"
      title := "Valid orders (counterexample test)"
      requirements :=
        [ { id := "X-01"
            title := "Every amount is at least 100. (Deliberately not satisfied by the SQL.)"
            conditions :=
              [ { text := "Every row has an amount of at least 100."
                  propositions :=
                    [ { id := "X-01.at-least-100"
                        statement := ``Shop.CounterexampleTest.amountsAtLeastHundred } ] } ] },
          { id := "X-02"
            title := "Every amount is positive, when no order has the amount 0."
            conditions :=
              [ { text := "Every row has a positive amount, under the assumption that no order has the amount 0."
                  propositions :=
                    [ { id := "X-02.positive"
                        statement := ``Shop.amountsPositive
                        assumptions := [``Shop.CounterexampleTest.noZeroAmountOrders] } ] } ] } ] } ]

end Shop.CounterexampleTest
