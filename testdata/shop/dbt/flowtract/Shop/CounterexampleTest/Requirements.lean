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

open Flowtract Flowtract.GoogleSql.Core

/-- 題名: 最終テーブルの金額は、どれも 100 以上の整数である（わざと満たされない文）

**Every amount in the final table is at least 100.** Not a requirement of the shop, and
not satisfied by its SQL.

意味: 最終テーブルのどの行も、`amount_cents` 列の値（金額）が 100 以上の数である。店の要件ではなく、フィクスチャの SQL は
これを満たさない（反例の検査のために、わざと置いた文）。

例: 行 `[1, 10, 500]` は満たす。`[7, 3, 1]` があれば満たさない。 -/
def amountsAtLeastHundred : ReqDef :=
  { target := "flowtract-fixture.mart.valid_orders"
    columns := Shop.validOrdersColumns
    post := fun _ output =>
      ∀ row ∈ output, ∃ amount : Int, row[2]? = some (Value.int amount) ∧ 100 ≤ amount }

/-- 題名: 金額が 0 の注文は無い（入力についての前提）

**No order has the amount 0.** An assumption about the input table of orders.

意味: 注文のテーブルが在り、金額（`amount_cents` 列）が 0 の行が無い、という入力についての前提。

例: 注文が `[1, 10, 500, FALSE]`、`[2, 10, -5, FALSE]` なら成り立つ。`[3, 10, 0, FALSE]` があれば
成り立たない。 -/
def noZeroAmountOrders : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.orders"]
    pred := fun db => ∃ orders, db Shop.ordersTable = some orders ∧
      ∀ order ∈ orders, order[2]? ≠ some (Value.int 0) }

/-- 意味: 反例の検査に使う、小さな要件体系。命題は 2 つ。2 つめは、入力についての前提を 1 つ明示する。 -/
def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.valid_orders"
      title := "有効な注文の一覧（反例の検査用）"
      requirements :=
        [ { id := "X-01"
            title := "最終テーブルの金額は、すべて 100 以上である（SQL はわざと満たさない）。"
            conditions :=
              [ { text := "どの行も、金額が 100 以上の整数である。"
                  propositions :=
                    [ { id := "X-01.at-least-100"
                        statement := ``Shop.CounterexampleTest.amountsAtLeastHundred } ]
                  description := {
                    scene := some {
                      who := "少額の注文を除いた集計を作りたい担当者"
                      situation := "元データには 100 セント未満の注文もある"
                      wants := "少額の注文が表に入っていないことを前提に、平均の注文額を出す" } } } ] },
          { id := "X-02"
            title := "金額が 0 の注文が無いとき、最終テーブルの金額はすべて正の数である。"
            conditions :=
              [ { text := "どの行も、金額が NULL でない正の数である（金額が 0 の注文は無いという前提のもとで述べる）。"
                  propositions :=
                    [ { id := "X-02.positive"
                        statement := ``Shop.amountsPositive
                        assumptions := [``Shop.CounterexampleTest.noZeroAmountOrders] } ]
                  description := {
                    scene := some {
                      who := "売上の集計を作る担当者"
                      situation := "注文の受付で、金額 0 の注文は登録できないと決まっている"
                      wants := "その決まりを前提として明示した上で、有効な注文の表をそのまま合計する" } } } ] } ] } ]

end Shop.CounterexampleTest
