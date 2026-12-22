import Shop.Requirements
import Flowtract.Reading.Ja

/-!
# Shop.PremiseReview.Requirements — the shop requirements with one stated assumption that no proof uses

A variant of the requirement system of the shop fixture for the published review page
(scripts/review_projects.py, case `shop-premises`). The proposition of R-01 states the
assumption that no order has the amount 0; its proof does not use it. The report then lists
the assumption as unused in the proofs of this run (which never means that it holds).
-/

namespace Shop.PremiseReview

open Flowtract Flowtract.GoogleSql.Core

/-- 題名: 金額が 0 の注文は無い（入力についての前提）

**No order has the amount 0.** An assumption about the input table of orders.

意味: 注文のテーブルが在り、金額（`amount_cents` 列）が 0 の行が無い、という入力についての前提。

例: 注文が `[1, 10, 500, FALSE]` だけなら成り立つ。`[3, 10, 0, FALSE]` があれば成り立たない。 -/
def noZeroAmountOrders : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.orders"]
    pred := fun db => ∃ orders, db Shop.ordersTable = some orders ∧
      ∀ order ∈ orders, order[2]? ≠ some (Value.int 0) }

/-- 意味: shop の要件体系の写し。R-01 の命題だけが、入力についての前提を 1 つ明示する。 -/
def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.valid_orders"
      title := "有効な注文の一覧（前提の分類を示す写し）"
      purpose := "売上の集計が、取消された注文や金額の無い注文を含まず、有効な注文を漏らさないようにする。"
      requirements :=
        [ { id := "R-01"
            title := "最終テーブルの金額は、すべて正の数である。"
            purpose := "金額が 0 以下または不明の行が集計に入ると、売上が誤る。"
            conditions :=
              [ { text := "どの行も、金額が NULL でない正の数である（金額が 0 の注文は無いという前提のもとで述べる）。"
                  propositions :=
                    [ { id := "R-01.amounts-positive", statement := ``Shop.amountsPositive
                        assumptions := [``Shop.PremiseReview.noZeroAmountOrders] } ]
                  description := {
                    scene := some {
                      who := "売上の集計を作る担当者"
                      situation := "取消や入力の誤りで、0 円の注文や金額の無い注文が、元データに残っていることがある"
                      wants := "有効な注文の表を、金額を確かめ直さずに合計する" } } } ] },
          { id := "R-02"
            title := "最終テーブルは、有効な注文に由来する行だけを持つ。"
            purpose := "取消された注文が残ると、売上が過大になる。"
            conditions :=
              [ { text := "どの行も、取消でなく金額が正の注文の行に由来し、その注文の件数より多くは現れない。"
                  propositions :=
                    [ { id := "R-02.only-qualifying", statement := ``Shop.onlyQualifyingOrders } ]
                  description := {
                    scene := some {
                      who := "売上の集計を作る担当者"
                      situation := "注文が後から取り消されることがあり、元データには取消の行も残っている"
                      wants := "取り消された注文や二重に数えた注文が、売上に入っていないと分かった上で合計する" } } } ] },
          { id := "R-03"
            title := "有効な注文は、すべて最終テーブルに在る。"
            purpose := "有効な注文が欠けると、売上が過小になる。"
            conditions :=
              [ { text := "取消でなく金額が正の注文の行は、その件数以上、最終テーブルに現れる。"
                  propositions :=
                    [ { id := "R-03.all-qualifying", statement := ``Shop.allQualifyingOrders } ]
                  description := {
                    scene := some {
                      who := "売上の集計を作る担当者"
                      situation := "集計した売上が、注文の件数から見込んだ額より少なく見える"
                      wants := "有効な注文が 1 件も抜けていないことを前提に、減った理由をほかに探す" } } } ] } ] } ]

-- the words of the readings of the stated assumptions (nothing here changes a definition or a proof)
reading_noun noZeroAmountOrdersWords : "前提『金額が 0 の注文は無い』（前提の分類を示す写し）" := noZeroAmountOrders
reading_names noZeroAmountOrders : orders => "注文の一覧", order => "注文の行"

end Shop.PremiseReview
