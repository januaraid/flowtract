import Shop.Requirements
import Flowtract.Reading.Ja

/-!
# Shop.CommonReview.Requirements — the shop requirements with a common assumption and an assumption a proof uses

A variant of the requirement system of the shop fixture for the published review page
(scripts/review_projects.py, case `shop-common`). The requirement system states one common
assumption (the table of orders exists), which is a premise of every proposition and of
normal execution and which no proof uses; the proposition of R-01 states one individual
assumption (no order has the amount 0), and its proof is a proof of the goal under that
assumption, so that the report lists it as used by a proof of this run (needing outside
confirmation). Being among the hypotheses of a proved goal is not being necessary for the
proof: the proof here is the fixture's proof without the assumption, weakened.
-/

namespace Shop.CommonReview

open Flowtract Flowtract.GoogleSql.Core

/-- 題名: 注文のテーブルが在る（入力についての共通の前提）

**The table of orders exists.** A common assumption about the input.

意味: 入力のデータベースに、注文のテーブル（`raw.orders`）が在る、という前提。

例: 注文のテーブルが空でも成り立つ。テーブルが無ければ成り立たない。 -/
def ordersPresent : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.orders"]
    pred := fun db => ∃ orders, db Shop.ordersTable = some orders }

/-- 題名: 金額が 0 の注文は無い（入力についての前提）

**No order has the amount 0.** An assumption about the input table of orders.

意味: 注文のテーブルが在り、金額（`amount_cents` 列）が 0 の行が無い、という入力についての前提。

例: 注文が `[1, 10, 500, FALSE]` だけなら成り立つ。`[3, 10, 0, FALSE]` があれば成り立たない。 -/
def noZeroAmountOrders : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.orders"]
    pred := fun db => ∃ orders, db Shop.ordersTable = some orders ∧
      ∀ order ∈ orders, order[2]? ≠ some (Value.int 0) }

/-- 意味: shop の要件体系の写し。共通の前提を 1 つ、R-01 の命題に個別の前提を 1 つ明示する。 -/
def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.valid_orders"
      title := "有効な注文の一覧（共通の前提と、証明が使った前提を示す写し）"
      purpose := "売上の集計が、取消された注文や金額の無い注文を含まず、有効な注文を漏らさないようにする。"
      commonAssumptions := [``Shop.CommonReview.ordersPresent]
      requirements :=
        [ { id := "R-01"
            title := "最終テーブルの金額は、すべて正の数である。"
            purpose := "金額が 0 以下または不明の行が集計に入ると、売上が誤る。"
            conditions :=
              [ { text := "どの行も、金額が NULL でない正の数である（金額が 0 の注文は無いという前提のもとで述べる）。"
                  propositions :=
                    [ { id := "R-01.amounts-positive", statement := ``Shop.amountsPositive
                        assumptions := [``Shop.CommonReview.noZeroAmountOrders] } ]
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
reading_noun ordersPresentWords : "前提『注文のテーブルが在る』" := ordersPresent
reading_names ordersPresent : orders => "注文の一覧"
reading_noun noZeroAmountOrdersWords : "前提『金額が 0 の注文は無い』（共通の前提を示す写し）" := noZeroAmountOrders
reading_names noZeroAmountOrders : orders => "注文の一覧", order => "注文の行"

end Shop.CommonReview
