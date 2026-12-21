import Flowtract.Verify
import Flowtract.Spec
import Shop.Inputs

/-!
# Shop.Requirements — the requirement system of `mart.valid_orders`

The requirements of the final table `flowtract-fixture.mart.valid_orders` of the fictional
shop, written by hand: three statements (`Flowtract.ReqDef`) and the requirement system
that names them (`Shop.systems`, read by `flowtract check`, `flowtract instruct` and
`flowtract verify` as a literal). Nothing here is derived from the SQL, and nothing here is
a proof. Everything is fictional; there is no real data or business behind it.

The statements speak about the tables of the formal model: a row is the list of its
values, in the order of the kept columns of the declared schema (`Shop.inputs`). For
`raw.orders` these are `order_id`, `customer_id`, `amount_cents`, `is_cancelled` (the
TIMESTAMP columns have no value in the model). A value is `none` for NULL.
-/

namespace Shop

open Flowtract Flowtract.GoogleSql

/-- The name of the external input table of orders.

意味: 注文の外部入力テーブルの名前。 -/
def ordersTable : String := "flowtract-fixture.raw.orders"

/-- Whether an order row qualifies: it is not cancelled (`is_cancelled` is FALSE, not
NULL) and its amount is a number greater than zero (not NULL).

意味: 注文の行が「有効」かどうか。取消でなく（`is_cancelled` が FALSE。NULL は有効としない）、
金額（`amount_cents`）が NULL でない正の数である。

例: `[1, 10, 500, FALSE]` は有効。`[2, 10, 500, TRUE]`、`[3, 10, 0, FALSE]`、
`[4, 10, NULL, FALSE]`、`[5, 10, 500, NULL]` は有効でない。 -/
def qualifies (order : Row) : Bool :=
  match order[2]?, order[3]? with
  | some (some (Datum.int amount)), some (some (Datum.bool false)) => decide (0 < amount)
  | _, _ => false

/-- The row of the final table for an order row: its first three values (`order_id`,
`customer_id`, `amount_cents`).

意味: 注文の行から作られる、最終テーブルの行。先頭の 3 つの値（注文番号、顧客番号、金額）。

例: `[1, 10, 500, FALSE]` からは `[1, 10, 500]`。 -/
def outputOf (order : Row) : Row := order.take 3

/-- The rows the final table is required to hold, for a table of orders: the output row of
every qualifying order, once per order row.

意味: 注文のテーブルに対して、最終テーブルが持つべき行の全体。有効な注文の行それぞれについて、
その出力の行を 1 つずつ。

例: 注文が `[1, 10, 500, FALSE]`、`[2, 10, 500, TRUE]` なら、`[1, 10, 500]` の 1 行。 -/
def expectedRows (orders : Table) : Table := (orders.filter qualifies).map outputOf

/-- The columns of the final table, with their names and types, in order. Every statement about the
table states them, and the verification compares them with the output of the SQL.

意味: 最終テーブルの列の名前と型。注文番号、顧客番号、金額の順。 -/
def validOrdersColumns : List OutputColumn :=
  [⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩, ⟨"amount_cents", .int64⟩]

/-- 題名: 最終テーブルのどの行も、`amount_cents` 列の値（金額）が NULL でない正の数である

**Every amount in the final table is a number greater than zero.**

意味: 最終テーブルのどの行も、`amount_cents` 列の値（金額）が NULL でない正の数である。

例: 行 `[1, 10, 500]` は満たす。`[1, 10, 0]` や `[1, 10, NULL]` があれば満たさない。 -/
def amountsPositive : ReqDef :=
  { target := "flowtract-fixture.mart.valid_orders"
    columns := validOrdersColumns
    post := fun _ output =>
      ∀ row ∈ output, ∃ amount : Int, row[2]? = some (Value.int amount) ∧ 0 < amount }

/-- 題名: 注文のテーブルがあり、最終テーブルのどの行も、有効な注文から作る出力行として現れる回数より多くは現れない

**The final table holds no row that does not come from a qualifying order**: the
table of orders exists, and every row occurs in the final table at most as often as it is
the output row of a qualifying order.

意味: 最終テーブルには、有効な注文に由来しない行が無い。注文のテーブルが在り、どの行についても、
最終テーブルでの出現回数は、有効な注文の出力の行としての出現回数以下である。したがって、取消された
注文や金額が正でない注文の行は出力されず、同じ注文が水増しされることも無い。

例: 注文が `[1, 10, 500, FALSE]`、`[2, 10, 500, TRUE]` のとき、最終テーブルが `[1, 10, 500]` の
1 行なら満たす。`[2, 10, 500]` を含むか、`[1, 10, 500]` が 2 行あれば満たさない。 -/
def onlyQualifyingOrders : ReqDef :=
  { target := "flowtract-fixture.mart.valid_orders"
    columns := validOrdersColumns
    post := fun db output =>
      ∃ orders, db ordersTable = some orders ∧
        ∀ row : Row, output.count row ≤ (expectedRows orders).count row }

/-- 題名: 注文のテーブルがあり、有効な注文から作る出力行は、どれも、その回数以上、最終テーブルに現れる

**Every qualifying order is in the final table**: the table of orders exists, and
every row occurs in the final table at least as often as it is the output row of a
qualifying order.

意味: 有効な注文は、すべて最終テーブルに在る。注文のテーブルが在り、どの行についても、最終テーブル
での出現回数は、有効な注文の出力の行としての出現回数以上である。したがって、有効な注文が欠ける
ことも、同じ内容の 2 件の注文が 1 行にまとめられることも無い。

例: 注文が `[1, 10, 500, FALSE]`、`[7, 11, 500, FALSE]` のとき、最終テーブルが空なら満たさない。
`[1, 10, 500]` と `[7, 11, 500]` を含めば満たす。 -/
def allQualifyingOrders : ReqDef :=
  { target := "flowtract-fixture.mart.valid_orders"
    columns := validOrdersColumns
    post := fun db output =>
      ∃ orders, db ordersTable = some orders ∧
        ∀ row : Row, (expectedRows orders).count row ≤ output.count row }

/-- The requirement systems of the project: one, for `mart.valid_orders`.

意味: このプロジェクトの要件体系の一覧。`mart.valid_orders` の 1 つ。 -/
def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.valid_orders"
      title := "有効な注文の一覧"
      purpose := "売上の集計が、取消された注文や金額の無い注文を含まず、有効な注文を漏らさないようにする。"
      requirements :=
        [ { id := "R-01"
            title := "最終テーブルの金額は、すべて正の数である。"
            purpose := "金額が 0 以下または不明の行が集計に入ると、売上が誤る。"
            conditions :=
              [ { text := "どの行も、金額が NULL でない正の数である。"
                  propositions :=
                    [ { id := "R-01.amounts-positive", statement := ``Shop.amountsPositive } ]
                  description := {
                    summary := "売上の集計に、0 円以下の注文も、金額の分からない注文も混ざらない。"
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
                    summary := "取消された注文や金額が正でない注文の行は出力されず、同じ注文の行が水増しされることも無い。"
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
                    summary := "有効な注文が出力から欠けることも、同じ内容の 2 件の注文が 1 行にまとめられることも無い。"
                    scene := some {
                      who := "売上の集計を作る担当者"
                      situation := "集計した売上が、注文の件数から見込んだ額より少なく見える"
                      wants := "有効な注文が 1 件も抜けていないことを前提に、減った理由をほかに探す" } } },
                { text := "同じ注文番号の行は 2 つ以上現れない。"
                  description := {
                    scene := some {
                      who := "注文ごとの明細を、ほかの表と結合する担当者"
                      situation := "同じ注文番号の行が 2 つあると、結合した後の金額が倍になる"
                      wants := "注文番号だけで結合してよいかを判断する" }
                    confirm := [
                      { what := "元データの注文の表で、注文番号が重複していないこと"
                        how := "dbt の unique テストか、Dataform のアサーションで確かめる" }]
                    notFormal := "証明するには、元データの注文番号が重複しないという前提が要る。その前提をまだ書いていない。" } } ] } ] } ]

end Shop
