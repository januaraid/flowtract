import Flowtract.Verify.Reads
import Flowtract.Spec
import ShopReadings.Inputs

/-!
# ShopReadings.Requirements — an input that two statements read

`mart.customers` and `mart.sales` both read `raw.orders`, which is written while the pipeline runs. So the two may find different orders. What decides about
the name a statement writes is whether the statement needs the readings told apart:

* `orderNumberKnown` and `amountPositive` hold whichever reading is meant. They name none, and no premise about the table is needed.
* `amountsAddUp` depends on it. It names the reading of `mart.sales`.
* `oldOrdersMatch` writes the plain name: it holds for whichever reading of `raw.orders` is meant, under the premise `oldOrdersFixed` that part of the rows is the
  same in both. The premise says no more than this requirement needs; that the whole table stays unchanged is not assumed.

Everything is fictional.
-/

namespace ShopReadings

open Flowtract Flowtract.GoogleSql.Core

/-- 意味: 注文のテーブル `raw.orders` の内容のうち、`mart.sales` を作る文が読んだもの。

例: `mart.customers` を作った後に注文が 1 件入ると、その注文は、この内容にだけ在る。 -/
def ordersOfSales : String := "flowtract-fixture.raw.orders@flowtract-fixture.mart.sales"

/-- 意味: 最終テーブルの列。注文番号、金額、顧客が顧客の一覧に在るか。 -/
def columns : List OutputColumn := [⟨"order_id", .int64⟩, ⟨"amount_cents", .int64⟩, ⟨"is_listed", .bool⟩]

/-- 意味: 注文の行が有効なら、その金額。取消でなく（`is_cancelled` が FALSE）、金額が正の数である行を、有効とする。それ以外の行では 0。

例: `[1, 10, 500, FALSE]` では 500。`[2, 10, 500, TRUE]` と `[3, 10, NULL, FALSE]` では 0。 -/
def validAmount (order : Row) : Int :=
  match order[2]?, order[3]? with
  | some (some (Datum.int amount)), some (some (Datum.bool false)) => if 0 < amount then amount else 0
  | _, _ => 0

/-- 意味: 最終テーブルの行の金額。整数でなければ 0。 -/
def salesAmount (row : Row) : Int :=
  match row[1]? with
  | some (some (Datum.int amount)) => amount
  | _ => 0

/-- 題名: 最終テーブルのどの行も、注文番号が NULL でない -/
def orderNumberKnown : ReqDef :=
  { target := "flowtract-fixture.mart.sales"
    columns := columns
    post := fun _ output => ∀ row ∈ output, ∃ number : Int, row[0]? = some (Value.int number) }

/-- 題名: 最終テーブルのどの行も、金額が正の数である -/
def amountPositive : ReqDef :=
  { target := "flowtract-fixture.mart.sales"
    columns := columns
    post := fun _ output => ∀ row ∈ output, ∃ amount : Int, row[1]? = some (Value.int amount) ∧ 0 < amount }

/-- 題名: 最終テーブルの金額の合計は、`mart.sales` を作る文が読んだ、有効な注文の金額の合計に等しい -/
def amountsAddUp : ReqDef :=
  { target := "flowtract-fixture.mart.sales"
    columns := columns
    post := fun db output => ∃ orders, db ordersOfSales = some orders ∧ (output.map salesAmount).sum = (orders.map validAmount).sum }

/-- 意味: 以前のシステムから移した注文かどうか。注文番号が 1000 より小さいもの。

例: 注文番号 12 の注文は移したもの、2045 の注文は新しいもの。 -/
def isOld (order : Row) : Bool :=
  match order[0]? with
  | some (some (Datum.int number)) => decide (number < 1000)
  | _ => false

/-- 意味: 以前のシステムから移した注文は、もう変わらない、という前提。新しい注文については、何も述べない。

例: 顧客の一覧を作る文と明細を作る文の間に、新しい注文 2046 が入ってもよい。注文 12 の金額は変わらない。 -/
def oldOrdersFixed : AssumptionDef :=
  Flowtract.Verify.fixedRows ["flowtract-fixture.raw.orders@flowtract-fixture.mart.customers", "flowtract-fixture.raw.orders@flowtract-fixture.mart.sales"] isOld

/-- 題名: 以前のシステムから移した注文の明細は、どちらの文が読んだ注文と見比べても、注文番号と金額が一致する -/
def oldOrdersMatch : ReqDef :=
  { target := "flowtract-fixture.mart.sales"
    columns := columns
    post := fun db output => ∃ orders, db "flowtract-fixture.raw.orders" = some orders ∧
      ∀ row ∈ output, isOld row = true → ∃ order ∈ orders, order[0]? = row[0]? ∧ validAmount order = salesAmount row }

/-- 意味: このプロジェクトの要件体系の一覧。`mart.sales` の 1 つ。 -/
def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.sales"
      title := "売上の明細"
      purpose := "注文が入り続けている間に作った表でも、売上を誤らないようにする。"
      requirements :=
        [ { id := "SALES-01"
            title := "どの行も、どの注文のいくらの売上かが分かる。"
            conditions :=
              [ { text := "注文番号は NULL でない。"
                  propositions := [ { id := "SALES-01.order-number", statement := ``ShopReadings.orderNumberKnown } ]
                  description := {
                    summary := "注文のテーブルがいつ読まれても成り立つので、どの読み取りについての条件かを書く必要が無い。"
                    scene := some {
                      who := "売上の問い合わせに答える担当者"
                      situation := "明細の 1 行について、元の注文を調べたい"
                      wants := "注文番号で、元の注文を必ず引けるようにする" } } },
                { text := "金額は正の数である。"
                  propositions := [ { id := "SALES-01.amount-positive", statement := ``ShopReadings.amountPositive } ]
                  description := {
                    summary := "これも、注文のテーブルがいつ読まれても成り立つ。"
                    scene := some {
                      who := "売上の集計を作る担当者"
                      situation := "0 円の注文や金額の無い注文が、元データに残っている"
                      wants := "明細を、金額を確かめ直さずに合計する" } } } ] },
          { id := "SALES-02"
            title := "売上の合計は、注文の金額の合計と一致する。"
            conditions :=
              [ { text := "明細の金額の合計は、明細を作る文が読んだ時点の、有効な注文の金額の合計に等しい。"
                  propositions := [ { id := "SALES-02.total", statement := ``ShopReadings.amountsAddUp } ]
                  description := {
                    summary := "注文は、顧客の一覧を作った後にも入る。比べる相手は、明細を作る文が読んだ注文である。"
                    scene := some {
                      who := "売上の合計を報告する担当者"
                      situation := "日中にパイプラインを動かすので、実行の間にも注文が入る"
                      wants := "明細の合計を、どの時点の注文と突き合わせればよいかを知る" } } },
                { text := "以前のシステムから移した注文の明細は、注文番号と金額が、注文のテーブルのものと一致する。"
                  propositions := [ { id := "SALES-02.old-orders", statement := ``ShopReadings.oldOrdersMatch, assumptions := [``ShopReadings.oldOrdersFixed] } ]
                  description := {
                    summary := "移した注文はもう変わらないので、どの文が読んだ注文と比べるかを書かなくてよい。"
                    scene := some {
                      who := "システムの移行を監査する担当者"
                      situation := "移した注文の明細を、いま見ている注文のテーブルと見比べている"
                      wants := "新しい注文が入り続けていても、移した分の売上が合っていることを確かめる" } } },
                { text := "どの明細の顧客も、顧客の一覧に在る。"
                  description := {
                    summary := "明細と顧客の一覧を、顧客番号で結合できる。"
                    scene := some {
                      who := "顧客ごとの売上を集計する担当者"
                      situation := "顧客の一覧を作った直後に、新しい顧客の注文が入ることがある"
                      wants := "一覧に無い顧客の売上が、結合で抜けるかどうかを知る" }
                    notFormal := "2 つの文の間に注文が入ると成り立たない。注文のテーブルが実行中に変わらないという前提を置いてよいかを、業務の担当者に確かめていない。" } } ] } ] } ]

end ShopReadings
