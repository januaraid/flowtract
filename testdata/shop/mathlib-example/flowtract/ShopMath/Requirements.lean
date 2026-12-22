import Flowtract.Verify
import Flowtract.Spec
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Int.Order.Basic
import ShopMath.Inputs

/-!
# ShopMath.Requirements — a requirement system that uses Mathlib

An example for `flowtract verify` with an external Lean package: two statements about the
final table `flowtract-fixture.mart.valid_orders` of the fictional shop. The first is
written with a definition of Mathlib (`Set.Ici`, the set of the numbers from a bound
upwards), so that the requirement itself depends on Mathlib; the proof of the second uses
a theorem of Mathlib about sums of lists (`ShopMath.Proofs`). Everything is fictional;
nothing here is a proof.

A row is the list of its values, in the order of the kept columns: `order_id`,
`customer_id`, `amount_cents`.
-/

namespace ShopMath

open Flowtract Flowtract.GoogleSql.Core

/-- The amount of a row of the final table, in cents: its third value if that is a number,
and 0 otherwise (NULL, another type, no third value).

意味: 最終テーブルの行の金額（セント）。`amount_cents` 列の値が数ならその値、そうでなければ 0。

例: `[1, 10, 500]` では 500。`[1, 10, NULL]` では 0。 -/
def amountOf (row : Row) : Int :=
  match row[2]? with
  | some (some (Datum.int amount)) => amount
  | _ => 0

/-- The columns of the final table, with their names and types, in order. Every statement about the
table states them, and the verification compares them with the output of the SQL.

意味: 最終テーブルの列の名前と型。注文番号、顧客番号、金額の順。 -/
def validOrdersColumns : List OutputColumn :=
  [⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩, ⟨"amount_cents", .int64⟩]

/-- **Every amount in the final table is at least one cent.**

意味: 最終テーブルのどの行も、金額が 1 セント以上である（金額が「1 以上の整数の集合」に属する）。

例: 行 `[1, 10, 500]` は満たす。`[1, 10, 0]` や `[1, 10, NULL]` があれば満たさない。 -/
def amountsAtLeastOne : ReqDef :=
  { target := "flowtract-fixture.mart.valid_orders"
    columns := validOrdersColumns
    post := fun _ output => ∀ row ∈ output, amountOf row ∈ Set.Ici (1 : Int) }

/-- **The total of the amounts is at least the number of rows.**

意味: 最終テーブルの金額の合計（セント）は、行数以上である。

例: 行が `[1, 10, 500]`、`[2, 11, 1]` なら合計 501 ≥ 2 で満たす。`[1, 10, 0]` だけなら満たさない。 -/
def totalAtLeastCount : ReqDef :=
  { target := "flowtract-fixture.mart.valid_orders"
    columns := validOrdersColumns
    post := fun _ output => (output.length : Int) ≤ (output.map amountOf).sum }

/-- 意味: Mathlib を使う例の要件体系。`mart.valid_orders` の 1 つ。 -/
def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.valid_orders"
      title := "有効な注文の一覧（Mathlib を使う例）"
      requirements :=
        [ { id := "M-01"
            title := "最終テーブルの金額は、すべて 1 セント以上である。"
            conditions :=
              [ { text := "どの行も、金額が 1 以上の整数である。"
                  propositions :=
                    [ { id := "M-01.at-least-one", statement := ``ShopMath.amountsAtLeastOne } ]
                  description := {
                    scene := some {
                      who := "売上の集計を作る担当者"
                      situation := "取消や入力の誤りで、0 円の注文や金額の無い注文が、元データに残っていることがある"
                      wants := "有効な注文の表を、金額を確かめ直さずに合計する" } } } ] },
          { id := "M-02"
            title := "金額の合計は、行数以上である。"
            conditions :=
              [ { text := "金額の合計（セント）は、最終テーブルの行数以上である。"
                  propositions :=
                    [ { id := "M-02.total", statement := ``ShopMath.totalAtLeastCount } ]
                  description := {
                    scene := some {
                      who := "日次の売上を見張る担当者"
                      situation := "合計だけを見ていて、明細は開かない"
                      wants := "合計が行数を下回ったときに、金額の入力の誤りを疑う" } } } ] } ] } ]

end ShopMath
