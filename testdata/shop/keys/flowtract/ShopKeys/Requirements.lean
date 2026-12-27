import Flowtract.Verify
import Flowtract.Spec
import ShopKeys.Inputs

/-!
# ShopKeys.Requirements — a table that declares a primary key

`mart.customers` has one row per customer and declares the customer number as its primary key: in Dataform with `ALTER TABLE`, in dbt with an enforced contract.
BigQuery does not check the key. That the rows satisfy it is part of normal execution, which Flowtract adds to every requirement system, so that no requirement here names the key.
`mart.customers_ungrouped` is the same table made with SQL that forgot the GROUP BY.

Everything is fictional.
-/

namespace ShopKeys

open Flowtract Flowtract.GoogleSql.Core

/-- 意味: 最終テーブルの列。顧客番号と、その顧客の注文の最大の金額。 -/
def columns : List OutputColumn := [⟨"customer_id", .int64⟩, ⟨"largest_cents", .int64⟩]

/-- 意味: 顧客ごとに、多くても 1 行しか無いこと。

例: 顧客 10 の行が 2 つある表では、成り立たない。 -/
def oneRowEach (output : Table) : Prop := (output.map (·[0]?)).Nodup

/-- 題名: 最終テーブルに、同じ顧客の行は 2 つ無い -/
def oneRowPerCustomer : ReqDef :=
  { target := "flowtract-fixture.mart.customers"
    columns := columns
    post := fun _ output => oneRowEach output }

/-- 題名: `GROUP BY` を書き忘れた表にも、同じ顧客の行は 2 つ無い -/
def oneRowPerCustomerUngrouped : ReqDef :=
  { target := "flowtract-fixture.mart.customers_ungrouped"
    columns := columns
    post := fun _ output => oneRowEach output }

/-- 意味: 顧客ごとの表の要件体系。 -/
def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.customers"
      title := "顧客ごとの最大の注文"
      purpose := "顧客ごとの集計を、二重に数えずに使えるようにする。"
      requirements :=
        [ { id := "CUSTOMERS-01"
            title := "1 人の顧客は、1 行にまとまっている。"
            conditions :=
              [ { text := "同じ顧客の行は、2 つ無い。"
                  propositions := [ { id := "CUSTOMERS-01.one-row", statement := ``ShopKeys.oneRowPerCustomer } ]
                  description := {
                    summary := "表が顧客番号を主キーと宣言しているので、書いた行がキーを守ることは、Flowtract が加える正常実行の要件でも証明する。"
                    scene := some {
                      who := "顧客ごとの集計を結合して使う担当者"
                      situation := "売上の表に、この表を顧客番号で結合する"
                      wants := "結合しても、売上の行が増えないことを確かめる" } } } ] } ] } ]

/-- 意味: `GROUP BY` を書き忘れた表の要件体系。要件は、正しい表と同じ。 -/
def ungroupedSystems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.customers_ungrouped"
      title := "顧客ごとの最大の注文（SQL の誤り）"
      purpose := "顧客ごとの集計を、二重に数えずに使えるようにする。"
      requirements :=
        [ { id := "CUSTOMERS-01"
            title := "1 人の顧客は、1 行にまとまっている。"
            conditions :=
              [ { text := "同じ顧客の行は、2 つ無い。"
                  propositions := [ { id := "CUSTOMERS-01.one-row", statement := ``ShopKeys.oneRowPerCustomerUngrouped } ]
                  description := {
                    summary := "この SQL は、注文が 2 つある顧客の行を 2 つ書く。宣言した主キーを破るので、正常実行への反例になる。"
                    scene := some {
                      who := "SQL を直した開発者"
                      situation := "GROUP BY を消してしまったことに、気付いていない"
                      wants := "主キーを宣言した表に重複が入ることを、実行の前に知る" } } } ] } ] } ]

end ShopKeys
