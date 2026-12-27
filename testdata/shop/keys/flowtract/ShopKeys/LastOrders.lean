import Flowtract.Verify
import Flowtract.Spec
import ShopKeys.Inputs

/-!
# ShopKeys.LastOrders — an incremental table that declares a primary key

`mart.last_orders` has the last order of every customer. The first run and a full refresh make the table, every other run updates it with a MERGE on the customer number, which is
also the declared primary key. The update leaves rows of earlier runs in the table, so that the key can only hold afterwards if it held before: `earlierKeyed` states it.
`mart.last_orders_ungrouped` is the same table made with SQL that forgot the GROUP BY.

Everything is fictional.
-/

namespace ShopKeys

open Flowtract Flowtract.GoogleSql.Core

/-- 意味: どの行にも顧客番号があり、同じ顧客の行が 2 つ無いこと。 -/
def OneEach (t : Table) : Prop := (∀ r ∈ t, r[0]? ≠ some none) ∧ (t.map (·[0]?)).Nodup

/-- 意味: 更新前の `mart.last_orders` では、どの行にも顧客番号があり、同じ顧客の行は 2 つ無い。

これまでの実行がこの SQL のものだけなら、作成と更新がこれを保つ。実際の表で確かめるには、顧客番号ごとに行を数え、2 行以上の番号と NULL が無いことを見る。 -/
def earlierKeyed : AssumptionDef :=
  { tables := ["flowtract-fixture.mart.last_orders"]
    pred := fun db => ∀ t, db "flowtract-fixture.mart.last_orders" = some t → OneEach t }

/-- 意味: 更新前の `mart.last_orders_ungrouped` では、どの行にも顧客番号があり、同じ顧客の行は 2 つ無い。 -/
def earlierKeyedUngrouped : AssumptionDef :=
  { tables := ["flowtract-fixture.mart.last_orders_ungrouped"]
    pred := fun db => ∀ t, db "flowtract-fixture.mart.last_orders_ungrouped" = some t → OneEach t }

/-- 意味: 最終テーブルの列。顧客番号と、その顧客の最後の注文の番号。 -/
def lastColumns : List OutputColumn := [⟨"customer_id", .int64⟩, ⟨"last_order_id", .int64⟩]

/-- 題名: 実行の後の最終テーブルのどの行にも顧客番号があり、同じ顧客の行は 2 つ無い -/
def lastOneEach : ReqDef :=
  { target := "flowtract-fixture.mart.last_orders"
    columns := lastColumns
    post := fun _ output => OneEach output }

/-- 題名: `GROUP BY` を書き忘れた表のどの行にも顧客番号があり、同じ顧客の行は 2 つ無い -/
def lastOneEachUngrouped : ReqDef :=
  { target := "flowtract-fixture.mart.last_orders_ungrouped"
    columns := lastColumns
    post := fun _ output => OneEach output }

/-- 意味: 顧客ごとの最後の注文の表の要件体系。 -/
def lastSystems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.last_orders"
      title := "顧客ごとの最後の注文"
      purpose := "顧客ごとの最後の注文を、いつでも 1 行で引けるようにする。"
      commonAssumptions := [``ShopKeys.earlierKeyed]
      requirements :=
        [ { id := "LAST-01"
            title := "1 人の顧客は、更新を重ねても 1 行にまとまっている。"
            conditions :=
              [ { text := "どの行にも顧客番号があり、同じ顧客の行は、2 つ無い。"
                  propositions := [ { id := "LAST-01.one-row", statement := ``ShopKeys.lastOneEach } ]
                  description := {
                    summary := "作成、更新、全件の作り直しのどれの後でも成り立つ。更新では、前からの行についての前提を使う。"
                    scene := some {
                      who := "顧客ごとの最後の注文を引く担当者"
                      situation := "毎日の更新の後で、顧客番号で 1 件を引く"
                      wants := "2 件返ることが無いことを確かめる" } } } ] } ] } ]

/-- 意味: `GROUP BY` を書き忘れた表の要件体系。要件は、正しい表と同じ。 -/
def lastUngroupedSystems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.last_orders_ungrouped"
      title := "顧客ごとの最後の注文（SQL の誤り）"
      purpose := "顧客ごとの最後の注文を、いつでも 1 行で引けるようにする。"
      commonAssumptions := [``ShopKeys.earlierKeyedUngrouped]
      requirements :=
        [ { id := "LAST-01"
            title := "1 人の顧客は、更新を重ねても 1 行にまとまっている。"
            conditions :=
              [ { text := "どの行にも顧客番号があり、同じ顧客の行は、2 つ無い。"
                  propositions := [ { id := "LAST-01.one-row", statement := ``ShopKeys.lastOneEachUngrouped } ]
                  description := {
                    summary := "この SQL の更新は、新しい注文が 2 つある顧客の行を 2 つ足す。宣言した主キーを破るので、正常実行への反例になる。"
                    scene := some {
                      who := "SQL を直した開発者"
                      situation := "GROUP BY を消してしまったが、最初の実行では重複が無かった"
                      wants := "後の更新で重複が入りうることを、実行の前に知る" } } } ] } ] } ]

end ShopKeys
