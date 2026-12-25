import Flowtract.Verify
import Flowtract.Spec
import Flowtract.GoogleSql.Core.Lib.Cast.Write
import ShopHistory.Inputs

/-!
# ShopHistory.Orders.Requirements — a small requirement system for a dbt snapshot

**Not the requirements of the shop.** `mart.orders_check` keeps the history of the orders. A dbt snapshot recognises a record by the MD5 of the
key and the time of the update, so that two records are not mixed up is a premise about the texts that really occur.
-/

namespace ShopHistory.Orders

open Flowtract Flowtract.GoogleSql.Core

/-- 意味: 注文番号 `n` と更新時刻 `u` をつなげた文字列を UTF-8 で表したもの。dbt の snapshot が、識別子を作るためにハッシュ関数に渡す。 -/
def idText (n u : Int) : List UInt8 := Txt.utf8 (String.ofList (intChars n) ++ "|" ++ String.ofList (timestampChars u)).toList

/-- 意味: 注文番号 `n` と更新時刻 `u` の記録の識別子。`idText` の MD5 を 16 進数で書いた文字列。 -/
def recordId (n u : Int) : String := String.ofList (Txt.toHex (Hash.md5 (idText n u)))

/-- 意味: 行の番号 `i` の列（注文番号）と `j` の列（時刻）から作る `idText`。どちらかが NULL なら、なし。 -/
def idTextAt (i j : Nat) (r : Row) : Option (List UInt8) :=
  match r[i]?, r[j]? with
  | some (some (.int n)), some (some (.timestamp u)) => some (idText n u)
  | _, _ => none

/-- 意味: 履歴の行 `r` が、今も有効な記録であること。`dbt_valid_to` が NULL である。 -/
def isOpen (r : Row) : Bool := decide (r[6]? = some none)

/-- 意味: 履歴の表であること。どの行にも注文番号と時刻と、その 2 つから作った識別子があり、識別子は重複せず、有効な記録は、1 つの注文に 2 つ無い。 -/
def History (t : Table) : Prop :=
  (∀ r ∈ t, ∃ n u, r[0]? = some (some (.int n)) ∧ r[4]? = some (some (.timestamp u)) ∧ r[3]? = some (some (.str (recordId n u)))) ∧
  (t.map (·[3]?)).Nodup ∧ ((t.filter isOpen).map (·[0]?)).Nodup

/-- 意味: 注文の元データでは、どの行にも注文番号と更新時刻があり、注文番号は重複しない。 -/
def ordersKeyed : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.orders"]
    pred := fun db => ∀ t, db "flowtract-fixture.raw.orders" = some t →
      (∀ r ∈ t, ∃ n u, r[0]? = some (some (.int n)) ∧ r[5]? = some (some (.timestamp u))) ∧ (t.map (·[0]?)).Nodup }

/-- 意味: 更新前の `mart.orders_check` は、履歴の表である。 -/
def historyKept : AssumptionDef :=
  { tables := ["flowtract-fixture.mart.orders_check"]
    pred := fun db => ∀ t, db "flowtract-fixture.mart.orders_check" = some t → History t }

/-- 意味: 注文の金額が変われば、更新時刻も変わる。有効な記録と同じ注文番号、同じ更新時刻の注文は、金額も同じである。 -/
def changesDated : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.orders", "flowtract-fixture.mart.orders_check"]
    pred := fun db => ∀ orders t, db "flowtract-fixture.raw.orders" = some orders → db "flowtract-fixture.mart.orders_check" = some t →
      ∀ o ∈ orders, ∀ r ∈ t, isOpen r = true → o[0]? = r[0]? → o[5]? = r[4]? → o[2]? = r[1]? }

/-- 意味: 注文に実際に現れる、注文番号と更新時刻の組の中では、MD5 の値が衝突しない。snapshot のテーブルがまだ無いときのための前提。
2 つのテーブルについて述べる `idsApart` は、片方が無ければ何も述べない。 -/
def orderIdsApart : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.orders"]
    pred := fun db => ∀ t, db "flowtract-fixture.raw.orders" = some t → Hash.NoCollision Hash.md5 (t.filterMap (idTextAt 0 5)) }

/-- 意味: 注文と、更新前の記録に実際に現れる、注文番号と時刻の組の中では、MD5 の値が衝突しない。 -/
def idsApart : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.orders", "flowtract-fixture.mart.orders_check"]
    pred := fun db => Hash.NoCollision Hash.md5
      (((db "flowtract-fixture.raw.orders").getD []).filterMap (idTextAt 0 5) ++
        ((db "flowtract-fixture.mart.orders_check").getD []).filterMap (idTextAt 0 4)) }

/-- 題名: 記録の識別子は重複せず、1 つの注文の有効な記録は、多くても 1 つである

意味: 実行の後の `mart.orders_check` は、履歴の表である。 -/
def outputHistory : ReqDef :=
  { target := "flowtract-fixture.mart.orders_check"
    columns := [⟨"order_id", .int64⟩, ⟨"amount_cents", .int64⟩, ⟨"updated_at", .timestamp⟩, ⟨"dbt_scd_id", .string⟩,
      ⟨"dbt_updated_at", .timestamp⟩, ⟨"dbt_valid_from", .timestamp⟩, ⟨"dbt_valid_to", .timestamp⟩]
    post := fun _ t => History t }

/-- 意味: snapshot についての、小さな要件体系。 -/
def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.orders_check"
      title := "Order history (snapshot test)"
      commonAssumptions := [``ShopHistory.Orders.ordersKeyed, ``ShopHistory.Orders.historyKept, ``ShopHistory.Orders.changesDated, ``ShopHistory.Orders.orderIdsApart, ``ShopHistory.Orders.idsApart]
      requirements :=
        [ { id := "S-01"
            title := "An order has at most one record that is valid now."
            conditions :=
              [ { text := "No identifier of a record occurs twice, and no order has two records without an end."
                  propositions := [ { id := "S-01.history", statement := ``ShopHistory.Orders.outputHistory } ] } ] } ] } ]

end ShopHistory.Orders
