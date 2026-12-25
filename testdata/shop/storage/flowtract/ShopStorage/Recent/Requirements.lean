import Flowtract.Verify
import Flowtract.Spec
import ShopStorage.Inputs

/-! # ShopStorage.Recent.Requirements — `mart.recent_order_ids` reads a table of the project whose old rows expire -/

namespace ShopStorage.Recent

open Flowtract Flowtract.GoogleSql.Core

/-- 意味: 日付 `d` が、最終テーブルを作る文を始めた日の 29 日前以降で、日ごとの分割を持つ最後の日（2159-12-31）までにあること。 -/
def Recent [RunMoment] (d : Int) : Prop := RunMoment.today - 29 ≤ d ∧ d ≤ 69395

/-- 題名: 直近 30 日の注文は、途中のテーブルの行が期限で消えても、出力に在る

意味: 直近の日の注文の番号は、どれも最終テーブルに在る。途中のテーブル `mart.orders_30d` の行は 30 日で消えるが、直近の日の行は、まだ消えていない。 -/
def recentOrders : ReqDef :=
  { target := "flowtract-fixture.mart.recent_order_ids"
    columns := [⟨"order_id", .int64⟩]
    post := fun db t => ∃ orders, db "flowtract-fixture.raw.orders" = some orders ∧
      ∀ id amount d, [id, amount, some (.date d)] ∈ orders → Recent d → [id] ∈ t }

def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.recent_order_ids"
      title := "Every order of the last days is present."
      requirements :=
        [ { id := "O-01"
            title := "Every order of the last days is present."
            conditions :=
              [ { text := "Every order of the day of the run, of the 29 days before it and of later days up to 2159-12-31 is present, although old rows of a table on the way expire."
                  propositions := [ { id := "O-01.recent", statement := ``ShopStorage.Recent.recentOrders } ]
                  description := {
                    scene := some {
                      who := "A developer who keeps a table for 30 days only"
                      situation := "Old partitions disappear at a time nobody chooses"
                      wants := "To be sure that no order of the last days is lost" } } } ] } ] } ]

end ShopStorage.Recent
