import Flowtract.Verify
import Flowtract.Spec
import ShopStorage.Inputs

/-!
# ShopStorage.Log.Requirements — `mart.order_log`, an incremental table that reads a table of the project whose old rows expire

A run appends the orders of the day of the run and of the day before. They come from `mart.orders_30d`, which keeps a day for 30 days: the
statement below has to hold although any older row of that table may be gone when the log reads it.
-/

namespace ShopStorage.Log

open Flowtract Flowtract.GoogleSql.Core

/-- 題名: どの実行の後も、実行の日と前の日の注文が、ログに在る

意味: `raw.orders` にあり、日付が、ログを書く文を始めた日の前日以後で 2159-12-31 までの注文は、実行の後の `mart.order_log` に、注文番号と日付の行として在る。
最初の作成でも、更新でも、全件更新でも同じである。

述べていないこと: それより前の日の注文について。同じ注文が 1 回だけ在ること（1 日に 2 回実行すれば、2 回入る）。

例: 12 月 10 日に書くなら、12 月 9 日と 10 日の注文がどれも在る。

変数:
* `id` — 注文番号
* `amount` — 金額
* `d` — 日付（1970-01-01 からの日数） -/
def lastDays : ReqDef :=
  { target := "flowtract-fixture.mart.order_log"
    columns := [⟨"order_id", .int64⟩, ⟨"day", .date⟩]
    post := fun db t => ∀ orders, db "flowtract-fixture.raw.orders" = some orders →
      ∀ id amount d, [id, amount, some (.date d)] ∈ orders → RunMoment.today - 1 ≤ d → d ≤ 69395 → [id, some (.date d)] ∈ t }

/-- 意味: 注文のログについての、小さな要件体系。 -/
def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.order_log"
      title := "Order log (incremental, reads a table that expires)"
      requirements :=
        [ { id := "L-01"
            title := "The orders of the day of a run and of the day before are in the log after the run."
            conditions :=
              [ { text := "Every order dated from the day before the log is written up to 2159-12-31 is in the log after every run."
                  propositions := [ { id := "L-01.days", statement := ``ShopStorage.Log.lastDays } ]
                  description := {
                    scene := some {
                      who := "A developer who runs the pipeline every day"
                      situation := "The table on the way keeps its days for 30 days only"
                      wants := "To be sure that a daily run misses no order" } } } ] } ] } ]

end ShopStorage.Log
