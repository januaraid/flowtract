import Flowtract.Verify
import Flowtract.Spec
import Shop.Inputs

/-!
# Shop.OverwriteTest.Requirements — a small requirement system that names the moment of the run

**Not the requirements of the shop.** One statement about `mart.events_insert_overwrite`, of which a run replaces the days it reads events
of. The SQL reads the events of the last two days, counted from the moment at which its own statement begins; the statement below counts them
from the moment at which the table is written, which is not earlier.
-/

namespace Shop.OverwriteTest

open Flowtract Flowtract.GoogleSql.Core

/-- 題名: 実行の時点から見て直近 2 日の出来事は、どれも出力に在る

意味: 出来事の元データにあり、日時が、最終テーブルを書く文を始める時点の 2 日前以後である出来事は、実行の後の
`mart.events_insert_overwrite` に、出来事番号、注文番号、日時の行として在る。日時が実行の時点より後の出来事も含む。

例: 12 月 10 日 12 時に書くなら、12 月 8 日 12 時以後の出来事がどれも在る。それより前の出来事については何も述べない。

変数:
* `event` — 出来事番号
* `order` — 注文番号
* `kind` — 出来事の種類
* `at_` — 出来事の日時（1970-01-01 00:00:00 UTC からのマイクロ秒） -/
def recentEvents : ReqDef :=
  { target := "flowtract-fixture.mart.events_insert_overwrite"
    columns := [⟨"event_id", .int64⟩, ⟨"order_id", .int64⟩, ⟨"occurred_at", .timestamp⟩]
    post := fun db output => ∀ events, db "flowtract-fixture.raw.order_events" = some events →
      ∀ (event order kind : Value) (at_ : Int), [event, order, kind, some (.timestamp at_)] ∈ events →
        RunMoment.now - 2 * 86400000000 ≤ at_ → [event, order, some (.timestamp at_)] ∈ output }

/-- 意味: 日ごとに入れ替えるテーブルについての、小さな要件体系。 -/
def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.events_insert_overwrite"
      title := "Order events by day (overwrite test)"
      requirements :=
        [ { id := "O-01"
            title := "The events of the last two days are in the table after every run."
            conditions :=
              [ { text := "Every event of the source that is not older than two days when the table is written is in the output."
                  propositions := [ { id := "O-01.recent", statement := ``Shop.OverwriteTest.recentEvents } ] } ] } ] } ]

end Shop.OverwriteTest
