import Flowtract.Verify
import Flowtract.Spec
import Shop.Inputs

/-!
# Shop.AppendTest.Requirements — a small requirement system for a table that only grows

**Not the requirements of the shop.** One statement about `staging.order_events_log`, to which every run adds the events that are newer than
the newest one it has. That no event is added twice follows from what the table and the source have to do with each other, so the assumption
about the state before the run speaks about both tables.
-/

namespace Shop.AppendTest

open Flowtract Flowtract.GoogleSql.Core

/-- 意味: ログ `t` のどの行も、出来事の元データ `events` の行であり、同じ出来事番号（先頭の列）の行が 2 つ無いこと。 -/
def LogOf (events t : Table) : Prop := (∀ r ∈ t, r ∈ events) ∧ (t.map (·[0]?)).Nodup

/-- 意味: 出来事の元データでは、出来事番号（先頭の列）が重複しない。 -/
def eventsKeyed : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.order_events"]
    pred := fun db => ∀ t, db "flowtract-fixture.raw.order_events" = some t → (t.map (·[0]?)).Nodup }

/-- 意味: 更新前の `staging.order_events_log` は、今の出来事の元データのログである。元データから行が消えたり、書き換わったりしていない
ことを含む。 -/
def logKept : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.order_events", "flowtract-fixture.staging.order_events_log"]
    pred := fun db => ∀ events t, db "flowtract-fixture.raw.order_events" = some events → db "flowtract-fixture.staging.order_events_log" = some t →
      LogOf events t }

/-- 題名: ログのどの行も元データの出来事であり、同じ出来事は 2 度現れない

意味: 実行の後の `staging.order_events_log` のどの行も、出来事の元データにある行で、出来事番号は重複しない。 -/
def outputLog : ReqDef :=
  { target := "flowtract-fixture.staging.order_events_log"
    columns := [⟨"event_id", .int64⟩, ⟨"order_id", .int64⟩, ⟨"event_type", .string⟩, ⟨"occurred_at", .timestamp⟩]
    post := fun db t => ∀ events, db "flowtract-fixture.raw.order_events" = some events → LogOf events t }

/-- 意味: 行を足すだけのテーブルについての、小さな要件体系。 -/
def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.staging.order_events_log"
      title := "Event log (append test)"
      commonAssumptions := [``Shop.AppendTest.eventsKeyed, ``Shop.AppendTest.logKept]
      requirements :=
        [ { id := "A-01"
            title := "The log has events of the source, each at most once."
            conditions :=
              [ { text := "Every row is an event of the source, and no event number occurs twice."
                  propositions := [ { id := "A-01.log", statement := ``Shop.AppendTest.outputLog } ] } ] } ] } ]

end Shop.AppendTest
