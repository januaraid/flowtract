import Flowtract.Verify
import Flowtract.Spec
import ShopHistory.Inputs

/-!
# ShopHistory.Events.Requirements — a microbatch model of dbt: a log of events, one day at a time
-/

namespace ShopHistory.Events

open Flowtract Flowtract.GoogleSql.Core

/-- 意味: `t` は、元データ `events` の行から作ったログである。どの行も、元データの 1 行の、出来事の番号、注文番号、時刻であり、同じ番号の行は 2 つ無い。 -/
def LogOf (events t : Table) : Prop :=
  (∀ r ∈ t, ∃ e ∈ events, r[0]? = e[0]? ∧ r[1]? = e[1]? ∧ r[2]? = e[3]?) ∧ (t.map (·[0]?)).Nodup

/-- 意味: 元データでは、同じ番号の出来事は 2 つ無い。 -/
def eventsKeyed : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.order_events"]
    pred := fun db => ∀ t, db "flowtract-fixture.raw.order_events" = some t → (t.map (·[0]?)).Nodup }

/-- 意味: 更新前の `mart.events_microbatch` は、今の元データの行から作ったログである。元データの行が、後から消えたり変わったりしないことを含む。 -/
def logKept : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.order_events", "flowtract-fixture.mart.events_microbatch"]
    pred := fun db => ∀ events t, db "flowtract-fixture.raw.order_events" = some events →
      db "flowtract-fixture.mart.events_microbatch" = some t → LogOf events t }

/-- 題名: ログの行は、どれも元データの行であり、同じ出来事は 1 回だけ現れる

意味: 実行の後の `mart.events_microbatch` は、元データの行から作ったログである。 -/
def outputLog : ReqDef :=
  { target := "flowtract-fixture.mart.events_microbatch"
    columns := [⟨"event_id", .int64⟩, ⟨"order_id", .int64⟩, ⟨"occurred_at", .timestamp⟩]
    post := fun db t => ∀ events, db "flowtract-fixture.raw.order_events" = some events → LogOf events t }

/-- 意味: microbatch についての、小さな要件体系。 -/
def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.events_microbatch"
      title := "Event log, one day at a time (microbatch test)"
      commonAssumptions := [``ShopHistory.Events.eventsKeyed, ``ShopHistory.Events.logKept]
      requirements :=
        [ { id := "M-01"
            title := "Every event is in the log at most once."
            conditions :=
              [ { text := "Every row of the log is a row of the source, and no event occurs twice."
                  propositions := [ { id := "M-01.log", statement := ``ShopHistory.Events.outputLog } ] } ] } ] } ]

end ShopHistory.Events
