import Shop.OverwriteTest.Goals
import Flowtract.GoogleSql.Core.Merge.Forms
import Flowtract.GoogleSql.Core.Merge.Variable
import Flowtract.Verify.Branches

/-!
# Shop.OverwriteTest.Proofs — the events of the last two days are in the table after every run

What has to be thought about: the statement that reads the events begins no later than the one that writes the table (`ordered`), so an event
that is recent for the second is recent for the first. The rest is what the statements do: `Merge.replace` says that every row of the source of
a MERGE ON FALSE is in the table afterwards.
-/

namespace Shop.OverwriteTest

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify Shop.OverwriteTest.Goals

namespace ProofAux

abbrev raw : String := "flowtract-fixture.raw.order_events"
abbrev written : String := "flowtract-fixture.mart.events_insert_overwrite@after"
abbrev staging : String := "flowtract-fixture.mart.events_insert_overwrite@after@0/flowtract_staging"

abbrev table : String := "flowtract-fixture.mart.events_insert_overwrite"
abbrev list : String := "flowtract-fixture.mart.events_insert_overwrite@after@1/@0:dataform_partitions_for_replacement"
abbrev check : String := "flowtract-fixture.mart.events_insert_overwrite@after#2"

/-- What the SQL selects from an event. -/
abbrev picked : List Expr := [.col 0, .col 1, .col 3]
/-- `occurred_at >= TIMESTAMP_SUB(CURRENT_TIMESTAMP(), INTERVAL 2 DAY)`; a filter of a goal has its conditions in one AND. -/
abbrev recent : Expr := .conn false [.call .le [.call (.lib (.time (.unshift .day))) [.call .now [], .lit .int64 (some (.int 2))], .col 3]]
/-- The days of the rows read, for the variable. -/
abbrev dayOf : Expr := .call (.lib (.time .dateOf)) [.col 2]
/-- `DATE(occurred_at) IN UNNEST(the variable)` -/
abbrev inDays : Expr := .call (.lib (.arr .inArray)) [dayOf, .call (.field 0) [.col 3]]
abbrev days : Rel := .project [.ifNull (.col 0) (.lit (.array .date) (some (.arr [])))] (.agg [] [⟨.arrayAgg, [.col 0]⟩] (.agg [.col 3] []
  (.project [.col 0, .col 1, .col 2, dayOf] (.filter (.conn false [.call .not [.call .isNull [dayOf]]]) (.scan staging)))))
abbrev source : Rel := .project picked (.filter recent (.scan raw))

/-- An event has four columns; the last is a time. -/
abbrev Event (r : Row) : Prop := ∃ a b c d, r = [a, b, c, d] ∧ d.HasType .timestamp

theorem event {r : Row} (h : r.Typed [.int64, .int64, .string, .timestamp]) : Event r := by
  match r, h with
  | [a, b, c, d], h =>
    simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at h
    exact ⟨a, b, c, d, rfl, h.2.2.2.1⟩

/-- The condition does not fail at a moment in the range of the premise, and it is TRUE for the last two days. -/
theorem recent_eval {env : Env} (hc : env.toClock.InService) {o : Cells} {r : Row} (h : Event r) : (recent.eval env o r.full).errs = [] ∧
    ∀ t, r[3]? = some (some (.timestamp t)) → env.now - 2 * TimePart.day.micros ≤ t → (recent.eval env o r.full).val.isTrue = true := by
  obtain ⟨a, b, c, d, rfl, hd⟩ := h
  have hs := hc.sub (env := env) (p := .day) (n := 2) (by decide)
  have hn : Fn.app env .now [] = .ok (some (.timestamp env.now)) := rfl
  have e : recent.eval env o (Row.full [a, b, c, d]) =
      .conn false [EDen.ofRes [] true (cmp leD [some (.timestamp (env.now - 2 * TimePart.day.micros)), d])] := by
    simp [Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.pure, EDen.ofRes, hn, hs, show Fn.app env .le = cmp leD from rfl]
  rw [e]
  rcases d with _ | d
  · exact ⟨rfl, nofun⟩
  · cases d <;> first | (simp [Value.HasType, Datum.HasType] at hd; done) | skip
    refine ⟨by simp [cmp, strict2, leD, EDen.ofRes, EDen.conn, Value.isBoolish]; (repeat' split) <;> rfl, fun t ht hle => ?_⟩
    cases ht
    simp [cmp, strict2, leD, EDen.ofRes, EDen.conn, EDen.is, Value.isTrue, Value.isBoolish, hle]

/-- A row that passes `x IS NOT NULL` has a value there. -/
theorem kept {env : Env} {x : EDen} (h : (EDen.conn false [.call (Fn.app env .not) [.call (Fn.app env .isNull) [x]]]).val.isTrue = true) :
    ∃ d, x.val = some d := by
  obtain ⟨v, ok, errs⟩ := x
  rcases v with _ | v
  · cases ok <;> cases errs <;> cases h
  · exact ⟨v, rfl⟩

/-- The list of days has no NULL element: the rows without a day were left out before. -/
theorem days_solid {w : World} {db : Database} {ch : Choice} {s : Site} (he : (days.den w db ch s (Row.full [])).errs = []) :
    ∀ r ∈ (days.den w db ch s (Row.full [])).rows, (r.headD none).Solid := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  have key := Rel.arrayAgg_rows (o := []) h1 fun r hr => by
    obtain ⟨h2, -, r2⟩ := Rel.agg_rows (o := []) (Rel.agg_rows (o := []) h1).1
    obtain ⟨h3, r3⟩ := Rel.project_rows (o := []) (Rel.agg_rows (o := []) (Rel.agg_rows (o := []) h1).1).1
    obtain ⟨-, r4⟩ := Rel.filter_rows (o := []) h3
    rw [r2] at hr
    obtain ⟨⟨⟨k, g⟩, i⟩, hx, rfl⟩ := List.mem_map.1 hr
    obtain ⟨k', hk, e⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hx)
    cases e
    obtain ⟨b, hb, rfl⟩ := Den.mem_keysOf.1 hk
    rw [r3, r4] at hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    obtain ⟨d, hd⟩ := kept (List.mem_filter.1 ha).2
    exact ⟨d, congrArg some hd⟩
  intro r hr
  rw [r1] at hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
  have ha := key a ha
  rcases a with _ | ⟨_ | v, a⟩
  · exact nofun
  · intro xs e; cases e; exact nofun
  · exact ha

/-- Both goals, in every case. -/
theorem goal (b : Branch) : Closure.Goal ((program.at fun _ => b).decls []) (program.at fun _ => b).required (program.at fun _ => b).nodes
    (program.at fun _ => b).target (assumeOf (program.at fun _ => b) []) (postOf recentEvents written) := by
  rcases b with ⟨_ | _, _ | _⟩
  case true.false =>            -- the table is there: the days of the events read are replaced
    refine Closure.Goal.storedTables fun E db _ _ _ ha => ?_
    obtain ⟨events, he, hr⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    obtain ⟨old, hT, hr'⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    have ht : ∀ r ∈ events, Event r := fun r h => event (hr r h).stored.typed
    have now : (E.day staging).InService := ha.2.2.inService _ (by decide)
    have before : (E.day staging).now ≤ (E.day written).now := ha.2.2.ordered (staging, written) (by decide)
    -- the events read
    refine Closure.StoredSteps.table source (fun ch => ⟨⟨⟨trivial, ?_⟩, exprsSafe_static (by decide)⟩, fun h =>
      ⟨fun r _ => by simp [Row.write_asIs (ts := [.int64, .int64, .timestamp]) (by decide)], fun new hn => ?_⟩⟩) rfl
    · intro e hem _ c hc
      obtain rfl := List.mem_singleton.1 hem
      obtain ⟨r, hr, rfl⟩ := Rel.scan_reach he hc
      rw [(recent_eval now (ht r hr)).1]; exact nofun
    rw [show (fun r : Row => r.write [.int64, .int64, .timestamp]) = some from funext (Row.write_asIs (by decide)), List.filterMap_some] at hn
    have there : ∀ (a b c : Value) (t : Int), [a, b, c, some (.timestamp t)] ∈ events → (E.day written).now - 2 * 86400000000 ≤ t →
        [a, b, some (.timestamp t)] ∈ new := by
      intro a b c t hm hle
      obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h
      obtain ⟨-, r2⟩ := Rel.filter_rows (o := []) h1
      refine hn.mem_iff.1 ?_
      rw [r1, r2]
      refine List.mem_map.2 ⟨_, List.mem_filter.2 ⟨(Rel.scan_rows he).mem_iff.2 hm, (recent_eval now (ht _ hm)).2 t rfl ?_⟩, rfl⟩
      have e : TimePart.day.micros = 86400000000 := rfl
      rw [e]
      show (E.day staging).now - 2 * 86400000000 ≤ t
      omega
    have wide : ∀ b ∈ new, b.length = 3 := fun b hb => by
      obtain ⟨-, r1⟩ := Rel.project_rows (o := []) h
      rw [r1] at hn
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 (hn.mem_iff.2 hb)
      rfl
    clear h hn
    -- the days to be replaced, in a variable
    refine Closure.StoredSteps.table (.setTo "value" .date days) (fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun h => ?_⟩) rfl
    obtain ⟨v, e, wv⟩ := Rel.setTo_rows (o := []) h fun _ _ => days_solid
    rw [e]
    refine ⟨fun r hr => by rw [List.mem_singleton.1 hr, wv]; exact nofun, fun vs hv => ?_⟩
    rw [List.filterMap_cons, wv] at hv
    obtain rfl := List.perm_singleton.1 hv.symm
    clear h hv e wv
    refine Closure.Steps.stored (by decide) ?_
    -- the condition of the DELETE, evaluated on no row
    refine Closure.Steps.table (.project [.col 3] (.project [.col 0, .col 1, .col 2, inDays] (.apply .scalar 3 (.scan list)
      (.filter (.conn false [.lit .bool (some (.bool false))]) (.scan table))))) (fun ch => ⟨Rel.reads_variable (v := v) (by simp [Database.set]), fun _ _ _ => ?_⟩) rfl
    -- the MERGE
    refine Merge.replace_listed (T := table) (SRC := .scan staging) rfl [v] id (fun src => src.Perm new)
      (by simpa [Database.set, table] using hT) (fun a h => (hr' a h).stored.typed.length) ?_ ?_ ?_ ?_ ?_
    · intro db' h; simp [h, Database.set]
    · intro db' h ch s
      have hs : db' staging = some new := by rw [h _ (by decide)]; simp [Database.set, staging]
      exact ⟨trivial, fun _ => ⟨fun b hb => wide b ((Rel.scan_rows hs).mem_iff.1 hb), Rel.scan_rows hs⟩⟩
    · intro b hb
      match b, hb with
      | [_, _, _], _ => exact ⟨rfl, rfl⟩
    · exact fun a ha => Merge.deletes (hr' a ha).stored.typed.length
    · intro src t t₁ t₂ hS hp
      refine ⟨t, rfl, fun events' he' a b c t' hm hle => ?_⟩
      cases (he.symm.trans he' : some events = some events')
      refine hp.mem_iff.2 (List.mem_append_right _ ?_)
      rw [List.map_id]
      exact hS.mem_iff.2 (there a b c t' hm hle)
  all_goals                     -- the creation, and the full refresh, which has the same query
    refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨events, he, hr⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    refine Closure.Steps.table (.project picked (.scan raw)) fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun h t hp => ⟨t, rfl, ?_⟩⟩
    intro events' he' a b c t' hm _
    cases (he.symm.trans he' : some events = some events')
    obtain ⟨-, r1⟩ := Rel.project_rows (o := []) h
    refine hp.mem_iff.1 ?_
    rw [r1]
    exact List.mem_map.2 ⟨_, (Rel.scan_rows he).mem_iff.2 hm, rfl⟩

end ProofAux

theorem goals : program.runGoal [] [] ∧ program.postGoal [] recentEvents [] :=
  Program.goals_by_branch "flowtract-fixture.mart.events_insert_overwrite" ProofAux.goal

theorem recent_post : Goals.«O-01.recent».post := goals.2
theorem runs : Goals.normalExecution := goals.1

theorem premises_sat : program.satShown [] [] .empty :=
  ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide) nofun (by decide) nofun⟩

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "O-01.recent", proof := ``Shop.OverwriteTest.recent_post, used := [], witness := ``Shop.OverwriteTest.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success, proof := ``Shop.OverwriteTest.runs, used := [],
      witness := ``Shop.OverwriteTest.premises_sat } ]

end Shop.OverwriteTest
