import Shop.AppendTest.Goals
import Flowtract.GoogleSql.Core.Merge.Newest
import Flowtract.Verify.Branches

/-!
# Shop.AppendTest.Proofs — a log to which only new events are added

The query of the run reads the events that are newer than the newest one in the log. `Rel.newer_rows` says that such an event has a time
no row of the log has; so it is not in the log, and because event numbers are unique in the source, its number is not in the log either.
-/

namespace Shop.AppendTest

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify Shop.AppendTest.Goals

namespace ProofAux

/-- The events that are newer than the newest one in the log. -/
abbrev newer : Rel :=
  .filter (.conn false [.call .lt [.col 4, .col 3]])
    (.apply .scalar 4 (.agg [] [⟨.max, [.col 3]⟩] (.scan "flowtract-fixture.staging.order_events_log")) (.scan "flowtract-fixture.raw.order_events"))

abbrev source : Rel := .project (Merge.cols 4) newer

/-- An event has four columns; the last is a time. -/
abbrev Four (r : Row) : Prop := ∃ a b c d, r = [a, b, c, d] ∧ (d.isSome = true → d.ordered = true)

theorem four {r : Row} (h : r.Typed [.int64, .int64, .string, .timestamp]) : Four r := by
  match r, h with
  | [a, b, c, d], h =>
    refine ⟨a, b, c, d, rfl, fun hd => ?_⟩
    obtain ⟨_, e, this⟩ := h.get (i := 3) rfl
    cases e
    rcases d with _ | d
    · cases hd
    · have := this _ rfl
      cases d <;> first | rfl | cases this | simp [Datum.HasType] at this

/-- What the source of the run is: events, each at most once, none of which has a time that a row of the log has. -/
structure New (events old new : Table) : Prop where
  below : Below new events
  apart : ∀ a ∈ old, ∀ b ∈ new, a[3]? ≠ b[3]?

theorem source_new {w : World} {db : Database} {events old : Table} (he : db "flowtract-fixture.raw.order_events" = some events)
    (hT : db "flowtract-fixture.staging.order_events_log" = some old) (ht : ∀ r ∈ events, Four r) (ch : Choice) (s : Site)
    (h : (source.den w db ch s (Row.full [])).errs = []) : New events old (source.den w db ch s (Row.full [])).rows := by
  obtain ⟨h1, r1⟩ := Rel.project_rows h
  have there : ∀ {ch s r}, r ∈ ((Rel.scan "flowtract-fixture.raw.order_events").den w db ch s (Row.full [])).rows → Four r :=
    fun hr => ht _ ((Rel.scan_rows he).mem_iff.1 hr)
  constructor
  · have k : (source.den w db ch s (Row.full [])).Keeps id
        (events.map (rowOf (exprsOf w.env (Row.full []) (Merge.cols 4)))) :=
      .project <| .filter <| .apply (.scan he) fun r hr v => by obtain ⟨a, b, c, d, rfl, -⟩ := there hr; rfl
    rw [Den.Keeps, List.map_id, List.map_congr_left (g := id) fun r hr => by obtain ⟨a, b, c, d, rfl, -⟩ := ht r hr; rfl, List.map_id] at k
    exact k
  · intro a ha b hb
    rw [r1] at hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
    obtain ⟨r', hr', ⟨m, rfl⟩, -, no⟩ := Rel.newer_rows hT h1 (fun r hr => by
      obtain ⟨a, b, c, d, rfl, hd⟩ := there hr
      exact ⟨rfl, fun v hv hs => by cases hv; exact hd hs⟩) (by decide) r hr
    obtain ⟨a', b, c, d, rfl, -⟩ := there hr'
    exact no a ha

abbrev assumptions : List AssumptionDef := [eventsKeyed, logKept]

/-- Both goals, in every case. -/
theorem goal (b : Branch) : Closure.Goal ((program.at fun _ => b).decls []) (program.at fun _ => b).required (program.at fun _ => b).nodes
    (program.at fun _ => b).target (assumeOf (program.at fun _ => b) assumptions) (postOf outputLog) := by
  rcases b with ⟨_ | _, _ | _⟩
  case true.false =>            -- the log is there: dbt adds the new events with a MERGE ON FALSE
    refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨events, he, hr⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    obtain ⟨old, hT, hr'⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    have ht : ∀ r ∈ events, Four r := fun r h => four (hr r h).stored.typed
    have ke : (events.map (·[0]?)).Nodup := stateSatisfies_holds.1 (ha.1.2 eventsKeyed List.mem_cons_self) events he
    have kl : LogOf events old := ha.1.2 logKept (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) (by simp [logKept, he, hT]) events old
      (restrictTo_eq he) (restrictTo_eq hT)
    refine Merge.replace (SRC := source) rfl [] (fun _ => false) id (New events old) hT (fun a h => (hr' a h).stored.typed.length)
      (fun _ _ => rfl) (fun db' same ch s => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun h => ?_⟩) (Merge.each (n := 4) fun _ _ _ _ => ⟨rfl, rfl⟩)
      (fun a h _ => by obtain ⟨_, _, _, _, rfl, -⟩ := four (hr' a h).stored.typed; rfl) nofun ?_
    · have new := source_new ((same _ (by decide)).trans he) ((same _ (by decide)).trans hT) ht ch s h
      refine ⟨fun b hb => ?_, new⟩
      obtain ⟨_, _, _, _, rfl, -⟩ := ht b (new.below.mem hb); rfl
    rintro new t _ _ ⟨below, apart⟩ hp
    rw [List.map_id, show (old.filter fun _ => !false) = old from List.filter_eq_self.2 fun _ _ => rfl] at hp
    refine ⟨t, rfl, fun events' he' => ?_⟩
    cases (he.symm.trans he' : some events = some events')
    refine ⟨fun r hr => ?_, (hp.map _).nodup_iff.2 (keyed_append kl.2 ((below.map _).nodup ke) fun a ha b hb e => ?_)⟩
    · exact (List.mem_append.1 (hp.mem_iff.1 hr)).elim (kl.1 r) below.mem
    · exact apart a ha b hb (by rw [eq_of_key ke (kl.1 a ha) (below.mem hb) e])
  all_goals                     -- the creation, and the full refresh, which has the same query
    refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨events, he, hr⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    have ht : ∀ r ∈ events, Four r := fun r h => four (hr r h).stored.typed
    have ke : (events.map (·[0]?)).Nodup := stateSatisfies_holds.1 (ha.1.2 eventsKeyed List.mem_cons_self) events he
    refine Closure.Steps.table (.scan "flowtract-fixture.raw.order_events") fun ch => ⟨trivial, fun _ t hp => ⟨t, rfl, fun events' he' => ?_⟩⟩
    cases (he.symm.trans he' : some events = some events')
    have k : Below t events := .of_perm (hp.symm.trans (Rel.scan_rows he))
    exact ⟨fun r => k.mem, (k.map _).nodup ke⟩

end ProofAux

theorem goals : program.runGoal [] ProofAux.assumptions ∧ program.postGoal [] outputLog ProofAux.assumptions :=
  Program.goals_by_branch "flowtract-fixture.staging.order_events_log" ProofAux.goal

theorem log_post : Goals.«A-01.log».post := goals.2
theorem runs : Goals.normalExecution := goals.1

theorem premises_sat : program.satShown [] ProofAux.assumptions .empty := by
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide) nofun (by decide) fun a ha db empty => ?_⟩
  rcases List.mem_cons.1 ha with rfl | ha
  · intro t h; rw [empty _ t h]; exact .nil
  · obtain rfl := List.mem_singleton.1 ha
    intro _ t _ h; rw [empty _ t h]; exact ⟨nofun, .nil⟩

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "A-01.log", proof := ``Shop.AppendTest.log_post, used := [``eventsKeyed, ``logKept],
      witness := ``Shop.AppendTest.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success, proof := ``Shop.AppendTest.runs,
      used := [``eventsKeyed, ``logKept], witness := ``Shop.AppendTest.premises_sat } ]

end Shop.AppendTest
