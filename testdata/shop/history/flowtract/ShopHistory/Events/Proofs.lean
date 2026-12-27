import ShopHistory.Events.Goals
import Flowtract.GoogleSql.Core.Merge.Partitions
import Flowtract.Verify.Branches

/-!
# ShopHistory.Events.Proofs — a log that is rebuilt one day at a time

A run reads the events of one batch and replaces the days on which they lie. An event that is in the log and in the batch is one event of the source,
so it has one time: its old row lies on a replaced day and is gone. `Batch.window_steps` settles the choice of the batch, `Batch.source_rows` says
which events are read, `Batch.select_risks` that reading them does not fail, `Partitions.replace_steps` what the MERGE leaves.
-/

namespace ShopHistory.Events

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify ShopHistory.Events.Goals

namespace ProofAux

abbrev rawT := "flowtract-fixture.raw.order_events"
abbrev logT := "flowtract-fixture.mart.events_microbatch"

abbrev assumptions : List AssumptionDef := [eventsKeyed, logKept]

abbrev GoalOf (b : Branch) : Prop := Closure.Goal ((program.at fun _ => b).decls []) (program.at fun _ => b).required
    (program.at fun _ => b).nodes (program.at fun _ => b).target (assumeOf (program.at fun _ => b) assumptions) (postOf outputLog)

/-- An event of the source: its number, its order and its time are kept. -/
def kept (e : Row) : Row := [e[0]?.getD none, e[1]?.getD none, e[3]?.getD none]

/-- The query of a batch, over the events whose time lies in it. -/
abbrev batch (N B : String) : Rel :=
  .project [.col 0, .col 1, .col 3] (.project (Merge.cols 4) (Batch.sourcePlan 4 (.col 3) rawT N B))

theorem four {r : Row} (h : r.Typed [.int64, .int64, .string, .timestamp]) : ∃ a b c d, r = [a, b, c, d] ∧ d.HasType .timestamp := by
  match r, h with
  | [a, b, c, d], h => exact ⟨a, b, c, d, rfl, Datum.optHasType_iff.1 h.2.2.2.1⟩

/-- Its rows are events, each at most once, and every one has a time. -/
theorem batch_rows {w : World} {db : Database} {ch : Choice} {s : Site} {N B : String} {events : Table} {b e : Int} (he : db rawT = some events)
    (hN : db N = some [[some (.timestamp e)]]) (hB : db B = some [[some (.timestamp b)]])
    (ty : ∀ r ∈ events, r.Typed [.int64, .int64, .string, .timestamp]) (h : ((batch N B).den w db ch s (Row.full [])).errs = []) :
    Below ((batch N B).den w db ch s (Row.full [])).rows (events.map kept) ∧
      ∀ r ∈ ((batch N B).den w db ch s (Row.full [])).rows, ∃ x y u, r = [x, y, some (.timestamp u)] ∧ Value.HasType (some (.timestamp u)) .timestamp := by
  have e' := Batch.select_rows he hN hB (fun r hr => (ty r hr).length) (fun r hr => by
    obtain ⟨_, _, _, d, rfl, hd⟩ := four (ty r hr); exact ⟨d, rfl, hd⟩) (by decide) h
  rw [List.map_congr_left (g := kept) fun r hr => by obtain ⟨_, _, _, _, rfl, _⟩ := four (ty r (List.mem_filter.1 hr).1); rfl] at e'
  refine ⟨(Below.of_perm e').trans ((Below.of_sublist List.filter_sublist).map _), fun r hr => ?_⟩
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 (e'.mem_iff.1 hr)
  obtain ⟨h3, h4⟩ := List.mem_filter.1 hr'
  obtain ⟨a, c, _, d, rfl, hd⟩ := four (ty r' h3)
  obtain ⟨u, h5, _⟩ := Batch.inWindow_some h4
  obtain rfl : d = _ := h5
  exact ⟨a, c, u, rfl, hd⟩

/-- What the query of a batch gives: rows of the source, no event twice. -/
theorem logOf_below {events t : Table} (ke : (events.map (·[0]?)).Nodup) (ty : ∀ r ∈ events, r.Typed [.int64, .int64, .string, .timestamp])
    (h : Below t (events.map kept)) : LogOf events t := by
  refine ⟨fun r hr => ?_, (h.map _).nodup ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (h.mem hr)
    obtain ⟨a, b, c, d, rfl, -⟩ := four (ty e he)
    exact ⟨_, he, rfl, rfl, rfl⟩
  · rw [List.map_map, List.map_congr_left (g := (·[0]?)) fun e he => by obtain ⟨a, b, c, d, rfl, -⟩ := four (ty e he); rfl]
    exact ke

/-- The day of a row of the log, which is the partition the run replaces. -/
def day (r : Row) : Value := Partitions.startOf .day (r[2]?.getD none)

/-- Both goals, in every case. -/
theorem goal (b : Branch) : GoalOf b := by
  rcases b with ⟨_ | _, _ | _⟩
  case true.false =>            -- the log is there: the days of the new rows are replaced
    refine Closure.Goal.storedTables fun E db _ _ _ ha => ?_
    obtain ⟨events, he, hr⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    obtain ⟨old, hL, hr'⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    have ty : ∀ r ∈ events, r.Typed [.int64, .int64, .string, .timestamp] := fun r h => (hr r h).stored.typed
    have tl : ∀ r ∈ old, r.Typed [.int64, .int64, .timestamp] := fun r h => (hr' r h).stored.typed
    have ke : (events.map (·[0]?)).Nodup := stateSatisfies_holds.1 (ha.1.2 eventsKeyed List.mem_cons_self) events he
    have kl : LogOf events old := ha.1.2 logKept (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) (by simp [logKept, he, hL]) events old
      (restrictTo_eq he) (restrictTo_eq hL)
    refine Partitions.declared_step (t := .timestamp) fun db₀ same₀ => ?_
    refine Batch.window_steps .day (by decide) fun b e db' _ _ hB hN same => ?_
    refine Closure.StoredSteps.plain (batch _ _) fun ch => ⟨Batch.select_risks hN hB, fun h new hn => ?_⟩
    have he' := (same rawT (by decide) (by decide) (by decide)).trans ((same₀ _ (by decide)).trans he)
    have hL' := (same logT (by decide) (by decide) (by decide)).trans ((same₀ _ (by decide)).trans hL)
    obtain ⟨k1, k2⟩ := batch_rows he' hN hB ty h
    have k1 := (Below.of_perm hn.symm).trans k1
    have ln := logOf_below ke ty k1
    refine Partitions.replace_steps (L := logT) (.call (.lib (.time (.trunc .day))) [.col 2]) day rfl
      (by simpa [Database.set, logT] using hL') (by simp [Database.set]; rfl)
      (fun a h => (tl a h).length) (fun b hb => by obtain ⟨_, _, _, rfl, _⟩ := k2 b (hn.mem_iff.2 hb); rfl) (fun r hr env => ?_)
      (fun v env => Merge.each (n := 3) fun _ _ _ => ⟨rfl, rfl⟩) fun y db'' hy hd => ⟨y, hd, fun events' he' => ?_⟩
    · obtain ⟨a, b, c, rfl, hc⟩ : ∃ a b c, r = [a, b, c] ∧ c.HasType .timestamp := by
        rcases hr with hr | hr
        · match r, tl r hr with
          | [a, b, c], h => exact ⟨a, b, c, rfl, Datum.optHasType_iff.1 h.2.2.1⟩
        · obtain ⟨a, b, u, e, h⟩ := k2 r (hn.mem_iff.2 hr); exact ⟨a, b, _, e, h⟩
      exact ⟨Partitions.trunc_eval (by decide) rfl hc, Partitions.startOf_plain _ _⟩
    cases (he.symm.trans he' : some events = some events')
    refine ⟨fun r hr => (List.mem_append.1 (hy.mem_iff.1 hr)).elim (fun h => kl.1 r (List.mem_filter.1 h).1) (ln.1 r),
      (hy.map _).nodup_iff.2 (Partitions.replaced_keyed kl.2 ln.2 fun a h₁ b h₂ e => ?_)⟩
    obtain ⟨x, hx, ex, -, tx⟩ := kl.1 a h₁
    obtain ⟨z, hz, ez, -, tz⟩ := ln.1 b h₂
    have same : a[2]? = b[2]? := by rw [tx, tz, eq_of_key ke hx hz (ex.symm.trans (e.trans ez))]
    obtain ⟨_, _, _, rfl, -⟩ := k2 b (hn.mem_iff.2 h₂)
    exact ⟨by simp only [day, same], nofun⟩
  all_goals                     -- the creation, and the full refresh, which has the same statements: the rows of one batch
    refine Closure.Goal.storedTables fun E db _ _ _ ha => ?_
    obtain ⟨events, he, hr⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    have ty : ∀ r ∈ events, r.Typed [.int64, .int64, .string, .timestamp] := fun r h => (hr r h).stored.typed
    have ke : (events.map (·[0]?)).Nodup := stateSatisfies_holds.1 (ha.1.2 eventsKeyed List.mem_cons_self) events he
    refine Batch.window_steps .day (by decide) fun b e db' _ _ hB hN same => Closure.Steps.stored (by decide) ?_
    refine Closure.Steps.table (batch _ _) fun ch => ⟨Batch.select_risks hN hB, fun h t ht => ⟨t, rfl, fun events' he' => ?_⟩⟩
    cases (he.symm.trans he' : some events = some events')
    exact logOf_below ke ty ((Below.of_perm ht.symm).trans (batch_rows ((same _ (by decide) (by decide) (by decide)).trans he) hN hB ty h).1)

end ProofAux

theorem goals : program.runGoal [] ProofAux.assumptions ∧ program.postGoal [] outputLog ProofAux.assumptions :=
  Program.goals_by_branch "flowtract-fixture.mart.events_microbatch" ProofAux.goal

theorem log_post : Goals.«M-01.log».post := goals.2
theorem runs : Goals.normalExecution := goals.1

theorem premises_sat : program.satShown [] ProofAux.assumptions .empty := by
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide) nofun (by decide) fun a ha db empty => ?_⟩
  rcases List.mem_cons.1 ha with rfl | ha
  · intro t h; rw [empty _ t h]; exact .nil
  · obtain rfl := List.mem_singleton.1 ha
    intro _ t _ h; rw [empty _ t h]; exact ⟨nofun, .nil⟩

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "M-01.log", proof := ``ShopHistory.Events.log_post, used := [``eventsKeyed, ``logKept],
      witness := ``ShopHistory.Events.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success, proof := ``ShopHistory.Events.runs,
      used := [``eventsKeyed, ``logKept], witness := ``ShopHistory.Events.premises_sat } ]

end ShopHistory.Events
