import Shop.Micro.Goals
import Flowtract.GoogleSql.Core.Merge.Forms
import Flowtract.Verify.Branches

/-!
# Shop.Micro.Proofs — SKELETON: the four `sorry` are what is missing
-/

namespace Shop.Micro

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify Shop.Micro.Goals

namespace ProofAux

abbrev rawT := "flowtract-fixture.raw.order_events"
abbrev logT := "flowtract-fixture.mart.events_microbatch"

abbrev assumptions : List AssumptionDef := [eventsKeyed, logKept]

abbrev GoalOf (b : Branch) : Prop := Closure.Goal ((program.at fun _ => b).decls []) (program.at fun _ => b).required
    (program.at fun _ => b).nodes (program.at fun _ => b).target (assumeOf (program.at fun _ => b) assumptions) (postOf outputLog)

/-- What the query of a batch gives: rows of the source, no event twice. -/
theorem logOf_below {events t : Table} (ke : (events.map (·[0]?)).Nodup)
    (h : Below t (events.map fun e => [e[0]?.getD none, e[1]?.getD none, e[3]?.getD none])) (wid : ∀ e ∈ events, e.length = 4) : LogOf events t := by
  have at' : ∀ e ∈ events, ∃ a b c d, e = [a, b, c, d] := fun e he => by
    match e, wid e he with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  refine ⟨fun r hr => ?_, (h.map _).nodup ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (h.mem hr)
    obtain ⟨a, b, c, d, rfl⟩ := at' e he
    exact ⟨_, he, rfl, rfl, rfl⟩
  · rw [List.map_map, List.map_congr_left (g := (·[0]?)) fun e he => by obtain ⟨a, b, c, d, rfl⟩ := at' e he; rfl]
    exact ke

/-- The creation. A full refresh has the same statements, whether the table is there or not. -/
theorem goal_new : GoalOf ⟨false, false⟩ := by
  sorry

/-- The table is there: the days of the new rows are replaced. -/
theorem goal_there : GoalOf ⟨true, false⟩ := by
  sorry

theorem goal_refresh : GoalOf ⟨true, true⟩ := by
  sorry

/-- Both goals, in every case. -/
theorem goal : ∀ b, GoalOf b
  | ⟨true, false⟩ => goal_there
  | ⟨true, true⟩ => goal_refresh
  | ⟨false, false⟩ | ⟨false, true⟩ => goal_new

end ProofAux

theorem goals : program.runGoal [] ProofAux.assumptions ∧ program.postGoal [] outputLog ProofAux.assumptions :=
  Program.goals_by_branch "flowtract-fixture.mart.events_microbatch" ProofAux.goal

theorem log_post : Goals.«M-01.log».post := goals.2
theorem runs : Goals.normalExecution := goals.1

/-- `satShown_empty` does not apply yet: see the handover, "the witness". With `Rel.bare` in the library the proof is the one in the comment. -/
theorem premises_sat : program.satShown [] ProofAux.assumptions .empty := by
  sorry
/-
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide) nofun (by decide) fun a ha db empty => ?_⟩
  rcases List.mem_cons.1 ha with rfl | ha
  · intro t h; rw [empty _ t h]; exact .nil
  · obtain rfl := List.mem_singleton.1 ha
    intro _ t _ h; rw [empty _ t h]; exact ⟨nofun, .nil⟩
-/

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "M-01.log", proof := ``Shop.Micro.log_post, used := [``eventsKeyed, ``logKept],
      witness := ``Shop.Micro.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success, proof := ``Shop.Micro.runs,
      used := [``eventsKeyed, ``logKept], witness := ``Shop.Micro.premises_sat } ]

end Shop.Micro
