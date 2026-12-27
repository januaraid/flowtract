import ShopKeys.LastDataform.Goals
import ShopKeys.LastRows

/-!
# ShopKeys.LastDataform.Proofs — the declared key of a table that a MERGE updates

The key is asked after the creation and after the MERGE. In the update it holds because the source has one row per customer (`grouped`) and the rows before had (`earlierKeyed`).
-/

namespace ShopKeys.LastDataform

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify ShopKeys.LastDataform.Goals

/-- Both goals, in every case. -/
theorem goal (b : Branch) : Closure.Goal ((program.at fun _ => b).decls []) (program.at fun _ => b).required (program.at fun _ => b).nodes
    (program.at fun _ => b).target (assumeOf (program.at fun _ => b) [earlierKeyed]) (postOf lastOneEach) := by
  rcases b with ⟨_ | _, _ | _⟩
  case true.false =>            -- the table is there: the MERGE
    refine Closure.Goal.tables fun E db _ _ _ given => ?_
    obtain ⟨a, ha, la⟩ := inputsConform_iff.1 given.1.1 _ List.mem_cons_self
    obtain ⟨old, hT, ho⟩ := inputsConform_iff.1 given.1.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    have la := fun r h => isOrder (la r h)
    have ko : OneEach old := stateSatisfies_holds.1 (given.1.2 earlierKeyed List.mem_cons_self) old hT
    refine Merge.unique_key (T := last) rfl 0 0 id (fun t => KeyedAt 0 t ∧ ∀ r ∈ t, IsCustomer r) [.int64, .int64] hT (fun r h => (ho r h).stored.typed)
      (fun db' same ch s => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he => ?_⟩) (fun _ h => h.1) (Merge.each (n := 2) fun _ _ => ⟨rfl, rfl, Merge.each (n := 2) fun _ _ _ => rfl⟩)
      (Merge.each (n := 2) fun _ _ => rfl) fun src t _ _ hS h => ?_
    · have hq := fun ch s => newer_orders (w := E.at (last ++ "@after#acts")) (ch := ch) (s := s) ((same orders (by decide)).trans ha) la
      exact ⟨fun b hb => by obtain ⟨_, _, rfl, -⟩ := customers (hq _ _) b hb; rfl, keyedAt_of (grouped (hq _ _) he), customers (hq _ _)⟩
    · obtain ⟨k, two⟩ := merged (fun r h => (ho r h).stored.typed) ko hS.2 h
      exact .primaryKey "flowtract-fixture.mart.last_orders@after" 2 [0] (t := t) (by simp [Database.set]) two k.holds fun _ => ⟨t, rfl, oneEach_of k⟩
  all_goals                     -- the creation, and the full refresh, which has the same query
    refine Closure.Goal.tables fun E db _ _ _ given => ?_
    obtain ⟨a, ha, la⟩ := inputsConform_iff.1 given.1.1 _ List.mem_cons_self
    have la := fun r h => isOrder (la r h)
    refine Closure.Steps.table (perCustomer 0 (.scan orders)) fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he t ht => ?_⟩
    have key := key_perm ht (grouped (scanned ha la) he)
    exact .primaryKey "flowtract-fixture.mart.last_orders@after" 2 [0] (t := t) (by simp [Database.set])
      (fun r hr => by obtain ⟨_, _, rfl, -⟩ := customers (scanned ha la) r (ht.mem_iff.2 hr); rfl) key fun _ => ⟨t, rfl, oneEach_of (keyedAt_of key)⟩

theorem goals : program.runGoal [] [earlierKeyed] ∧ program.postGoal [] lastOneEach [earlierKeyed] :=
  Program.goals_by_branch last goal

theorem oneRow_post : Goals.«LAST-01.one-row».post := goals.2
theorem normalExecution_run : Goals.normalExecution := goals.1

/-- The premises hold of a run on empty tables. -/
theorem premises_sat : program.satShown [] [earlierKeyed] .empty := by
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide) nofun (by decide) fun a ha db empty => ?_⟩
  obtain rfl := List.mem_singleton.1 ha
  intro t h; rw [empty _ t h]; exact ⟨nofun, .nil⟩

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "LAST-01.one-row", proof := ``ShopKeys.LastDataform.oneRow_post, used := [``ShopKeys.earlierKeyed], witness := ``ShopKeys.LastDataform.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success
      proof := ``ShopKeys.LastDataform.normalExecution_run, used := [``ShopKeys.earlierKeyed], witness := ``ShopKeys.LastDataform.premises_sat } ]

end ShopKeys.LastDataform
