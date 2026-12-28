import Day.Goals
import Flowtract.Verify.Branches
import Flowtract.Verify.Counterexample
import Flowtract.GoogleSql.Core.Several
import Flowtract.GoogleSql.Core.Merge.Forms
namespace Day
open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify Day.Goals

abbrev asm : List AssumptionDef := [ordersHaveId, beforeHaveId]
abbrev past := "demo-shop.mart.final (before)"

/-- The first run: the table is not there yet, and the node that reads it fails. -/
def firstRun : Counterexample :=
  { inputs := [("demo-shop.raw.orders", [[Value.int 1, Value.int 5]])]
    shown := .failure .argument
    note := "The table is not there before the first run." }

theorem firstRun_refutes : Program.runRefutes program [] asm firstRun :=
  ⟨by decide, runRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel) (conforms_nil rfl)
    (fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact stateSatisfies_holds.2 fun t h => by cases h; exact fun r hr => by obtain rfl := List.mem_singleton.1 hr; exact ⟨1, rfl⟩
      · obtain rfl := List.mem_singleton.1 ha
        exact stateSatisfies_holds.2 fun t h => by cases h) (by same_run)⟩

theorem present (r : Bool) : Closure.Goal ((program.at fun _ => ⟨true, r⟩).decls []) (program.at fun _ => ⟨true, r⟩).required (program.at fun _ => ⟨true, r⟩).nodes
    (program.at fun _ => ⟨true, r⟩).target (assumeOf (program.at fun _ => ⟨true, r⟩) asm) (postOf allHaveId) := by
  cases r <;>
  · refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨orders, ho, -⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    obtain ⟨old, hT, -⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    have ko : HasId orders := stateSatisfies_holds.1 (ha.1.2 ordersHaveId List.mem_cons_self) orders ho
    have kt : HasId old := stateSatisfies_holds.1 (ha.1.2 beforeHaveId (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))) old hT
    refine Closure.Steps.table (.union (.scan past) (.project [.col 0, .col 1] (.filter (.conn false [.lit .bool (some (.bool false))]) (.scan past)))) fun ch =>
      ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he t ht => ?_⟩
    have k1 : HasId t := by
      obtain ⟨-, h2, h3⟩ := Rel.union_rows (o := []) he
      obtain ⟨h4, h5⟩ := Rel.project_rows (o := []) h2
      obtain ⟨-, h6⟩ := Rel.filter_rows (o := []) h4
      intro r hr
      rw [← ht.mem_iff, h3, List.mem_append, h5, h6] at hr
      rcases hr with hr | hr
      · exact kt r ((Rel.scan_rows hT).mem_iff.1 hr)
      · obtain ⟨a, ha, -⟩ := List.mem_map.1 hr
        exact absurd (List.mem_filter.1 ha).2 Bool.false_ne_true
    refine Closure.Steps.table (.scan (past ++ "@after")) fun ch => ⟨trivial, fun _ u hu => ?_⟩
    have k2 : HasId u := fun r hr => k1 r ((Rel.scan_rows (by rfl)).mem_iff.1 (hu.mem_iff.2 hr))
    refine Closure.Steps.table (.union (.scan "demo-shop.raw.orders") (.scan "demo-shop.mart.prev")) fun ch =>
      ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he v hv => ⟨v, rfl, fun r hr => ?_⟩⟩
    rw [← hv.mem_iff, (Rel.union_rows (o := []) he).2.2, List.mem_append] at hr
    rcases hr with hr | hr
    · exact ko r ((Rel.scan_rows (t := orders) (by simpa [Database.set] using ho)).mem_iff.1 hr)
    · exact k2 r ((Rel.scan_rows (by rfl)).mem_iff.1 hr)

abbrev missing : Rel := .project [.lit .int64 none, .lit .int64 none] (.filter (.call (.builtin (.typed (.mk (.raiseAs .bool) [.string]))) [.lit .string (some (.str "the table is not there before the first run"))])
  (.project [.lit .int64 (some (.int 1))] (.values [] [[]])))
theorem absent (r : Bool) : ∀ E db st, ((program.at fun _ => ⟨false, r⟩).run E db st).ok = false := by
  intro E db st
  have h : (Closure.runNodes E [] (program.at fun _ => ⟨false, r⟩).nodes st db).ok = false := by cases r <;> rfl
  have e : ((program.at fun _ => ⟨false, r⟩).run E db st) =
      let s := Closure.runNodes E [] (program.at fun _ => ⟨false, r⟩).nodes st db
      match s.db (program.at fun _ => ⟨false, r⟩).target with | some t => ⟨t, s.ok, s.errs⟩ | none => ⟨[], false, Closure.noTable s.errs⟩ := by cases r <;> rfl
  rw [e]; dsimp only; split
  · exact h
  · rfl

theorem id_post : Goals.«D-01.id».post := by
  intro p E db st hr hok
  rw [show program.at p = program.at fun _ => p past from rfl] at hr hok ⊢
  generalize p past = b at hr hok ⊢
  rcases b with ⟨_ | _, r⟩
  · rw [absent] at hok; cases hok
  · exact (goals_iff.2 (present r)).2 E db st hr hok

theorem premises_sat : program.satShown [] asm .empty := by
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide) nofun (by decide) fun a ha db empty => ?_⟩
  rcases List.mem_cons.1 ha with rfl | ha
  · intro t h; rw [empty _ t h]; exact nofun
  · obtain rfl := List.mem_singleton.1 ha
    intro t h; rw [empty _ t h]; exact nofun

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "D-01.id", proof := ``Day.id_post, used := [``ordersHaveId, ``beforeHaveId], witness := ``Day.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success, counterexample := some ``Day.firstRun, proof := ``Day.firstRun_refutes } ]
end Day
