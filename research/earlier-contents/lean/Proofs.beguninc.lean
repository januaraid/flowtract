import Day.Goals
import Flowtract.Verify.Branches
import Flowtract.GoogleSql.Core.Several
import Flowtract.GoogleSql.Core.Merge.Forms
namespace Day
open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify Day.Goals

abbrev asm : List AssumptionDef := [ordersHaveId, beforeHaveId]
abbrev past := "demo-shop.mart.final (before)"
/-- What the node of the earlier contents makes where the table is missing: no row. -/
abbrev created : Rel := .project [.lit .int64 none, .lit .int64 none] (.filter (.conn false [.lit .bool (some (.bool false))])
  (.project [.lit .int64 (some (.int 1))] (.values [] [[]])))
/-- What it makes where the table is there: its rows. -/
abbrev kept : Rel := .union (.scan past) (.project [.col 0, .col 1] (.filter (.conn false [.lit .bool (some (.bool false))]) (.scan past)))

theorem HasId.perm {t u : Table} (h : HasId t) (p : u.Perm t) : HasId u := fun r hr => h r (p.mem_iff.1 hr)

/-- The plan of `created`. Its filter is FALSE, so it gives no row. -/
theorem created_rows {w db ch s} (h : (created.den w db ch s (Row.full [])).errs = []) : (created.den w db ch s (Row.full [])).rows = [] := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h
  obtain ⟨-, r2⟩ := Rel.filter_rows (o := []) h1
  rw [r1, r2, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  exact fun _ _ => Bool.false_ne_true

/-- The rows of `kept` are those of the table. -/
theorem kept_rows {w db ch s} {old : Table} (hT : db past = some old) (ko : HasId old) (h : (kept.den w db ch s (Row.full [])).errs = []) :
    HasId (kept.den w db ch s (Row.full [])).rows := by
  obtain ⟨-, h2, h3⟩ := Rel.union_rows (o := []) h
  obtain ⟨h4, h5⟩ := Rel.project_rows (o := []) h2
  obtain ⟨-, h6⟩ := Rel.filter_rows (o := []) h4
  intro r hr
  rw [h3, List.mem_append, h5, h6] at hr
  rcases hr with hr | hr
  · exact ko r ((Rel.scan_rows hT).mem_iff.1 hr)
  · obtain ⟨a, ha, -⟩ := List.mem_map.1 hr
    exact absurd (List.mem_filter.1 ha).2 Bool.false_ne_true

theorem union_ids {a b : Rel} {w db ch s} (h : ((Rel.union a b).den w db ch s (Row.full [])).errs = [])
    (ha : ∀ {ch s}, (a.den w db ch s (Row.full [])).errs = [] → HasId (a.den w db ch s (Row.full [])).rows)
    (hb : ∀ {ch s}, (b.den w db ch s (Row.full [])).errs = [] → HasId (b.den w db ch s (Row.full [])).rows) :
    HasId ((Rel.union a b).den w db ch s (Row.full [])).rows := by
  obtain ⟨h1, h2, h3⟩ := Rel.union_rows (o := []) h
  intro r hr
  rw [h3, List.mem_append] at hr
  exact hr.elim (ha h1 r) (hb h2 r)

theorem scan_ids {n : String} {w db ch s} {t : Table} (h : db n = some t) (k : HasId t) : HasId ((Rel.scan n).den w db ch s (Row.full [])).rows := k.perm (Rel.scan_rows h)

theorem project_ids {a : Rel} {w db ch s} (h : ((Rel.project [.col 0, .col 1] a).den w db ch s (Row.full [])).errs = [])
    (ha : ∀ {ch s}, (a.den w db ch s (Row.full [])).errs = [] → HasId (a.den w db ch s (Row.full [])).rows) :
    HasId ((Rel.project [.col 0, .col 1] a).den w db ch s (Row.full [])).rows := by
  obtain ⟨h1, h2⟩ := Rel.project_rows (o := []) h
  intro r hr
  rw [h2] at hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  obtain ⟨n, hn⟩ := ha h1 x hx
  match x, hn with
  | _ :: _, hn => exact ⟨n, hn⟩

/-- One of the branches of the node of the earlier contents, and one of the target. -/
abbrev both (b c : Branch) : Case := fun n => if n = past then b else c

/-- The two names stand for one table (`same`). A case in which only one of them is there does not occur. -/
theorem goal (b c : Branch) : Closure.Goal ((program.at (both b c)).decls []) (program.at (both b c)).required (program.at (both b c)).nodes
    (program.at (both b c)).target (assumeOf (program.at (both b c)) asm) (postOf allHaveId) := by
  rcases b with ⟨_ | _, _ | _⟩ <;> rcases c with ⟨_ | _, _ | _⟩
  case true.false.true.false | true.true.true.false =>   -- the table is there and is updated
    refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨orders, ho, -⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    have ko : HasId orders := stateSatisfies_holds.1 (ha.1.2 ordersHaveId List.mem_cons_self) orders ho
    have same : db past = db "demo-shop.mart.final" := by
      obtain ⟨r, hr, e⟩ := ha.2.1.2 _ List.mem_cons_self
      obtain rfl := List.mem_singleton.1 hr
      exact e
    obtain ⟨old, hT, -⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have kt : HasId old := stateSatisfies_holds.1 (ha.1.2 beforeHaveId (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))) old hT
    refine Closure.Steps.table kept fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he t ht => ?_⟩
    have k1 : HasId t := (kept_rows hT kt he).perm ht.symm
    refine Closure.Steps.table (.scan (past ++ "@after")) fun ch => ⟨trivial, fun _ u hu => ?_⟩
    have k2 : HasId u := (scan_ids (by rfl) k1).perm hu.symm
    refine Closure.Steps.table (.union (.scan "demo-shop.mart.final") (.project [.col 0, .col 1] (.union (.scan "demo-shop.raw.orders") (.scan "demo-shop.mart.prev")))) fun ch =>
      ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he v hv => ⟨v, rfl, HasId.perm ?_ hv.symm⟩⟩
    refine union_ids he (fun _ => scan_ids (t := old) (by simpa [Database.set, same] using hT) kt) fun h => project_ids h fun h => ?_
    exact union_ids h (fun _ => scan_ids (t := orders) (by simpa [Database.set] using ho) ko) (fun _ => scan_ids (by rfl) k2)
  case true.false.true.true | true.true.true.true =>     -- the table is there and is made anew
    refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨orders, ho, -⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    have ko : HasId orders := stateSatisfies_holds.1 (ha.1.2 ordersHaveId List.mem_cons_self) orders ho
    have same : db past = db "demo-shop.mart.final" := by
      obtain ⟨r, hr, e⟩ := ha.2.1.2 _ List.mem_cons_self
      obtain rfl := List.mem_singleton.1 hr
      exact e
    obtain ⟨old, hT, -⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have kt : HasId old := stateSatisfies_holds.1 (ha.1.2 beforeHaveId (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))) old hT
    refine Closure.Steps.table kept fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he t ht => ?_⟩
    have k1 : HasId t := (kept_rows hT kt he).perm ht.symm
    refine Closure.Steps.table (.scan (past ++ "@after")) fun ch => ⟨trivial, fun _ u hu => ?_⟩
    have k2 : HasId u := (scan_ids (by rfl) k1).perm hu.symm
    refine Closure.Steps.table (.union (.scan "demo-shop.raw.orders") (.scan "demo-shop.mart.prev")) fun ch =>
      ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he v hv => ⟨v, rfl, HasId.perm ?_ hv.symm⟩⟩
    exact union_ids he (fun _ => scan_ids (t := orders) (by simpa [Database.set] using ho) ko) (fun _ => scan_ids (by rfl) k2)
  case false.false.false.false | false.false.false.true | false.true.false.false | false.true.false.true =>   -- the first run
    refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨orders, ho, -⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    have ko : HasId orders := stateSatisfies_holds.1 (ha.1.2 ordersHaveId List.mem_cons_self) orders ho
    have same : db past = db "demo-shop.mart.final" := by
      obtain ⟨r, hr, e⟩ := ha.2.1.2 _ List.mem_cons_self
      obtain rfl := List.mem_singleton.1 hr
      exact e
    refine Closure.Steps.table created fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he t ht => ?_⟩
    have k1 : HasId t := by
      have := ht.symm; rw [created_rows he] at this; rw [this.eq_nil]; exact nofun
    refine Closure.Steps.table (.scan (past ++ "@after")) fun ch => ⟨trivial, fun _ u hu => ?_⟩
    have k2 : HasId u := (scan_ids (by rfl) k1).perm hu.symm
    refine Closure.Steps.table (.union (.scan "demo-shop.raw.orders") (.scan "demo-shop.mart.prev")) fun ch =>
      ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he v hv => ⟨v, rfl, HasId.perm ?_ hv.symm⟩⟩
    exact union_ids he (fun _ => scan_ids (t := orders) (by simpa [Database.set] using ho) ko) (fun _ => scan_ids (by rfl) k2)
  case true.false.false.false | true.false.false.true | true.true.false.false | true.true.false.true =>
    refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨orders, ho, -⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    have ko : HasId orders := stateSatisfies_holds.1 (ha.1.2 ordersHaveId List.mem_cons_self) orders ho
    have same : db past = db "demo-shop.mart.final" := by
      obtain ⟨r, hr, e⟩ := ha.2.1.2 _ List.mem_cons_self
      obtain rfl := List.mem_singleton.1 hr
      exact e
    obtain ⟨old, hT, -⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact nomatch (hT.symm.trans same).trans (ha.2.1.1 "demo-shop.mart.final" (by decide))
  all_goals
    refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨orders, ho, -⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    have ko : HasId orders := stateSatisfies_holds.1 (ha.1.2 ordersHaveId List.mem_cons_self) orders ho
    have same : db past = db "demo-shop.mart.final" := by
      obtain ⟨r, hr, e⟩ := ha.2.1.2 _ List.mem_cons_self
      obtain rfl := List.mem_singleton.1 hr
      exact e
    obtain ⟨old, hT, -⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact nomatch (hT.symm.trans same.symm).trans (ha.2.1.1 past (by decide))

theorem goals : program.runGoal [] asm ∧ program.postGoal [] allHaveId asm := by
  have one : ∀ p : Case, program.at p = program.at (both (p past) (p "demo-shop.mart.final")) := fun p => rfl
  exact ⟨fun p => by rw [one p]; exact (goals_iff (rd := allHaveId).2 (goal _ _)).1, fun p => by rw [one p]; exact (goals_iff (rd := allHaveId).2 (goal _ _)).2⟩

theorem id_post : Goals.«D-01.id».post := goals.2
theorem runs : Goals.normalExecution := goals.1

theorem premises_sat : program.satShown [] asm .empty := by
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide) nofun (by decide) fun a ha db empty => ?_⟩
  rcases List.mem_cons.1 ha with rfl | ha
  · intro t h; rw [empty _ t h]; exact nofun
  · obtain rfl := List.mem_singleton.1 ha
    intro t h; rw [empty _ t h]; exact nofun

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "D-01.id", proof := ``Day.id_post, used := [``ordersHaveId, ``beforeHaveId], witness := ``Day.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success, proof := ``Day.runs, used := [``ordersHaveId, ``beforeHaveId], witness := ``Day.premises_sat } ]
end Day
