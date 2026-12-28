import Day.Goals
import Flowtract.Verify.Branches
import Flowtract.GoogleSql.Core.Several
import Flowtract.GoogleSql.Core.Merge.Forms
import Flowtract.GoogleSql.Core.Drawn
namespace Day
open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify Day.Goals

abbrev asm : List AssumptionDef := [ordersHaveId, beforeHaveId]
abbrev past := "demo-shop.mart.a (before)"
/-- What the node of the earlier contents makes where the table is missing: no row. -/
abbrev created : Rel := .project [.lit .int64 none, .lit .int64 none] (.filter (.conn false [.lit .bool (some (.bool false))])
  (.project [.lit .int64 (some (.int 1))] (.values [] [[]])))
/-- What it makes where the table is there: its rows. -/
abbrev kept : Rel := .union (.scan past) (.project [.col 0, .col 1] (.filter (.conn false [.lit .bool (some (.bool false))]) (.scan past)))

theorem HasId.perm {t u : Table} (h : HasId t) (p : u.Perm t) : HasId u := fun r hr => h r (p.mem_iff.1 hr)

/-- Every row has the two columns, and a number in the first. -/
def Good (t : Table) : Prop := HasId t ∧ ∀ r ∈ t, r.length = 2

theorem Good.perm {t u : Table} (h : Good t) (p : u.Perm t) : Good u := ⟨h.1.perm p, fun r hr => h.2 r (p.mem_iff.1 hr)⟩

/-- The plan of `created`. Its filter is FALSE, so it gives no row. -/
theorem created_rows {w db ch s} (h : (created.den w db ch s (Row.full [])).errs = []) : (created.den w db ch s (Row.full [])).rows = [] := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h
  obtain ⟨-, r2⟩ := Rel.filter_rows (o := []) h1
  rw [r1, r2, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  exact fun _ _ => Bool.false_ne_true

/-- The rows of `kept` are those of the table. -/
theorem kept_good {w db ch s} {old : Table} (hT : db past = some old) (ko : Good old) (h : (kept.den w db ch s (Row.full [])).errs = []) :
    Good (kept.den w db ch s (Row.full [])).rows := by
  obtain ⟨-, h2, h3⟩ := Rel.union_rows (o := []) h
  obtain ⟨h4, h5⟩ := Rel.project_rows (o := []) h2
  obtain ⟨-, h6⟩ := Rel.filter_rows (o := []) h4
  suffices key : ∀ r ∈ (kept.den w db ch s (Row.full [])).rows, r ∈ old from ⟨fun r hr => ko.1 r (key r hr), fun r hr => ko.2 r (key r hr)⟩
  intro r hr
  rw [h3, List.mem_append, h5, h6] at hr
  rcases hr with hr | hr
  · exact (Rel.scan_rows hT).mem_iff.1 hr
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

theorem two_columns {t : Schema.Table} {r : Row} (h : InputRow t r) (n : (Translate.modelColumns t).length = 2 := by rfl) : r.length = 2 := by
  have := (cellsTyped_full.2 h.stored.typed).length
  simpa [Row.full, n] using this

/-- The plan of what the reader finds: one of the two contents. -/
abbrev found : Rel := Rel.drawnPlan (past ++ "@after") "demo-shop.mart.a" 2

theorem goal (b : Branch) : Closure.Goal ((program.at fun _ => b).decls []) (program.at fun _ => b).required (program.at fun _ => b).nodes
    (program.at fun _ => b).target (assumeOf (program.at fun _ => b) asm) (postOf allHaveId) := by
  have rest : ∀ {E : RunWorld} {db : Database} {D : Decls} {t orders : Table}, Good t → db "demo-shop.raw.orders" = some orders → Good orders →
      Closure.Steps E (fun db => ∃ t, db "demo-shop.mart.final" = some t ∧ HasId t) D []
        [("demo-shop.mart.a", .table (.scan "demo-shop.raw.orders") [.int64, .int64]),
         ("demo-shop.mart.a (seen by demo-shop.mart.r)", .table (.drawn (past ++ "@after") "demo-shop.mart.a" 2) [.int64, .int64]),
         ("demo-shop.mart.r", .table (.scan "demo-shop.mart.a (seen by demo-shop.mart.r)") [.int64, .int64]),
         ("demo-shop.mart.final", .table (.scan "demo-shop.mart.r") [.int64, .int64])] (db.set (past ++ "@after") t) := by
    intro E db D t orders kt ho ko
    refine Closure.Steps.table (.scan "demo-shop.raw.orders") fun ch => ⟨trivial, fun _ a ha => ?_⟩
    have ka : Good a := (ko.perm (Rel.scan_rows ((show (db.set (past ++ "@after") t) "demo-shop.raw.orders" = db "demo-shop.raw.orders" from ite_eq_right (by decide)).trans ho))).perm ha.symm
    refine Closure.Steps.table found fun ch => ?_
    obtain ⟨-, -, i, -, hrows⟩ := drawn_den (n := 2) (w := E.at "demo-shop.mart.a (seen by demo-shop.mart.r)") (ch := ch) (s := .top "demo-shop.mart.a (seen by demo-shop.mart.r)") (o := [])
      (a := past ++ "@after") (b := "demo-shop.mart.a") (db := (db.set (past ++ "@after") t).set "demo-shop.mart.a" a) (A := t) (B := a) (by rfl) (by rfl) kt.2 ka.2
    refine ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ u hu => ?_⟩
    have ku : Good u := by
      rcases hrows with ⟨-, h⟩ | ⟨-, h⟩
      · exact kt.perm (hu.symm.trans h)
      · exact ka.perm (hu.symm.trans h)
    refine Closure.Steps.table (.scan "demo-shop.mart.a (seen by demo-shop.mart.r)") fun ch => ⟨trivial, fun _ v hv => ?_⟩
    have kv : HasId v := (scan_ids (by rfl) ku.1).perm hv.symm
    refine Closure.Steps.table (.scan "demo-shop.mart.r") fun ch => ⟨trivial, fun _ x hx => ⟨x, rfl, ?_⟩⟩
    exact (scan_ids (by rfl) kv).perm hx.symm
  rcases b with ⟨_ | _, _ | _⟩ <;>
  · refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨orders, ho, co⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    have ko : Good orders := ⟨stateSatisfies_holds.1 (ha.1.2 ordersHaveId List.mem_cons_self) orders ho, fun r hr => two_columns (co r hr)⟩
    first
    | obtain ⟨old, hT, cT⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
      have kt : HasId old := stateSatisfies_holds.1 (ha.1.2 beforeHaveId (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))) old hT
      refine Closure.Steps.table kept fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he t ht => ?_⟩
      exact rest (t := t) ((kept_good hT ⟨kt, fun r hr => two_columns (cT r hr)⟩ he).perm ht.symm) ho ko
    | refine Closure.Steps.table created fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he t ht => ?_⟩
      have k1 : Good t := by
        have := ht.symm; rw [created_rows he] at this; rw [this.eq_nil]; exact ⟨nofun, nofun⟩
      exact rest k1 ho ko

theorem goals : program.runGoal [] asm ∧ program.postGoal [] allHaveId asm := Program.goals_by_branch past goal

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
