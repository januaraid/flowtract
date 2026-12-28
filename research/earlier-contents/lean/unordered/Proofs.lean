import Day.Goals
import Flowtract.Verify.Branches
import Flowtract.Verify.Counterexample
import Flowtract.GoogleSql.Core.Drawn
import Flowtract.GoogleSql.Core.Ended
import Flowtract.GoogleSql.Core.Merge.Rows
namespace Day
open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify Day.Goals

abbrev asm : List AssumptionDef := [ordersFull, beforeFull]
abbrev past := "demo-shop.mart.a (before)"
abbrev seen := "demo-shop.mart.a (seen by demo-shop.mart.r)"

theorem Full.perm {t u : Table} (h : Full t) (p : u.Perm t) : Full u := fun r hr => h r (p.mem_iff.1 hr)
theorem Full.wide {t : Table} (h : Full t) : ∀ r ∈ t, r.length = 2 := fun r hr => by obtain ⟨n, m, rfl⟩ := h r hr; rfl

abbrev on : Expr := .call .eq [.col 0, .col 2]
/-- A row finds itself: this needs that both references read one contents. -/
theorem meets (w : World) (n m : Int) : ((on.eval w.env (Row.full []) (Row.full ([Value.int n, Value.int m] ++ [Value.int n, Value.int m]))).val).isTrue = true := by
  have h : Fn.app w.env .eq [Value.int n, Value.int n] = .ok (some (.bool (decide (n = n)))) := rfl
  simp [Expr.eval, Expr.evalList, EDen.call, cellAt, EDen.pure, EDen.ofRes, h]
  rfl

/-- What the later nodes need: whatever the two contents are, if their rows are full, so are those of the target. -/
theorem later {E : RunWorld} {D : Decls} {db : Database} {A B : Table} (hA : db (past ++ "@after") = some A) (hB : db "demo-shop.mart.a" = some B) (fA : Full A) (fB : Full B) :
    Closure.OkSteps E (fun db' => ∃ t, db' "demo-shop.mart.final" = some t ∧ Full t) D [] ((program.at fun _ => ⟨true, false⟩).nodes.drop 2) db := by
  refine Closure.OkSteps.table (Rel.drawnPlan (past ++ "@after") "demo-shop.mart.a" 2) fun ch _ _ t ht => ?_
  obtain ⟨-, -, i, -, h⟩ := drawn_den (w := E.at seen) (ch := ch) (s := .top seen) (o := []) hA hB fA.wide fB.wide
  have ft : Full t := by
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact fA.perm (ht.symm.trans h)
    · exact fB.perm (ht.symm.trans h)
  clear ht h
  refine Closure.OkSteps.table (.project [.col 0, .col 3] (.join .left 2 2 on (.scan seen) (.scan seen))) fun ch _ he u hu => ?_
  have fu : Full u := by
    refine Full.perm ?_ hu.symm
    obtain ⟨h1, h2⟩ := Rel.project_rows (o := []) (he (Rel.quiet_risks _ (by decide) _ _ _))
    obtain ⟨-, -, h3⟩ := Rel.left_rows (o := []) h1
    intro r hr
    rw [h2, h3] at hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
    have ha := (Rel.scan_rows (by rfl)).mem_iff.1 ha
    obtain ⟨n, m, rfl⟩ := ft a ha
    unfold Den.leftRows at hx
    split at hx
    · rename_i hn
      have : [Value.int n, Value.int m] ∈ Den.matched (on.eval (E.at "demo-shop.mart.r").env (Row.full [])) [Value.int n, Value.int m]
          (Rel.den (E.at "demo-shop.mart.r") (db.set seen t) (.scan seen) ((ch.kid 0).kid 1) (((Site.top "demo-shop.mart.r").at 0).right .left) (Row.full [])).rows :=
        List.mem_filter.2 ⟨(Rel.scan_rows (by rfl)).mem_iff.2 ha, meets _ n m⟩
      simp only [Bool.and_true, List.isEmpty_iff] at hn
      rw [hn] at this; cases this
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      obtain ⟨n', m', rfl⟩ := ft b ((Rel.scan_rows (by rfl)).mem_iff.1 (List.mem_filter.1 hb).1)
      exact ⟨n, m', rfl⟩
  refine Closure.OkSteps.table (.scan "demo-shop.mart.r") fun ch _ _ v hv => ⟨v, rfl, fu.perm (hv.symm.trans (Rel.scan_rows (by rfl)))⟩

abbrev keep : Rel := .union (.scan past) (.project [.col 0, .col 1] (.filter (.conn false [.lit .bool (some (.bool false))]) (.scan past)))
abbrev maybe : Rel := .project [.lit .int64 none, .lit .int64 none] (.filter (Expr.perhaps "the table is not there yet when it is read in the first run") .either)

theorem full_post : Goals.«D-01.full».post := by
  intro p E db st hr hok
  rw [show program.at p = program.at fun _ => p past from rfl] at hr hok ⊢
  generalize p past = b at hr hok ⊢
  have first : ∀ {ch : Choice} {t : Table}, ((Rel.scan "demo-shop.raw.orders").den (E.at "demo-shop.mart.a") db ch (.top "demo-shop.mart.a") (Row.full [])).rows.Perm t → Full t := by
    intro ch t ht
    obtain ⟨orders, ho, -⟩ := inputsConform_iff.1 hr.input.1 _ List.mem_cons_self
    exact Full.perm (stateSatisfies_holds.1 (hr.input.2 ordersFull List.mem_cons_self) orders ho) (ht.symm.trans (Rel.scan_rows ho))
  have fits : ((program.at fun _ => b).decls []).Fits db := hr.input.1.fits
  obtain ⟨_ | _, r⟩ := b
  · -- the first run: the earlier contents are missing, which gives no rows or a failure
    refine Closure.ok_steps (post := Full) hr.world fits hr.sizes ?_ hok (by cases r <;> decide +kernel) (by cases r <;> decide)
    cases r <;>
    · refine Closure.OkSteps.table (.scan "demo-shop.raw.orders") fun ch _ _ t ht => ?_
      refine Closure.OkSteps.table maybe fun ch' _ _ u hu => ?_
      rw [perhaps_rows] at hu
      obtain rfl := hu.nil_eq
      exact later rfl (by rfl) nofun (first ht)
  · refine Closure.ok_steps (post := Full) hr.world fits hr.sizes ?_ hok (by cases r <;> decide +kernel) (by cases r <;> decide)
    obtain ⟨old, hT, -⟩ := inputsConform_iff.1 hr.input.1 { table := past, columns := [{ name := "order_id", type := .int64 }, { name := "amount", type := .int64 }] } (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    have fo : Full old := stateSatisfies_holds.1 (hr.input.2 beforeFull (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))) old hT
    cases r <;>
    · refine Closure.OkSteps.table (.scan "demo-shop.raw.orders") fun ch _ _ t ht => ?_
      refine Closure.OkSteps.table keep fun ch' _ he u hu => ?_
      refine later rfl (by rfl) (Full.perm ?_ hu.symm) (first ht)
      obtain ⟨-, h2, h3⟩ := Rel.union_rows (o := []) (he (Rel.quiet_risks _ (by decide) _ _ _))
      obtain ⟨h4, h5⟩ := Rel.project_rows (o := []) h2
      obtain ⟨-, h6⟩ := Rel.filter_rows (o := []) h4
      intro x hx
      rw [h3, List.mem_append, h5, h6] at hx
      rcases hx with hx | hx
      · exact fo x ((Rel.scan_rows (t := old) ((show _ = db past from by simp [Database.set, past]).trans hT)).mem_iff.1 hx)
      · obtain ⟨a, ha, -⟩ := List.mem_map.1 hx
        exact absurd (List.mem_filter.1 ha).2 Bool.false_ne_true

/-- The first run in which the reader comes before the maker. -/
def firstRun : Counterexample :=
  { inputs := [("demo-shop.raw.orders", [[Value.int 1, Value.int 5]])]
    shown := .failure .argument
    note := "The table is not there before the first run." }

theorem firstRun_refutes : Program.runRefutes program [] asm firstRun :=
  ⟨by decide, runRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel) (conforms_nil rfl)
    (fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact stateSatisfies_holds.2 fun t h => by cases h; exact fun r hr => by obtain rfl := List.mem_singleton.1 hr; exact ⟨1, 5, rfl⟩
      · obtain rfl := List.mem_singleton.1 ha
        exact stateSatisfies_holds.2 fun t h => by cases h) (by same_run)⟩

theorem premises_sat : program.satShown [] asm .empty := by
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide) nofun (by decide) fun a ha db empty => ?_⟩
  rcases List.mem_cons.1 ha with rfl | ha
  · intro t h; rw [empty _ t h]; exact nofun
  · obtain rfl := List.mem_singleton.1 ha
    intro t h; rw [empty _ t h]; exact nofun

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "D-01.full", proof := ``Day.full_post, used := [``ordersFull, ``beforeFull], witness := ``Day.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success, counterexample := some ``Day.firstRun, proof := ``Day.firstRun_refutes } ]

end Day
