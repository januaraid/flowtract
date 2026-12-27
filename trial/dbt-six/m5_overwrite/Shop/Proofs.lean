import Shop.Goals
import Flowtract.Verify.Toolbox

namespace Shop
open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

abbrev raw : String := "flowtract-fixture.raw.orders"
abbrev table : String := "flowtract-fixture.staging_mart.m5_overwrite"
abbrev tmp : String := "flowtract-fixture.staging_mart.m5_overwrite@after@1/flowtract-fixture.staging_mart.m5_overwrite__dbt_tmp"
abbrev list : String := "flowtract-fixture.staging_mart.m5_overwrite@after@2/@0:dbt_partitions_for_replacement"
abbrev staging : Rel := .project [.col 0, .col 1, .call (.builtin (.text .lower)) [.col 2], .col 3, .col 5, .call (.lib (.time .dateOf)) [.col 4]] (.scan raw)
abbrev positive : List Expr := [.call .le [.lit .numeric (some (.numeric 0)), .col 3], .call .not [.call .isNull [.col 5]]]
abbrev limit : Expr := .call (.lib (.time (.unshift .day))) [.call .currentDate [], .lit .int64 (some (.int 3))]
abbrev picked (more : List Expr) : Rel := .project [.col 0, .col 5, .col 2, .col 3] (.filter (.conn false (positive ++ more)) staging)
abbrev source : Rel := picked [.call .le [limit, .col 5]]
/-- The days of the rows read, for the variable, and the condition of the DELETE. -/
abbrev dayOf : Expr := .call (.builtin (.typed (.mk .date [.date]))) [.col 1]
abbrev days : Rel := .project [.call (.struct [""]) [.col 0]] (.agg [] [⟨.of ⟨1, true, true, none, [], none⟩ .arrayAgg, [dayOf]⟩] (.scan tmp))
abbrev types : List SqlType := [.int64, .date, .string, .numeric]

variable {w : World} {db : Database} {ch : Choice} {s : Site} {rows : Table}

theorem limit_ok {env : Env} (now : env.toClock.InService) {o c : Cells} : (limit.eval env o c).errs = [] := by
  have hc : Fn.app env .currentDate [] = .ok (some (.date env.today)) := rfl
  have := now.subDays (env := env) (n := 3) (by decide)
  simp [Expr.eval, Expr.evalList, EDen.call, EDen.pure, EDen.ofRes, hc, this]

theorem source_risks {D : Decls} (hr : db raw = some rows) (ty : ∀ r ∈ rows, r.Typed [.int64, .int64, .string, .numeric, .timestamp, .timestamp])
    (now : w.env.toClock.InService) : source.Risks D w db ch s (Row.full []) := by
  refine ⟨⟨Rel.quiet_risks _ (by decide) _ _ _, ?_⟩, exprsSafe_static (by decide)⟩
  refine exprsSafe_fixed (os := []) (ts := [.int64, .int64, .string, .numeric, .timestamp, .date]) (us := [.bool]) (cellsTyped_full.2 trivial) (fun c hc => ?_) rfl rfl fun k hk => ?_
  · obtain ⟨c', hc', rfl⟩ := Rel.project_reach hc
    obtain ⟨r, hr', rfl⟩ := Rel.scan_reach hr hc'
    exact cellsOf_typed (os := []) ((cellsTyped_full (r := [])).2 trivial) (cellsTyped_full.2 (ty r hr')) rfl
  · obtain rfl : k = limit := by simpa using (show k ∈ [limit] from hk)
    exact limit_ok now

theorem numeric_cases {v : Value} (h : v.HasType .numeric) : v = none ∨ ∃ q : Int, v = some (.numeric q) := by
  rcases v with _ | v
  · exact .inl rfl
  · cases v <;> first | exact .inr ⟨_, rfl⟩ | (simp [Value.HasType, Datum.HasType] at h)

theorem le_zero {env : Env} {o c : Cells} {v : Value} (hc : c[3]? = some (some v)) (hv : v.HasType .numeric)
    (t : ((Expr.call .le [.lit .numeric (some (.numeric 0)), .col 3]).eval env o c).val = some (.bool true)) : ∃ q : Int, v = some (.numeric q) ∧ 0 ≤ q := by
  rcases numeric_cases hv with rfl | ⟨q, rfl⟩
  · exact absurd t (by simp [Expr.eval, Expr.evalList, cellAt, hc, EDen.call, EDen.pure, EDen.ofRes, Fn.app, cmp, strict2])
  · exact ⟨q, rfl, by simpa [Expr.eval, Expr.evalList, cellAt, hc, EDen.call, EDen.pure, EDen.ofRes, Fn.app, cmp, strict2, leD] using t⟩

/-- WHERE amount >= 0. -/
theorem picked_good {more : List Expr} (hr : db raw = some rows) (ty : ∀ r ∈ rows, r.Typed [.int64, .int64, .string, .numeric, .timestamp, .timestamp]) :
    Good ((picked more).den w db ch s (Row.full [])).rows ∧ ∀ r ∈ ((picked more).den w db ch s (Row.full [])).rows, r.length = 4 := by
  suffices h : ∀ r ∈ ((picked more).den w db ch s (Row.full [])).rows, (∃ q : Int, r[3]? = some (some (.numeric q)) ∧ 0 ≤ q) ∧ r.length = 4 from
    ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩
  intro r h
  obtain ⟨r, h', rfl⟩ := List.mem_map.1 (Rel.project_sub.subset h)
  obtain ⟨h1, t⟩ := List.mem_filter.1 (Rel.filter_sub.subset h')
  have t := Expr.each_true t _ List.mem_cons_self
  obtain ⟨r, h2, rfl⟩ := List.mem_map.1 (Rel.project_sub.subset h1)
  have ty := ty r ((Rel.scan_rows hr).mem_iff.1 h2)
  match r, ty.length with
  | [a, b, c, d, e, f], _ =>
    simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at ty
    obtain ⟨q, rfl, hq⟩ := le_zero (v := d) rfl ty.2.2.2.1 t
    exact ⟨⟨q, rfl, hq⟩, rfl⟩

theorem good_perm {t t' : Table} (p : t.Perm t') (g : Good t) : Good t' := fun r h => g r (p.mem_iff.2 h)

theorem goal (b : Branch) : Closure.Goal ((Goals.program.at fun _ => b).decls []) (Goals.program.at fun _ => b).required (Goals.program.at fun _ => b).nodes
    (Goals.program.at fun _ => b).target (assumeOf (Goals.program.at fun _ => b) [goodBefore]) (postOf goodAfter table) := by
  rcases b with ⟨_ | _, _ | _⟩
  case true.false =>
    refine Closure.Goal.storedTables fun E db _ _ _ ha => ?_
    obtain ⟨rows, hr, hi⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    obtain ⟨old, hT, hold⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    have ty : ∀ r ∈ rows, r.Typed [.int64, .int64, .string, .numeric, .timestamp, .timestamp] := fun r h => (hi r h).stored.typed
    have go : Good old := stateSatisfies_holds.1 (ha.1.2 goodBefore List.mem_cons_self) old hT
    have now : (E.day tmp).InService := ha.2.2.inService _ (by decide)
    -- the variable is declared, without a value
    refine Closure.StoredSteps.table _ (fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ => ⟨fun r hr => ?_, fun t₀ _ => ?_⟩⟩) rfl
    · obtain rfl := List.mem_singleton.1 hr; exact nofun
    -- the rows of the last days
    have hr' : db.set "flowtract-fixture.staging_mart.m5_overwrite@after@0/@0:dbt_partitions_for_replacement" t₀ raw = some rows := by simpa [Database.set, raw] using hr
    refine Closure.StoredSteps.table source (fun ch => ⟨source_risks hr' ty now, fun h =>
      ⟨fun r _ => by simp [Row.write_asIs (ts := types) (by decide)], fun new hn => ?_⟩⟩) rfl
    rw [show (fun r : Row => r.write types) = some from funext (Row.write_asIs (by decide)), List.filterMap_some] at hn
    obtain ⟨gn, wide⟩ := picked_good (w := E.at tmp) (ch := ch) (s := .top tmp) (more := [.call .le [limit, .col 5]]) hr' ty
    replace gn := good_perm hn gn
    replace wide : ∀ b ∈ new, b.length = 4 := fun b hb => wide b (hn.mem_iff.2 hb)
    clear h hn
    -- the days to be replaced, in a variable
    refine Closure.StoredSteps.table (.setToField "value" .date (.agg [] [⟨.of ⟨1, true, true, none, [], none⟩ .arrayAgg, [dayOf]⟩] (.scan tmp))) (fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun h => ?_⟩) rfl
    obtain ⟨v, e, wv⟩ := Rel.setToField_rows (o := []) h fun _ _ he => Rel.arrayAgg_ignoreNulls (o := []) rfl he
    rw [e]
    refine ⟨fun r hr => by rw [List.mem_singleton.1 hr, wv]; exact nofun, fun vs hv => ?_⟩
    rw [List.filterMap_cons, wv] at hv
    obtain rfl := List.perm_singleton.1 hv.symm
    clear h hv e wv
    refine Closure.Steps.stored (by decide) ?_
    -- the condition of the DELETE, evaluated on no row
    refine Closure.Steps.table (.project [.col 4] (.project [.col 0, .col 1, .col 2, .col 3, .call (.lib (.arr .inArray)) [dayOf, .call (.field 0) [.col 4]]] (.apply .scalar 4 (.scan list)
      (.filter (.conn false [.lit .bool (some (.bool false))]) (.scan table))))) (fun ch => ⟨Rel.reads_variable (v := v) (by simp [Database.set]), fun _ _ _ => ?_⟩) rfl
    -- the MERGE
    refine Merge.replace_listed (T := table) (SRC := .scan tmp) rfl [v] id Good
      (by simpa [Database.set, table] using hT) (fun a h => (hold a h).stored.typed.length) ?_ ?_ ?_ ?_ ?_
    · intro db' h; simp [h, Database.set]
    · intro db' h ch s
      have hs : db' tmp = some new := by rw [h _ (by decide)]; simp [Database.set, tmp]
      exact ⟨trivial, fun _ => ⟨fun b hb => wide b ((Rel.scan_rows hs).mem_iff.1 hb), good_perm (Rel.scan_rows hs).symm gn⟩⟩
    · intro b hb
      match b, hb with
      | [_, _, _, _], _ => exact ⟨rfl, rfl⟩
    · exact fun a ha => Merge.deletes (hold a ha).stored.typed.length
    · intro src t t₁ t₂ hS hp
      refine ⟨t, rfl, good_perm hp.symm fun r hr => ?_⟩
      rcases List.mem_append.1 hr with h | h
      · exact go r (List.mem_filter.1 h).1
      · rw [List.map_id] at h; exact hS r h
  all_goals
    refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨rows, hr, hi⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    exact Closure.Steps.table (picked []) fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ t hp =>
      ⟨t, rfl, good_perm hp (picked_good (more := []) hr fun r h => (hi r h).stored.typed).1⟩⟩

theorem goals : Goals.program.runGoal [] [goodBefore] ∧ Goals.program.postGoal [] goodAfter [goodBefore] := Program.goals_by_branch table goal
theorem good_post : Goals.«R-01.good».post := goals.2
theorem runs : Goals.normalExecution := goals.1

theorem premises_sat : Goals.program.satShown [] [goodBefore] .empty := by
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide) nofun (by decide) fun a ha db empty => ?_⟩
  obtain rfl := List.mem_singleton.1 ha
  intro t h; rw [empty _ t h]; exact nofun

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "R-01.good", proof := ``Shop.good_post, used := [``goodBefore], witness := ``Shop.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success, proof := ``Shop.runs, used := [``goodBefore], witness := ``Shop.premises_sat } ]

end Shop
