import Shop.Goals
import Flowtract.Verify.Toolbox

namespace Shop
open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify Shop.Goals

abbrev T : String := "flowtract-fixture.mart.daily_sales"
abbrev R1 : String := "flowtract-fixture.raw.orders@flowtract-fixture.mart.daily_sales/flowtract-fixture.mart.daily_sales(1/3)"
abbrev R2 : String := "flowtract-fixture.raw.orders@flowtract-fixture.mart.daily_sales/flowtract-fixture.mart.daily_sales(2/3)"
abbrev R3 : String := "flowtract-fixture.raw.orders@flowtract-fixture.mart.daily_sales/flowtract-fixture.mart.daily_sales(3/3)"
abbrev V1 : String := "flowtract-fixture.mart.daily_sales@after@1/@0:d"
abbrev V2 : String := "flowtract-fixture.mart.daily_sales@after@4/@0:d"
abbrev V3 : String := "flowtract-fixture.mart.daily_sales@after@7/@0:d"

abbrev IsOrder (r : Row) : Prop := Row.Typed r [.int64, .string, .int64, .date]
abbrev IsSale (r : Row) : Prop := Row.Typed r [.date, .int64, .int64]

/-- The rows of one day, and what the orders of the day become. -/
abbrev onDay (d : Value) (t : Table) : Table := t.filter fun r => decide (r[0]? = some d)
abbrev sales (d : Value) (a : Table) : Table := (a.filter fun o => decide (o[3]? = some d)).map fun o => [o[3]?.getD none, o[0]?.getD none, o[2]?.getD none]

/-- `d` of a round, a STRUCT with one value. -/
abbrev day (d : Int) : Value := some (.struct [some (.date d)])

/-- `DELETE … WHERE ordered_on = d.day` -/
abbrev del (V n : String) : Rel := .project [.col 0, .col 1, .col 2] (.filter (.conn false [.ite (.col 3) (.lit .bool (some (.bool false))) (.lit .bool (some (.bool true)))])
  (.project [.col 0, .col 1, .col 2, .call .eq [.col 0, .call (.field 0) [.col 3]]] (.apply .scalar 3 (.scan V) (.scan n))))
/-- `SELECT ordered_on, order_id, amount_cents FROM orders WHERE ordered_on = d.day` -/
abbrev ins (V R : String) : Rel := .project [.col 0, .col 1, .col 2] (.project [.col 3, .col 0, .col 2] (.project [.col 0, .col 1, .col 2, .col 3]
  (.filter (.conn false [.call .eq [.col 3, .call (.field 0) [.col 4]]]) (.apply .scalar 4 (.scan V) (.scan R)))))

section
variable {D : Decls} {w : World} {db : Database} {ch : Choice} {s : Site} {V n R : String} {a old : Table} {d : Int}

/-- A comparison of a date with the day of the round. -/
theorem is_day {o r : Cells} {i j : Nat} {x : Value} (hx : cellAt r i = .pure x) (tx : Value.HasType x .date) (hj : cellAt r j = .pure (day d)) :
    (Expr.call .eq [.col i, .call (.field 0) [.col j]]).eval w.env o r = .pure (x.bind fun _ => some (.bool (decide (x = some (.date d))))) := by
  have hf : (Expr.call (.field 0) [.col j]).eval w.env o r = .pure (some (.date d)) := by simp only [Expr.eval, Expr.evalList, hj]; rfl
  rw [Expr.eval, Expr.evalList, Expr.evalList, Expr.evalList, hf, Expr.eval, hx]
  rcases Value.date_cases tx with rfl | ⟨x, rfl⟩
  · rfl
  · simp [EDen.pure, EDen.call, EDen.ofRes, Fn.app, cmp, strict2, eqD]

theorem del_ok (hV : db V = some [[day d]]) (hT : db n = some old) (ty : ∀ r ∈ old, IsSale r) : (del V n).Risks D w db ch s (Row.full []) ∧
    (((del V n).den w db ch s (Row.full [])).errs = [] → ((del V n).den w db ch s (Row.full [])).rows.Perm (old.filter fun r => !decide (r[0]? = some (some (.date d))))) := by
  refine ⟨⟨⟨⟨Rel.variable_risks hV trivial, exprsSafe_static rfl⟩, exprsSafe_static rfl⟩, exprsSafe_static rfl⟩, fun he => ?_⟩
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  obtain ⟨h2, r2⟩ := Rel.filter_rows (o := []) h1
  obtain ⟨h3, r3⟩ := Rel.project_rows (o := []) h2
  obtain ⟨-, r4⟩ := Rel.variable_rows (o := []) hV h3
  rw [r1, r2, r3, r4, List.map_map, List.filter_map, List.map_map]
  have p := Rel.scan_rows (w := w) (ch := (((ch.kid 0).kid 0).kid 0).kid 0) (s := ((((s.at 0).at 0).under (Expr.conn false [.ite (.col 3) (.lit .bool (some (.bool false))) (.lit .bool (some (.bool true)))]).drops).at 0).at 0) (out := Row.full []) hT
  refine .trans (.of_eq ?_) (p.filter _)
  have ty := fun r hr => ty r (p.mem_iff.1 hr)
  refine (congrArg (List.map _) (List.filter_congr (q := fun r => !decide (r[0]? = some (some (.date d)))) ?_)).trans ((List.map_congr_left (g := id) ?_).trans (List.map_id _))
  rotate_left
  · intro r hr
    match r, ty r (List.mem_filter.1 hr).1 with
    | [_, _, _], _ => rfl
  · intro r hr
    match r, ty r hr with
    | [x, y, z], ty =>
      have tx : Value.HasType x .date := by
        simp only [Datum.FieldsHaveType, Datum.optHasType_iff] at ty
        exact ty.1
      have := is_day (w := w) (d := d) (o := Row.full []) (r := Row.full [x, y, z, day d]) (i := 0) (j := 3) rfl tx rfl
      show ((Expr.conn false [.ite (.col 3) (.lit .bool (some (.bool false))) (.lit .bool (some (.bool true)))]).eval w.env (Row.full []) (Row.full [x, y, z,
        ((Expr.call .eq [.col 0, .call (.field 0) [.col 3]]).eval w.env (Row.full []) (Row.full [x, y, z, day d])).val])).val.isTrue = _
      rw [this]
      rcases x with _ | x
      · rfl
      · by_cases e : (some x : Value) = some (.date d) <;> simp [e] <;> rfl

theorem ins_ok (hV : db V = some [[day d]]) (ha : db R = some a) (ty : ∀ r ∈ a, IsOrder r) : (ins V R).Risks D w db ch s (Row.full []) ∧
    (((ins V R).den w db ch s (Row.full [])).errs = [] → ((ins V R).den w db ch s (Row.full [])).rows.Perm (sales (some (.date d)) a)) := by
  refine ⟨⟨⟨⟨⟨Rel.variable_risks hV trivial, exprsSafe_static rfl⟩, exprsSafe_static rfl⟩, exprsSafe_static rfl⟩, exprsSafe_static rfl⟩, fun he => ?_⟩
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  obtain ⟨h2, r2⟩ := Rel.project_rows (o := []) h1
  obtain ⟨h3, r3⟩ := Rel.project_rows (o := []) h2
  obtain ⟨h4, r4⟩ := Rel.filter_rows (o := []) h3
  obtain ⟨-, r5⟩ := Rel.variable_rows (o := []) hV h4
  rw [r1, r2, r3, r4, r5, List.map_map, List.map_map, List.filter_map, List.map_map]
  have p := Rel.scan_rows (w := w) (ch := ((((ch.kid 0).kid 0).kid 0).kid 0).kid 0)
    (s := ((((((s.at 0).at 0).at 0).under (Expr.conn false [.call .eq [.col 3, .call (.field 0) [.col 4]]]).drops).at 0))) (out := Row.full []) ha
  refine .trans (.of_eq ?_) ((p.filter _).map _)
  have ty := fun r hr => ty r (p.mem_iff.1 hr)
  refine (congrArg (List.map _) (List.filter_congr (q := fun r => decide (r[3]? = some (some (.date d)))) ?_)).trans (List.map_congr_left ?_)
  rotate_left
  · intro r hr
    match r, ty r (List.mem_filter.1 hr).1 with
    | [_, _, _, _], _ => rfl
  · intro r hr
    match r, ty r hr with
    | [x, y, z, u], ty =>
      have tu : Value.HasType u .date := by
        simp only [Datum.FieldsHaveType, Datum.optHasType_iff] at ty
        exact ty.2.2.2.1
      have := is_day (w := w) (d := d) (o := Row.full []) (r := Row.full [x, y, z, u, day d]) (i := 3) (j := 4) rfl tu rfl
      show ((Expr.conn false [.call .eq [.col 3, .call (.field 0) [.col 4]]]).eval w.env (Row.full []) (Row.full [x, y, z, u, day d])).val.isTrue = _
      rw [Expr.eval, Expr.evalList, Expr.evalList, this]
      rcases u with _ | u
      · rfl
      · by_cases e : (some u : Value) = some (.date d) <;> simp [e] <;> rfl
end

theorem sales_typed {a : Table} (ty : ∀ r ∈ a, IsOrder r) (d : Value) : ∀ r ∈ sales d a, IsSale r := fun r hr => by
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hr
  match o, ty o (List.mem_filter.1 ho).1 with
  | [_, _, _, _], ty =>
    simp only [Datum.FieldsHaveType] at ty ⊢
    exact ⟨ty.2.2.2.1, ty.1, ty.2.2.1, trivial⟩

/-- After a round the rows of its day are those of the orders, and the rows of every other day are as before. -/
theorem round {old t₁ new t a : Table} {d : Value} (h₁ : t₁.Perm (old.filter fun r => !decide (r[0]? = some d))) (hn : new.Perm (sales d a)) (h : t.Perm (t₁ ++ new)) (d' : Value) :
    (onDay d' t).Perm (if d' = d then sales d a else onDay d' old) := by
  refine (h.trans (h₁.append hn)).filter _ |>.trans ?_
  have inDay : ∀ r ∈ sales d a, r[0]? = some d := fun r hr => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hr
    have := of_decide_eq_true (List.mem_filter.1 ho).2
    simp [this]
  rw [List.filter_append, List.filter_filter]
  split
  · next e =>
    subst e
    rw [List.filter_eq_nil_iff.2 fun r _ => by simp, List.filter_eq_self.2 fun r hr => by simp [inDay r hr]]
    exact .refl _
  · next ne =>
    have none : (sales d a).filter (fun r => decide (r[0]? = some d')) = [] := List.filter_eq_nil_iff.2 fun r hr => by simp [inDay r hr, Ne.symm ne]
    rw [none, List.append_nil]
    refine .of_eq (List.filter_congr fun r _ => ?_)
    by_cases e : r[0]? = some d' <;> simp [e, ne]

set_option hygiene false in
/-- The nodes after the table before the script, `$n`. The creation has an empty one. -/
macro "script " n:term : tactic => `(tactic| (
    have ty (a : Table) := sales_typed (a := a)
    refine .constant ?_
    refine Closure.Steps.table (del V1 $n) (fun ch => have k := del_ok (d := 20788) (old := old) (by simp [Database.set]) (by simpa [Database.set, T] using hT) ho; ⟨k.1, fun he t hp => ?_⟩)
    have k₁ := hp.symm.trans (k.2 he)
    have o₁ : ∀ r ∈ t, IsSale r := fun r hr => ho r (List.mem_filter.1 (k₁.mem_iff.1 hr)).1
    refine Merge.append_step (T := "flowtract-fixture.mart.daily_sales@2") (old := t) (ins V1 R1) (fun new => new.Perm (sales (some (.date 20788)) a₁)) (by simp [Database.set])
      (fun ch s => ins_ok (d := 20788) (by simp [Database.set, V1]) (by simpa [Database.set, R1] using h₁) l₁) fun new u hn p => ?_
    have r₁ := round k₁ hn p
    have o₂ : ∀ r ∈ u, IsSale r := fun r hr => (List.mem_append.1 (p.mem_iff.1 hr)).elim (o₁ r) fun h => ty _ l₁ _ r (hn.mem_iff.1 h)
    refine .constant ?_
    refine Closure.Steps.table (del V2 "flowtract-fixture.mart.daily_sales@3") (fun ch => have k := del_ok (d := 20789) (old := u) (by simp [Database.set]) (by simp [Database.set]) o₂; ⟨k.1, fun he t hp => ?_⟩)
    have k₂ := hp.symm.trans (k.2 he)
    have o₃ : ∀ r ∈ t, IsSale r := fun r hr => o₂ r (List.mem_filter.1 (k₂.mem_iff.1 hr)).1
    refine Merge.append_step (T := "flowtract-fixture.mart.daily_sales@5") (old := t) (ins V2 R2) (fun new => new.Perm (sales (some (.date 20789)) a₂)) (by simp [Database.set])
      (fun ch s => ins_ok (d := 20789) (by simp [Database.set, V2]) (by simpa [Database.set, R2] using h₂) l₂) fun new v hn p => ?_
    have r₂ := round k₂ hn p
    have o₄ : ∀ r ∈ v, IsSale r := fun r hr => (List.mem_append.1 (p.mem_iff.1 hr)).elim (o₃ r) fun h => ty _ l₂ _ r (hn.mem_iff.1 h)
    refine .constant ?_
    refine Closure.Steps.table (del V3 "flowtract-fixture.mart.daily_sales@6") (fun ch => have k := del_ok (d := 20790) (old := v) (by simp [Database.set]) (by simp [Database.set]) o₄; ⟨k.1, fun he t hp => ?_⟩)
    have k₃ := hp.symm.trans (k.2 he)
    refine Merge.append_step (T := "flowtract-fixture.mart.daily_sales@8") (old := t) (ins V3 R3) (fun new => new.Perm (sales (some (.date 20790)) a₃)) (by simp [Database.set])
      (fun ch s => ins_ok (d := 20790) (by simp [Database.set, V3]) (by simpa [Database.set, R3] using h₃) l₃) fun new x hn p => ⟨x, rfl, fun a' ha' d hd => ?_⟩
    have r₃ := round k₃ hn p
    obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
    have g {b : Table} (q : a.Perm b) (d : Value) : (sales d b).Perm (sales d a) := (q.symm.filter _).map _
    rcases hd with rfl | rfl | rfl
    · exact ((r₃ _).trans (by simpa using r₂ (some (.date 20788)))).trans (by simpa using (r₁ (some (.date 20788))).trans (by simpa using g p₁ _))
    · exact (r₃ _).trans (by simpa using (r₂ (some (.date 20789))).trans (by simpa using g p₂ _))
    · exact (r₃ _).trans (by simpa using g p₃ _)))

theorem goal (b : Branch) : Closure.Goal ((program.at fun _ => b).decls []) (program.at fun _ => b).required (program.at fun _ => b).nodes
    (program.at fun _ => b).target (assumeOf (program.at fun _ => b) [ordersKept]) (postOf daysMatch) := by
  rcases b with ⟨_ | _, _ | _⟩
  all_goals
    refine Closure.Goal.tables fun E db _ _ _ given => ?_
    obtain ⟨a, ha, la⟩ := inputsConform_iff.1 given.1.1 _ (.head _)
    obtain ⟨a₁, h₁, l₁⟩ := inputsConform_iff.1 given.1.1 _ (.tail _ (.head _))
    obtain ⟨a₂, h₂, l₂⟩ := inputsConform_iff.1 given.1.1 _ (.tail _ (.tail _ (.head _)))
    obtain ⟨a₃, h₃, l₃⟩ := inputsConform_iff.1 given.1.1 _ (.tail _ (.tail _ (.tail _ (.head _))))
    have same := (unchanged_holds (by simp [ha, h₁, h₂, h₃])).1 (given.1.2 ordersKept List.mem_cons_self)
    have p₁ := same R1 (by simp) a a₁ ha h₁
    have p₂ := same R2 (by simp) a a₂ ha h₂
    have p₃ := same R3 (by simp) a a₃ ha h₃
    replace l₁ := fun r h => (l₁ r h).stored.typed
    replace l₂ := fun r h => (l₂ r h).stored.typed
    replace l₃ := fun r h => (l₃ r h).stored.typed
  case true.false | true.true =>
    obtain ⟨old, hT, ho⟩ := inputsConform_iff.1 given.1.1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    replace ho := fun r h => (ho r h).stored.typed
    script T
  all_goals
    refine Closure.Steps.created ?_
    obtain ⟨old, hT, ho⟩ : ∃ old, (db.set "flowtract-fixture.mart.daily_sales@0" []) "flowtract-fixture.mart.daily_sales@0" = some old ∧ ∀ r ∈ old, IsSale r := ⟨[], by simp [Database.set], nofun⟩
    script "flowtract-fixture.mart.daily_sales@0"

theorem goals : program.runGoal [] [ordersKept] ∧ program.postGoal [] daysMatch [ordersKept] :=
  Program.goals_by_branch T goal

theorem days_post : Goals.«S-01.days-match».post := goals.2
theorem normalExecution_run : Goals.normalExecution := goals.1

theorem premises_sat : program.satShown [] [ordersKept] .empty := by
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide +kernel) nofun (by decide +kernel) fun a ha db empty => ?_⟩
  obtain rfl := List.mem_singleton.1 ha
  intro r _ x y hx hy; rw [empty _ x hx, empty _ y hy]

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "S-01.days-match", proof := ``Shop.days_post, used := [``Shop.ordersKept], witness := ``Shop.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success
      proof := ``Shop.normalExecution_run, used := [``Shop.ordersKept], witness := ``Shop.premises_sat } ]

end Shop
