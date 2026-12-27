import Shop.Goals
import Flowtract.Verify.Toolbox

namespace Shop
open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify Shop.Goals

abbrev orders : String := "flowtract-fixture.raw.orders"
abbrev R1 : String := "flowtract-fixture.raw.orders@flowtract-fixture.mart.marks/flowtract-fixture.mart.marks(1/4)"
abbrev R2 : String := "flowtract-fixture.raw.orders@flowtract-fixture.mart.marks/flowtract-fixture.mart.marks(2/4)"
abbrev R3 : String := "flowtract-fixture.raw.orders@flowtract-fixture.mart.marks/flowtract-fixture.mart.marks(3/4)"
abbrev R4 : String := "flowtract-fixture.raw.orders@flowtract-fixture.mart.marks/flowtract-fixture.mart.marks(4/4)"
abbrev V1 : String := "flowtract-fixture.mart.marks@1/@0:r"
abbrev V2 : String := "flowtract-fixture.mart.marks@3/@0:r"
abbrev V3 : String := "flowtract-fixture.mart.marks@5/@0:r~1"
abbrev V4 : String := "flowtract-fixture.mart.marks@7/@0:r~1"

abbrev Typed (r : Row) : Prop := Row.Typed r [.int64, .string, .int64, .date]

/-- What every row of the table is: the number of an order and a mark the order may have. -/
def Marked (a : Table) (r : Row) : Prop := ∃ o ∈ a, r[0]? = o[0]? ∧ ∃ m, r[1]? = some m ∧ Marks o m

/-- `r` of a round, a STRUCT with one value. -/
abbrev r (d : Datum) : Value := some (.struct [some d])

/-- The orders whose status is that of the round, marked with it. -/
abbrev byStatus (V R : String) : Rel := .project [.col 0, .col 1] (.project [.col 0, .call (.field 0) [.col 4]] (.apply .scalar 4 (.scan V)
  (.project [.col 0, .col 1, .col 2, .col 3] (.filter (.conn false [.call .eq [.col 1, .call (.field 0) [.col 4]]]) (.apply .scalar 4 (.scan V) (.scan R))))))

/-- The orders with at least the amount of the round. -/
abbrev byAmount (V R : String) : Rel := .project [.col 0, .col 1] (.project [.col 0, .lit .string (some (.str "large"))]
  (.project [.col 0, .col 1, .col 2, .col 3] (.filter (.conn false [.call .le [.call (.field 0) [.col 4], .col 2]]) (.apply .scalar 4 (.scan V) (.scan R)))))

section
variable {D : Decls} {w : World} {db : Database} {ch : Choice} {s : Site} {V R : String} {a : Table}

theorem byStatus_ok {m : String} (hV : db V = some [[r (.str m)]]) (ha : db R = some a) (ty : ∀ o ∈ a, Typed o) : (byStatus V R).Risks D w db ch s (Row.full []) ∧
    (((byStatus V R).den w db ch s (Row.full [])).errs = [] → ∀ x ∈ ((byStatus V R).den w db ch s (Row.full [])).rows, Marked a x) := by
  refine ⟨⟨⟨Rel.variable_risks hV ⟨⟨Rel.variable_risks hV trivial, exprsSafe_static rfl⟩, exprsSafe_static rfl⟩, exprsSafe_static rfl⟩, exprsSafe_static rfl⟩, fun he x hx => ?_⟩
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  obtain ⟨h2, r2⟩ := Rel.project_rows (o := []) h1
  obtain ⟨h3, r3⟩ := Rel.variable_rows (o := []) hV h2
  obtain ⟨h4, r4⟩ := Rel.project_rows (o := []) h3
  obtain ⟨h5, r5⟩ := Rel.filter_rows (o := []) h4
  obtain ⟨-, r6⟩ := Rel.variable_rows (o := []) hV h5
  rw [r1, r2, r3, r4, r5, r6] at hx
  simp only [List.map_map, List.mem_map, List.mem_filter] at hx
  obtain ⟨_, ⟨⟨o, ho, rfl⟩, hp⟩, rfl⟩ := hx
  have ho := (Rel.scan_rows ha).mem_iff.1 ho
  match o, (ty o ho).length with
  | [n, st, am, dt], _ =>
    have h := Expr.each_true hp _ List.mem_cons_self
    exact ⟨_, ho, rfl, _, rfl, .inr ⟨nofun, Expr.col_true (o := []) (r := [n, st, am, dt]) (t := .string) h⟩⟩

theorem byAmount_ok {k : Int} (h10 : 10000 ≤ k) (hk : Value.HasType (some (.int k)) .int64) (hV : db V = some [[r (.int k)]]) (ha : db R = some a) (ty : ∀ o ∈ a, Typed o) : (byAmount V R).Risks D w db ch s (Row.full []) ∧
    (((byAmount V R).den w db ch s (Row.full [])).errs = [] → ∀ x ∈ ((byAmount V R).den w db ch s (Row.full [])).rows, Marked a x) := by
  refine ⟨⟨⟨⟨⟨Rel.variable_risks hV trivial, exprsSafe_static rfl⟩, exprsSafe_static rfl⟩, exprsSafe_static rfl⟩, exprsSafe_static rfl⟩, fun he x hx => ?_⟩
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  obtain ⟨h2, r2⟩ := Rel.project_rows (o := []) h1
  obtain ⟨h4, r4⟩ := Rel.project_rows (o := []) h2
  obtain ⟨h5, r5⟩ := Rel.filter_rows (o := []) h4
  obtain ⟨-, r6⟩ := Rel.variable_rows (o := []) hV h5
  rw [r1, r2, r4, r5, r6] at hx
  simp only [List.map_map, List.mem_map, List.mem_filter] at hx
  obtain ⟨_, ⟨⟨o, ho, rfl⟩, hp⟩, rfl⟩ := hx
  have ho := (Rel.scan_rows ha).mem_iff.1 ho
  match o, (ty o ho).length with
  | [n, st, am, dt], _ =>
    have h := Expr.each_true hp _ List.mem_cons_self
    obtain ⟨v, hv, hm⟩ := (ty _ ho).get (i := 2) rfl
    cases hv
    obtain ⟨x, y, hx, hy, le⟩ := Expr.int_true (o := []) (a := .lit .int64 (some (.int k))) (b := .col 2) (c := Row.full [n, st, am, dt]) h hk hm
    cases hx
    exact ⟨_, ho, rfl, _, rfl, .inl ⟨rfl, y, congrArg some hy, Int.le_trans h10 le⟩⟩
end

theorem marked_perm {a b : Table} (h : a.Perm b) {x : Row} : Marked a x → Marked b x := fun ⟨o, ho, k⟩ => ⟨o, h.mem_iff.1 ho, k⟩

theorem goal : Closure.Goal ((program.at fun _ => ⟨false, false⟩).decls []) (program.at fun _ => ⟨false, false⟩).required (program.at fun _ => ⟨false, false⟩).nodes
    (program.at fun _ => ⟨false, false⟩).target (assumeOf (program.at fun _ => ⟨false, false⟩) [ordersKept]) (postOf marksRight (program.at fun _ => ⟨false, false⟩).target) := by
  refine Closure.Goal.tables fun E db _ _ _ given => ?_
  obtain ⟨a, ha, la⟩ := inputsConform_iff.1 given.1.1 _ List.mem_cons_self
  obtain ⟨a₁, h₁, l₁⟩ := inputsConform_iff.1 given.1.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨a₂, h₂, l₂⟩ := inputsConform_iff.1 given.1.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨a₃, h₃, l₃⟩ := inputsConform_iff.1 given.1.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨a₄, h₄, l₄⟩ := inputsConform_iff.1 given.1.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have same := (unchanged_holds (by simp [ha, h₁, h₂, h₃, h₄])).1 (given.1.2 ordersKept List.mem_cons_self)
  have p₁ := (same R1 (by simp) a a₁ ha h₁).symm
  have p₂ := (same R2 (by simp) a a₂ ha h₂).symm
  have p₃ := (same R3 (by simp) a a₃ ha h₃).symm
  have p₄ := (same R4 (by simp) a a₄ ha h₄).symm
  refine Closure.Steps.created (.constant ?_)
  refine Merge.append_step (T := "flowtract-fixture.mart.marks@0") (byStatus V1 R1) (fun t => ∀ x ∈ t, Marked a₁ x) (old := []) (by simp [Database.set])
    (fun ch s => byStatus_ok (m := "paid") (by simp [Database.set]) (by simpa [Database.set, R1] using h₁) fun r h => (l₁ r h).stored.typed) fun new t new₁ k₁ => .constant ?_
  refine Merge.append_step (T := "flowtract-fixture.mart.marks@2") (byStatus V2 R2) (fun t => ∀ x ∈ t, Marked a₂ x) (old := t) (by simp [Database.set])
    (fun ch s => byStatus_ok (m := "shipped") (by simp [Database.set]) (by simpa [Database.set, R2] using h₂) fun r h => (l₂ r h).stored.typed) fun new t new₂ k₂ => .constant ?_
  refine Merge.append_step (T := "flowtract-fixture.mart.marks@4") (byAmount V3 R3) (fun t => ∀ x ∈ t, Marked a₃ x) (old := t) (by simp [Database.set])
    (fun ch s => byAmount_ok (k := 10000) (by decide) (by decide) (by simp [Database.set]) (by simpa [Database.set, R3] using h₃) fun r h => (l₃ r h).stored.typed) fun new t new₃ k₃ => .constant ?_
  refine Merge.append_step (T := "flowtract-fixture.mart.marks@6") (byAmount V4 R4) (fun t => ∀ x ∈ t, Marked a₄ x) (old := t) (by simp [Database.set])
    (fun ch s => byAmount_ok (k := 50000) (by decide) (by decide) (by simp [Database.set]) (by simpa [Database.set, R4] using h₄) fun r h => (l₄ r h).stored.typed) fun new t new₄ k₄ => ?_
  refine ⟨t, rfl, fun a' ha' x hx => ?_⟩
  obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
  replace new₁ := fun x h => marked_perm p₁ (new₁ x h)
  replace new₂ := fun x h => marked_perm p₂ (new₂ x h)
  replace new₃ := fun x h => marked_perm p₃ (new₃ x h)
  replace new₄ := fun x h => marked_perm p₄ (new₄ x h)
  simp only [k₄.mem_iff, k₃.mem_iff, k₂.mem_iff, k₁.mem_iff, List.mem_append, List.not_mem_nil, false_or] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · exact new₁ x hx
  · exact new₂ x hx
  · exact new₃ x hx
  · exact new₄ x hx

theorem goals : program.runGoal [] [ordersKept] ∧ program.postGoal [] marksRight [ordersKept] := Program.goals_of_one goal
theorem marks_post : Goals.«S-01.marks-right».post := goals.2
theorem normalExecution_run : Goals.normalExecution := goals.1

theorem premises_sat : program.satShown [] [ordersKept] .empty := by
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide +kernel) nofun (by decide +kernel) fun a ha db empty => ?_⟩
  obtain rfl := List.mem_singleton.1 ha
  intro r _ x y hx hy; rw [empty _ x hx, empty _ y hy]

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "S-01.marks-right", proof := ``Shop.marks_post, used := [``Shop.ordersKept], witness := ``Shop.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success
      proof := ``Shop.normalExecution_run, used := [``Shop.ordersKept], witness := ``Shop.premises_sat } ]

end Shop
