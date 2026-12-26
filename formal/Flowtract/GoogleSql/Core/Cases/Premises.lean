import Flowtract.GoogleSql.Core.Established

/-!
# Flowtract.GoogleSql.Core.Cases.Premises — what `Closure.Goal` alone would let through

* Arrays: NULL is an element inside a statement and an error in its result; a NULL array is
  stored as an empty one.
* Contracts that nothing satisfies, or two that contradict one another, make a goal true and
  are never an established verification.
* A plan without a type (grouping FLOAT64, MIN and MAX of FLOAT64, comparing arrays) is never
  established.
-/

namespace Flowtract.GoogleSql.Core.Cases.Premises

def i (n : Int) : Value := .int n
def E : RunWorld := ⟨fun _ => .ofDay 0 (by decide), .plain, fun _ _ _ => .error .external, fun _ => .plain⟩
def db (t : Table) : Database := fun n => if n = "t" then some t else none
def run (nodes : Closure) (t : Table) : Core.Run := Closure.run E nodes "out" (fun _ => {}) (db t)

/-! ## Arrays in results -/

/-- `SELECT ARRAY_AGG(x) FROM t`. -/
def collect : Rel := .agg [] [⟨.arrayAgg, [.col 0]⟩] (.scan "t")
def ints : SqlType := .array .int64
def len (e : Expr) : Expr := .call .arrayLength [e]

/-- A NULL element fails the statement, as a table and as a view. -/
example : Err.nullElement ∈ (run [("out", .table collect [ints])] [[i 1], [none]]).errs ∧
    Err.nullElement ∈ (run [("out", .view collect [ints])] [[i 1], [none]]).errs ∧
    (run [("out", .table collect [ints])] [[i 1], [i 2]]).errs = [] := by decide
/-- Also inside a STRUCT, and when an upstream table is written. -/
def pair : SqlType := .struct [("a", ints)]
example : Err.nullElement ∈ (run [("out", .table (.values [pair] [[some (.struct [some (.arr [i 1, none])])]]) [pair])] []).errs ∧
    Err.nullElement ∈ (run [("a", .table collect [ints]), ("out", .table (.project [len (.col 0)] (.scan "a")) [.int64])]
      [[i 1], [none]]).errs := by decide
/-- Inside one statement it is a value like any other: `ARRAY_LENGTH` counts it. -/
example : (run [("out", .table (.project [len (.col 0)] collect) [.int64])] [[i 1], [none]]).rows = [[i 2]] ∧
    (run [("out", .table (.project [len (.col 0)] collect) [.int64])] [[i 1], [none]]).errs = [] ∧
    (run [("a", .view collect [ints]), ("out", .table (.project [len (.col 0)] (.scan "a")) [.int64])]
      [[i 1], [none]]).rows = [[i 2]] := by decide
/-- A NULL array is NULL inside a statement and empty once it is stored, also in a STRUCT. -/
def seen : Rel := .project [.call .isNull [.col 0], len (.col 0)] (.scan "a")
def structNull : Rel := .values [pair] [[some (.struct [none])]]
example : (run [("a", .table collect [ints]), ("out", .table seen [.bool, .int64])] []).rows = [[Value.bool false, i 0]] ∧
    (run [("a", .view collect [ints]), ("out", .table seen [.bool, .int64])] []).rows = [[Value.bool true, none]] ∧
    (run [("a", .table structNull [pair]), ("out", .table (.project [.call .isNull [.col 0], .call .isNull [.call (.field 0) [.col 0]],
      len (.call (.field 0) [.col 0])] (.scan "a")) [.bool, .bool, .int64])] []).rows = [[Value.bool false, Value.bool false, i 0]] := by decide

/-- **`ARRAY_AGG` over a column that may be NULL is refuted.** -/
theorem collect_refuted (post : RunWorld → Database → Table → Prop) :
    ¬ Closure.Goal { tables := fun n => if n = "t" then some [.int64] else none } (fun _ => []) [("out", .table collect [ints])]
      "out" (fun _ _ => True) post :=
  Closure.Goal.refuted E (db [[none]]) (fun _ => {}) (fun _ _ h => by cases h)
    (fun n ts h => by
      simp only at h
      split at h <;> cases h
      rename_i e; subst e
      exact ⟨_, rfl, by decide⟩)
    (fun _ _ _ _ h => nomatch h) trivial (by decide) (.inl (by decide))

/-! ## Contracts -/

def f : Callee := { fn := "ds.udf" }
/-- No result is allowed, and no failure. -/
def impossible : Contract := { callee := f, form := .scalar [.int64] .int64, allows := fun _ _ => False, fails := Clause.never }
def one : Closure := [("out", .table (.values [.int64] [[i 1]]) [.int64])]
def impossibleD : Decls := { tables := fun _ => none, contracts := [impossible] }

theorem typedOne : impossible.TypedArgs ⟨[], [[i 1]]⟩ := by
  refine ⟨trivial, fun r hr => ?_, fun _ => rfl⟩
  rw [List.mem_singleton.1 hr]
  show Row.Typed [i 1] [.int64]
  decide

/-- The goal holds for every statement … -/
theorem impossible_goal (post : RunWorld → Database → Table → Prop) :
    Closure.Goal impossibleD (fun _ => []) one "out" (fun _ _ => True) post := by
  intro E db hE
  have h := (hE "out" impossible List.mem_cons_self).permits (.top "x") _ typedOne
  unfold Contract.Permits at h
  split at h
  · exact h.2.elim
  · exact h.2.elim

/-- 題名: どの結果も失敗も許さない契約があると、その相手を呼ばなくても検証は成立しない

… and no verification is established. -/
theorem impossible_not_established {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop} :
    ¬ Closure.Established impossibleD (fun _ => []) one "out" assume post := fun h => by
  obtain ⟨E, _, _, hE, -⟩ := h.witness
  have h := (hE "out" impossible List.mem_cons_self).permits (.top "x") _ typedOne
  unfold Contract.Permits at h
  split at h
  · exact h.2.elim
  · exact h.2.elim

/-- 題名: 同じ相手に契約を 2 つ宣言すると、検証は成立しない

Two contracts for one callee are never declared soundly, whatever they say. -/
theorem two_not_established {c c' : Contract} (h : c.callee = c'.callee) {tables : String → Option (List SqlType)}
    {required : String → List Nat} {nodes : Closure} {target : String}
    {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop} :
    ¬ Closure.Established { tables := tables, contracts := [c, c'] } required nodes target assume post := fun e => by
  have := e.distinct
  simp [h] at this

/-! ## Types -/

def floats : Decls := { tables := fun n => if n = "t" then some [.float64] else if n = "a" then some [ints] else none }
def ill (q : Rel) : Prop := q.type? floats [] = none
instance (q : Rel) : Decidable (ill q) := inferInstanceAs (Decidable (_ = _))

/-- GROUP BY, DISTINCT, MIN and MAX of FLOAT64 (`0` and `-0`, NaN), `=` of arrays. -/
example : ill (.agg [.col 0] [⟨.countStar, []⟩] (.scan "t")) ∧ ill (.distinct (.scan "t")) ∧
    ill (.agg [] [⟨.max, [.col 0]⟩] (.scan "t")) ∧ ill (.agg [] [⟨.min, [.col 0]⟩] (.scan "t")) ∧
    ill (.project [.call .eq [.col 0, .col 0]] (.scan "a")) := by decide
/-- So no such pipeline is established. -/
example (cols : List SqlType) {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop} :
    ¬ Closure.Established floats (fun _ => []) [("out", .table (.agg [] [⟨.max, [.col 0]⟩] (.scan "t")) cols)] "out" assume post :=
  fun h => by
    have := h.typed.types
    simp only [Closure.typed, Bool.and_eq_true, decide_eq_true_eq] at this
    exact absurd (this.1.1.symm.trans (by decide : _ = none)) (by simp)

/-! ## A table the pipeline writes is no input -/

/-- `out` reads `a` before `a` is written, and `a` is declared as an input besides. -/
def forward : Closure := [("out", .table (.scan "a") [.int64]), ("a", .table (.values [.int64] [[some (.int (-1))]]) [.int64])]
def inputA : Decls := { tables := fun n => if n = "a" then some [.int64] else none }

/-- **Whatever a premise says about `a`, no verification is established** — neither with `a` declared
as an input, nor without: then `out` reads a table that is not there yet. -/
example (required : String → List Nat) {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop} :
    ¬ Closure.Established inputA required forward "out" assume post ∧
    ¬ Closure.Established { tables := fun _ => none } required forward "out" assume post :=
  ⟨fun h => absurd h.typed (by decide), fun h => absurd h.typed (by decide)⟩
/-- A node that reads itself. -/
example : ¬ Closure.WellTyped inputA [("a", .table (.scan "a") [.int64])] ∧
    ¬ Closure.WellTyped { tables := fun _ => none } [("a", .table (.scan "a") [.int64])] := by decide
/-- An array of arrays is no type of a column. -/
example : ¬ Closure.WellTyped { tables := fun _ => some [.array .int64] }
    [("b", .table (.agg [] [⟨.arrayAgg, [.col 0]⟩] (.scan "t")) [.array (.array .int64)])] := by decide

end Flowtract.GoogleSql.Core.Cases.Premises
