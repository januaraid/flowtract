import Flowtract.Sql.Lowering

/-!
# Flowtract.Sql.Examples

Concrete, kernel-checked examples of NULL / three-valued logic, bag semantics, INT64
overflow, evaluation-order nondeterminism, fail-closed lowering, and a counterexample
showing that a typical NULL-incorrect lowering is *not* sound.
-/

namespace Flowtract.Sql.Examples

open Flowtract Flowtract.Sql Flowtract.Sql.IR

/-- Opaque functions always fail in these examples (any choice would do). -/
def noFn : FnSem := fun _ _ => .error .unformalized

def nullRow : Row := [none]
def oneRow : Row := [some 1]

def db1 : Database := fun t => if t = "t" then some [nullRow, oneRow, oneRow] else none

def q (c : Cond) : Query := { source := "t", select := [.col 0], filter := c }

/-! ### NULL and three-valued logic -/

/-- `x = NULL` is UNKNOWN for every row, so no row is returned. -/
example : (q (.eq (.col 0) (.lit none))).runStrict noFn db1 = .ok [] := rfl

/-- `NOT (x = NULL)` is also UNKNOWN: no row is returned. -/
example : (q (.not (.eq (.col 0) (.lit none)))).runStrict noFn db1 = .ok [] := rfl

/-- `x IS NULL` selects exactly the NULL row. -/
example : (q (.isNull (.col 0))).runStrict noFn db1 = .ok [[none]] := rfl

/-- `x = 1` drops the NULL row (UNKNOWN), keeps both duplicates (bag semantics). -/
example : (q (.eq (.col 0) (.lit (some 1)))).runStrict noFn db1 =
    .ok [[some 1], [some 1]] := rfl

/-! ### Bag semantics: order is not observable, multiplicity is -/

theorem all_strict : (q (.const .T)).runStrict noFn db1 = .ok [[none], [some 1], [some 1]] := rfl
theorem all_lenient : (q (.const .T)).runLenient noFn db1 = .ok [[none], [some 1], [some 1]] := rfl

theorem bag_any_order :
    srcSem noFn (q (.const .T)) db1 (.success [[some 1], [none], [some 1]]) := by
  refine Or.inl ⟨[[none], [some 1], [some 1]], _, rfl, Or.inl all_strict, ?_⟩
  exact List.Perm.swap _ _ _

theorem bag_multiplicity_matters :
    ¬ srcSem noFn (q (.const .T)) db1 (.success [[none], [some 1]]) := by
  intro h
  rcases h with ⟨t₀, t, ho, hr, hp⟩ | ⟨ho, _⟩
  · cases ho
    rcases hr with hr | hr <;> (first | rw [all_strict] at hr | rw [all_lenient] at hr) <;>
      cases hr <;>
    exact absurd hp.length_eq (by decide)
  · cases ho

/-! ### INT64 overflow is a failure, not wrap-around -/

def dbMax : Database := fun t => if t = "t" then some [[some int64Max]] else none

def overflowQ : Query :=
  { source := "t", select := [.add (.col 0) (.lit (some 1))], filter := .const .T }

theorem overflow_fails : srcSem noFn overflowQ dbMax .failure :=
  Or.inr ⟨rfl, ⟨[some int64Max], List.mem_singleton.2 rfl, Or.inr
    ⟨_, List.mem_singleton.2 rfl, by decide⟩⟩⟩

theorem overflow_strict : overflowQ.runStrict noFn dbMax = .error .overflow := rfl
theorem overflow_lenient : overflowQ.runLenient noFn dbMax = .error .overflow := rfl

theorem overflow_no_success (t : Table) : ¬ srcSem noFn overflowQ dbMax (.success t) := by
  intro h
  rcases h with ⟨t₀, t', ho, hr, _⟩ | ⟨ho, _⟩
  · rcases hr with hr | hr <;>
      (first | rw [overflow_strict] at hr | rw [overflow_lenient] at hr) <;> cases hr
  · cases ho

/-! ### Evaluation order: `FALSE AND <error>` may succeed or fail -/

def errCond : Cond := .eq (.add (.col 0) (.lit (some 1))) (.lit (some 0))

def shortQ : Query := { source := "t", select := [.col 0], filter := .and (.const .F) errCond }

theorem short_lenient : shortQ.runLenient noFn dbMax = .ok [] := rfl
theorem short_strict : shortQ.runStrict noFn dbMax = .error .overflow := rfl

theorem short_may_succeed : srcSem noFn shortQ dbMax (.success []) :=
  Or.inl ⟨[], [], rfl, Or.inr short_lenient, List.Perm.refl _⟩

theorem short_may_fail : srcSem noFn shortQ dbMax .failure :=
  Or.inr ⟨rfl, ⟨[some int64Max], List.mem_singleton.2 rfl, Or.inl (by decide)⟩⟩

/-! ### Fail-closed lowering -/

/-- An unformalized function is rejected (→ UNSUPPORTED), never approximated. -/
example : lowerQ ({ source := "t", select := [.fn "SAFE_DIVIDE" (.col 0)], filter := .const .T } : Query) = none := by
  decide

/-- A supported query lowers. -/
example : (lowerQ (q (.isNull (.col 0)))).isSome = true := by decide

/-- I-04: order-dependent queries (ORDER BY / LIMIT) are UNSUPPORTED. -/
example : lowerQ { q (.const .T) with orderBy := [.col 0] } = none := by decide
example : lowerQ { q (.const .T) with limit := some 1 } = none := by decide

/-! ### A NULL-incorrect lowering is refuted -/

/-- Common bug: translating `x IS NULL` into `x = NULL`. -/
def badLowerC : Cond → Option IPred
  | .isNull a => (lowerE a).map fun x => .cmp .eq x (.const none)
  | c => lowerC c

def badLowerQ (q : Query) : Option Plan :=
  match badLowerC q.filter, lowerL q.select with
  | some p, some es => some { table := q.source, pred := p, proj := es }
  | _, _ => none

theorem badLower_unsound : ¬ LoweringSound badLowerQ (srcSem noFn) irSem := by
  intro h
  have hl : badLowerQ (q (.isNull (.col 0))) =
      some { table := "t", pred := .cmp .eq (.ref 0) (.const none), proj := [.ref 0] } := by
    decide
  have hsrc : srcSem noFn (q (.isNull (.col 0))) db1 (.success [[none]]) :=
    Or.inl ⟨[[none]], _, rfl, Or.inl rfl, List.Perm.refl _⟩
  have bs : Plan.runStrict db1
      { table := "t", pred := .cmp .eq (.ref 0) (.const none), proj := [.ref 0] } = some [] := rfl
  have bl : Plan.runLenient db1
      { table := "t", pred := .cmp .eq (.ref 0) (.const none), proj := [.ref 0] } = some [] := rfl
  have hir := (h _ _ hl db1 _).1 hsrc
  rcases hir with ⟨t₀, t, ho, hr, hp⟩ | ⟨ho, _⟩
  · cases ho
    rcases hr with hr | hr <;> (first | rw [bs] at hr | rw [bl] at hr) <;> cases hr <;>
    exact absurd hp.length_eq (by decide)
  · cases ho

end Flowtract.Sql.Examples
