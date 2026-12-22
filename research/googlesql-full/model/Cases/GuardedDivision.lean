import GModel.Typing

/-!
# P4. A division that must not fail

`SELECT IF(x = 0, 0, DIV(100, x)) FROM t` runs normally on every table. The same division
behind `WHERE x <> 0` does not in the model: nothing in the documentation says that the
SELECT list is not evaluated on a row the filter drops, so the model permits the failure.
-/

namespace Cases.GuardedDivision

open GModel

def isZero : Expr := .call .eq [.col 0, .lit (.int 0)]
def division : Expr := .call .div [.lit (.int 100), .col 0]

def guarded : Rel := .project [.ite isZero (.lit (.int 0)) division] (.table "t")
def filtered : Rel := .project [division] (.filter (.call .not [isZero]) (.table "t"))
def safe : Rel := .project [.safe .div [.lit (.int 100), .col 0]] (.table "t")

-- begin proof
theorem div_range (i : Int) : InInt64 ((100 : Int).tdiv i) := by
  have h : ((100 : Int).tdiv i).natAbs ≤ 100 := by
    rw [Int.natAbs_tdiv]; exact Nat.div_le_self _ _
  unfold InInt64 int64Min int64Max; omega

theorem guarded_runs (w : World) (db : Database) (t : Table) (hdb : db "t" = some t)
    (hs : ∀ r ∈ t, Val.hasTypes r [.int64] = true) :
    Verified w guarded db fun out => out.length = t.length := by
  refine Rel.verified (fun _ _ h h' => h.length_eq.symm.trans h') fun ch => ⟨?_, by simp [Rel.run, guarded, Rel.den, hdb, Den.project]⟩
  simp only [Rel.run, guarded, Rel.den, hdb, Den.project, List.nil_append, Den.reach_leaf, errsOnAll_nil]
  intro f hf r hr
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hf
  subst hf
  obtain ⟨v, rfl, hv⟩ : ∃ v, r = [v] ∧ v.hasType .int64 = true := by
    have := hs r hr
    rcases r with _ | ⟨a, _ | _⟩ <;> simp_all [Val.hasTypes]
  rcases int_cases hv with rfl | ⟨i, rfl, -⟩
  · rfl
  · by_cases h : i = 0
    · subst h; rfl
    · simp [isZero, division, Expr.den, Expr.denList, EDen.call, EDen.ofRes, EDen.pure, EDen.ite, Fn.app, cmp,
        strict2, eqV, h, Val.isBoolish, Val.isTrue, int64?, div_range i]
-- end proof

def w0 : World := ⟨0, fun _ _ => .error .raised⟩
def one (t : Table) : Database := fun n => if n = "t" then some t else none

/-- Counterexample to normal execution: the row `x = 0` is dropped, and may still fail. -/
theorem filtered_may_fail (post : Table → Prop) : ¬ Verified w0 filtered (one [[.int 0]]) post :=
  Rel.fails .id (by decide)

example : (filtered.run w0 .id (one [[.int 0], [.int 7], [.null]])).rows = [[.int 14]] := by decide
example : (filtered.run w0 .id (one [[.int 0], [.int 7], [.null]])).errs = [.divByZero] := by decide
example : (safe.run w0 .id (one [[.int 0], [.int (-7)], [.null]])).rows = [[.null], [.int (-14)], [.null]] := by decide
example : (safe.run w0 .id (one [[.int 0], [.int (-7)], [.null]])).errs = [] := by decide
/-- An unguarded division fails for certain: there is no successful run. -/
example : ((Rel.project [division] (.table "t")).run w0 .id (one [[.int 0]])).ok = false := by decide

end Cases.GuardedDivision
