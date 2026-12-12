import Flowtract.Core.Outcome

/-!
# Flowtract.Core.Examples

Concrete positive and negative examples for the core notions (first-task §3):
always-failing pipeline, nondeterministic bad outcome, contradictory assumptions.
All statements are machine-checked.
-/

namespace Flowtract.Core.Examples

open Flowtract

/-- Requirement used by the examples: output equals input. -/
def idContract (requireSuccess : Bool) : Contract Nat Nat :=
  { admissible := fun _ => True, post := fun i s => s = i, requireSuccess }

/-- Positive: the deterministic identity pipeline. -/
def identityRun : Semantics Nat Nat := fun i o => o = .success i

theorem identity_correct : Correct identityRun (idContract true) := by
  refine ⟨?_, fun _ => ?_⟩
  · intro i s _ h
    cases h
    rfl
  · intro i _
    refine ⟨⟨i, rfl⟩, ?_⟩
    intro o ho
    exact ⟨i, ho⟩

/-! ### Always-failing pipeline -/

def alwaysFail : Semantics Nat Nat := fun _ o => o = .failure

/-- Partial correctness holds (vacuously in the successful outcomes) ... -/
theorem alwaysFail_partial : PartialCorrect alwaysFail (idContract true) :=
  partialCorrect_of_noSuccess _ _ (fun _ _ h => by cases h)

/-- ... but the success guarantee is refuted, so `Correct` with `requireSuccess` fails. -/
theorem alwaysFail_not_total : ¬ TotalSuccess alwaysFail (idContract true) := by
  intro h
  obtain ⟨⟨s, hs⟩, _⟩ := h 0 trivial
  cases hs

theorem alwaysFail_successViolation : SuccessViolation alwaysFail (idContract true) :=
  ⟨0, trivial, Or.inr (Or.inl rfl)⟩

theorem alwaysFail_not_correct : ¬ Correct alwaysFail (idContract true) :=
  fun h => alwaysFail_not_total (h.2 rfl)

/-- With `requireSuccess = false` the same pipeline is `Correct`: the report must
therefore state separately that no success guarantee was given. -/
theorem alwaysFail_correct_without_success :
    Correct alwaysFail (idContract false) :=
  ⟨alwaysFail_partial, fun h => by cases h⟩

/-! ### Nondeterministic bad outcome -/

/-- Permits the correct result *and* a wrong one. -/
def nondetRun : Semantics Nat Nat := fun i o => o = .success i ∨ o = .success (i + 1)

theorem nondet_has_good_outcome : ∀ i, ∃ s, nondetRun i (.success s) ∧ s = i :=
  fun i => ⟨i, Or.inl rfl, rfl⟩

theorem nondet_not_partial : ¬ PartialCorrect nondetRun (idContract false) := by
  intro h
  have := h 0 1 trivial (Or.inr rfl)
  cases this

theorem nondet_postViolation : PostViolation nondetRun (idContract false) :=
  ⟨0, 1, trivial, Or.inr rfl, fun h => by cases h⟩

/-! ### Contradictory assumptions -/

def contradictory : Contract Nat Nat :=
  { admissible := fun i => i = 0 ∧ i = 1, post := fun _ _ => False, requireSuccess := true }

theorem contradictory_unsat : ¬ Satisfiable contradictory := by
  intro ⟨i, h0, h1⟩
  rw [h0] at h1
  cases h1

/-- Even a postcondition of `False` is "proved" vacuously: hence the verification must demand
satisfiability evidence. -/
theorem contradictory_vacuous (run : Semantics Nat Nat) : Correct run contradictory :=
  let h := vacuous_of_unsatisfiable run contradictory contradictory_unsat
  ⟨h.1, fun _ => h.2⟩

theorem idContract_satisfiable (b : Bool) : Satisfiable (idContract b) := ⟨0, trivial⟩

/-! ### Why an extra assumption that is not stated gives only CONDITIONAL -/

/-- Correct when the extra assumption `i > 0` is added ... -/
def zeroBug : Semantics Nat Nat := fun i o => o = .success (if i = 0 then 7 else i)

theorem zeroBug_correct_with_extra :
    Correct zeroBug ⟨fun i => i > 0, fun i s => s = i, false⟩ := by
  refine ⟨?_, fun h => by cases h⟩
  intro i s hi hr
  cases hr
  simp [Nat.ne_of_gt hi]

/-- ... but not under the stated (weaker) assumptions. -/
theorem zeroBug_not_correct_stated : ¬ Correct zeroBug (idContract false) := by
  intro h
  have := h.1 0 7 trivial rfl
  cases this

end Flowtract.Core.Examples
