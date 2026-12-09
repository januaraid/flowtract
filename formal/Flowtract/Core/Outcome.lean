/-!
# Flowtract.Core.Outcome

Execution outcomes, contracts and the two separate guarantees required by D04 / REQ-23:

* `PartialCorrect`: every *successful* outcome of an admissible input satisfies the
  postcondition (says nothing about failure or divergence).
* `TotalSuccess`: every admissible input has at least one successful outcome and no
  failing or diverging outcome.

Executions are a *relation* (`Semantics`) so that nondeterminism (REQ-32) is modelled as
several permitted outcomes for one input. A requirement must hold for **all** permitted
successful outcomes; one good outcome is not enough.

Status: definitions = abstract specification; theorems in this file = machine-checked.
-/

namespace Flowtract

/-- Result of one permitted execution. `failure` is an engine/runtime error (including
type-bound overflow); `divergence` is non-termination or absence of a result. -/
inductive Outcome (S : Type) where
  | success (s : S)
  | failure
  | divergence
  deriving DecidableEq, Repr

/-- Semantics as a relation from input to permitted outcomes. -/
abbrev Semantics (I S : Type) := I → Outcome S → Prop

/-- An approved contract. `admissible` = approved assumptions `A(D,C)`,
`post` = approved postcondition `P(D,C,O)`, `requireSuccess` = whether the approved
requirement additionally demands the success guarantee (D04). -/
structure Contract (I S : Type) where
  admissible : I → Prop
  post : I → S → Prop
  requireSuccess : Bool

variable {I S : Type}

def PartialCorrect (run : Semantics I S) (c : Contract I S) : Prop :=
  ∀ i s, c.admissible i → run i (.success s) → c.post i s

def TotalSuccess (run : Semantics I S) (c : Contract I S) : Prop :=
  ∀ i, c.admissible i →
    (∃ s, run i (.success s)) ∧ (∀ o, run i o → ∃ s, o = .success s)

def Correct (run : Semantics I S) (c : Contract I S) : Prop :=
  PartialCorrect run c ∧ (c.requireSuccess = true → TotalSuccess run c)

/-- Non-vacuity of the assumptions (REQ-25). Existence of a witness only; it does not
establish business adequacy of the assumptions. -/
def Satisfiable (c : Contract I S) : Prop :=
  ∃ i, c.admissible i

/-- Counterexample to partial correctness (REQ-11): an admissible input with a permitted
successful outcome that violates the postcondition. -/
def PostViolation (run : Semantics I S) (c : Contract I S) : Prop :=
  ∃ i s, c.admissible i ∧ run i (.success s) ∧ ¬ c.post i s

/-- Counterexample to the success guarantee: an admissible input that may fail, may
diverge, or has no successful outcome. -/
def SuccessViolation (run : Semantics I S) (c : Contract I S) : Prop :=
  ∃ i, c.admissible i ∧
    ((¬ ∃ s, run i (.success s)) ∨ run i .failure ∨ run i .divergence)

theorem partialCorrect_iff_no_postViolation (run : Semantics I S) (c : Contract I S) :
    PartialCorrect run c ↔ ¬ PostViolation run c := by
  constructor
  · intro h ⟨i, s, ha, hr, hn⟩
    exact hn (h i s ha hr)
  · intro h i s ha hr
    exact Classical.byContradiction fun hn => h ⟨i, s, ha, hr, hn⟩

theorem totalSuccess_iff_no_successViolation (run : Semantics I S) (c : Contract I S) :
    TotalSuccess run c ↔ ¬ SuccessViolation run c := by
  constructor
  · intro h ⟨i, ha, hv⟩
    obtain ⟨hex, hall⟩ := h i ha
    rcases hv with hno | hf | hd
    · exact hno hex
    · obtain ⟨s, hs⟩ := hall _ hf
      cases hs
    · obtain ⟨s, hs⟩ := hall _ hd
      cases hs
  · intro h i ha
    refine ⟨?_, ?_⟩
    · exact Classical.byContradiction fun hno => h ⟨i, ha, Or.inl hno⟩
    · intro o ho
      cases o with
      | success s => exact ⟨s, rfl⟩
      | failure => exact absurd ⟨i, ha, Or.inr (Or.inl ho)⟩ h
      | divergence => exact absurd ⟨i, ha, Or.inr (Or.inr ho)⟩ h

theorem correct_no_postViolation {run : Semantics I S} {c : Contract I S}
    (h : Correct run c) : ¬ PostViolation run c :=
  (partialCorrect_iff_no_postViolation run c).1 h.1

/-- Why `Satisfiable` is a separate obligation: with unsatisfiable assumptions every
pipeline is vacuously partially correct *and* totally successful. -/
theorem vacuous_of_unsatisfiable (run : Semantics I S) (c : Contract I S)
    (h : ¬ Satisfiable c) : PartialCorrect run c ∧ TotalSuccess run c := by
  refine ⟨fun i _ ha _ => absurd ⟨i, ha⟩ h, fun i ha => absurd ⟨i, ha⟩ h⟩

/-- Partial correctness says nothing about failures: a refutation of the success
guarantee is never a refutation of partial correctness. -/
theorem partialCorrect_of_noSuccess (run : Semantics I S) (c : Contract I S)
    (h : ∀ i s, ¬ run i (.success s)) : PartialCorrect run c :=
  fun i s _ hr => absurd hr (h i s)

/-- Assumption weakening: a proof under weaker assumptions (a subset of the approved
ones) is a proof under the approved assumptions. Justifies classifying a proof that uses
only approved assumptions as PROVED (`Flowtract.Verdict`). -/
theorem correct_of_stronger_assumptions {run : Semantics I S} {c c' : Contract I S}
    (hadm : ∀ i, c'.admissible i → c.admissible i) (hpost : c'.post = c.post)
    (hsucc : c'.requireSuccess = c.requireSuccess) (h : Correct run c) : Correct run c' := by
  refine ⟨fun i s ha hr => hpost ▸ h.1 i s (hadm i ha) hr, fun hs => ?_⟩
  have ht := h.2 (hsucc ▸ hs)
  exact fun i ha => ht i (hadm i ha)

end Flowtract
