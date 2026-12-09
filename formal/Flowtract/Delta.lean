import Flowtract.Core.Outcome

/-!
# Flowtract.Delta — full / delta / equivalence verification (REQ-35 – REQ-41)

Preservation is defined on the *same admissible input domain* as equality of the sets of
**observed** permitted outcomes, where an approved observation projection maps each
version's output to a common observation type. Failure and divergence are observed as
such, so a version that may fail where the other succeeds is not equivalent.
Inclusion (`Refines`) is a strictly weaker, separately reported guarantee.

Preservation is *not* correctness: a baseline bug is preserved (`baseline_bug`).
-/

namespace Flowtract

def Outcome.map {S O : Type} (f : S → O) : Outcome S → Outcome O
  | .success s => .success (f s)
  | .failure => .failure
  | .divergence => .divergence

variable {I S₁ S₂ O : Type}

def Observed {S : Type} (run : Semantics I S) (obs : S → O) (i : I) (o : Outcome O) : Prop :=
  ∃ o', run i o' ∧ o'.map obs = o

/-- REQ-38: behaviour preserved within the approved observation scope. -/
def Preserves (adm : I → Prop) (oldRun : Semantics I S₁) (obsOld : S₁ → O)
    (newRun : Semantics I S₂) (obsNew : S₂ → O) : Prop :=
  ∀ i, adm i → ∀ o, Observed oldRun obsOld i o ↔ Observed newRun obsNew i o

/-- Weaker guarantee: every new observed outcome was an old one. Must be approved and
reported separately. -/
def Refines (adm : I → Prop) (oldRun : Semantics I S₁) (obsOld : S₁ → O)
    (newRun : Semantics I S₂) (obsNew : S₂ → O) : Prop :=
  ∀ i, adm i → ∀ o, Observed newRun obsNew i o → Observed oldRun obsOld i o

theorem Preserves.refines {adm : I → Prop} {oldRun : Semantics I S₁} {obsOld : S₁ → O}
    {newRun : Semantics I S₂} {obsNew : S₂ → O}
    (h : Preserves adm oldRun obsOld newRun obsNew) :
    Refines adm oldRun obsOld newRun obsNew :=
  fun i ha o hn => (h i ha o).2 hn

/-- Observation-level properties of the old version transfer to the new version. -/
theorem preserves_transfer_partial {adm : I → Prop} {oldRun : Semantics I S₁}
    {obsOld : S₁ → O} {newRun : Semantics I S₂} {obsNew : S₂ → O}
    (h : Preserves adm oldRun obsOld newRun obsNew) (P : I → O → Prop) (b : Bool)
    (hold : PartialCorrect oldRun ⟨adm, fun i s => P i (obsOld s), b⟩) :
    PartialCorrect newRun ⟨adm, fun i s => P i (obsNew s), b⟩ := by
  intro i s ha hr
  obtain ⟨o', ho', hm⟩ := (h i ha (.success (obsNew s))).2 ⟨_, hr, rfl⟩
  cases o' with
  | success s' =>
    simp only [Outcome.map, Outcome.success.injEq] at hm
    show P i (obsNew s)
    rw [← hm]
    exact hold i s' ha ho'
  | failure => cases hm
  | divergence => cases hm

theorem preserves_transfer_total {adm : I → Prop} {oldRun : Semantics I S₁}
    {obsOld : S₁ → O} {newRun : Semantics I S₂} {obsNew : S₂ → O}
    (h : Preserves adm oldRun obsOld newRun obsNew) (post : I → S₁ → Prop)
    (post' : I → S₂ → Prop) (b : Bool)
    (hold : TotalSuccess oldRun ⟨adm, post, b⟩) :
    TotalSuccess newRun ⟨adm, post', b⟩ := by
  intro i ha
  obtain ⟨⟨s, hs⟩, hall⟩ := hold i ha
  refine ⟨?_, ?_⟩
  · obtain ⟨o', ho', hm⟩ := (h i ha (.success (obsOld s))).1 ⟨_, hs, rfl⟩
    cases o' with
    | success s' => exact ⟨s', ho'⟩
    | failure => cases hm
    | divergence => cases hm
  · intro o ho
    cases o with
    | success s' => exact ⟨s', rfl⟩
    | failure =>
      obtain ⟨o', ho', hm⟩ := (h i ha .failure).2 ⟨_, ho, rfl⟩
      obtain ⟨s', rfl⟩ := hall o' ho'
      cases hm
    | divergence =>
      obtain ⟨o', ho', hm⟩ := (h i ha .divergence).2 ⟨_, ho, rfl⟩
      obtain ⟨s', rfl⟩ := hall o' ho'
      cases hm

/-! ### Mode guarantees (REQ-35, REQ-40, REQ-41) -/

/-- Full: every active required proposition holds for the new version. -/
def FullGuarantee {S : Type} (newRun : Semantics I S) (props : List (Contract I S)) : Prop :=
  ∀ c ∈ props, Correct newRun c

/-- Delta: added/changed propositions hold *and* behaviour is preserved in scope.
Reported as two separate results. -/
def DeltaGuarantee (newRun : Semantics I S₂) (deltaProps : List (Contract I S₂))
    (adm : I → Prop) (oldRun : Semantics I S₁) (obsOld : S₁ → O) (obsNew : S₂ → O) : Prop :=
  (∀ c ∈ deltaProps, Correct newRun c) ∧ Preserves adm oldRun obsOld newRun obsNew

def EquivalenceGuarantee (adm : I → Prop) (oldRun : Semantics I S₁) (obsOld : S₁ → O)
    (newRun : Semantics I S₂) (obsNew : S₂ → O) : Prop :=
  Preserves adm oldRun obsOld newRun obsNew

/-! ### Examples -/

/-- Outputs are pairs (amount, label). -/
def oldPair : Semantics Nat (Nat × Nat) := fun i o => o = .success (i, 0)
def newPair : Semantics Nat (Nat × Nat) := fun i o => o = .success (i, 1)

/-- Intentional change: the label column is excluded from the approved scope (REQ-39),
so behaviour is preserved on the projection `Prod.fst` ... -/
theorem intentional_change_preserved :
    Preserves (fun _ => True) oldPair Prod.fst newPair Prod.fst := by
  intro i _ o
  constructor <;> rintro ⟨o', ho', rfl⟩ <;> cases ho' <;> exact ⟨_, rfl, rfl⟩

/-- ... but not under the full observation: exclusions must be explicit. -/
theorem intentional_change_not_full :
    ¬ Preserves (fun _ => True) oldPair id newPair id := by
  intro h
  obtain ⟨o', ho', hm⟩ := (h 0 trivial (.success (0, 0))).1 ⟨_, rfl, rfl⟩
  cases ho'
  simp [Outcome.map] at hm

/-- Baseline bug: the old version computes `i + 1` instead of the required `i`.
A refactoring that keeps the bug is preserved, yet violates the requirement:
preservation is not correctness (v0.4: 既存の不具合を正しいとみなさない). -/
def buggy : Semantics Nat Nat := fun i o => o = .success (i + 1)

theorem baseline_bug :
    Preserves (fun _ => True) buggy id buggy id ∧
    ¬ PartialCorrect buggy ⟨fun _ => True, fun i s => s = i, false⟩ := by
  refine ⟨fun _ _ _ => Iff.rfl, ?_⟩
  intro h
  have := h 0 1 trivial rfl
  cases this

/-- Delta verification passes for an unrelated added proposition while the full
requirement fails: delta and full guarantees must be reported distinctly (REQ-41). -/
theorem delta_not_full :
    DeltaGuarantee buggy [⟨fun _ => True, fun i s => s > i, false⟩]
      (fun _ => True) buggy id id ∧
    ¬ FullGuarantee buggy [⟨fun _ => True, fun i s => s = i, false⟩] := by
  refine ⟨⟨?_, fun _ _ _ => Iff.rfl⟩, ?_⟩
  · intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    refine ⟨?_, fun h => by cases h⟩
    intro i s _ hr
    cases hr
    exact Nat.lt_succ_self i
  · intro h
    have := (h _ (List.mem_singleton.2 rfl)).1 0 1 trivial rfl
    cases this

def idRun : Semantics Nat Nat := fun i o => o = .success i

/-- One-sided failure: the new version may fail where the old one succeeds. -/
def mayFail : Semantics Nat Nat := fun i o => o = .success i ∨ o = .failure

theorem one_sided_failure_not_preserved :
    ¬ Preserves (fun _ => True) idRun id mayFail id := by
  intro h
  obtain ⟨o', ho', hm⟩ := (h 0 trivial .failure).2 ⟨_, Or.inr rfl, rfl⟩
  cases ho'
  cases hm

/-- Weak inclusion holds where equivalence does not (fewer outcomes in the new version). -/
def twoOutcomes : Semantics Nat Nat := fun i o => o = .success i ∨ o = .success (i + 1)

theorem refines_not_preserves :
    Refines (fun _ => True) twoOutcomes id idRun id ∧
    ¬ Preserves (fun _ => True) twoOutcomes id idRun id := by
  refine ⟨?_, ?_⟩
  · rintro i _ o ⟨o', ho', rfl⟩
    cases ho'
    exact ⟨_, Or.inl rfl, rfl⟩
  · intro h
    obtain ⟨o', ho', hm⟩ := (h 0 trivial (.success 1)).1 ⟨_, Or.inr rfl, rfl⟩
    cases ho'
    simp [Outcome.map] at hm

end Flowtract
