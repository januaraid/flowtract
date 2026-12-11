import Flowtract.Core.Outcome

/-!
# Flowtract.Delta — full / delta / equivalence verification (REQ-35 – REQ-41)

Preservation is defined on the *same admissible input domain* as equality of the sets of
**observed** permitted outcomes, where a stated observation projection maps each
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

/-- REQ-38: behaviour preserved within the stated observation scope.

意味: 旧い版と新しい版で「振る舞いが保たれている」ということ。認められた入力（`adm`）のどれに
ついても、観測範囲を通して見た実行結果の集まり（成功時の観測値、失敗、終わらない、のそれぞれ）
が、旧い版（`oldRun` を `obsOld` で観測）と新しい版（`newRun` を `obsNew` で観測）でちょうど
一致する。片方だけが失敗しうる場合は保たれていない。正しさとは別で、旧い版の不具合もそのまま
保たれる。

例: リファクタリングの前後で、label 列を観測範囲から除けば、sales_daily の残りの列の内容は
どの入力でも同じになる。 -/
def Preserves (adm : I → Prop) (oldRun : Semantics I S₁) (obsOld : S₁ → O)
    (newRun : Semantics I S₂) (obsNew : S₂ → O) : Prop :=
  ∀ i, adm i → ∀ o, Observed oldRun obsOld i o ↔ Observed newRun obsNew i o

/-- Weaker guarantee: every new observed outcome was an old one. Must be stated and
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

/-! ### Transfer to the real engine (RV-05, Q-04)

Requirement proofs transfer from a model to the engine under *conformance*
(engine outcomes ⊆ model outcomes, `TrustBoundary.endToEnd_partial`). Equivalence does
**not**: two over-approximating models may agree while the engines differ
(`overapprox_equiv_not_real`). Equivalence transfers under *exactness* of both versions
(`preserves_real_of_exact`); under conformance alone only the weaker statement
"every new engine outcome is permitted by the old model" holds
(`refines_model_of_conformance`). -/

/-- Engine outcomes coincide with the model outcomes. -/
def EngineExact {S : Type} (real model : Semantics I S) : Prop := ∀ i o, real i o ↔ model i o

theorem preserves_real_of_exact {adm : I → Prop}
    {mOld rOld : Semantics I S₁} {obsOld : S₁ → O} {mNew rNew : Semantics I S₂} {obsNew : S₂ → O}
    (h : Preserves adm mOld obsOld mNew obsNew)
    (eOld : EngineExact rOld mOld) (eNew : EngineExact rNew mNew) :
    Preserves adm rOld obsOld rNew obsNew := by
  intro i ha o
  constructor
  · rintro ⟨o', ho', hm⟩
    obtain ⟨o'', ho'', hm'⟩ := (h i ha o).1 ⟨o', (eOld i o').1 ho', hm⟩
    exact ⟨o'', (eNew i o'').2 ho'', hm'⟩
  · rintro ⟨o', ho', hm⟩
    obtain ⟨o'', ho'', hm'⟩ := (h i ha o).2 ⟨o', (eNew i o').1 ho', hm⟩
    exact ⟨o'', (eOld i o'').2 ho'', hm'⟩

theorem refines_model_of_conformance {adm : I → Prop}
    {mOld : Semantics I S₁} {obsOld : S₁ → O} {mNew rNew : Semantics I S₂} {obsNew : S₂ → O}
    (h : Preserves adm mOld obsOld mNew obsNew) (cNew : ∀ i o, rNew i o → mNew i o) :
    Refines adm mOld obsOld rNew obsNew := by
  rintro i ha o ⟨o', ho', hm⟩
  exact (h i ha o).2 ⟨o', cNew i o' ho', hm⟩

/-- Both models permit 0 and 1; the old engine always returns 0, the new one 1. -/
def overModel : Semantics Nat Nat := fun _ o => o = .success 0 ∨ o = .success 1
def engineOld : Semantics Nat Nat := fun _ o => o = .success 0
def engineNew : Semantics Nat Nat := fun _ o => o = .success 1

theorem overapprox_equiv_not_real :
    Preserves (fun _ => True) overModel id overModel id ∧
    (∀ i o, engineOld i o → overModel i o) ∧ (∀ i o, engineNew i o → overModel i o) ∧
    ¬ Preserves (fun _ => True) engineOld id engineNew id ∧
    ¬ EngineExact engineOld overModel := by
  refine ⟨fun _ _ _ => Iff.rfl, fun _ _ h => Or.inl h, fun _ _ h => Or.inr h, ?_, ?_⟩
  · intro h
    obtain ⟨o', ho', hm⟩ := (h 0 trivial (.success 0)).1 ⟨_, rfl, rfl⟩
    cases ho'
    simp [Outcome.map] at hm
  · intro h
    have := (h 0 (.success 1)).2 (Or.inr rfl)
    cases this

/-! ### Observational exactness from conformance (N-03)

For equivalence only the *observed* outcomes matter. If the model is deterministic up to
the observation, observational exactness follows from conformance and liveness alone —
the same obligations already needed for requirement proofs — so no extra exactness
assumption is needed for such fragments (`obsExact_of_conformance`). -/

def ObsExact {S : Type} (adm : I → Prop) (real model : Semantics I S) (obs : S → O) : Prop :=
  ∀ i, adm i → ∀ o, Observed real obs i o ↔ Observed model obs i o

theorem obsExact_of_conformance {S : Type} {adm : I → Prop} {real model : Semantics I S}
    {obs : S → O} (hconf : ∀ i o, real i o → model i o) (hlive : ∀ i, adm i → ∃ o, real i o)
    (hdet : ∀ i, adm i → ∀ o o', model i o → model i o' → o.map obs = o'.map obs) :
    ObsExact adm real model obs := by
  intro i ha o
  constructor
  · rintro ⟨o', ho', hm⟩
    exact ⟨o', hconf i o' ho', hm⟩
  · rintro ⟨o', ho', hm⟩
    obtain ⟨o'', ho''⟩ := hlive i ha
    exact ⟨o'', ho'', (hdet i ha o'' o' (hconf i o'' ho'') ho').trans hm⟩

theorem preserves_real_of_obsExact {adm : I → Prop}
    {mOld rOld : Semantics I S₁} {obsOld : S₁ → O} {mNew rNew : Semantics I S₂} {obsNew : S₂ → O}
    (h : Preserves adm mOld obsOld mNew obsNew)
    (eOld : ObsExact adm rOld mOld obsOld) (eNew : ObsExact adm rNew mNew obsNew) :
    Preserves adm rOld obsOld rNew obsNew := by
  intro i ha o
  rw [eOld i ha o, eNew i ha o]
  exact h i ha o

theorem obsExact_of_exact {S : Type} {adm : I → Prop} {real model : Semantics I S}
    {obs : S → O} (h : EngineExact real model) : ObsExact adm real model obs := by
  intro i _ o
  constructor
  · rintro ⟨o', ho', hm⟩
    exact ⟨o', (h i o').1 ho', hm⟩
  · rintro ⟨o', ho', hm⟩
    exact ⟨o', (h i o').2 ho', hm⟩

/-! ### Existing requirements under delta verification (RV-16)

An unchanged requirement `post` with assumptions `adm'` carries over from the baseline to
the new version only if (1) it was established for the baseline, (2) its admissible
inputs are admissible for preservation (`adm' ⊆ adm`), and (3) it depends only on what is
observed (`post` respects `obs`). Without (1) the baseline may be wrong (no baseline bug
is accepted as correct); without (2) or (3) preservation says nothing about it. -/

theorem preserves_transfer_restrict_partial {S O : Type} {adm adm' : I → Prop}
    (hsub : ∀ i, adm' i → adm i) {old new : Semantics I S} {obs : S → O}
    (h : Preserves adm old obs new obs) (post : I → S → Prop)
    (hresp : ∀ i s s', obs s = obs s' → post i s → post i s') (b : Bool)
    (hold : PartialCorrect old ⟨adm', post, b⟩) : PartialCorrect new ⟨adm', post, b⟩ := by
  intro i s ha hr
  obtain ⟨o', ho', hm⟩ := (h i (hsub i ha) (.success (obs s))).2 ⟨_, hr, rfl⟩
  cases o' with
  | success s' =>
    simp only [Outcome.map, Outcome.success.injEq] at hm
    exact hresp i s' s hm (hold i s' ha ho')
  | failure => cases hm
  | divergence => cases hm

theorem preserves_transfer_restrict_total {S O : Type} {adm adm' : I → Prop}
    (hsub : ∀ i, adm' i → adm i) {old new : Semantics I S} {obs : S → O}
    (h : Preserves adm old obs new obs) (post post' : I → S → Prop) (b b' : Bool)
    (hold : TotalSuccess old ⟨adm', post, b⟩) : TotalSuccess new ⟨adm', post', b'⟩ := by
  intro i ha
  obtain ⟨⟨s, hs⟩, hall⟩ := hold i ha
  have hp := h i (hsub i ha)
  refine ⟨?_, ?_⟩
  · obtain ⟨o', ho', hm⟩ := (hp (.success (obs s))).1 ⟨_, hs, rfl⟩
    cases o' with
    | success s' => exact ⟨s', ho'⟩
    | failure => cases hm
    | divergence => cases hm
  · intro o ho
    cases o with
    | success s' => exact ⟨s', rfl⟩
    | failure =>
      obtain ⟨o', ho', hm⟩ := (hp .failure).2 ⟨_, ho, rfl⟩
      obtain ⟨s', rfl⟩ := hall o' ho'
      cases hm
    | divergence =>
      obtain ⟨o', ho', hm⟩ := (hp .divergence).2 ⟨_, ho, rfl⟩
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

/-- Intentional change: the label column is excluded from the stated scope (REQ-39),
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

/-- Without a baseline proof, preservation never yields the existing requirement: the
preserved behaviour may be a baseline bug. -/
theorem preservation_without_baseline_proof :
    Preserves (fun _ => True) buggy id buggy id ∧
    ¬ PartialCorrect buggy ⟨fun _ => True, fun i s => s = i, false⟩ := baseline_bug

end Flowtract
