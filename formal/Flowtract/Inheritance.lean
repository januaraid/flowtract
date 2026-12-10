import Flowtract.Gate

/-!
# Flowtract.Inheritance — existing requirements inherited by a delta / equivalence release
(REQ-40, REQ-41)

A delta or equivalence release proves the required (changed) propositions and the
preservation of existing behaviour. An **existing** requirement — active, but outside the
required set — may be reported as *inherited* only if all of the following hold:

1. the **release gate passed** for this request (proof gate, snapshot, checks, policy);
2. the requirement has no coverage gap (`coverageGaps`: proved for the baseline under its
   own satisfiable assumptions, preservation assumptions included in them, postcondition
   within the preservation scope);
3. **its own** approved assumptions are confirmed on the release snapshot.

Otherwise it is reported as not inheritable, with the reasons. Nothing is reported as
guaranteed under unconfirmed or contradictory assumptions (`inherited_sound`).
-/

namespace Flowtract

/-- Approved assumptions of `p` without a passing, relevant check on the release snapshot. -/
def unconfirmed (c : Checkers) (rr : ReleaseRequest) (p : PropSpec) : AssumptionSet :=
  (rr.proof.spec.approvedFor p).filter fun a =>
    !confirmedBy rr.checks (checkRel c rr a) (checkPass c a)

/-- Coverage gaps of `p` for the request's baseline and preservation statement; a missing
baseline or statement counts as "no baseline proof". -/
def inheritGaps (c : Checkers) (rr : ReleaseRequest) (p : PropSpec) : List CoverageGap :=
  match rr.proof.impl.baseline, rr.proof.spec.preservationStatement with
  | some b, some st => coverageGaps c rr.proof b st p
  | _, _ => [.noBaselineProof]

/-- `p` is an active requirement of the head requirement version. -/
def activeRequirement (c : Checkers) (rr : ReleaseRequest) (p : PropSpec) : Bool :=
  match c.reqStore rr.proof.spec.reqRevision rr.proof.spec.target with
  | some head => head.entries.contains p
  | none => false

def inheritedOk (c : Checkers) (rr : ReleaseRequest) (p : PropSpec) : Bool :=
  releaseGate c rr && rr.proof.spec.mode != .full && activeRequirement c rr p &&
    (inheritGaps c rr p).isEmpty && (unconfirmed c rr p).isEmpty

inductive InheritStatus where
  | inherited
  /-- Not inheritable: whether the release gate passed, the coverage gaps and the
  unconfirmed assumptions. -/
  | notInheritable (released : Bool) (gaps : List CoverageGap) (unconfirmed : AssumptionSet)
  deriving DecidableEq, Repr

def inheritStatus (c : Checkers) (rr : ReleaseRequest) (p : PropSpec) : InheritStatus :=
  if inheritedOk c rr p then .inherited
  else .notInheritable (releaseGate c rr) (inheritGaps c rr p) (unconfirmed c rr p)

theorem inheritStatus_inherited_iff (c : Checkers) (rr : ReleaseRequest) (p : PropSpec) :
    inheritStatus c rr p = .inherited ↔ inheritedOk c rr p = true := by
  unfold inheritStatus
  cases inheritedOk c rr p <;> simp

/-- Report of every active requirement outside the required set. -/
def inheritanceReport (c : Checkers) (rr : ReleaseRequest) :
    List (PropSpec × InheritStatus) :=
  match c.reqStore rr.proof.spec.reqRevision rr.proof.spec.target with
  | some head =>
    (head.entries.filter fun p => !rr.proof.spec.propositions.contains p).map fun p =>
      (p, inheritStatus c rr p)
  | none => []

/-- No existing requirement is left out of the report. -/
theorem inheritanceReport_complete (c : Checkers) (rr : ReleaseRequest)
    (head : Repository.ReqVersion)
    (hh : c.reqStore rr.proof.spec.reqRevision rr.proof.spec.target = some head) (p : PropSpec)
    (hp : p ∈ head.entries) (hout : p ∉ rr.proof.spec.propositions) :
    (p, inheritStatus c rr p) ∈ inheritanceReport c rr := by
  simp only [inheritanceReport, hh, List.mem_map, List.mem_filter]
  exact ⟨p, ⟨hp, by simpa using hout⟩, rfl⟩

/-- An inherited status is reported only when the release gate passed. -/
theorem inherited_requires_release (c : Checkers) (rr : ReleaseRequest) (p : PropSpec)
    (hs : inheritStatus c rr p = .inherited) : releaseGate c rr = true := by
  have hok := (inheritStatus_inherited_iff c rr p).1 hs
  simp only [inheritedOk, Bool.and_eq_true] at hok
  exact hok.1.1.1.1

/-- A requirement reported as inherited holds for the new version (its generated goal
under its own approved assumptions); those assumptions are jointly satisfiable; and each
of them holds on the release snapshot (in the release context if context dependent). -/
theorem inherited_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (rr : ReleaseRequest) (p : PropSpec) (hs : inheritStatus c rr p = .inherited) :
    (genGoal rr.proof.spec rr.proof.impl.version p (rr.proof.spec.approvedFor p)).denote σ.E ∧
    satDenote σ.E (rr.proof.spec.approvedFor p) ∧
    (∀ a ∈ rr.proof.spec.approvedFor p, ∃ ctx, σ.holdsOn rr.snapshot a ctx ∧
      (ctxDep c a = true → ctx = rr.context)) := by
  have hok := (inheritStatus_inherited_iff c rr p).1 hs
  simp only [inheritedOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.isEmpty_iff] at hok
  obtain ⟨⟨⟨⟨hrel, hm⟩, _⟩, hgap⟩, hun⟩ := hok
  have hgate : gate c rr.proof = true := gate_complete c rr.proof (releaseGate_sound c rr hrel).proofGate
  unfold inheritGaps at hgap
  cases hb : rr.proof.impl.baseline with
  | none => simp [hb] at hgap
  | some b =>
    cases hst : rr.proof.spec.preservationStatement with
    | none => simp [hb, hst] at hgap
    | some st =>
      simp only [hb, hst] at hgap
      refine ⟨coverage_transfer σ c hc (gate c) (gate_isSound c) rr.proof hgate hm b st hb hst p hgap,
        ?_, fun a ha => ?_⟩
      · have hbase := hgap
        simp only [coverageGaps, List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false,
          Decidable.not_not] at hbase
        obtain ⟨⟨hbase, _⟩, _⟩ := hbase
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hbase
        obtain ⟨e, _, _, hbp⟩ := hbase
        exact (proved_semantics σ c hc hbp).2
      · have hconf : confirmedBy rr.checks (checkRel c rr a) (checkPass c a) = true := by
          have hnot : a ∉ unconfirmed c rr p := by rw [hun]; exact List.not_mem_nil
          simp only [unconfirmed, List.mem_filter, Bool.not_eq_true', not_and,
            Bool.not_eq_false] at hnot
          exact hnot ha
        obtain ⟨⟨k, _, hrel', hok'⟩, _⟩ := (confirmedBy_iff _ _ _).1 hconf
        simp only [checkRel, checkPass, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
          Bool.not_eq_true'] at hrel' hok'
        obtain ⟨⟨_, hks⟩, hctx⟩ := hrel'
        refine ⟨k.context, ?_, fun hd => ?_⟩
        · rw [← hks]
          exact hc.dataPass _ _ _ _ hok'
        · rcases hctx with h1 | h1
          · rw [hd] at h1
            cases h1
          · exact h1

/-- An existing requirement with an unconfirmed own assumption is reported as not
inheritable, whatever its coverage. -/
theorem unconfirmed_not_inherited (c : Checkers) (rr : ReleaseRequest) (p : PropSpec)
    (a : String × Digest) (ha : a ∈ rr.proof.spec.approvedFor p)
    (hno : confirmedBy rr.checks (checkRel c rr a) (checkPass c a) = false) :
    inheritStatus c rr p ≠ .inherited := by
  intro hs
  have hok := (inheritStatus_inherited_iff c rr p).1 hs
  simp only [inheritedOk, Bool.and_eq_true, List.isEmpty_iff] at hok
  have hmem : a ∈ unconfirmed c rr p := by
    simp only [unconfirmed, List.mem_filter, Bool.not_eq_true']
    exact ⟨ha, hno⟩
  rw [hok.2] at hmem
  cases hmem

/-- Without a passing release gate nothing is reported as inherited. -/
theorem no_inheritance_without_release (c : Checkers) (rr : ReleaseRequest) (p : PropSpec)
    (h : releaseGate c rr = false) : inheritStatus c rr p ≠ .inherited := by
  intro hs
  rw [inherited_requires_release c rr p hs] at h
  cases h

/-- Full verification inherits nothing (every active requirement is required). -/
theorem full_inherits_nothing (c : Checkers) (rr : ReleaseRequest) (p : PropSpec)
    (hm : rr.proof.spec.mode = .full) : inheritStatus c rr p ≠ .inherited := by
  intro hs
  have hok := (inheritStatus_inherited_iff c rr p).1 hs
  simp [inheritedOk, hm] at hok

end Flowtract
