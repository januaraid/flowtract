import Flowtract.Gate
import Flowtract.TestReplacement

/-!
# Flowtract.TestOmission — when an existing test may be omitted (REQ-27)

A decision separate from the proof gate. An existing test may be omitted only if

1. the **release gate passed** (proof and every approved assumption confirmed on the
   release snapshot);
2. the test is **registered**: its meaning is resolvable (`Checkers.testDef`), it is a test
   of the request's target table, and the registry — not the caller — says whether it also
   fails when the run fails;
3. a required postcondition is certified to imply the test property **under that
   proposition's approved assumptions** (the preconditions of the guarantee);
4. if the test fails on run errors: the success obligation of the same requirement is
   required as well.

A test whose meaning cannot be resolved is never omittable. The soundness theorem states
what the proof then guarantees about the test, and under which (confirmed, satisfiable)
assumptions.
-/

namespace Flowtract

open Flowtract.Sql Flowtract.Pipeline

/-- An existing test proposed for omission. -/
structure TestSpec where
  name : String
  /-- Id of the approved requirement claimed to imply the test. -/
  requirement : String
  /-- Digest of the test definition (key of the test registry). -/
  property : Digest
  deriving DecidableEq, Repr

def coversPost (c : Checkers) (rr : ReleaseRequest) (t : TestSpec) (p : PropSpec) : Bool :=
  p.id == t.requirement && p.kind == .post &&
    c.impliesTest (rr.proof.spec.approvedFor p) p.statement t.property

def coversSuccess (t : TestSpec) (q : PropSpec) : Bool :=
  q.id == t.requirement && q.kind == .success

def testOmittable (c : Checkers) (rr : ReleaseRequest) (t : TestSpec) : Bool :=
  releaseGate c rr &&
    match c.testDef t.property with
    | some (target, failsOnError) =>
      target == rr.proof.spec.target && rr.proof.spec.propositions.any (coversPost c rr t) &&
        (!failsOnError || rr.proof.spec.propositions.any (coversSuccess t))
    | none => false

/-- The proof gate alone never replaces a test. -/
theorem no_omission_without_release (c : Checkers) (rr : ReleaseRequest) (t : TestSpec)
    (h : releaseGate c rr = false) : testOmittable c rr t = false := by
  simp [testOmittable, h]

/-- A test whose meaning cannot be resolved is not omittable. -/
theorem unresolved_test_not_omittable (c : Checkers) (rr : ReleaseRequest) (t : TestSpec)
    (h : c.testDef t.property = none) : testOmittable c rr t = false := by
  simp [testOmittable, h]

/-- A test of another table is not omittable. -/
theorem foreign_test_not_omittable (c : Checkers) (rr : ReleaseRequest) (t : TestSpec)
    (target : String) (f : Bool) (h : c.testDef t.property = some (target, f))
    (hne : target ≠ rr.proof.spec.target) : testOmittable c rr t = false := by
  simp [testOmittable, h, hne]

/-- A test that fails on run errors is not replaced by a postcondition alone. -/
theorem no_omission_without_success (c : Checkers) (rr : ReleaseRequest) (t : TestSpec)
    (target : String) (h : c.testDef t.property = some (target, true))
    (hno : ∀ q ∈ rr.proof.spec.propositions, coversSuccess t q = false) :
    testOmittable c rr t = false := by
  cases hr : testOmittable c rr t
  · rfl
  · simp only [testOmittable, h, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true] at hr
    rcases hr.2.2 with h' | ⟨q, hq, hcov⟩
    · cases h'
    · rw [hno q hq] at hcov
      cases hcov

/-- Soundness of the omission decision. The test has a meaning `T`, it is a test of the
target, and for a required proposition `p` of the named requirement:
* every successful output of an input satisfying `p`'s approved assumptions satisfies `T`;
* those assumptions are jointly satisfiable, and each holds on the release snapshot;
* if the test fails on run errors, there is a required success obligation `q` of the same
  requirement such that every outcome of an input admissible for both passes the test,
  and `q`'s assumptions are satisfiable and hold on the snapshot as well. -/
theorem testOmittable_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (rr : ReleaseRequest) (t : TestSpec) (h : testOmittable c rr t = true) :
    ∃ T failsOnError, σ.test t.property = some T ∧
      c.testDef t.property = some (rr.proof.spec.target, failsOnError) ∧
      ∃ p ∈ rr.proof.spec.propositions, p.id = t.requirement ∧ ∃ sem,
        versionSem σ.E rr.proof.impl.version rr.proof.spec.target = some sem ∧
        (∀ db tb, asDenote σ.E (rr.proof.spec.approvedFor p) db → sem db (.success tb) → T db tb) ∧
        satDenote σ.E (rr.proof.spec.approvedFor p) ∧
        (∀ a ∈ rr.proof.spec.approvedFor p, ∃ ctx, σ.holdsOn rr.snapshot a ctx) ∧
        (failsOnError = true → ∃ q ∈ rr.proof.spec.propositions, q.id = t.requirement ∧
          satDenote σ.E (rr.proof.spec.approvedFor q) ∧
          (∀ a ∈ rr.proof.spec.approvedFor q, ∃ ctx, σ.holdsOn rr.snapshot a ctx) ∧
          ∀ db, asDenote σ.E (rr.proof.spec.approvedFor p) db →
            asDenote σ.E (rr.proof.spec.approvedFor q) db → ∀ o, sem db o → TestPasses T db o) := by
  simp only [testOmittable, Bool.and_eq_true] at h
  obtain ⟨hrel, hrest⟩ := h
  cases hdef : c.testDef t.property with
  | none => simp [hdef] at hrest
  | some m =>
    obtain ⟨target, foe⟩ := m
    simp only [hdef, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true] at hrest
    obtain ⟨⟨htgt, p, hp, hcov⟩, hsucc⟩ := hrest
    subst htgt
    obtain ⟨T, hT⟩ := hc.testDef _ _ hdef
    simp only [coversPost, Bool.and_eq_true, beq_iff_eq] at hcov
    obtain ⟨⟨hid, hkind⟩, himp⟩ := hcov
    obtain ⟨hden, hhold, _⟩ := releaseGate_semantic_sound σ c hc (releaseGate c)
      (releaseGate_sound c) rr hrel
    have hsem := gate_semantic_sound σ c hc (gate c) (gate_isSound c) rr.proof
      (gate_complete c rr.proof (releaseGate_sound c rr hrel).proofGate)
    have hall : ∀ x : PropSpec, x ∈ rr.proof.spec.propositions →
        ∀ a ∈ rr.proof.spec.approvedFor x, ∃ ctx, σ.holdsOn rr.snapshot a ctx := by
      intro x hx a ha
      have hmem : a ∈ rr.proof.spec.allAssumptions := by
        simp only [SpecIdentity.approvedFor, List.mem_append] at ha
        simp only [SpecIdentity.allAssumptions, List.mem_append, List.mem_flatMap]
        rcases ha with ha | ha
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr ⟨x, hx, ha⟩)
      obtain ⟨ctx, hctx, _⟩ := hhold a hmem
      exact ⟨ctx, hctx⟩
    have hpd := hden p hp
    simp only [Goal.denote, genGoal, hkind, ObligationKind.goalKind] at hpd
    obtain ⟨rd, sem, hrd, _, hsemv, hpc⟩ := hpd
    have hTimp := hc.impliesTest _ _ _ himp rd T hrd hT
    refine ⟨T, foe, hT, rfl, p, hp, hid, sem, hsemv,
      fun db tb hadm hrun => hTimp db tb hadm (hpc db tb hadm hrun), (hsem.2.1 p hp).2,
      hall p hp, ?_⟩
    intro hf
    rcases hsucc with hs | ⟨q, hq, hcq⟩
    · rw [hf] at hs
      cases hs
    · simp only [coversSuccess, Bool.and_eq_true, beq_iff_eq] at hcq
      obtain ⟨hqid, hqk⟩ := hcq
      have hqd := hden q hq
      simp only [Goal.denote, genGoal, hqk, ObligationKind.goalKind] at hqd
      obtain ⟨rd', sem', _, _, hsem', hts⟩ := hqd
      have hss : sem' = sem := Option.some.inj (hsem'.symm.trans hsemv)
      subst hss
      refine ⟨q, hq, hqid, (hsem.2.1 q hq).2, hall q hq, fun db hap haq => ?_⟩
      exact replacement_sound_total
        (c := ⟨fun i => asDenote σ.E (rr.proof.spec.approvedFor p) i ∧
          asDenote σ.E (rr.proof.spec.approvedFor q) i, rd.post, false⟩)
        (fun i s ha hr => hpc i s ha.1 hr) (fun i ha => hts i ha.2)
        (fun i s ha hpost => hTimp i s ha.1 hpost) db ⟨hap, haq⟩

end Flowtract
