import Flowtract.Gate
import Flowtract.Pipeline
import Flowtract.Sql.Lowering

/-!
# Flowtract.Obligations — Rust obligation catalog (F0; CP-04, CP-05)

Every Lean reference definition that the product will implement in Rust gets an
obligation: a proposition about a *candidate implementation* `f : Impl`. Typical forms:
* `refines`: `f` computes the same value as the Lean reference on all inputs;
* `soundFor`: whenever `f` accepts, the Lean acceptance condition holds;
* `completeFor`, `effectBounded` (F4) as needed.

Assurance levels (CP-04) are recorded per piece of evidence and kept apart: only a
formal proof discharges an obligation; differential tests and manual reviews are
recorded but never shown as a correctness proof. Evidence carries the fingerprint of the
reference definition it was produced against; evidence whose fingerprint differs from
the current one is stale, so maturity may regress and stale evidence never counts
(CP-05). `scripts/ObligationCheck.lean` computes the current fingerprints.

References are written with double-backtick names, so a missing reference is a
compile-time error.
-/

namespace Flowtract.Obligations

open Flowtract Flowtract.Sql

inductive Form where
  | refines
  | soundFor
  | completeFor
  | effectBounded
  deriving DecidableEq, Repr

inductive AssuranceLevel where
  | formalProof
  | differentialTest
  | manualReview
  deriving DecidableEq, Repr

structure Obligation where
  id : String
  rustItem : String
  leanRef : Lean.Name
  form : Form
  Impl : Type
  statement : Impl → Prop
  phase : String

def refinesOf {α β : Type} (ref : α → β) : (α → β) → Prop := fun f => ∀ x, f x = ref x

/-! ## F0: obligations for the v0.6 reference definitions -/

def catalog : List Obligation := [
  ⟨"OBL-GATE-001", "gate::proof_gate", ``Flowtract.gate, .refines,
    Checkers → Request → Bool, fun f => ∀ c r, f c r = gate c r, "F0"⟩,
  ⟨"OBL-GATE-002", "gate::release_gate", ``Flowtract.releaseGate, .refines,
    Checkers → ReleaseRequest → Bool, fun f => ∀ c r, f c r = releaseGate c r, "F0"⟩,
  ⟨"OBL-VERDICT-001", "verdict::classify", ``Flowtract.classify, .refines,
    Observation → Verdict, refinesOf classify, "F0"⟩,
  ⟨"OBL-VERDICT-002", "verdict::observe", ``Flowtract.observeWith, .refines,
    Checkers → AssumptionSet → (AssumptionSet → Goal) → Goal → Artifact → SatArtifact →
      SatArtifact → Observation,
    fun f => ∀ c ap go dg a s u, f c ap go dg a s u = observeWith c ap go dg a s u, "F0"⟩,
  ⟨"OBL-VERDICT-003", "verdict::sat_result", ``Flowtract.satResult, .refines,
    Checkers → AssumptionSet → SatArtifact → SatResult,
    fun f => ∀ c as a, f c as a = satResult c as a, "F0"⟩,
  ⟨"OBL-GOAL-001", "goal::generate", ``Flowtract.genGoal, .refines,
    SpecIdentity → VersionIdentity → PropSpec → AssumptionSet → Goal,
    fun f => ∀ s v p u, f s v p u = genGoal s v p u, "F0"⟩,
  ⟨"OBL-GOAL-002", "goal::generate_preservation", ``Flowtract.genPresGoal, .refines,
    SpecIdentity → VersionIdentity → VersionIdentity → Digest → Digest → AssumptionSet → Goal,
    fun f => ∀ s v b sc st u, f s v b sc st u = genPresGoal s v b sc st u, "F0"⟩,
  ⟨"OBL-DAG-001", "dag::check_closure", ``Flowtract.Dependency.checkClosure, .refines,
    Dependency.Graph → String → List String → Bool,
    fun f => ∀ g t o, f g t o = Dependency.checkClosure g t o, "F0"⟩,
  ⟨"OBL-DAG-002", "dag::closure_identity", ``Flowtract.Dependency.closureIdentity, .refines,
    Dependency.Graph → List String → Option (List (String × String)),
    fun f => ∀ g o, f g o = Dependency.closureIdentity g o, "F0"⟩,
  ⟨"OBL-DAG-003", "gate::version_ok", ``Flowtract.versionOk, .refines,
    Checkers → String → VersionIdentity → List String → Bool,
    fun f => ∀ c t v o, f c t v o = versionOk c t v o, "F0"⟩,
  ⟨"OBL-REQ-001", "requirements::requirements_ok", ``Flowtract.requirementsOk, .refines,
    Checkers → Request → Bool, fun f => ∀ c r, f c r = requirementsOk c r, "F0"⟩,
  ⟨"OBL-REQ-002", "requirements::check_transition", ``Flowtract.Repository.checkTransition,
    .refines, Repository.Transition → Bool, refinesOf Repository.checkTransition, "F0"⟩,
  ⟨"OBL-REQ-003", "requirements::delta_entries", ``Flowtract.Repository.deltaEntries, .refines,
    List Repository.Change → List PropSpec, refinesOf Repository.deltaEntries, "F0"⟩,
  ⟨"OBL-SQL-001", "sql::lower_query", ``Flowtract.Sql.lowerQ, .refines,
    Query → Option IR.Plan, refinesOf lowerQ, "F0"⟩,
  ⟨"OBL-SQL-002", "sql::lower_dag", ``Flowtract.Pipeline.lowerDag, .refines,
    List (String × Query) → Option (List (String × IR.Plan)), refinesOf Pipeline.lowerDag, "F0"⟩,
  ⟨"OBL-SQL-003", "sql::validate_lowering (alternative to OBL-SQL-001)",
    ``Flowtract.ValidatorSound, .soundFor, Query → IR.Plan → Bool,
    fun v => ∀ fnSem, ValidatorSound v (srcSem fnSem) IR.irSem, "F0"⟩,
  ⟨"OBL-SQL-004", "sql::exact_dag", ``Flowtract.Pipeline.exactDag, .refines,
    Pipeline.Arity → List (String × Query) → Bool,
    fun f => ∀ e n, f e n = Pipeline.exactDag e n, "F0"⟩,
  ⟨"OBL-SQL-005", "gate::exact_ok", ``Flowtract.exactOk, .refines,
    Checkers → Request → VersionIdentity → Bool, fun f => ∀ c r b, f c r b = exactOk c r b, "F0"⟩,
  ⟨"OBL-SQL-006", "pipeline::nodes", ``Flowtract.Pipeline.pipelineNodes, .refines,
    (Digest → Option Query) → List (String × Digest) → Option (List (String × Query)),
    fun f => ∀ r c, f r c = Pipeline.pipelineNodes r c, "F0"⟩,
  ⟨"OBL-DELTA-001", "delta::coverage_gaps", ``Flowtract.coverageGaps, .refines,
    Checkers → Request → VersionIdentity → Digest → PropSpec → List CoverageGap,
    fun f => ∀ c r b st p, f c r b st p = coverageGaps c r b st p, "F0"⟩,
  ⟨"OBL-REL-001", "release::snapshot_ok", ``Flowtract.snapshotOk, .refines,
    Checkers → ReleaseRequest → Bool, fun f => ∀ c r, f c r = snapshotOk c r, "F0"⟩,
  ⟨"OBL-REL-002", "release::check_relevant", ``Flowtract.checkRel, .refines,
    Checkers → ReleaseRequest → (String × Digest) → CheckRecord → Bool,
    fun f => ∀ c r a k, f c r a k = checkRel c r a k, "F0"⟩,
  ⟨"OBL-REL-003", "release::policy_ok", ``Flowtract.policyOk, .refines,
    Checkers → ReleaseRequest → Bool, fun f => ∀ c r, f c r = policyOk c r, "F0"⟩,
  ⟨"OBL-REUSE-001", "evidence::reusable", ``Flowtract.reusable, .refines,
    ProofEvidence → (String × ObligationKind) → Goal → Bool,
    fun f => ∀ e k g, f e k g = reusable e k g, "F0"⟩
]

/-- Reference definitions that F0 requires to carry an obligation. Later phases extend
this list; registration completeness is checked by `registered`. -/
def requiredRefs : List Lean.Name := [
  ``Flowtract.gate, ``Flowtract.releaseGate, ``Flowtract.classify, ``Flowtract.observeWith,
  ``Flowtract.satResult, ``Flowtract.genGoal, ``Flowtract.genPresGoal,
  ``Flowtract.Dependency.checkClosure, ``Flowtract.Dependency.closureIdentity,
  ``Flowtract.versionOk, ``Flowtract.requirementsOk, ``Flowtract.Repository.checkTransition,
  ``Flowtract.Repository.deltaEntries, ``Flowtract.Sql.lowerQ, ``Flowtract.Pipeline.lowerDag,
  ``Flowtract.Pipeline.exactDag, ``Flowtract.exactOk, ``Flowtract.Pipeline.pipelineNodes,
  ``Flowtract.coverageGaps, ``Flowtract.snapshotOk, ``Flowtract.checkRel, ``Flowtract.policyOk,
  ``Flowtract.reusable]

/-- Every required reference definition has at least one obligation. -/
theorem registered : requiredRefs.all (fun n => (catalog.map (·.leanRef)).contains n) = true := by
  decide

/-- Negative: dropping the obligation for `gate` makes registration incomplete. -/
example : (requiredRefs.all (fun n => ((catalog.drop 1).map (·.leanRef)).contains n)) = false := by
  decide

/-- Obligation identifiers are unique. -/
theorem ids_unique : (catalog.map (·.id)).Nodup := by decide

/-! ## Assurance and staleness (CP-04, CP-05) -/

structure Evidence where
  obligation : String
  level : AssuranceLevel
  /-- Fingerprint of the reference definition when the evidence was produced. -/
  refFingerprint : String
  artifact : Digest
  deriving DecidableEq, Repr

inductive Status where
  | proved
  | testedOnly
  | reviewedOnly
  | stale
  | open
  deriving DecidableEq, Repr

/-- Status from evidence that is valid for the **current** fingerprint only. -/
def status (current : String) (evs : List Evidence) : Status :=
  let valid := evs.filter (·.refFingerprint == current)
  if valid.any (·.level == .formalProof) then .proved
  else if valid.any (·.level == .differentialTest) then .testedOnly
  else if valid.any (·.level == .manualReview) then .reviewedOnly
  else if evs.isEmpty then .open
  else .stale

theorem status_proved_iff (current : String) (evs : List Evidence) :
    status current evs = .proved ↔
      ∃ e ∈ evs, e.refFingerprint = current ∧ e.level = .formalProof := by
  unfold status
  by_cases h : (evs.filter (·.refFingerprint == current)).any (·.level == .formalProof) = true
  · simp only [h, ↓reduceIte, true_iff]
    simp only [List.any_eq_true, List.mem_filter, beq_iff_eq] at h
    obtain ⟨e, ⟨he, hf⟩, hl⟩ := h
    exact ⟨e, he, hf, hl⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h'
      split at h' <;> (try split at h') <;> (try split at h') <;> cases h'
    · rintro ⟨e, he, hf, hl⟩
      exact absurd (by simp only [List.any_eq_true, List.mem_filter, beq_iff_eq]; exact ⟨e, ⟨he, hf⟩, hl⟩) h

/-- CP-04: differential tests and reviews never make an obligation proved. -/
theorem tests_never_prove (current : String) (evs : List Evidence)
    (h : ∀ e ∈ evs, e.level ≠ .formalProof) : status current evs ≠ .proved := by
  intro hp
  obtain ⟨e, he, _, hl⟩ := (status_proved_iff current evs).1 hp
  exact h e he hl

/-- CP-05: evidence produced against another fingerprint never counts. -/
theorem stale_never_proves (current : String) (evs : List Evidence)
    (h : ∀ e ∈ evs, e.refFingerprint ≠ current) : status current evs ≠ .proved := by
  intro hp
  obtain ⟨e, he, hf, _⟩ := (status_proved_iff current evs).1 hp
  exact h e he hf

/-- CP-05: maturity regresses when the reference definition changes. -/
example : status "fp1" [⟨"OBL-GATE-001", .formalProof, "fp1", "proof"⟩] = .proved ∧
    status "fp2" [⟨"OBL-GATE-001", .formalProof, "fp1", "proof"⟩] = .stale := by decide

example : status "fp1" [⟨"OBL-GATE-001", .differentialTest, "fp1", "tests"⟩] = .testedOnly := by
  decide

/-! ## Refinement implies the gate's soundness -/

theorem gate_refines_sound (f : Checkers → Request → Bool) (h : ∀ c r, f c r = gate c r)
    (c : Checkers) : GateSound c (f c) :=
  fun r hr => gate_sound c r ((h c r).symm ▸ hr)

theorem releaseGate_refines_sound (f : Checkers → ReleaseRequest → Bool)
    (h : ∀ c r, f c r = releaseGate c r) (c : Checkers) : ReleaseSound c (f c) :=
  fun r hr => releaseGate_sound c r ((h c r).symm ▸ hr)

/-- Recorded evidence (none yet: no Rust implementation exists). -/
def evidence : List Evidence := []

end Flowtract.Obligations
