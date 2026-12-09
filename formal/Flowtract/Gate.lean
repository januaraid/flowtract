import Flowtract.Identity

/-!
# Flowtract.Gate — proof gate (REQ-17, REQ-24, REQ-27, D02, D06)

`GateValid` is the semantic acceptance condition; `gate` is an executable reference
implementation proved sound *and* complete against it. The future Rust gate must
satisfy `GateSound` (implementation obligation, to be discharged via Aeneas or
differential testing against `gate`; see formal-review).

The required set is taken from the *approved* `SpecIdentity`, never from the request,
so obligations cannot be dropped silently.

The proof gate is not the release decision (D06): `ReleaseReady` additionally needs
residual checks and organizational policy, which this tool does not decide.
-/

namespace Flowtract

structure CheckRecord where
  assumptionId : String
  assumptionDigest : Digest
  snapshot : Digest
  passed : Bool
  deriving DecidableEq, Repr

structure Request where
  target : String
  spec : SpecIdentity
  approval : Option Approval
  impl : ImplIdentity
  /-- Data snapshot / execution the gate decision is for. -/
  snapshot : Digest
  evidence : List ProofEvidence
  checks : List CheckRecord
  deriving DecidableEq, Repr

/-- Every approved assumption has a passed check on the same snapshot. -/
def confirmed (r : Request) : Bool :=
  r.spec.assumptions.all fun a => r.checks.any fun c =>
    c.assumptionId == a.1 && c.assumptionDigest == a.2 && c.snapshot == r.snapshot && c.passed

def AssumptionsConfirmed (r : Request) : Prop :=
  ∀ a ∈ r.spec.assumptions, ∃ c ∈ r.checks,
    c.assumptionId = a.1 ∧ c.assumptionDigest = a.2 ∧ c.snapshot = r.snapshot ∧ c.passed = true

theorem confirmed_iff (r : Request) : confirmed r = true ↔ AssumptionsConfirmed r := by
  simp [confirmed, AssumptionsConfirmed, and_assoc]

def EvidenceValid (r : Request) (p : String × Digest) (e : ProofEvidence) : Prop :=
  e.propId = p.1 ∧ e.statement = p.2 ∧ e.assumptions = r.spec.assumptions ∧ e.impl = r.impl ∧
    classify p.2 e.sat (confirmed r) e.attempt = .proved

def GateValid (r : Request) : Prop :=
  r.spec.target = r.target ∧
  r.spec.propositions ≠ [] ∧
  (∃ a, r.approval = some a ∧ a.ValidFor r.spec) ∧
  ∀ p ∈ r.spec.propositions, ∃ e ∈ r.evidence, EvidenceValid r p e

def evidenceOk (r : Request) (p : String × Digest) (e : ProofEvidence) : Bool :=
  e.propId == p.1 && e.statement == p.2 && e.assumptions == r.spec.assumptions &&
    e.impl == r.impl && classify p.2 e.sat (confirmed r) e.attempt == .proved

def approvalOk (r : Request) : Bool :=
  match r.approval with
  | some a => a.spec == r.spec
  | none => false

/-- Executable reference gate. -/
def gate (r : Request) : Bool :=
  r.spec.target == r.target && !r.spec.propositions.isEmpty && approvalOk r &&
    r.spec.propositions.all fun p => r.evidence.any fun e => evidenceOk r p e

theorem approvalOk_iff (r : Request) :
    approvalOk r = true ↔ ∃ a, r.approval = some a ∧ a.ValidFor r.spec := by
  unfold approvalOk Approval.ValidFor
  cases r.approval <;> simp

theorem gate_iff (r : Request) : gate r = true ↔ GateValid r := by
  simp only [gate, GateValid, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, approvalOk_iff, List.all_eq_true, List.any_eq_true,
    evidenceOk, EvidenceValid, ne_eq, and_assoc]

/-- Implementation obligation for any product gate. -/
def GateSound (g : Request → Bool) : Prop := ∀ r, g r = true → GateValid r

theorem gate_sound : GateSound gate := fun r h => (gate_iff r).1 h

/-- REQ-24: an empty required set never passes, for every sound gate. -/
theorem empty_rejected (g : Request → Bool) (hg : GateSound g) (r : Request)
    (he : r.spec.propositions = []) : g r ≠ true :=
  fun hp => (hg r hp).2.1 he

theorem unapproved_rejected (g : Request → Bool) (hg : GateSound g) (r : Request)
    (hn : r.approval = none) : g r ≠ true := by
  intro hp
  obtain ⟨a, ha, _⟩ := (hg r hp).2.2.1
  rw [hn] at ha
  cases ha

/-- An approval for a different (e.g. edited) specification does not count. -/
theorem altered_spec_rejected (g : Request → Bool) (hg : GateSound g) (r : Request)
    (a : Approval) (ha : r.approval = some a) (hne : a.spec ≠ r.spec) : g r ≠ true := by
  intro hp
  obtain ⟨a', ha', hv⟩ := (hg r hp).2.2.1
  rw [ha] at ha'
  cases ha'
  exact hne hv

/-- Stale evidence (produced for another implementation identity) does not count. -/
theorem stale_rejected (g : Request → Bool) (hg : GateSound g) (r : Request)
    (p : String × Digest) (hp : p ∈ r.spec.propositions)
    (hstale : ∀ e ∈ r.evidence, e.propId = p.1 → e.impl ≠ r.impl) : g r ≠ true := by
  intro hg'
  obtain ⟨e, he, hid, _, _, himpl, _⟩ := (hg r hg').2.2.2 p hp
  exact hstale e he hid himpl

/-- REQ-09: evidence obtained under assumptions other than the approved ones (e.g. an
assumption added during proof search) does not count. -/
theorem foreign_assumptions_rejected (g : Request → Bool) (hg : GateSound g) (r : Request)
    (p : String × Digest) (hp : p ∈ r.spec.propositions)
    (hfor : ∀ e ∈ r.evidence, e.propId = p.1 → e.assumptions ≠ r.spec.assumptions) :
    g r ≠ true := by
  intro hg'
  obtain ⟨e, he, hid, _, has, _⟩ := (hg r hg').2.2.2 p hp
  exact hfor e he hid has

/-- Missing evidence for one required proposition blocks the gate. -/
theorem missing_rejected (g : Request → Bool) (hg : GateSound g) (r : Request)
    (p : String × Digest) (hp : p ∈ r.spec.propositions)
    (hmiss : ∀ e ∈ r.evidence, e.propId ≠ p.1) : g r ≠ true := by
  intro hg'
  obtain ⟨e, he, hid, _⟩ := (hg r hg').2.2.2 p hp
  exact hmiss e he hid

/-- CONDITIONAL (unconfirmed assumptions) does not pass. -/
theorem unconfirmed_rejected (g : Request → Bool) (hg : GateSound g) (r : Request)
    (hc : confirmed r = false) (hne : r.spec.propositions ≠ []) : g r ≠ true := by
  intro hg'
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨e, _, _, _, _, _, hv⟩ := (hg r hg').2.2.2 p hp
  rw [hc] at hv
  exact unconfirmed_not_proved _ _ _ hv

/-! ### Release decision is separate (D06, REQ-27) -/

structure ReleaseInputs where
  proofGate : Bool
  residualChecksPassed : Bool
  orgPolicyApproved : Bool
  deriving DecidableEq, Repr

def ReleaseReady (x : ReleaseInputs) : Prop :=
  x.proofGate = true ∧ x.residualChecksPassed = true ∧ x.orgPolicyApproved = true

theorem proofGate_not_release :
    ¬ (∀ x : ReleaseInputs, x.proofGate = true → ReleaseReady x) := by
  intro h
  have := (h ⟨true, false, true⟩ rfl).2.1
  cases this

/-- Separate report channels (REQ-27, REQ-41): formal verdicts, data-check results and
residual tests are never merged into one flag. -/
structure Report where
  mode : Mode
  verdicts : List (String × Verdict)
  preservation : Option Verdict
  dataChecks : List CheckRecord
  residualTests : List String
  proofGate : Bool
  deriving Repr

/-! ### Examples -/

def exImpl : ImplIdentity :=
  { implCommit := "c1", baselineCommit := none, closure := [("mart.sales", "h1")],
    configuration := "cfg", semanticsVersion := "sem-0.1", toolVersions := [("lean", "4.36.0")] }

def exSpec : SpecIdentity :=
  { target := "mart.sales", reqCommit := "r1", mode := .full,
    propositions := [("P1", "d1")], assumptions := [("A1", "a1")], observationScope := none }

def goodAudit : Audit := ⟨true, true, true, true⟩

def exEvidence : ProofEvidence :=
  { propId := "P1", statement := "d1", assumptions := [("A1", "a1")], impl := exImpl,
    sat := .witnessed, attempt := .proof "d1" goodAudit }

def exRequest : Request :=
  { target := "mart.sales", spec := exSpec, approval := some ⟨"owner", exSpec⟩, impl := exImpl,
    snapshot := "s1", evidence := [exEvidence], checks := [⟨"A1", "a1", "s1", true⟩] }

/-- Positive / non-vacuity: a complete request passes. -/
theorem exRequest_passes : gate exRequest = true := by decide

/-- Negative: empty required set. -/
example : gate { exRequest with spec := { exSpec with propositions := [] } } = false := by decide

/-- Negative: assumption checked on another snapshot (CONDITIONAL). -/
example : gate { exRequest with checks := [⟨"A1", "a1", "s0", true⟩] } = false := by decide

/-- Negative: altered implementation identity (upstream SQL changed) → evidence stale. -/
example : gate { exRequest with impl := { exImpl with closure := [("mart.sales", "h2")] } }
    = false := by decide

/-- Negative: approval of an older specification version. -/
example : gate { exRequest with approval := some ⟨"owner", { exSpec with reqCommit := "r0" }⟩ }
    = false := by decide

/-- Negative: contradictory assumptions. -/
example : gate { exRequest with evidence := [{ exEvidence with sat := .contradictory }] }
    = false := by decide

end Flowtract
