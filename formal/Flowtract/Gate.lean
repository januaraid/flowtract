import Flowtract.Identity

/-!
# Flowtract.Gate — proof gate and release gate (REQ-17, REQ-24, REQ-27, D02, D06)

Owner decision I-01 (2026-12-09): the formal verdict and the confirmation of assumptions
on real data are independent axes.

* **Proof gate** (`GateValid`, reference implementation `gate`): every approved required
  proposition has valid evidence classified PROVED for the current implementation
  identity. It does not read data snapshots or assumption-check results.
* **Release gate** (`ReleaseValid`, reference implementation `releaseGate`): proof gate
  ∧ every approved assumption has a passed check on the snapshot of the run being
  released ∧ residual checks ∧ organizational policy. Residual checks and the
  organizational decision are inputs; this tool does not decide them (D06).

Both reference implementations are proved sound and complete against their semantic
conditions. The future Rust implementations must satisfy `GateSound` / `ReleaseSound`
(implementation obligations).

The required set is taken from the *approved* `SpecIdentity`, never from the request,
so obligations cannot be dropped silently.
-/

namespace Flowtract

/-! ### Proof gate -/

structure Request where
  target : String
  spec : SpecIdentity
  approval : Option Approval
  impl : ImplIdentity
  evidence : List ProofEvidence
  deriving DecidableEq, Repr

def EvidenceValid (r : Request) (p : String × Digest) (e : ProofEvidence) : Prop :=
  e.propId = p.1 ∧ e.statement = p.2 ∧ e.assumptions = r.spec.assumptions ∧ e.impl = r.impl ∧
    classify p.2 r.spec.assumptions e.sat e.attempt = .proved

def GateValid (r : Request) : Prop :=
  r.spec.target = r.target ∧
  r.spec.propositions ≠ [] ∧
  (∃ a, r.approval = some a ∧ a.ValidFor r.spec) ∧
  ∀ p ∈ r.spec.propositions, ∃ e ∈ r.evidence, EvidenceValid r p e

def evidenceOk (r : Request) (p : String × Digest) (e : ProofEvidence) : Bool :=
  e.propId == p.1 && e.statement == p.2 && e.assumptions == r.spec.assumptions &&
    e.impl == r.impl && classify p.2 r.spec.assumptions e.sat e.attempt == .proved

def approvalOk (r : Request) : Bool :=
  match r.approval with
  | some a => a.spec == r.spec
  | none => false

/-- Executable reference proof gate. -/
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

/-- REQ-09: a proof that needs an assumption outside the approved set (e.g. a candidate
added during proof search) is CONDITIONAL and does not pass. -/
theorem foreign_assumptions_rejected (g : Request → Bool) (hg : GateSound g) (r : Request)
    (p : String × Digest) (hp : p ∈ r.spec.propositions)
    (hfor : ∀ e ∈ r.evidence, e.propId = p.1 → ∀ st used au, e.attempt = .proof st used au →
      withinApproved r.spec.assumptions used = false) :
    g r ≠ true := by
  intro hg'
  obtain ⟨e, he, hid, _, _, _, hv⟩ := (hg r hg').2.2.2 p hp
  obtain ⟨used, au, hatt, _, hw, _⟩ := (classify_proved_iff _ _ _ _).1 hv
  rw [hfor e he hid _ used au hatt] at hw
  cases hw

/-- REQ-25: evidence without a satisfiability witness does not pass. -/
theorem unwitnessed_rejected (g : Request → Bool) (hg : GateSound g) (r : Request)
    (p : String × Digest) (hp : p ∈ r.spec.propositions)
    (hsat : ∀ e ∈ r.evidence, e.propId = p.1 → e.sat ≠ .witnessed) : g r ≠ true := by
  intro hg'
  obtain ⟨e, he, hid, _, _, _, hv⟩ := (hg r hg').2.2.2 p hp
  obtain ⟨_, _, _, _, _, hs⟩ := (classify_proved_iff _ _ _ _).1 hv
  exact hsat e he hid hs

/-- Missing evidence for one required proposition blocks the gate. -/
theorem missing_rejected (g : Request → Bool) (hg : GateSound g) (r : Request)
    (p : String × Digest) (hp : p ∈ r.spec.propositions)
    (hmiss : ∀ e ∈ r.evidence, e.propId ≠ p.1) : g r ≠ true := by
  intro hg'
  obtain ⟨e, he, hid, _⟩ := (hg r hg').2.2.2 p hp
  exact hmiss e he hid

/-! ### Release gate (I-01, D06, REQ-27) -/

structure CheckRecord where
  assumptionId : String
  assumptionDigest : Digest
  snapshot : Digest
  passed : Bool
  deriving DecidableEq, Repr

structure ReleaseRequest where
  proof : Request
  /-- Data snapshot read by the run being released. -/
  snapshot : Digest
  checks : List CheckRecord
  residualChecksPassed : Bool
  orgPolicyApproved : Bool
  deriving DecidableEq, Repr

/-- Every approved assumption has a passed check on the released run's snapshot. -/
def confirmed (rr : ReleaseRequest) : Bool :=
  rr.proof.spec.assumptions.all fun a => rr.checks.any fun c =>
    c.assumptionId == a.1 && c.assumptionDigest == a.2 && c.snapshot == rr.snapshot && c.passed

def AssumptionsConfirmed (rr : ReleaseRequest) : Prop :=
  ∀ a ∈ rr.proof.spec.assumptions, ∃ c ∈ rr.checks,
    c.assumptionId = a.1 ∧ c.assumptionDigest = a.2 ∧ c.snapshot = rr.snapshot ∧ c.passed = true

theorem confirmed_iff (rr : ReleaseRequest) : confirmed rr = true ↔ AssumptionsConfirmed rr := by
  simp [confirmed, AssumptionsConfirmed, and_assoc]

def ReleaseValid (rr : ReleaseRequest) : Prop :=
  GateValid rr.proof ∧ AssumptionsConfirmed rr ∧
    rr.residualChecksPassed = true ∧ rr.orgPolicyApproved = true

def releaseGate (rr : ReleaseRequest) : Bool :=
  gate rr.proof && confirmed rr && rr.residualChecksPassed && rr.orgPolicyApproved

theorem releaseGate_iff (rr : ReleaseRequest) : releaseGate rr = true ↔ ReleaseValid rr := by
  simp only [releaseGate, ReleaseValid, Bool.and_eq_true, gate_iff, confirmed_iff, and_assoc]

def ReleaseSound (g : ReleaseRequest → Bool) : Prop := ∀ rr, g rr = true → ReleaseValid rr

theorem releaseGate_sound : ReleaseSound releaseGate := fun rr h => (releaseGate_iff rr).1 h

theorem release_requires_proof_gate (g : ReleaseRequest → Bool) (hg : ReleaseSound g)
    (rr : ReleaseRequest) (h : g rr = true) : GateValid rr.proof := (hg rr h).1

/-- Assumptions not confirmed on the released snapshot block release (not the verdict). -/
theorem unconfirmed_release_rejected (g : ReleaseRequest → Bool) (hg : ReleaseSound g)
    (rr : ReleaseRequest) (hc : confirmed rr = false) : g rr ≠ true := by
  intro h
  have := (confirmed_iff rr).2 (hg rr h).2.1
  rw [hc] at this
  cases this

/-- Separate report channels (REQ-27, REQ-41): formal verdicts, data-check results,
residual tests and the two gates are never merged into one flag. -/
structure Report where
  mode : Mode
  verdicts : List (String × Verdict)
  preservation : Option Verdict
  dataChecks : List CheckRecord
  residualTests : List String
  proofGate : Bool
  releaseGate : Option Bool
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
    sat := .witnessed, attempt := .proof "d1" [("A1", "a1")] goodAudit }

def exRequest : Request :=
  { target := "mart.sales", spec := exSpec, approval := some ⟨"owner", exSpec⟩, impl := exImpl,
    evidence := [exEvidence] }

def exRelease : ReleaseRequest :=
  { proof := exRequest, snapshot := "s1", checks := [⟨"A1", "a1", "s1", true⟩],
    residualChecksPassed := true, orgPolicyApproved := true }

/-- Positive / non-vacuity: a complete request passes the proof gate ... -/
theorem exRequest_passes : gate exRequest = true := by decide

/-- ... and the release gate. -/
theorem exRelease_passes : releaseGate exRelease = true := by decide

/-- I-01: assumption checked only on another snapshot. The verdict stays PROVED and the
proof gate passes; only the release gate fails. -/
theorem otherSnapshot_proof_pass_release_fail :
    gate exRelease.proof = true ∧
    releaseGate { exRelease with checks := [⟨"A1", "a1", "s0", true⟩] } = false := by decide

/-- Proof gate pass does not imply release (D06). -/
example : releaseGate { exRelease with residualChecksPassed := false } = false := by decide

/-- Negative: empty required set. -/
example : gate { exRequest with spec := { exSpec with propositions := [] } } = false := by decide

/-- Negative: altered implementation identity (upstream SQL changed) → evidence stale. -/
example : gate { exRequest with impl := { exImpl with closure := [("mart.sales", "h2")] } }
    = false := by decide

/-- Negative: approval of an older specification version. -/
example : gate { exRequest with approval := some ⟨"owner", { exSpec with reqCommit := "r0" }⟩ }
    = false := by decide

/-- Negative: contradictory assumptions. -/
example : gate { exRequest with evidence := [{ exEvidence with sat := .contradictory }] }
    = false := by decide

/-- Negative: proof relies on an unapproved candidate assumption (CONDITIONAL). -/
example : gate { exRequest with evidence :=
    [{ exEvidence with attempt := .proof "d1" [("A1", "a1"), ("A2", "a2")] goodAudit }] }
    = false := by decide

end Flowtract
