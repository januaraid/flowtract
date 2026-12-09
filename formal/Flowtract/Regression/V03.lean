/-!
# Flowtract.Regression.V03 — frozen v0.3 definitions (review target 2d47d36bf81908818909df82bb299f8526c6e114)

Verbatim copy (imports, module docstrings and `open Flowtract` removed; namespaces moved
under `Flowtract.V03`) of the gate-related definitions that the first independent review
examined. Used only by `Flowtract.Regression.RV` to demonstrate, machine-checked, the
defects RV-01..RV-07 *before* the fix. Not part of the specification.
-/

-- ===== frozen copy of formal/Flowtract/Verdict.lean at 2d47d36bf81908818909df82bb299f8526c6e114 =====

namespace Flowtract.V03

abbrev Digest := String

inductive Verdict where
  | proved
  | conditional
  | refuted
  | unknown
  | unsupported
  | error
  deriving DecidableEq, Repr

/-- Result of the independent proof audit. -/
structure Audit where
  kernelChecked : Bool
  noSorryOrAdmit : Bool
  onlyAllowedAxioms : Bool
  independentRecheck : Bool
  deriving DecidableEq, Repr

def Audit.ok (a : Audit) : Bool :=
  a.kernelChecked && a.noSorryOrAdmit && a.onlyAllowedAxioms && a.independentRecheck

abbrev AssumptionSet := List (String × Digest)

inductive Attempt where
  /-- `used`: assumptions the checked proof actually depends on. -/
  | proof (statement : Digest) (used : AssumptionSet) (audit : Audit)
  /-- `validated`: admissibility and violation re-evaluated by the trusted evaluator. -/
  | counterexample (validated : Bool)
  | timeout
  | exhausted
  | unsupported
  | toolFailure
  deriving DecidableEq, Repr

inductive SatStatus where
  | witnessed
  | contradictory
  | unchecked
  deriving DecidableEq, Repr

/-- Every assumption used by the proof is an approved one. Using fewer assumptions than
approved is allowed (`Core.Outcome.correct_of_stronger_assumptions`). -/
def withinApproved (approved used : AssumptionSet) : Bool := used.all approved.contains

def classify (approvedStmt : Digest) (approvedAs : AssumptionSet) (sat : SatStatus) :
    Attempt → Verdict
  | .toolFailure => .error
  | .unsupported => .unsupported
  | .timeout => .unknown
  | .exhausted => .unknown
  | .counterexample v => if v then .refuted else .error
  | .proof st used au =>
    if st ≠ approvedStmt then .error
    else if au.ok = false then .error
    else if sat = .contradictory then .error
    else if withinApproved approvedAs used = true ∧ sat = .witnessed then .proved
    else .conditional

theorem classify_proved_iff (stmt : Digest) (as : AssumptionSet) (sat : SatStatus)
    (a : Attempt) :
    classify stmt as sat a = .proved ↔
      ∃ used au, a = .proof stmt used au ∧ au.ok = true ∧
        withinApproved as used = true ∧ sat = .witnessed := by
  cases a with
  | proof st used au =>
    by_cases hst : st = stmt
    · subst hst
      cases hau : au.ok <;> cases hw : withinApproved as used <;> cases sat <;>
        simp [classify, hau, hw] <;>
        first
        | exact ⟨_, _, ⟨rfl, rfl⟩, hau, hw⟩
        | exact ⟨_, _, ⟨rfl, rfl⟩, hau⟩
    · simp [classify, hst]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

theorem classify_conditional_iff (stmt : Digest) (as : AssumptionSet) (sat : SatStatus)
    (a : Attempt) :
    classify stmt as sat a = .conditional ↔
      ∃ used au, a = .proof stmt used au ∧ au.ok = true ∧ sat ≠ .contradictory ∧
        (withinApproved as used = false ∨ sat = .unchecked) := by
  cases a with
  | proof st used au =>
    by_cases hst : st = stmt
    · subst hst
      cases hau : au.ok <;> cases hw : withinApproved as used <;> cases sat <;>
        simp [classify, hau, hw] <;>
        first
        | exact ⟨_, _, ⟨rfl, rfl⟩, hau, hw⟩
        | exact ⟨_, _, ⟨rfl, rfl⟩, hau⟩
    · simp [classify, hst]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

theorem classify_refuted_iff (stmt : Digest) (as : AssumptionSet) (sat : SatStatus)
    (a : Attempt) :
    classify stmt as sat a = .refuted ↔ a = .counterexample true := by
  cases a with
  | proof st used au =>
    by_cases hst : st = stmt <;> cases hau : au.ok <;> cases hw : withinApproved as used <;>
      cases sat <;> simp [classify, hst, hau, hw]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

/-- REQ-28: timeouts and exhausted searches are UNKNOWN, never REFUTED or PROVED. -/
theorem search_failure_unknown (stmt : Digest) (as : AssumptionSet) (sat : SatStatus) :
    classify stmt as sat .timeout = .unknown ∧ classify stmt as sat .exhausted = .unknown :=
  ⟨rfl, rfl⟩

/-- REQ-29: a proof of an altered statement is never PROVED. -/
theorem altered_statement_not_proved (stmt st : Digest) (h : st ≠ stmt) (as : AssumptionSet)
    (sat : SatStatus) (used : AssumptionSet) (au : Audit) :
    classify stmt as sat (.proof st used au) ≠ .proved := by
  simp [classify, h]

/-- REQ-09: a proof that needs an unapproved assumption is at best CONDITIONAL. -/
theorem unapproved_assumption_not_proved (stmt : Digest) (as : AssumptionSet)
    (sat : SatStatus) (used : AssumptionSet) (au : Audit)
    (h : withinApproved as used = false) :
    classify stmt as sat (.proof stmt used au) ≠ .proved := by
  intro hp
  obtain ⟨_, _, he, _, hw, _⟩ := (classify_proved_iff _ _ _ _).1 hp
  cases he
  rw [h] at hw
  cases hw

theorem unwitnessed_not_proved (stmt : Digest) (as : AssumptionSet) (a : Attempt) :
    classify stmt as .unchecked a ≠ .proved ∧ classify stmt as .contradictory a ≠ .proved := by
  constructor <;> intro h <;> obtain ⟨_, _, _, _, _, hs⟩ := (classify_proved_iff _ _ _ _).1 h <;>
    cases hs

/-! ### Examples -/

def okAudit : Audit := ⟨true, true, true, true⟩

/-- Non-vacuity: PROVED is reachable, with no reference to any data snapshot. -/
example : classify "p" [("A1", "a1")] .witnessed (.proof "p" [("A1", "a1")] okAudit) = .proved :=
  by decide

/-- Using fewer assumptions than approved is still PROVED. -/
example : classify "p" [("A1", "a1")] .witnessed (.proof "p" [] okAudit) = .proved := by decide

/-- A candidate assumption awaiting approval yields CONDITIONAL. -/
example : classify "p" [("A1", "a1")] .witnessed
    (.proof "p" [("A1", "a1"), ("A2", "a2")] okAudit) = .conditional := by decide

/-- A modified approved assumption (other digest) is not an approved assumption. -/
example : classify "p" [("A1", "a1")] .witnessed (.proof "p" [("A1", "a1'")] okAudit)
    = .conditional := by decide

/-- Satisfiability not yet witnessed yields CONDITIONAL. -/
example : classify "p" [] .unchecked (.proof "p" [] okAudit) = .conditional := by decide

end Flowtract.V03

-- ===== frozen copy of formal/Flowtract/Identity.lean at 2d47d36bf81908818909df82bb299f8526c6e114 =====

/-!
# Flowtract.Identity — identity, approval binding, evidence and reuse
(REQ-04, REQ-14, REQ-15, REQ-29, REQ-36, REQ-39, REQ-42, REQ-44)

Digests are opaque strings computed outside the formal model. Their collision
resistance and the authenticity of approvers are external obligations
(`TrustBoundary`). The model binds *all* components by equality, so any change of any
component invalidates approval or reuse.
-/

namespace Flowtract.V03

inductive Mode where
  | full
  | delta
  | equivalence
  deriving DecidableEq, Repr

/-- What the requirement owner approves (per final table). -/
structure SpecIdentity where
  target : String
  /-- Commit of the requirement repository (may differ from the implementation repo). -/
  reqCommit : Digest
  mode : Mode
  /-- Active required propositions: id and digest of normalized statement + definitions. -/
  propositions : List (String × Digest)
  /-- Approved assumptions: id and digest. -/
  assumptions : List (String × Digest)
  /-- Approved observation projection for delta/equivalence (REQ-39). -/
  observationScope : Option Digest
  deriving DecidableEq, Repr

/-- What the evidence was produced against. -/
structure ImplIdentity where
  implCommit : Digest
  /-- Baseline commit for delta / equivalence (REQ-36). -/
  baselineCommit : Option Digest
  /-- Every node of the verified dependency closure with its compiled-SQL digest. -/
  closure : List (String × Digest)
  /-- Compilation settings, materialization, execution context. -/
  configuration : Digest
  semanticsVersion : String
  toolVersions : List (String × String)
  deriving DecidableEq, Repr

structure Approval where
  /-- Authenticity of the approver identity is an external obligation. -/
  approver : String
  spec : SpecIdentity
  deriving DecidableEq, Repr

def Approval.ValidFor (a : Approval) (s : SpecIdentity) : Prop := a.spec = s

/-- REQ-04: any change of the approved identity invalidates the approval. -/
theorem approval_invalid_of_change (a : Approval) (s : SpecIdentity) (h : a.spec ≠ s) :
    ¬ a.ValidFor s := h

/-- Evidence for one proposition. -/
structure ProofEvidence where
  propId : String
  statement : Digest
  assumptions : List (String × Digest)
  impl : ImplIdentity
  sat : SatStatus
  attempt : Attempt
  deriving DecidableEq, Repr

/-- Conservative reuse criterion (REQ-15, REQ-42): identical proposition, statement,
assumptions and *entire* implementation identity (including the transitive closure). -/
def reusable (ev : ProofEvidence) (propId : String) (statement : Digest)
    (assumptions : List (String × Digest)) (impl : ImplIdentity) : Bool :=
  ev.propId == propId && ev.statement == statement && ev.assumptions == assumptions &&
    ev.impl == impl

theorem reusable_sound (ev : ProofEvidence) (propId : String) (statement : Digest)
    (assumptions : List (String × Digest)) (impl : ImplIdentity)
    (h : reusable ev propId statement assumptions impl = true) :
    ev.propId = propId ∧ ev.statement = statement ∧ ev.assumptions = assumptions ∧
      ev.impl = impl := by
  simpa [reusable, and_assoc] using h

/-- Invalidation completeness for upstream changes: a change in any transitive
dependency's compiled SQL blocks reuse. -/
theorem closure_change_blocks_reuse (ev : ProofEvidence) (propId : String)
    (statement : Digest) (assumptions : List (String × Digest)) (impl : ImplIdentity)
    (h : ev.impl.closure ≠ impl.closure) :
    reusable ev propId statement assumptions impl = false := by
  cases hr : reusable ev propId statement assumptions impl
  · rfl
  · exact absurd (congrArg ImplIdentity.closure (reusable_sound _ _ _ _ _ hr).2.2.2) h

theorem semantics_change_blocks_reuse (ev : ProofEvidence) (propId : String)
    (statement : Digest) (assumptions : List (String × Digest)) (impl : ImplIdentity)
    (h : ev.impl.semanticsVersion ≠ impl.semanticsVersion) :
    reusable ev propId statement assumptions impl = false := by
  cases hr : reusable ev propId statement assumptions impl
  · rfl
  · exact absurd (congrArg ImplIdentity.semanticsVersion
      (reusable_sound _ _ _ _ _ hr).2.2.2) h

end Flowtract.V03

-- ===== frozen copy of formal/Flowtract/Gate.lean at 2d47d36bf81908818909df82bb299f8526c6e114 =====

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

namespace Flowtract.V03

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

end Flowtract.V03

-- ===== frozen copy of formal/Flowtract/Repository.lean at 2d47d36bf81908818909df82bb299f8526c6e114 =====

/-!
# Flowtract.Repository — persistent requirement sets (REQ-43, REQ-44, v0.4 要件蓄積型)

Per final table the requirement repository holds the set of active propositions (id and
statement digest). A transition from the old to the new active set is acceptable only
if every addition, modification and retirement is covered by an explicit approved
change record. Silent deletion or silent modification is rejected.
-/

namespace Flowtract.V03.Repository


structure Entry where
  id : String
  digest : Digest
  deriving DecidableEq, Repr

inductive ChangeKind where
  | add
  | modify
  | retire
  deriving DecidableEq, Repr

structure Change where
  kind : ChangeKind
  id : String
  newDigest : Option Digest
  approver : String
  deriving DecidableEq, Repr

def TransitionApproved (old new : List Entry) (log : List Change) : Prop :=
  (∀ e ∈ old, e ∈ new ∨
    ∃ c ∈ log, c.id = e.id ∧ (c.kind = .retire ∨ c.kind = .modify)) ∧
  (∀ e ∈ new, e ∈ old ∨
    ∃ c ∈ log, c.id = e.id ∧ c.newDigest = some e.digest ∧ (c.kind = .add ∨ c.kind = .modify)) ∧
  (∀ c ∈ log, c.kind = .retire → ∀ e ∈ new, e.id ≠ c.id)

def checkTransition (old new : List Entry) (log : List Change) : Bool :=
  old.all (fun e => new.contains e ||
    log.any fun c => c.id == e.id && (c.kind == .retire || c.kind == .modify)) &&
  new.all (fun e => old.contains e ||
    log.any fun c => c.id == e.id && c.newDigest == some e.digest &&
      (c.kind == .add || c.kind == .modify)) &&
  log.all (fun c => c.kind != .retire || new.all fun e => e.id != c.id)

theorem checkTransition_sound (old new : List Entry) (log : List Change)
    (h : checkTransition old new log = true) : TransitionApproved old new log := by
  simp only [checkTransition, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, List.any_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, and_assoc] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun c hc hr e he => ?_⟩
  rcases h3 c hc with h | h
  · exact absurd hr h
  · exact h e he

/-- Silent deletion is never approved. -/
theorem silent_deletion_rejected (old new : List Entry) (log : List Change) (e : Entry)
    (he : e ∈ old) (hn : e ∉ new) (hlog : ∀ c ∈ log, c.id ≠ e.id) :
    ¬ TransitionApproved old new log := by
  intro ⟨h1, _, _⟩
  rcases h1 e he with h | ⟨c, hc, hid, _⟩
  · exact hn h
  · exact hlog c hc hid

def p1 : Entry := ⟨"P1", "d1"⟩
def p2 : Entry := ⟨"P2", "d2"⟩

example : checkTransition [p1, p2] [p1] [] = false := by decide
example : checkTransition [p1, p2] [p1] [⟨.retire, "P2", none, "owner"⟩] = true := by decide
example : checkTransition [p1] [⟨"P1", "d1'"⟩] [] = false := by decide
example : checkTransition [p1] [⟨"P1", "d1'"⟩] [⟨.modify, "P1", some "d1'", "owner"⟩] = true := by
  decide

end Flowtract.V03.Repository

-- ===== frozen copy of formal/Flowtract/Dependency.lean at 2d47d36bf81908818909df82bb299f8526c6e114 =====

namespace Flowtract.V03.Dependency

structure Node where
  name : String
  declaredDeps : List String
  sqlRefs : List String
  deriving DecidableEq, Repr

structure Graph where
  nodes : List Node
  sources : List String
  deriving DecidableEq, Repr

def Graph.find? (g : Graph) (n : String) : Option Node := g.nodes.find? (·.name == n)

/-- Transitive dependency reachability from the target. -/
inductive Reach (g : Graph) (root : String) : String → Prop
  | refl : Reach g root root
  | step {m d : String} {node : Node} :
      Reach g root m → g.find? m = some node → d ∈ node.declaredDeps → Reach g root d

def ClosureSpec (g : Graph) (root : String) (S : List String) : Prop :=
  ∀ n, Reach g root n → n ∈ S ∨ n ∈ g.sources

def RefsConsistent (g : Graph) (S : List String) : Prop :=
  ∀ n ∈ S, ∃ node, g.find? n = some node ∧ ∀ x, x ∈ node.sqlRefs ↔ x ∈ node.declaredDeps

def nodeClosed (g : Graph) (S : List String) (n : String) : Bool :=
  match g.find? n with
  | none => false
  | some node =>
    node.declaredDeps.all (fun d => S.contains d || g.sources.contains d) &&
    node.sqlRefs.all (fun x => node.declaredDeps.contains x) &&
    node.declaredDeps.all (fun x => node.sqlRefs.contains x)

def checkClosure (g : Graph) (root : String) (S : List String) : Bool :=
  S.contains root && S.all (nodeClosed g S) &&
  g.sources.all (fun s => g.nodes.all (fun nd => nd.name != s))

theorem find?_name {g : Graph} {n : String} {node : Node} (h : g.find? n = some node) :
    node.name = n ∧ node ∈ g.nodes := by
  unfold Graph.find? at h
  exact ⟨by simpa using List.find?_some h, List.mem_of_find?_eq_some h⟩

theorem checkClosure_sound (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : ClosureSpec g root S ∧ RefsConsistent g S := by
  simp only [checkClosure, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at h
  obtain ⟨⟨hroot, hall⟩, hdisj⟩ := h
  have closed : ∀ n ∈ S, ∀ node, g.find? n = some node →
      (∀ d ∈ node.declaredDeps, d ∈ S ∨ d ∈ g.sources) ∧
      (∀ x, x ∈ node.sqlRefs ↔ x ∈ node.declaredDeps) := by
    intro n hn node hf
    have hc := hall n hn
    simp only [nodeClosed, hf, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    exact ⟨h1, fun x => ⟨h2 x, h3 x⟩⟩
  refine ⟨?_, ?_⟩
  · intro n hr
    induction hr with
    | refl => exact Or.inl hroot
    | @step m d node _ hf hd ih =>
      rcases ih with hm | hm
      · exact (closed m hm node hf).1 d hd
      · obtain ⟨hname, hmem⟩ := find?_name hf
        have := hdisj m hm node hmem
        simp [hname] at this
  · intro n hn
    have hc := hall n hn
    cases hf : g.find? n with
    | none => simp [nodeClosed, hf] at hc
    | some node => exact ⟨node, rfl, (closed n hn node hf).2⟩

/-! ### Examples -/

def exGraph : Graph :=
  { nodes := [{ name := "mart.sales", declaredDeps := ["stg.orders"], sqlRefs := ["stg.orders"] },
              { name := "stg.orders", declaredDeps := ["raw.orders"], sqlRefs := ["raw.orders"] }],
    sources := ["raw.orders"] }

/-- Positive: the complete closure is accepted. -/
example : checkClosure exGraph "mart.sales" ["mart.sales", "stg.orders"] = true := by decide

/-- Negative: a missing transitive dependency is rejected. -/
example : checkClosure exGraph "mart.sales" ["mart.sales"] = false := by decide

def hiddenSales : Node :=
  { name := "mart.sales", declaredDeps := ["stg.orders"], sqlRefs := ["stg.orders", "stg.customers"] }

def stgOrders : Node := { name := "stg.orders", declaredDeps := ["raw.orders"], sqlRefs := ["raw.orders"] }

def hiddenGraph : Graph := { nodes := [hiddenSales, stgOrders], sources := ["raw.orders"] }

def unresolvedGraph : Graph := { nodes := exGraph.nodes, sources := [] }

/-- Negative: a hidden dependency (referenced in SQL, not declared) is rejected. -/
example : checkClosure hiddenGraph "mart.sales" ["mart.sales", "stg.orders"] = false := by decide

/-- Negative: an unresolved dependency (neither compiled node nor declared source). -/
example : checkClosure unresolvedGraph "mart.sales" ["mart.sales", "stg.orders", "raw.orders"]
    = false := by decide

end Flowtract.V03.Dependency
