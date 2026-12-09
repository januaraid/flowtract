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

/-! ### Examples -/

def okAudit : Audit := ⟨true, true, true, true⟩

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

/-- Evidence for one proposition. -/
structure ProofEvidence where
  propId : String
  statement : Digest
  assumptions : List (String × Digest)
  impl : ImplIdentity
  sat : SatStatus
  attempt : Attempt
  deriving DecidableEq, Repr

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

def releaseGate (rr : ReleaseRequest) : Bool :=
  gate rr.proof && confirmed rr && rr.residualChecksPassed && rr.orgPolicyApproved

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

def checkTransition (old new : List Entry) (log : List Change) : Bool :=
  old.all (fun e => new.contains e ||
    log.any fun c => c.id == e.id && (c.kind == .retire || c.kind == .modify)) &&
  new.all (fun e => old.contains e ||
    log.any fun c => c.id == e.id && c.newDigest == some e.digest &&
      (c.kind == .add || c.kind == .modify)) &&
  log.all (fun c => c.kind != .retire || new.all fun e => e.id != c.id)

def p1 : Entry := ⟨"P1", "d1"⟩
def p2 : Entry := ⟨"P2", "d2"⟩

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

/-! ### Examples -/

end Flowtract.V03.Dependency
