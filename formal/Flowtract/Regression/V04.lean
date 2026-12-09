/-!
# Flowtract.Regression.V04 — frozen v0.4 definitions (review target a3ba0f7e2b15b86023303b44fac0cc96d4a67079)

Verbatim copy (imports, module docstrings and `open Flowtract` removed; namespaces moved
under `Flowtract.V04`) of the definitions examined by the second independent review.
Used only by `Flowtract.Regression.RV2` to show the defects RV-08..RV-11 *before* the
fix. Not part of the specification.
-/

-- ===== frozen copy of formal/Flowtract/Verdict.lean at a3ba0f7e2b15b86023303b44fac0cc96d4a67079 =====

namespace Flowtract.V04

abbrev Digest := String

/-- Assumption references: id and digest of the approved definition. -/
abbrev AssumptionSet := List (String × Digest)

inductive Verdict where
  | proved
  | conditional
  | refuted
  | unknown
  | unsupported
  | invalidAssumptions
  | error
  deriving DecidableEq, Repr

/-- Q-07: postcondition (partial correctness) and success guarantee are judged apart. -/
inductive ObligationKind where
  | post
  | success
  deriving DecidableEq, Repr

/-- Result of a satisfiability checker on a stored witness / refutation artifact. -/
inductive SatResult where
  | witnessed
  | contradictory
  | unchecked
  deriving DecidableEq, Repr

/-- What the trusted checkers established about one attempt. -/
inductive Observation where
  | proof (statementMatches : Bool) (kernelAndAuditOk : Bool) (withinApproved : Bool)
      (approvedSat : SatResult) (usedSat : SatResult)
  | counterexample (valid : Bool)
  | timeout
  | exhausted
  | unsupported
  | toolFailure
  deriving DecidableEq, Repr

/-- Every assumption used by the proof is an approved one (same id and digest). -/
def withinApproved (approved used : AssumptionSet) : Bool := used.all approved.contains

def classify : Observation → Verdict
  | .toolFailure => .error
  | .unsupported => .unsupported
  | .timeout => .unknown
  | .exhausted => .unknown
  | .counterexample v => if v then .refuted else .error
  | .proof sm ok w aS uS =>
    if sm = false then .error
    else if ok = false then .error
    else if aS = .contradictory ∨ uS = .contradictory then .invalidAssumptions
    else if w = true then (if aS = .witnessed then .proved else .unknown)
    else if aS = .witnessed ∧ uS = .witnessed then .conditional
    else .unknown

end Flowtract.V04

-- ===== frozen copy of formal/Flowtract/Identity.lean at a3ba0f7e2b15b86023303b44fac0cc96d4a67079 =====

/-!
# Flowtract.Identity — identity, approval binding, evidence artifacts and reuse
(REQ-04, REQ-14, REQ-15, REQ-29, REQ-36, REQ-39, REQ-42, REQ-44; Q-05, Q-07, RV-02, RV-06)

Digests are opaque strings computed outside the formal model. Their collision
resistance and the authenticity of approvers are external obligations (Q-08: concrete
mechanisms are chosen in architecture design; the required guarantee is that equal
digests denote equal content and that an `Approval` was issued by the named owner).

Evidence records carry **artifacts** (proof terms, witnesses, counterexamples by digest),
not claims such as "audit passed": all verdict-relevant facts are recomputed by the
trusted checkers in `Flowtract.Gate` (RV-02).
-/

namespace Flowtract.V04

inductive Mode where
  | full
  | delta
  | equivalence
  deriving DecidableEq, Repr

/-- One approved required obligation (Q-07: `kind` separates postcondition and success
guarantee; Q-05: proposition-specific assumptions). -/
structure PropSpec where
  id : String
  kind : ObligationKind
  statement : Digest
  localAssumptions : AssumptionSet
  deriving DecidableEq, Repr

def PropSpec.key (p : PropSpec) : String × ObligationKind := (p.id, p.kind)

/-- What the requirement owner approves (per final table). -/
structure SpecIdentity where
  target : String
  /-- Commit of the requirement repository (may differ from the implementation repo). -/
  reqCommit : Digest
  mode : Mode
  /-- Active required obligations (for `delta`: the added/changed ones only, REQ-37). -/
  propositions : List PropSpec
  /-- Table-wide approved assumptions (Q-05). -/
  commonAssumptions : AssumptionSet
  /-- Approved observation projection for delta/equivalence (REQ-39). -/
  observationScope : Option Digest
  /-- Approved preservation statement for delta/equivalence (RV-01, Q-06). -/
  preservationStatement : Option Digest
  deriving DecidableEq, Repr

/-- Approved assumptions of one obligation: table-wide ∪ proposition-specific (Q-05). -/
def SpecIdentity.approvedFor (s : SpecIdentity) (p : PropSpec) : AssumptionSet :=
  s.commonAssumptions ++ p.localAssumptions

def SpecIdentity.allAssumptions (s : SpecIdentity) : AssumptionSet :=
  s.commonAssumptions ++ s.propositions.flatMap (·.localAssumptions)

/-- RV-06: obligation keys are unique and an assumption id never denotes two different
definitions. -/
def SpecIdentity.WellFormed (s : SpecIdentity) : Prop :=
  (s.propositions.map PropSpec.key).Nodup ∧
  ∀ a ∈ s.allAssumptions, ∀ b ∈ s.allAssumptions, a.1 = b.1 → a.2 = b.2

instance (s : SpecIdentity) : Decidable s.WellFormed := by
  unfold SpecIdentity.WellFormed; infer_instance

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
  /-- Authenticity of the approver identity is an external obligation (Q-08). -/
  approver : String
  spec : SpecIdentity
  deriving DecidableEq, Repr

/-- Stored satisfiability artifact for an assumption set. -/
inductive SatArtifact where
  | witness (d : Digest)
  | contradiction (d : Digest)
  | none
  deriving DecidableEq, Repr

/-- Stored result of one attempt. -/
inductive Artifact where
  /-- Proof term (by digest) and the assumptions it depends on. -/
  | proof (proofDigest : Digest) (used : AssumptionSet)
  | counterexample (witness : Digest)
  | timeout
  | exhausted
  | unsupported
  | toolFailure
  deriving DecidableEq, Repr

/-- Evidence for one obligation. -/
structure ProofEvidence where
  key : String × ObligationKind
  statement : Digest
  impl : ImplIdentity
  artifact : Artifact
  /-- Satisfiability artifact for the obligation's *approved* assumption set (RV-03). -/
  approvedSat : SatArtifact
  /-- Satisfiability artifact for the set the proof *uses* (RV-03). -/
  usedSat : SatArtifact
  deriving DecidableEq, Repr

/-- Evidence for the preservation obligation of delta / equivalence mode (RV-01). -/
structure PreservationEvidence where
  impl : ImplIdentity
  baseline : Digest
  scope : Digest
  statement : Digest
  artifact : Artifact
  deriving DecidableEq, Repr

end Flowtract.V04

-- ===== frozen copy of formal/Flowtract/Gate.lean at a3ba0f7e2b15b86023303b44fac0cc96d4a67079 =====

/-!
# Flowtract.Gate — checkers, proof gate, release gate
(REQ-17, REQ-24, REQ-27, D02, D06, I-01, I-05, Q-05, Q-06; RV-01, RV-02, RV-03, RV-07)

## Connection of checkers, propositions, identities, approvals, evidence and gates (RV-02)

* `Interp` is the *meaning* fixed by the trusted elaboration of the approved Lean files:
  which mathematical proposition a statement digest denotes for an implementation
  identity under an assumption set (`holds`), satisfiability of assumption sets, model
  preservation, engine exactness, and assumption truth on a data snapshot.
* `Checkers` are the trusted programs the gate **re-runs on stored artifacts** (kernel
  re-check, axiom audit, counterexample evaluator, satisfiability witness / refutation
  checkers, preservation checker, exactness table, data-check result reader).
* `CheckersSound σ c` states, per checker, the implication from its `true` result to the
  mathematical fact. These are the **external trust obligations** (kernel correctness,
  evaluator correctness, engine conformance tables, snapshot binding). They are
  hypotheses of the theorems below, never axioms, and nothing is "guaranteed" without
  them. A Boolean copied from a report is never consulted: `observe` recomputes every
  verdict-relevant fact from artifacts.

`gate_semantic_sound` / `releaseGate_semantic_sound` then derive, from a passing gate
and sound checkers, the mathematical propositions for the *current* implementation
identity under the *approved* assumptions.
-/

namespace Flowtract.V04

/-! ## Meaning and checkers -/

structure Checkers where
  kernel : ImplIdentity → Digest → AssumptionSet → Digest → Bool
  audit : Digest → Bool
  counterexample : ImplIdentity → Digest → AssumptionSet → Digest → Bool
  satWitness : ImplIdentity → AssumptionSet → Digest → Bool
  satRefutation : ImplIdentity → AssumptionSet → Digest → Bool
  preservation : ImplIdentity → Digest → Digest → Digest → Digest → Bool
  preservationCex : ImplIdentity → Digest → Digest → Digest → Digest → Bool
  exact : ImplIdentity → Digest → Bool
  dataCheck : Digest → (String × Digest) → Digest → Option Bool

def satResult (c : Checkers) (i : ImplIdentity) (as : AssumptionSet) : SatArtifact → SatResult
  | .witness d => if c.satWitness i as d then .witnessed else .unchecked
  | .contradiction d => if c.satRefutation i as d then .contradictory else .unchecked
  | .none => .unchecked

/-- Observation recomputed from artifacts by the trusted checkers (RV-02). -/
def observe (c : Checkers) (i : ImplIdentity) (s : SpecIdentity) (p : PropSpec)
    (e : ProofEvidence) : Observation :=
  match e.artifact with
  | .proof prf used =>
    .proof (e.statement == p.statement) (c.kernel i p.statement used prf && c.audit prf)
      (withinApproved (s.approvedFor p) used) (satResult c i (s.approvedFor p) e.approvedSat)
      (satResult c i used e.usedSat)
  | .counterexample w => .counterexample (c.counterexample i p.statement (s.approvedFor p) w)
  | .timeout => .timeout
  | .exhausted => .exhausted
  | .unsupported => .unsupported
  | .toolFailure => .toolFailure

def evidenceVerdict (c : Checkers) (i : ImplIdentity) (s : SpecIdentity) (p : PropSpec)
    (e : ProofEvidence) : Verdict :=
  classify (observe c i s p e)

/-! ## Proof gate -/

structure Request where
  target : String
  spec : SpecIdentity
  approval : Option Approval
  impl : ImplIdentity
  evidence : List ProofEvidence
  preservation : List PreservationEvidence
  deriving DecidableEq, Repr

def relevant (r : Request) (p : PropSpec) (e : ProofEvidence) : Bool :=
  e.key == p.key && e.impl == r.impl

/-- At least one PROVED evidence and no REFUTED / INVALID_ASSUMPTIONS evidence for the
same obligation and identity (RV-07). -/
def obligationOk (c : Checkers) (r : Request) (p : PropSpec) : Bool :=
  r.evidence.any (fun e => relevant r p e && evidenceVerdict c r.impl r.spec p e == .proved) &&
  r.evidence.all (fun e => !relevant r p e ||
    (evidenceVerdict c r.impl r.spec p e != .refuted &&
     evidenceVerdict c r.impl r.spec p e != .invalidAssumptions))

def presProved (c : Checkers) (r : Request) (b sc st : Digest) (pe : PreservationEvidence) :
    Bool :=
  pe.impl == r.impl && pe.baseline == b && pe.scope == sc && pe.statement == st &&
    match pe.artifact with
    | .proof prf _ => c.preservation r.impl b sc st prf && c.audit prf
    | _ => false

def presNoCex (c : Checkers) (r : Request) (b sc st : Digest) (pe : PreservationEvidence) :
    Bool :=
  !(pe.impl == r.impl && pe.baseline == b && pe.scope == sc) ||
    match pe.artifact with
    | .counterexample w => !c.preservationCex r.impl b sc st w
    | _ => true

/-- RV-01 / Q-06: in delta and equivalence mode, baseline, approved scope, approved
preservation statement, exactness certificate (RV-05) and a checked preservation proof
without conflicting counterexample are all mandatory. -/
def preservationOk (c : Checkers) (r : Request) : Bool :=
  match r.spec.mode with
  | .full => true
  | _ =>
    match r.impl.baselineCommit, r.spec.observationScope, r.spec.preservationStatement with
    | some b, some sc, some st =>
      c.exact r.impl b && r.preservation.any (presProved c r b sc st) &&
        r.preservation.all (presNoCex c r b sc st)
    | _, _, _ => false

def approvalOk (r : Request) : Bool :=
  match r.approval with
  | some a => a.spec == r.spec
  | none => false

/-- Executable reference proof gate. -/
def gate (c : Checkers) (r : Request) : Bool :=
  decide r.spec.WellFormed && r.spec.target == r.target &&
    (!r.spec.propositions.isEmpty || r.spec.mode != .full) && approvalOk r &&
    r.spec.propositions.all (obligationOk c r) && preservationOk c r

/-! ### Rejection theorems (hold for every sound gate) -/

/-! ## Release gate (I-01, D06, REQ-27, RV-07) -/

structure CheckRecord where
  assumption : String × Digest
  snapshot : Digest
  /-- Stored result artifact; read by the trusted `dataCheck`, never a reported flag. -/
  result : Digest
  deriving DecidableEq, Repr

structure ReleaseRequest where
  proof : Request
  /-- Data snapshot read by the run being released. -/
  snapshot : Digest
  checks : List CheckRecord
  residualChecksPassed : Bool
  orgPolicyApproved : Bool
  deriving DecidableEq, Repr

/-- Confirmed: at least one passing check on the released snapshot and every check of
that assumption on that snapshot passes (no failing or unreadable record, RV-07). -/
def assumptionConfirmed (c : Checkers) (rr : ReleaseRequest) (a : String × Digest) : Bool :=
  rr.checks.any (fun k => k.assumption == a && k.snapshot == rr.snapshot &&
    c.dataCheck k.snapshot a k.result == some true) &&
  rr.checks.all (fun k => !(k.assumption == a && k.snapshot == rr.snapshot) ||
    c.dataCheck k.snapshot a k.result == some true)

def releaseGate (c : Checkers) (rr : ReleaseRequest) : Bool :=
  gate c rr.proof && rr.proof.spec.allAssumptions.all (assumptionConfirmed c rr) &&
    rr.residualChecksPassed && rr.orgPolicyApproved

/-! ## CI gate selection (I-05) -/

end Flowtract.V04

-- ===== frozen copy of formal/Flowtract/Repository.lean at a3ba0f7e2b15b86023303b44fac0cc96d4a67079 =====

/-!
# Flowtract.Repository — persistent requirement sets (REQ-43, REQ-44; RV-04)

Per final table the requirement repository holds the active obligations (id and
statement digest). A transition `old → new` of one table at one base version is valid
only if

* ids are unique in `old`, `new` and the change log (one record per id);
* every change record **applies to this transition** (same table, same base version)
  and its kind matches the actual effect exactly:
  - `add`: id absent from `old`, present in `new` with the recorded digest;
  - `modify`: id present in `old` with the recorded old digest and in `new` with a
    *different* recorded new digest;
  - `retire`: id present in `old` with the recorded old digest and absent from `new`;
* every difference between `old` and `new` is covered by a record.

Consequences (proved): removal needs a `retire` record (`removal_requires_retire`); a
`modify` record can never delete; records of another table / base version or records
without effect are rejected.
-/

namespace Flowtract.V04.Repository

/-! ### Examples -/

end Flowtract.V04.Repository

-- ===== frozen copy of formal/Flowtract/Dependency.lean at a3ba0f7e2b15b86023303b44fac0cc96d4a67079 =====

namespace Flowtract.V04.Dependency

/-! ### Examples -/

end Flowtract.V04.Dependency
