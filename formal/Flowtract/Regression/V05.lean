import Flowtract.Sql.Lowering
import Flowtract.Delta

/-!
# Flowtract.Regression.V05 — frozen v0.5 definitions (review target 145e4b55b4a5c7f0db9262949c48a05bfba31eb0)

Verbatim copy (imports, module docstrings and `open Flowtract` removed; namespaces moved
under `Flowtract.V05`) of the definitions examined by the third independent review.
Used only by `Flowtract.Regression.RV3` to show the defects RV-12..RV-16 / N-16 *before*
the fix. Not part of the specification. Imports the unchanged SQL fragment and `Delta`.
-/

-- ===== frozen copy of formal/Flowtract/Verdict.lean at 145e4b55b4a5c7f0db9262949c48a05bfba31eb0 =====

namespace Flowtract.V05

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

end Flowtract.V05

-- ===== frozen copy of formal/Flowtract/Identity.lean at 145e4b55b4a5c7f0db9262949c48a05bfba31eb0 =====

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

namespace Flowtract.V05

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
  /-- Baseline requirement commit for delta / equivalence (RV-10). -/
  baseReqCommit : Option Digest
  mode : Mode
  /-- Active required obligations (for `delta`: the added/changed ones only, REQ-37). -/
  propositions : List PropSpec
  /-- Table-wide approved assumptions (Q-05). -/
  commonAssumptions : AssumptionSet
  /-- Approved observation projection for delta/equivalence (REQ-39). -/
  observationScope : Option Digest
  /-- Approved preservation statement for delta/equivalence (RV-01, Q-06). -/
  preservationStatement : Option Digest
  /-- Approved assumptions of the preservation statement (RV-08). -/
  preservationAssumptions : AssumptionSet
  deriving DecidableEq, Repr

/-- Approved assumptions of one obligation: table-wide ∪ proposition-specific (Q-05). -/
def SpecIdentity.approvedFor (s : SpecIdentity) (p : PropSpec) : AssumptionSet :=
  s.commonAssumptions ++ p.localAssumptions

/-- Every approved assumption that a release must confirm on data: table-wide,
proposition-specific and preservation assumptions (Q-05, RV-08). -/
def SpecIdentity.allAssumptions (s : SpecIdentity) : AssumptionSet :=
  s.commonAssumptions ++ s.propositions.flatMap (·.localAssumptions) ++
    s.preservationAssumptions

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
  /-- Digest of the official CLI compiled artifact (Dataform compilation result / dbt
  manifest) from which the dependency graph is read (RV-09). -/
  compiledArtifact : Digest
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
  /-- Satisfiability artifact for the approved preservation assumptions (RV-08). -/
  approvedSat : SatArtifact
  /-- Satisfiability artifact for the assumptions the preservation proof uses (RV-08). -/
  usedSat : SatArtifact
  deriving DecidableEq, Repr

end Flowtract.V05

-- ===== frozen copy of formal/Flowtract/Dependency.lean at 145e4b55b4a5c7f0db9262949c48a05bfba31eb0 =====

namespace Flowtract.V05.Dependency

inductive NodeKind where
  | table
  | view
  | incremental
  | operation
  deriving DecidableEq, Repr

structure Node where
  name : String
  kind : NodeKind
  /-- Other names under which SQL may refer to this node (e.g. unqualified names). -/
  aliases : List String
  declaredDeps : List String
  sqlRefs : List String
  /-- Digest of the node's compiled SQL (bound into `ImplIdentity.closure`, RV-09). -/
  sqlDigest : String
  deriving DecidableEq, Repr

structure Graph where
  nodes : List Node
  sources : List String
  deriving DecidableEq, Repr

def Graph.find? (g : Graph) (n : String) : Option Node := g.nodes.find? (·.name == n)

/-- The implementation-identity view of a checked closure: every node with its compiled
SQL digest, in certificate order (RV-09). `none` if a name is not a compiled node. -/
def closureIdentity (g : Graph) (S : List String) : Option (List (String × String)) :=
  S.mapM fun n => (g.find? n).map fun nd => (n, nd.sqlDigest)

/-- Everything a reference string may denote. -/
def Graph.candidates (g : Graph) (ref : String) : List String :=
  (g.nodes.filter fun nd => nd.name == ref || nd.aliases.contains ref).map (·.name) ++
    g.sources.filter (· == ref)

/-- Unique resolution; `none` if unresolved or ambiguous. -/
def Graph.resolve (g : Graph) (ref : String) : Option String :=
  match g.candidates ref with
  | [x] => some x
  | _ => none

def nodeOk (g : Graph) (S : List String) (n : String) : Bool :=
  match g.find? n with
  | none => false
  | some node =>
    node.sqlRefs.all (fun r =>
      match g.resolve r with
      | some x => if x == n then node.kind == .incremental else node.declaredDeps.contains x
      | none => false) &&
    node.declaredDeps.all (fun d =>
      (g.sources.contains d || (S.contains d && decide (S.idxOf d < S.idxOf n))) &&
      node.sqlRefs.any (fun r => g.resolve r == some d))

def checkClosure (g : Graph) (root : String) (S : List String) : Bool :=
  decide (g.nodes.map (·.name)).Nodup && decide S.Nodup && S.contains root &&
    g.sources.all (fun s => g.nodes.all (fun nd => nd.name != s)) && S.all (nodeOk g S)

/-! ### Examples -/

end Flowtract.V05.Dependency

-- ===== frozen copy of formal/Flowtract/Repository.lean at 145e4b55b4a5c7f0db9262949c48a05bfba31eb0 =====

/-!
# Flowtract.Repository — persistent requirement sets (REQ-43, REQ-44; RV-04, RV-10)

The requirement repository holds, per final table and requirement commit, the active
obligations (`PropSpec`: key, statement, proposition-specific assumptions) and the
table-wide assumptions (`ReqVersion`). Entries are identified by their obligation key
`(id, kind)`.

A transition `old → new` of one table from one base version is valid only if

* keys are unique in `old`, `new` and the change log (one record per key);
* every change record **applies to this transition** (same table, same base version)
  and its kind matches the actual effect exactly:
  - `add`: key absent from `old`, the recorded entry is in `new`;
  - `modify`: the recorded old entry is in `old`, the recorded *different* new entry with
    the same key is in `new`;
  - `retire`: the recorded old entry is in `old`, the key is absent from `new`;
* every difference between `old` and `new` is covered by a record.

`deltaEntries` derives the added and modified obligations from the change log; the gate
uses it in delta mode (RV-10).
-/

namespace Flowtract.V05.Repository

/-- Content of the requirement repository for one table at one commit. -/
structure ReqVersion where
  entries : List PropSpec
  commonAssumptions : AssumptionSet
  deriving DecidableEq, Repr

inductive ChangeKind where
  | add
  | modify
  | retire
  deriving DecidableEq, Repr

structure Change where
  table : String
  /-- Requirement commit this change was approved against. -/
  baseVersion : Digest
  kind : ChangeKind
  key : String × ObligationKind
  old : Option PropSpec
  new : Option PropSpec
  approver : String
  deriving DecidableEq, Repr

structure Transition where
  table : String
  baseVersion : Digest
  old : List PropSpec
  new : List PropSpec
  log : List Change
  deriving DecidableEq, Repr

def Effect (t : Transition) (c : Change) : Prop :=
  match c.kind, c.old, c.new with
  | .add, none, some e => e.key = c.key ∧ (∀ x ∈ t.old, x.key ≠ c.key) ∧ e ∈ t.new
  | .modify, some e₀, some e₁ =>
    e₀.key = c.key ∧ e₁.key = c.key ∧ e₀ ≠ e₁ ∧ e₀ ∈ t.old ∧ e₁ ∈ t.new
  | .retire, some e₀, none => e₀.key = c.key ∧ e₀ ∈ t.old ∧ ∀ x ∈ t.new, x.key ≠ c.key
  | _, _, _ => False

def effectOk (t : Transition) (c : Change) : Bool :=
  match c.kind, c.old, c.new with
  | .add, none, some e => e.key == c.key && t.old.all (·.key != c.key) && t.new.contains e
  | .modify, some e₀, some e₁ =>
    e₀.key == c.key && e₁.key == c.key && e₀ != e₁ && t.old.contains e₀ && t.new.contains e₁
  | .retire, some e₀, none => e₀.key == c.key && t.old.contains e₀ && t.new.all (·.key != c.key)
  | _, _, _ => false

def checkTransition (t : Transition) : Bool :=
  decide (t.old.map PropSpec.key).Nodup && decide (t.new.map PropSpec.key).Nodup &&
  decide (t.log.map Change.key).Nodup &&
  t.log.all (fun c => c.table == t.table && c.baseVersion == t.baseVersion && effectOk t c) &&
  t.old.all (fun e => t.new.contains e || t.log.any (·.key == e.key)) &&
  t.new.all (fun e => t.old.contains e || t.log.any (·.key == e.key))

/-! ### Derived delta set (RV-10) -/

/-- Added and modified obligations, derived from the change log. -/
def deltaEntries (log : List Change) : List PropSpec :=
  log.filterMap fun c => if c.kind = .retire then none else c.new

/-! ### Examples -/

end Flowtract.V05.Repository

-- ===== frozen copy of formal/Flowtract/Gate.lean at 145e4b55b4a5c7f0db9262949c48a05bfba31eb0 =====

/-!
# Flowtract.Gate — checkers, proof gate, release gate
(REQ-17, REQ-24, REQ-26, REQ-27, REQ-43, D02, D06, I-01, I-05, Q-05, Q-06;
 RV-01, RV-02, RV-03, RV-07, RV-08, RV-09, RV-10, RV-11; N-05)

## Connection of checkers, propositions, identities, approvals, evidence and gates (RV-02)

* `Interp` is the *meaning* fixed by the trusted elaboration of the approved Lean files.
* `Checkers` are the trusted programs the gate **re-runs on stored artifacts**: kernel
  re-check, axiom audit, counterexample evaluator, satisfiability checkers, preservation
  checker, exactness table, data-check result reader, compiled-artifact reader (RV-09),
  requirement-repository reader (RV-10), release-policy registry and attestation verifier
  (RV-11).
* `CheckersSound σ c` lists, per checker, the implication from its result to the
  mathematical / real-world fact. These are the **external trust obligations**; they are
  hypotheses, never axioms.

## Acceptance conditions
* Proof gate (`GateValid`): well-formed approved spec, approval, **checked dependency
  closure bound to `ImplIdentity`** (RV-09), **required set equal to the active
  requirement set of the requirement commit** (full) or to the change-log delta (delta)
  (RV-10), every obligation PROVED without conflicting evidence (RV-07), and in delta /
  equivalence mode a PROVED preservation obligation under approved, satisfiable
  preservation assumptions (RV-01, RV-08) plus exactness (RV-05).
* Release gate (`ReleaseValid`): proof gate, every approved assumption (table-wide,
  proposition-specific, preservation) confirmed on the released snapshot, and every
  residual check and the organizational approval required by the **trusted release
  policy of the target** attested for the current implementation, snapshot and execution
  context by verified attestations (RV-11). No self-declared Boolean is consulted.

Both reference gates are proved sound **and complete** w.r.t. these conditions (N-05).
-/

namespace Flowtract.V05

/-! ## Release attestations and policy (RV-11) -/

inductive AttestKind where
  | residual (name : String)
  | orgApproval
  deriving DecidableEq, Repr

/-- A signed statement by `issuer` about `subject` in a given snapshot and execution
context. Authenticity and issuer authorization are checked by `Checkers.attestation`. -/
structure Attestation where
  kind : AttestKind
  issuer : String
  subject : ImplIdentity
  snapshot : Digest
  context : Digest
  record : Digest
  deriving DecidableEq, Repr

/-- Release policy of a target, read from the trusted organizational policy registry. -/
structure ReleasePolicy where
  residualChecks : List String
  approvers : List String
  deriving DecidableEq, Repr

/-! ## Meaning and checkers -/

structure Interp where
  holds : ImplIdentity → Digest → AssumptionSet → Prop
  sat : ImplIdentity → AssumptionSet → Prop
  weaken : ∀ i st (a b : AssumptionSet), (∀ x ∈ a, x ∈ b) → holds i st a → holds i st b
  /-- Model-level preservation (impl, baseline, scope, statement) under an assumption set. -/
  preservedModel : ImplIdentity → Digest → Digest → Digest → AssumptionSet → Prop
  presWeaken : ∀ i b sc st (a a' : AssumptionSet), (∀ x ∈ a, x ∈ a') →
    preservedModel i b sc st a → preservedModel i b sc st a'
  exact : ImplIdentity → Digest → Prop
  holdsOn : Digest → (String × Digest) → Prop
  /-- The real-world fact stated by an attestation (residual check passed / approval). -/
  attested : Attestation → Prop

structure Checkers where
  kernel : ImplIdentity → Digest → AssumptionSet → Digest → Bool
  audit : Digest → Bool
  counterexample : ImplIdentity → Digest → AssumptionSet → Digest → Bool
  satWitness : ImplIdentity → AssumptionSet → Digest → Bool
  satRefutation : ImplIdentity → AssumptionSet → Digest → Bool
  preservation : ImplIdentity → Digest → Digest → Digest → AssumptionSet → Digest → Bool
  preservationCex : ImplIdentity → Digest → Digest → Digest → AssumptionSet → Digest → Bool
  exact : ImplIdentity → Digest → Bool
  dataCheck : Digest → (String × Digest) → Digest → Option Bool
  /-- Reader of the official compiled artifact (RV-09). -/
  graph : Digest → Option Dependency.Graph
  /-- Reader of the requirement repository: commit, table → version content (RV-10). -/
  reqStore : Digest → String → Option Repository.ReqVersion
  /-- Reader of the approved change log between two requirement commits (RV-10). -/
  reqLog : Digest → Digest → String → Option (List Repository.Change)
  /-- Organizational release-policy registry (RV-11). -/
  policy : String → Option ReleasePolicy
  /-- Attestation verifier: `some true` authentic and positive, `some false` authentic
  and negative, `none` not authentic / unreadable (RV-11). -/
  attestation : Attestation → Option Bool

def satResult (c : Checkers) (i : ImplIdentity) (as : AssumptionSet) : SatArtifact → SatResult
  | .witness d => if c.satWitness i as d then .witnessed else .unchecked
  | .contradiction d => if c.satRefutation i as d then .contradictory else .unchecked
  | .none => .unchecked

/-- Observation of one attempt, recomputed by the checkers (RV-02). `proofCheck` and
`cexCheck` are the statement-specific checkers; `approved` the approved assumptions. -/
def observeWith (c : Checkers) (i : ImplIdentity) (proofCheck : AssumptionSet → Digest → Bool)
    (cexCheck : Digest → Bool) (stmtOk : Bool) (approved : AssumptionSet)
    (a : Artifact) (aSat uSat : SatArtifact) : Observation :=
  match a with
  | .proof prf used =>
    .proof stmtOk (proofCheck used prf && c.audit prf) (withinApproved approved used)
      (satResult c i approved aSat) (satResult c i used uSat)
  | .counterexample w => .counterexample (cexCheck w)
  | .timeout => .timeout
  | .exhausted => .exhausted
  | .unsupported => .unsupported
  | .toolFailure => .toolFailure

def evidenceVerdict (c : Checkers) (i : ImplIdentity) (s : SpecIdentity) (p : PropSpec)
    (e : ProofEvidence) : Verdict :=
  classify (observeWith c i (fun used prf => c.kernel i p.statement used prf)
    (fun w => c.counterexample i p.statement (s.approvedFor p) w) (e.statement == p.statement)
    (s.approvedFor p) e.artifact e.approvedSat e.usedSat)

/-! ## Generic acceptance patterns -/

/-- Some relevant item is PROVED and no relevant item is REFUTED / INVALID (RV-07). -/
def provedNoConflict {α : Type} (xs : List α) (rel : α → Bool) (v : α → Verdict) : Bool :=
  xs.any (fun x => rel x && v x == .proved) &&
  xs.all (fun x => !rel x || (v x != .refuted && v x != .invalidAssumptions))

/-- Some relevant item is positively confirmed and every relevant item is (RV-07). -/
def confirmedBy {α : Type} (xs : List α) (rel ok : α → Bool) : Bool :=
  xs.any (fun x => rel x && ok x) && xs.all (fun x => !rel x || ok x)

def sameSet {α : Type} [DecidableEq α] (a b : List α) : Bool := a.all b.contains && b.all a.contains

/-! ## Proof gate -/

structure Request where
  target : String
  spec : SpecIdentity
  approval : Option Approval
  impl : ImplIdentity
  /-- Topological-order certificate for the dependency closure (untrusted, checked). -/
  closureOrder : List String
  evidence : List ProofEvidence
  preservation : List PreservationEvidence
  deriving DecidableEq, Repr

def relevant (r : Request) (p : PropSpec) (e : ProofEvidence) : Bool :=
  e.key == p.key && e.impl == r.impl

def approvalOk (r : Request) : Bool :=
  match r.approval with
  | some a => a.spec == r.spec
  | none => false

/-! ### RV-09: dependency closure bound to the implementation identity -/

def closureOk (c : Checkers) (r : Request) : Bool :=
  match c.graph r.impl.compiledArtifact with
  | some g => Dependency.checkClosure g r.spec.target r.closureOrder &&
      Dependency.closureIdentity g r.closureOrder == some r.impl.closure
  | none => false

/-! ### RV-10: required set = active requirement set / derived delta -/

def modeReqOk (c : Checkers) (r : Request) (head : Repository.ReqVersion) : Bool :=
  match r.spec.mode with
  | .full => sameSet r.spec.propositions head.entries
  | .delta =>
    match r.spec.baseReqCommit with
    | none => false
    | some b =>
      match c.reqStore b r.spec.target, c.reqLog b r.spec.reqCommit r.spec.target with
      | some base, some log =>
        base.commonAssumptions == head.commonAssumptions &&
        Repository.checkTransition ⟨r.spec.target, b, base.entries, head.entries, log⟩ &&
        sameSet r.spec.propositions (Repository.deltaEntries log)
      | _, _ => false
  | .equivalence =>
    match r.spec.baseReqCommit with
    | none => false
    | some b =>
      match c.reqStore b r.spec.target with
      | some base => base == head && r.spec.propositions.isEmpty
      | none => false

def requirementsOk (c : Checkers) (r : Request) : Bool :=
  match c.reqStore r.spec.reqCommit r.spec.target with
  | none => false
  | some head => head.commonAssumptions == r.spec.commonAssumptions && modeReqOk c r head

/-! ### RV-01 / RV-05 / RV-08: preservation obligation -/

def presMatch (r : Request) (b sc : Digest) (pe : PreservationEvidence) : Bool :=
  pe.impl == r.impl && pe.baseline == b && pe.scope == sc

/-- Verdict of preservation evidence under the approved preservation assumptions (RV-08):
the same classification as ordinary obligations, so approved-set satisfiability is
required and contradictory assumptions yield INVALID_ASSUMPTIONS. -/
def presVerdict (c : Checkers) (r : Request) (b sc st : Digest) (pe : PreservationEvidence) :
    Verdict :=
  classify (observeWith c r.impl (fun used prf => c.preservation r.impl b sc st used prf)
    (fun w => c.preservationCex r.impl b sc st r.spec.preservationAssumptions w)
    (pe.statement == st) r.spec.preservationAssumptions pe.artifact pe.approvedSat pe.usedSat)

def preservationOk (c : Checkers) (r : Request) : Bool :=
  match r.spec.mode with
  | .full => true
  | _ =>
    match r.impl.baselineCommit, r.spec.observationScope, r.spec.preservationStatement with
    | some b, some sc, some st =>
      c.exact r.impl b && provedNoConflict r.preservation (presMatch r b sc) (presVerdict c r b sc st)
    | _, _, _ => false

/-! ### The proof gate -/

def obligationsOk (c : Checkers) (r : Request) : Bool :=
  r.spec.propositions.all fun p =>
    provedNoConflict r.evidence (relevant r p) (evidenceVerdict c r.impl r.spec p)

/-- Executable reference proof gate. -/
def gate (c : Checkers) (r : Request) : Bool :=
  decide r.spec.WellFormed && r.spec.target == r.target &&
    (!r.spec.propositions.isEmpty || r.spec.mode != .full) && approvalOk r &&
    closureOk c r && requirementsOk c r && obligationsOk c r && preservationOk c r

/-! ### Semantic consequences -/

/-! ### Rejection theorems (hold for every sound gate) -/

/-! ## Release gate (I-01, D06, REQ-27, RV-07, RV-11) -/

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
  /-- Execution context of that run (environment, run id). -/
  context : Digest
  checks : List CheckRecord
  attestations : List Attestation
  deriving DecidableEq, Repr

def checkRel (rr : ReleaseRequest) (a : String × Digest) (k : CheckRecord) : Bool :=
  k.assumption == a && k.snapshot == rr.snapshot

def checkPass (c : Checkers) (a : String × Digest) (k : CheckRecord) : Bool :=
  c.dataCheck k.snapshot a k.result == some true

/-- Attestation bound to the current implementation, snapshot and execution context. -/
def attBound (rr : ReleaseRequest) (a : Attestation) : Bool :=
  a.subject == rr.proof.impl && a.snapshot == rr.snapshot && a.context == rr.context

def residualRel (rr : ReleaseRequest) (name : String) (a : Attestation) : Bool :=
  a.kind == .residual name && attBound rr a

def orgRel (rr : ReleaseRequest) (pol : ReleasePolicy) (a : Attestation) : Bool :=
  a.kind == .orgApproval && pol.approvers.contains a.issuer && attBound rr a

def attPass (c : Checkers) (a : Attestation) : Bool := c.attestation a == some true

def policyOk (c : Checkers) (rr : ReleaseRequest) : Bool :=
  match c.policy rr.proof.spec.target with
  | some pol =>
    pol.residualChecks.all (fun n => confirmedBy rr.attestations (residualRel rr n) (attPass c)) &&
    confirmedBy rr.attestations (orgRel rr pol) (attPass c)
  | none => false

def releaseGate (c : Checkers) (rr : ReleaseRequest) : Bool :=
  gate c rr.proof &&
    rr.proof.spec.allAssumptions.all (fun a => confirmedBy rr.checks (checkRel rr a) (checkPass c a)) &&
    policyOk c rr

/-! ## CI gate selection (I-05) -/

end Flowtract.V05

-- ===== frozen copy of formal/Flowtract/Pipeline.lean at 145e4b55b4a5c7f0db9262949c48a05bfba31eb0 =====

/-!
# Flowtract.Pipeline — from implementation identity to pipeline semantics (N-02, RV-09)

* `RunDag`: composed semantics of a dependency closure executed in its topological
  order. Each node reads the current database and writes its output under its own name.
  An incremental node that reads its own name sees the **previous state** of its target
  (RV-06 state reference) because the write happens after the read. A failing or
  diverging node aborts the run (no partial result is observable).
* `pipelineNodes`: the closure recorded in `ImplIdentity.closure` (node names and
  compiled-SQL digests, bound to the checked compiled graph by the gate, RV-09) mapped
  to resolved queries by a trusted `Resolver` (GoogleSQL resolution of the compiled
  SQL; external obligation).
* `implSemantics`: the source semantics of the implementation identity for a target.
* `runDag_lower` / `dagLowering_sound`: lowering every node preserves the composed
  semantics (proved from `Sql.lowerQ_sound`).
* `runDag_mono`: node-level conformance implies pipeline-level conformance.
* `pipelineInterp`: an `Interp` whose `holds` is correctness of exactly this semantics,
  so `Gate.gate_semantic_sound` speaks about the pipeline denoted by the identity.
-/

namespace Flowtract.V05.Pipeline

open Flowtract.Sql

def setTable (db : Database) (n : String) (t : Table) : Database :=
  fun x => if x = n then some t else db x

inductive RunDag {α : Type} (sem : α → Semantics Database Table) :
    List (String × α) → Database → Outcome Database → Prop
  | nil (db : Database) : RunDag sem [] db (.success db)
  | step {n : String} {a : α} {rest : List (String × α)} {db : Database} {t : Table}
      {o : Outcome Database} :
      sem a db (.success t) → RunDag sem rest (setTable db n t) o → RunDag sem ((n, a) :: rest) db o
  | fail {n : String} {a : α} {rest : List (String × α)} {db : Database} :
      sem a db .failure → RunDag sem ((n, a) :: rest) db .failure
  | diverge {n : String} {a : α} {rest : List (String × α)} {db : Database} :
      sem a db .divergence → RunDag sem ((n, a) :: rest) db .divergence

/-- Observable result for a target table. -/
def output (target : String) : Outcome Database → Outcome Table
  | .success db =>
    match db target with
    | some t => .success t
    | none => .failure
  | .failure => .failure
  | .divergence => .divergence

def dagSem {α : Type} (sem : α → Semantics Database Table) (nodes : List (String × α))
    (target : String) : Semantics Database Table :=
  fun db o => ∃ o', RunDag sem nodes db o' ∧ output target o' = o

/-! ## From implementation identity to semantics -/

/-- Trusted resolution of compiled SQL (by digest) to a resolved query. -/
structure Resolver where
  query : Digest → Option Query

def pipelineNodes (res : Resolver) (i : ImplIdentity) : Option (List (String × Query)) :=
  i.closure.mapM fun nd => (res.query nd.2).map fun q => (nd.1, q)

def implSemantics (fnSem : FnSem) (res : Resolver) (i : ImplIdentity) (target : String) :
    Option (Semantics Database Table) :=
  (pipelineNodes res i).map fun nodes => dagSem (srcSem fnSem) nodes target

/-- The meaning of a statement for an implementation identity: correctness of the
pipeline denoted by that identity. Assumptions are predicates on input databases; an
assumption set is their conjunction. Unresolvable identities make every statement false
(fail closed). -/
def pipelineInterp (fnSem : FnSem) (res : Resolver) (target : String)
    (assumption : String × Digest → Database → Prop)
    (post : Digest → Database → Table → Prop) (requireSuccess : Digest → Bool)
    (baselineSem : Digest → Option (Semantics Database Table)) (obs : Digest → Table → Table)
    (exact : ImplIdentity → Digest → Prop) (holdsOn : Digest → (String × Digest) → Prop)
    (attested : Attestation → Prop) : Interp where
  holds i st as := ∃ sem, implSemantics fnSem res i target = some sem ∧
    Correct sem ⟨fun x => ∀ a ∈ as, assumption a x, post st, requireSuccess st⟩
  sat _ as := ∃ x, ∀ a ∈ as, assumption a x
  weaken := by
    intro i st a b hab ⟨sem, hsem, hc⟩
    exact ⟨sem, hsem, correct_of_stronger_assumptions
      (c := ⟨fun x => ∀ y ∈ a, assumption y x, post st, requireSuccess st⟩)
      (fun x hx y hy => hx y (hab y hy)) rfl rfl hc⟩
  preservedModel i b sc _ as := ∃ sem old, implSemantics fnSem res i target = some sem ∧
    baselineSem b = some old ∧
    Preserves (fun x => ∀ a ∈ as, assumption a x) old (obs sc) sem (obs sc)
  presWeaken := by
    intro i b sc st a a' hab ⟨sem, old, hs, ho, hp⟩
    exact ⟨sem, old, hs, ho, fun x hx => hp x (fun y hy => hx y (hab y hy))⟩
  exact := exact
  holdsOn := holdsOn
  attested := attested

/-! ## Examples -/

end Flowtract.V05.Pipeline
