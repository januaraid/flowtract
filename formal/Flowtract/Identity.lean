import Flowtract.Verdict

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

namespace Flowtract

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

def Approval.ValidFor (a : Approval) (s : SpecIdentity) : Prop := a.spec = s

/-- REQ-04: any change of the approved identity invalidates the approval. -/
theorem approval_invalid_of_change (a : Approval) (s : SpecIdentity) (h : a.spec ≠ s) :
    ¬ a.ValidFor s := h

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

/-- Conservative reuse criterion (REQ-15, REQ-42): same obligation, statement and
*entire* implementation identity (including the transitive closure). Reused evidence is
still re-checked by the gate under the current approved assumptions. -/
def reusable (ev : ProofEvidence) (key : String × ObligationKind) (statement : Digest)
    (impl : ImplIdentity) : Bool :=
  ev.key == key && ev.statement == statement && ev.impl == impl

theorem reusable_sound (ev : ProofEvidence) (key : String × ObligationKind)
    (statement : Digest) (impl : ImplIdentity) (h : reusable ev key statement impl = true) :
    ev.key = key ∧ ev.statement = statement ∧ ev.impl = impl := by
  simpa [reusable, and_assoc] using h

theorem closure_change_blocks_reuse (ev : ProofEvidence) (key : String × ObligationKind)
    (statement : Digest) (impl : ImplIdentity) (h : ev.impl.closure ≠ impl.closure) :
    reusable ev key statement impl = false := by
  cases hr : reusable ev key statement impl
  · rfl
  · exact absurd (congrArg ImplIdentity.closure (reusable_sound _ _ _ _ hr).2.2) h

theorem semantics_change_blocks_reuse (ev : ProofEvidence) (key : String × ObligationKind)
    (statement : Digest) (impl : ImplIdentity)
    (h : ev.impl.semanticsVersion ≠ impl.semanticsVersion) :
    reusable ev key statement impl = false := by
  cases hr : reusable ev key statement impl
  · rfl
  · exact absurd (congrArg ImplIdentity.semanticsVersion (reusable_sound _ _ _ _ hr).2.2) h

end Flowtract
