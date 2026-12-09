import Flowtract.Verdict

/-!
# Flowtract.Identity — identity, approval binding, evidence and reuse
(REQ-04, REQ-14, REQ-15, REQ-29, REQ-36, REQ-39, REQ-42, REQ-44)

Digests are opaque strings computed outside the formal model. Their collision
resistance and the authenticity of approvers are external obligations
(`TrustBoundary`). The model binds *all* components by equality, so any change of any
component invalidates approval or reuse.
-/

namespace Flowtract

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

end Flowtract
