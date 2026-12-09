import Flowtract.Verdict

/-!
# Flowtract.Identity — identities, approvals, generated goals, evidence
(REQ-04, REQ-14, REQ-15, REQ-29, REQ-36, REQ-39, REQ-42, REQ-44;
 Q-05, Q-07, RV-02, RV-06, RV-12, RV-13)

Digests are opaque strings computed outside the formal model (collision resistance and
approver authenticity are external obligations, Q-08).

* `VersionIdentity` identifies one implementation version: commit, compiled artifact,
  dependency closure, configuration, semantics version. The **baseline** of delta /
  equivalence verification is a full `VersionIdentity` (RV-13).
* `Goal` is the **proof obligation** — kind, target table, implementation version,
  baseline version, approved statement, observation scope, assumptions. Goals are
  produced only by `genGoal` / `genPresGoal` from the approved specification and the
  implementation identity (RV-12). A prover (AI or human) supplies a proof artifact and
  declares which goal it proves; the gate accepts it only if that declaration equals the
  generated goal, so the prover cannot choose or alter what is proved.
-/

namespace Flowtract

inductive Mode where
  | full
  | delta
  | equivalence
  deriving DecidableEq, Repr

/-- One approved required obligation (Q-07, Q-05). -/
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
  reqCommit : Digest
  /-- Baseline requirement commit for delta / equivalence (RV-10, RV-13). -/
  baseReqCommit : Option Digest
  mode : Mode
  propositions : List PropSpec
  commonAssumptions : AssumptionSet
  observationScope : Option Digest
  preservationStatement : Option Digest
  preservationAssumptions : AssumptionSet
  deriving DecidableEq, Repr

def SpecIdentity.approvedFor (s : SpecIdentity) (p : PropSpec) : AssumptionSet :=
  s.commonAssumptions ++ p.localAssumptions

def SpecIdentity.allAssumptions (s : SpecIdentity) : AssumptionSet :=
  s.commonAssumptions ++ s.propositions.flatMap (·.localAssumptions) ++
    s.preservationAssumptions

def SpecIdentity.WellFormed (s : SpecIdentity) : Prop :=
  (s.propositions.map PropSpec.key).Nodup ∧
  ∀ a ∈ s.allAssumptions, ∀ b ∈ s.allAssumptions, a.1 = b.1 → a.2 = b.2

instance (s : SpecIdentity) : Decidable s.WellFormed := by
  unfold SpecIdentity.WellFormed; infer_instance

/-- RV-13: identity of one implementation version. -/
structure VersionIdentity where
  commit : Digest
  /-- Official CLI compiled artifact (RV-09). -/
  compiledArtifact : Digest
  /-- Checked dependency closure: node name and compiled-SQL digest, topological order. -/
  closure : List (String × Digest)
  /-- Execution configuration (materializations, write mode; RV-15). -/
  configuration : Digest
  semanticsVersion : String
  deriving DecidableEq, Repr

structure ImplIdentity where
  implCommit : Digest
  compiledArtifact : Digest
  /-- Full identity of the baseline version for delta / equivalence (RV-13). -/
  baseline : Option VersionIdentity
  closure : List (String × Digest)
  configuration : Digest
  semanticsVersion : String
  toolVersions : List (String × String)
  deriving DecidableEq, Repr

def ImplIdentity.version (i : ImplIdentity) : VersionIdentity :=
  ⟨i.implCommit, i.compiledArtifact, i.closure, i.configuration, i.semanticsVersion⟩

structure Approval where
  approver : String
  spec : SpecIdentity
  deriving DecidableEq, Repr

def Approval.ValidFor (a : Approval) (s : SpecIdentity) : Prop := a.spec = s

theorem approval_invalid_of_change (a : Approval) (s : SpecIdentity) (h : a.spec ≠ s) :
    ¬ a.ValidFor s := h

/-! ## Generated proof obligations (RV-12) -/

inductive GoalKind where
  | post
  | success
  | preservation
  deriving DecidableEq, Repr

def ObligationKind.goalKind : ObligationKind → GoalKind
  | .post => .post
  | .success => .success

structure Goal where
  kind : GoalKind
  target : String
  impl : VersionIdentity
  baseline : Option VersionIdentity
  statement : Digest
  scope : Option Digest
  assumptions : AssumptionSet
  deriving DecidableEq, Repr

/-- The only way an ordinary obligation's goal is formed: from the approved spec, the
approved proposition, the version under verification and the assumptions the proof
uses (which the gate then compares with the approved ones). -/
def genGoal (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec) (used : AssumptionSet) :
    Goal :=
  ⟨p.kind.goalKind, s.target, v, none, p.statement, none, used⟩

/-- The only way the preservation goal is formed (RV-12, RV-13). -/
def genPresGoal (s : SpecIdentity) (v b : VersionIdentity) (sc st : Digest)
    (used : AssumptionSet) : Goal :=
  ⟨.preservation, s.target, v, some b, st, some sc, used⟩

/-- RV-12: a generated goal determines kind, target, version, statement and assumptions;
any difference in one of them is a different goal. -/
theorem genGoal_inj {s s' : SpecIdentity} {v v' : VersionIdentity} {p p' : PropSpec}
    {u u' : AssumptionSet} (h : genGoal s v p u = genGoal s' v' p' u') :
    p.kind.goalKind = p'.kind.goalKind ∧ s.target = s'.target ∧ v = v' ∧
      p.statement = p'.statement ∧ u = u' := by
  simp only [genGoal, Goal.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem goalKind_inj {k k' : ObligationKind} (h : k.goalKind = k'.goalKind) : k = k' := by
  cases k <;> cases k' <;> simp_all [ObligationKind.goalKind]

/-! ## Evidence -/

inductive SatArtifact where
  | witness (d : Digest)
  | contradiction (d : Digest)
  | none
  deriving DecidableEq, Repr

inductive Artifact where
  | proof (proofDigest : Digest) (used : AssumptionSet)
  | counterexample (witness : Digest)
  | timeout
  | exhausted
  | unsupported
  | toolFailure
  deriving DecidableEq, Repr

/-- Evidence for one obligation. `goal` is what the prover *declares* to have proved; it
is accepted only if it equals the generated goal (RV-12). -/
structure ProofEvidence where
  key : String × ObligationKind
  goal : Goal
  artifact : Artifact
  approvedSat : SatArtifact
  usedSat : SatArtifact
  deriving DecidableEq, Repr

/-- Evidence for the preservation obligation (RV-01, RV-08, RV-13). -/
structure PreservationEvidence where
  goal : Goal
  artifact : Artifact
  approvedSat : SatArtifact
  usedSat : SatArtifact
  deriving DecidableEq, Repr

/-- Conservative reuse criterion (REQ-15, REQ-42): the declared goal (which contains the
whole version identity, statement and assumptions) must be identical. -/
def reusable (ev : ProofEvidence) (key : String × ObligationKind) (g : Goal) : Bool :=
  ev.key == key && ev.goal == g

theorem reusable_sound (ev : ProofEvidence) (key : String × ObligationKind) (g : Goal)
    (h : reusable ev key g = true) : ev.key = key ∧ ev.goal = g := by
  simpa [reusable] using h

theorem closure_change_blocks_reuse (ev : ProofEvidence) (key : String × ObligationKind)
    (g : Goal) (h : ev.goal.impl.closure ≠ g.impl.closure) : reusable ev key g = false := by
  cases hr : reusable ev key g
  · rfl
  · exact absurd (congrArg (fun g => g.impl.closure) (reusable_sound _ _ _ hr).2) h

theorem semantics_change_blocks_reuse (ev : ProofEvidence) (key : String × ObligationKind)
    (g : Goal) (h : ev.goal.impl.semanticsVersion ≠ g.impl.semanticsVersion) :
    reusable ev key g = false := by
  cases hr : reusable ev key g
  · rfl
  · exact absurd (congrArg (fun g => g.impl.semanticsVersion) (reusable_sound _ _ _ hr).2) h

end Flowtract
