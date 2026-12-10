import Flowtract.Verdict

/-!
# Flowtract.Identity — identities, generated goals, evidence
(REQ-04, REQ-14, REQ-15, REQ-29, REQ-36, REQ-39, REQ-42, REQ-44;
 Q-05, Q-07, RV-02, RV-06, RV-12, RV-13)

Digests are opaque strings computed outside the formal model (collision resistance is an
external obligation, Q-08).

* `VersionIdentity` identifies one implementation version: revision, compiled artifact,
  dependency closure, configuration, semantics version. The **baseline** of delta /
  equivalence verification is a full `VersionIdentity` (RV-13).
* `Goal` is the **proof obligation** — kind, target table, implementation version,
  baseline version, stated statement, observation scope, assumptions. Goals are
  produced only by `genGoal` / `genPresGoal` from the stated specification and the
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

/-- One stated required obligation (Q-07, Q-05). -/
structure PropSpec where
  id : String
  kind : ObligationKind
  statement : Digest
  localAssumptions : AssumptionSet
  deriving DecidableEq, Repr

def PropSpec.key (p : PropSpec) : String × ObligationKind := (p.id, p.kind)

/-- The specification of one final table: what is required of it, under which stated
assumptions. It is the formal side of the requirement artifact that people review. -/
structure SpecIdentity where
  target : String
  /-- Identifier of the revision of the requirement repository. It is an opaque content
  identifier: a Git commit id is one possibility, a digest of the stored files is
  another. Nothing in the specification requires the repository to be under Git. -/
  reqRevision : Digest
  /-- Baseline requirement revision for delta / equivalence (RV-10, RV-13). -/
  baseReqRevision : Option Digest
  mode : Mode
  propositions : List PropSpec
  commonAssumptions : AssumptionSet
  observationScope : Option Digest
  preservationStatement : Option Digest
  preservationAssumptions : AssumptionSet
  deriving DecidableEq, Repr

def SpecIdentity.statedFor (s : SpecIdentity) (p : PropSpec) : AssumptionSet :=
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
  /-- Identifier of the revision of the project sources (opaque; not necessarily a Git
  commit id). What is verified is decided by the compiled artifact and the closure
  below, never by this identifier alone. -/
  revision : Digest
  /-- Official CLI compiled artifact (RV-09). -/
  compiledArtifact : Digest
  /-- Checked dependency closure: node name and compiled-SQL digest, topological order. -/
  closure : List (String × Digest)
  /-- Execution configuration (materializations, write mode; RV-15). -/
  configuration : Digest
  semanticsVersion : String
  deriving DecidableEq, Repr

structure ImplIdentity where
  implRevision : Digest
  compiledArtifact : Digest
  /-- Full identity of the baseline version for delta / equivalence (RV-13). -/
  baseline : Option VersionIdentity
  closure : List (String × Digest)
  configuration : Digest
  semanticsVersion : String
  toolVersions : List (String × String)
  deriving DecidableEq, Repr

def ImplIdentity.version (i : ImplIdentity) : VersionIdentity :=
  ⟨i.implRevision, i.compiledArtifact, i.closure, i.configuration, i.semanticsVersion⟩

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

/-- The only way an ordinary obligation's goal is formed: from the stated spec, the
stated proposition, the version under verification and the assumptions the proof
uses (which the gate then compares with the stated ones). -/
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

/-- **Provenance** of a piece of evidence: the tool versions it was produced and checked
with and the requirement revision it was produced against (REQ-14, REQ-44).

Provenance is not part of what is proved. Whether a proof is valid is decided only by
re-running the checkers on the artifact for the generated goal (`evidenceVerdict` does
not read the binding, `verdict_ignores_binding` in `Flowtract.Gate`). The binding decides
something else: whether stored evidence belongs to the run it is presented in, and
whether it may be reused without a new proof search (`reusable`). -/
structure EvidenceBinding where
  toolVersions : List (String × String)
  reqRevision : Digest
  deriving DecidableEq, Repr

/-- The binding of evidence produced for the version under verification. -/
def genBinding (s : SpecIdentity) (i : ImplIdentity) : EvidenceBinding :=
  ⟨i.toolVersions, s.reqRevision⟩

/-- Evidence for one obligation. `goal` is what the prover *declares* to have proved; it
is accepted only if it equals the generated goal (RV-12). -/
structure ProofEvidence where
  key : String × ObligationKind
  binding : EvidenceBinding
  goal : Goal
  artifact : Artifact
  statedSat : SatArtifact
  usedSat : SatArtifact
  deriving DecidableEq, Repr

/-- Evidence for the preservation obligation (RV-01, RV-08, RV-13). -/
structure PreservationEvidence where
  binding : EvidenceBinding
  goal : Goal
  artifact : Artifact
  statedSat : SatArtifact
  usedSat : SatArtifact
  deriving DecidableEq, Repr

/-- Conservative reuse criterion (REQ-15, REQ-42): stored evidence may be presented again
without a new proof search only if its key, its declared goal (which contains the whole
version identity, statement and assumptions) and its provenance are identical to what the
current run generates. Reuse never skips the check of the proof: the gate re-runs the
checkers on every evidence item it is given. -/
def reusable (ev : ProofEvidence) (key : String × ObligationKind) (g : Goal)
    (b : EvidenceBinding) : Bool :=
  ev.key == key && ev.goal == g && ev.binding == b

/-- **再利用できる証拠は、命題・証明目標・束縛がすべて一致するものだけである。** -/
theorem reusable_sound (ev : ProofEvidence) (key : String × ObligationKind) (g : Goal)
    (b : EvidenceBinding) (h : reusable ev key g b = true) :
    ev.key = key ∧ ev.goal = g ∧ ev.binding = b := by
  simpa [reusable, and_assoc] using h

/-- 依存閉包が異なる証拠は、再利用しない。 -/
theorem closure_change_blocks_reuse (ev : ProofEvidence) (key : String × ObligationKind)
    (g : Goal) (b : EvidenceBinding) (h : ev.goal.impl.closure ≠ g.impl.closure) :
    reusable ev key g b = false := by
  cases hr : reusable ev key g b
  · rfl
  · exact absurd (congrArg (fun g => g.impl.closure) (reusable_sound _ _ _ _ hr).2.1) h

/-- 意味論の版が異なる証拠は、再利用しない。 -/
theorem semantics_change_blocks_reuse (ev : ProofEvidence) (key : String × ObligationKind)
    (g : Goal) (b : EvidenceBinding)
    (h : ev.goal.impl.semanticsVersion ≠ g.impl.semanticsVersion) :
    reusable ev key g b = false := by
  cases hr : reusable ev key g b
  · rfl
  · exact absurd (congrArg (fun g => g.impl.semanticsVersion) (reusable_sound _ _ _ _ hr).2.1) h

/-- 別の版のツールで作られた証拠は、再利用しない。 -/
theorem tool_change_blocks_reuse (ev : ProofEvidence) (key : String × ObligationKind)
    (g : Goal) (b : EvidenceBinding) (h : ev.binding.toolVersions ≠ b.toolVersions) :
    reusable ev key g b = false := by
  cases hr : reusable ev key g b
  · rfl
  · exact absurd (congrArg (·.toolVersions) (reusable_sound _ _ _ _ hr).2.2) h

/-- 別の要件の版に対して作られた証拠は、再利用しない。 -/
theorem reqRevision_change_blocks_reuse (ev : ProofEvidence) (key : String × ObligationKind)
    (g : Goal) (b : EvidenceBinding) (h : ev.binding.reqRevision ≠ b.reqRevision) :
    reusable ev key g b = false := by
  cases hr : reusable ev key g b
  · rfl
  · exact absurd (congrArg (·.reqRevision) (reusable_sound _ _ _ _ hr).2.2) h

end Flowtract
