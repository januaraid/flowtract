import Flowtract.Gate
import Flowtract.Pipeline
import Flowtract.Sql.Lowering
import Flowtract.Lifecycle
import Flowtract.Assumption
import Flowtract.Bound

/-!
# Flowtract.Obligations — proof obligations of the Rust implementation

Every Lean reference definition that the product implements in Rust gets an obligation:
a proposition about a *candidate implementation* `f : Impl`, given as a named statement
in `Flowtract.Obligations.Stmt`. Forms:
* `refines`: `f` computes the same value as the Lean reference on all inputs;
* `soundFor`: whenever `f` accepts, the Lean acceptance condition holds.

An obligation is discharged by a Lean theorem of type `Stmt.X impl`, where `impl` is the
Lean translation of the Rust code; Lean checks it like any other theorem. Until then it is
open. Tests and reviews never discharge an obligation. Faithfulness of the translation
(Charon/Aeneas) and of the build to the Rust sources is outside Lean (trust boundary).

The catalog is maintained by review: a new computable definition that the product must
implement is added here in the change that introduces it.
-/

namespace Flowtract.Obligations

open Flowtract Flowtract.Sql

inductive Form where
  | refines
  | soundFor
  | completeFor
  | effectBounded
  deriving DecidableEq, Repr

structure Obligation where
  id : String
  rustItem : String
  leanRef : Lean.Name
  form : Form
  Impl : Type
  /-- A constant of `Stmt`. -/
  statement : Impl → Prop
  phase : String

/-! ## Obligation statements (named, so that proofs can be checked against them) -/

namespace Stmt

def ASSUME_001 (f : Assumption.Assumption → Query) : Prop :=
  ∀ a, f a = Assumption.Assumption.checkQuery a
def VERDICT_004 (f : Observation → Bool) : Prop := ∀ o, f o = kernelChecked o
def LIFE_002 (f : Lifecycle.LState → Bool) : Prop := ∀ s, f s = decide (Lifecycle.Accepted s)
def GATE_001 (f : Checkers → Request → Bool) : Prop := ∀ c r, f c r = gate c r
def GATE_002 (f : Checkers → ReleaseRequest → Bool) : Prop := ∀ c r, f c r = releaseGate c r
def GATE_003 (f : Checkers → GateSelection → ReleaseRequest → Bool) : Prop :=
  ∀ c s r, f c s r = ciDecision c s r
def VERDICT_001 (f : Observation → Verdict) : Prop := ∀ o, f o = classify o
def VERDICT_002 (f : Checkers → AssumptionSet → (AssumptionSet → Goal) → Goal → Artifact →
    SatArtifact → SatArtifact → Observation) : Prop :=
  ∀ c ap go dg a s u, f c ap go dg a s u = observeWith c ap go dg a s u
def VERDICT_003 (f : Checkers → AssumptionSet → SatArtifact → SatResult) : Prop :=
  ∀ c as a, f c as a = satResult c as a
def GOAL_001 (f : SpecIdentity → VersionIdentity → PropSpec → AssumptionSet → Goal) : Prop :=
  ∀ s v p u, f s v p u = genGoal s v p u
def GOAL_002 (f : SpecIdentity → VersionIdentity → VersionIdentity → Digest → Digest →
    AssumptionSet → Goal) : Prop :=
  ∀ s v b sc st u, f s v b sc st u = genPresGoal s v b sc st u
def DAG_001 (f : Dependency.Graph → String → List String → Bool) : Prop :=
  ∀ g t o, f g t o = Dependency.checkClosure g t o
def DAG_002 (f : Dependency.Graph → List String → Option (List (String × String))) : Prop :=
  ∀ g o, f g o = Dependency.closureIdentity g o
def DAG_003 (f : Checkers → String → VersionIdentity → List String → Bool) : Prop :=
  ∀ c t v o, f c t v o = versionOk c t v o
def REQ_001 (f : Checkers → Request → Bool) : Prop := ∀ c r, f c r = requirementsOk c r
def REQ_002 (f : Repository.Transition → Bool) : Prop := ∀ t, f t = Repository.checkTransition t
def REQ_003 (f : List Repository.Change → List PropSpec) : Prop :=
  ∀ cs, f cs = Repository.deltaEntries cs
def LIFE_001 (f : Lifecycle.LState → Lifecycle.Event → Lifecycle.LState) : Prop :=
  ∀ s e, f s e = Lifecycle.step s e
def SQL_001 (f : Query → Option IR.Plan) : Prop := ∀ q, f q = lowerQ q
def SQL_002 (f : List (String × Query) → Option (List (String × IR.Plan))) : Prop :=
  ∀ n, f n = Pipeline.lowerDag n
def SQL_003 (v : Query → IR.Plan → Bool) : Prop := ∀ fnSem, ValidatorSound v (srcSem fnSem) IR.irSem
def SQL_004 (f : Pipeline.Arity → List (String × Query) → Bool) : Prop :=
  ∀ e n, f e n = Pipeline.exactDag e n
def SQL_005 (f : Checkers → Request → VersionIdentity → Bool) : Prop :=
  ∀ c r b, f c r b = exactOk c r b
def SQL_006 (f : (Digest → Option Query) → List (String × Digest) → Option (List (String × Query))) :
    Prop := ∀ r c, f r c = Pipeline.pipelineNodes r c
def DELTA_001 (f : Checkers → Request → VersionIdentity → Digest → PropSpec → List CoverageGap) :
    Prop := ∀ c r b st p, f c r b st p = coverageGaps c r b st p
def REL_001 (f : Checkers → ReleaseRequest → Bool) : Prop := ∀ c r, f c r = snapshotOk c r
def REL_002 (f : Checkers → ReleaseRequest → (String × Digest) → CheckRecord → Bool) : Prop :=
  ∀ c r a k, f c r a k = checkRel c r a k
def REL_003 (f : Checkers → ReleaseRequest → Bool) : Prop := ∀ c r, f c r = policyOk c r
def REUSE_001 (f : ProofEvidence → (String × ObligationKind) → Goal → Bool) : Prop :=
  ∀ e k g, f e k g = reusable e k g

/-! The connected gates of `Flowtract.Bound`. -/
def BOUND_001 (f : BoundCheckers → BoundRequest → Bool) : Prop := ∀ c r, f c r = boundGate c r
def BOUND_002 (f : BoundCheckers → BoundReleaseRequest → Bool) : Prop :=
  ∀ c r, f c r = boundReleaseGate c r
def BOUND_003 (f : BoundCheckers → GateSelection → BoundReleaseRequest → Bool) : Prop :=
  ∀ c s r, f c s r = boundCiDecision c s r
def BOUND_004 (f : BoundRequest → Bool) : Prop := ∀ r, f r = bindingsOk r
def BOUND_005 (f : BoundCheckers → BoundRequest → Bool) : Prop := ∀ c r, f c r = nlOk c r
def BOUND_006 (f : BoundCheckers → BoundRequest → Bool) : Prop := ∀ c r, f c r = lifecycleOk c r
def BOUND_007 (f : BoundCheckers → BoundRequest → Bool) : Prop := ∀ c r, f c r = conformanceOk c r
def GOAL_003 (f : SpecIdentity → ImplIdentity → PropSpec → AssumptionSet → BoundGoal) : Prop :=
  ∀ s i p u, f s i p u = genBoundGoal s i p u
def GOAL_004 (f : SpecIdentity → ImplIdentity → VersionIdentity → Digest → Digest →
    AssumptionSet → BoundGoal) : Prop :=
  ∀ s i b sc st u, f s i b sc st u = genBoundPresGoal s i b sc st u
def REUSE_002 (f : BoundEvidence → (String × ObligationKind) → BoundGoal → Bool) : Prop :=
  ∀ e k g, f e k g = reusableBound e k g
def LIFE_003 (f : BoundCheckers → BoundRequest → Lifecycle.Event) : Prop :=
  ∀ c r, f c r = gateRecord c r
def DELTA_002 (f : Checkers → ReleaseRequest → PropSpec → InheritStatus) : Prop :=
  ∀ c r p, f c r p = inheritStatus c r p
def DELTA_003 (f : Checkers → ReleaseRequest → List (PropSpec × InheritStatus)) : Prop :=
  ∀ c r, f c r = inheritanceReport c r
def TEST_001 (f : BoundCheckers → BoundReleaseRequest → TestSpec → Bool) : Prop :=
  ∀ c r t, f c r t = testReplaceable c r t
def TEST_002 (f : TestSpec → PropSpec → Bool) : Prop := ∀ t q, f t q = coversSuccess t q
def BOUND_008 (f : BoundRequest → Request) : Prop := ∀ r, f r = r.core
def BOUND_009 (f : BoundReleaseRequest → ReleaseRequest) : Prop := ∀ r, f r = r.core
def BOUND_010 (f : BoundEvidence → BoundGoal) : Prop := ∀ e, f e = e.declared
def LIFE_004 (f : BoundRequest → Lifecycle.LState) : Prop := ∀ r, f r = lifecycleState r
def DELTA_004 (f : Checkers → ReleaseRequest → PropSpec → Bool) : Prop :=
  ∀ c r p, f c r p = inheritedOk c r p

end Stmt

def catalog : List Obligation := [
  ⟨"OBL-GATE-001", "gate::proof_gate", ``Flowtract.gate, .refines, _, Stmt.GATE_001, "F0"⟩,
  ⟨"OBL-GATE-002", "gate::release_gate", ``Flowtract.releaseGate, .refines, _, Stmt.GATE_002, "F0"⟩,
  ⟨"OBL-GATE-003", "gate::ci_decision", ``Flowtract.ciDecision, .refines, _, Stmt.GATE_003, "F0"⟩,
  ⟨"OBL-VERDICT-004", "verdict::kernel_checked", ``Flowtract.kernelChecked, .refines, _,
    Stmt.VERDICT_004, "F0"⟩,
  ⟨"OBL-ASSUME-001", "assumption::check_query", ``Flowtract.Assumption.Assumption.checkQuery,
    .refines, _, Stmt.ASSUME_001, "F0"⟩,
  ⟨"OBL-LIFE-002", "lifecycle::accepted", ``Flowtract.Lifecycle.instDecidableAccepted, .refines, _,
    Stmt.LIFE_002, "F0"⟩,
  ⟨"OBL-VERDICT-001", "verdict::classify", ``Flowtract.classify, .refines, _, Stmt.VERDICT_001, "F0"⟩,
  ⟨"OBL-VERDICT-002", "verdict::observe", ``Flowtract.observeWith, .refines, _, Stmt.VERDICT_002, "F0"⟩,
  ⟨"OBL-VERDICT-003", "verdict::sat_result", ``Flowtract.satResult, .refines, _, Stmt.VERDICT_003, "F0"⟩,
  ⟨"OBL-GOAL-001", "goal::generate", ``Flowtract.genGoal, .refines, _, Stmt.GOAL_001, "F0"⟩,
  ⟨"OBL-GOAL-002", "goal::generate_preservation", ``Flowtract.genPresGoal, .refines, _,
    Stmt.GOAL_002, "F0"⟩,
  ⟨"OBL-DAG-001", "dag::check_closure", ``Flowtract.Dependency.checkClosure, .refines, _,
    Stmt.DAG_001, "F0"⟩,
  ⟨"OBL-DAG-002", "dag::closure_identity", ``Flowtract.Dependency.closureIdentity, .refines, _,
    Stmt.DAG_002, "F0"⟩,
  ⟨"OBL-DAG-003", "gate::version_ok", ``Flowtract.versionOk, .refines, _, Stmt.DAG_003, "F0"⟩,
  ⟨"OBL-REQ-001", "requirements::requirements_ok", ``Flowtract.requirementsOk, .refines, _,
    Stmt.REQ_001, "F0"⟩,
  ⟨"OBL-REQ-002", "requirements::check_transition", ``Flowtract.Repository.checkTransition,
    .refines, _, Stmt.REQ_002, "F0"⟩,
  ⟨"OBL-REQ-003", "requirements::delta_entries", ``Flowtract.Repository.deltaEntries, .refines, _,
    Stmt.REQ_003, "F0"⟩,
  ⟨"OBL-LIFE-001", "lifecycle::step", ``Flowtract.Lifecycle.step, .refines, _, Stmt.LIFE_001, "F0"⟩,
  ⟨"OBL-SQL-001", "sql::lower_query", ``Flowtract.Sql.lowerQ, .refines, _, Stmt.SQL_001, "F0"⟩,
  ⟨"OBL-SQL-002", "sql::lower_dag", ``Flowtract.Pipeline.lowerDag, .refines, _, Stmt.SQL_002, "F0"⟩,
  ⟨"OBL-SQL-003", "sql::validate_lowering (alternative to OBL-SQL-001)",
    ``Flowtract.ValidatorSound, .soundFor, _, Stmt.SQL_003, "F0"⟩,
  ⟨"OBL-SQL-004", "sql::exact_dag", ``Flowtract.Pipeline.exactDag, .refines, _, Stmt.SQL_004, "F0"⟩,
  ⟨"OBL-SQL-005", "gate::exact_ok", ``Flowtract.exactOk, .refines, _, Stmt.SQL_005, "F0"⟩,
  ⟨"OBL-SQL-006", "pipeline::nodes", ``Flowtract.Pipeline.pipelineNodes, .refines, _,
    Stmt.SQL_006, "F0"⟩,
  ⟨"OBL-DELTA-001", "delta::coverage_gaps", ``Flowtract.coverageGaps, .refines, _,
    Stmt.DELTA_001, "F0"⟩,
  ⟨"OBL-REL-001", "release::snapshot_ok", ``Flowtract.snapshotOk, .refines, _, Stmt.REL_001, "F0"⟩,
  ⟨"OBL-REL-002", "release::check_relevant", ``Flowtract.checkRel, .refines, _, Stmt.REL_002, "F0"⟩,
  ⟨"OBL-REL-003", "release::policy_ok", ``Flowtract.policyOk, .refines, _, Stmt.REL_003, "F0"⟩,
  ⟨"OBL-REUSE-001", "evidence::reusable", ``Flowtract.reusable, .refines, _, Stmt.REUSE_001, "F0"⟩,
  ⟨"OBL-BOUND-001", "gate::bound_proof_gate", ``Flowtract.boundGate, .refines, _, Stmt.BOUND_001, "F1"⟩,
  ⟨"OBL-BOUND-002", "gate::bound_release_gate", ``Flowtract.boundReleaseGate, .refines, _,
    Stmt.BOUND_002, "F1"⟩,
  ⟨"OBL-BOUND-003", "gate::bound_ci_decision", ``Flowtract.boundCiDecision, .refines, _,
    Stmt.BOUND_003, "F1"⟩,
  ⟨"OBL-BOUND-004", "evidence::bindings_ok", ``Flowtract.bindingsOk, .refines, _, Stmt.BOUND_004, "F1"⟩,
  ⟨"OBL-BOUND-005", "approval::nl_ok", ``Flowtract.nlOk, .refines, _, Stmt.BOUND_005, "F1"⟩,
  ⟨"OBL-BOUND-006", "approval::lifecycle_ok", ``Flowtract.lifecycleOk, .refines, _,
    Stmt.BOUND_006, "F1"⟩,
  ⟨"OBL-BOUND-007", "gate::conformance_ok", ``Flowtract.conformanceOk, .refines, _,
    Stmt.BOUND_007, "F1"⟩,
  ⟨"OBL-GOAL-003", "goal::generate_bound", ``Flowtract.genBoundGoal, .refines, _, Stmt.GOAL_003, "F1"⟩,
  ⟨"OBL-GOAL-004", "goal::generate_bound_preservation", ``Flowtract.genBoundPresGoal, .refines, _,
    Stmt.GOAL_004, "F1"⟩,
  ⟨"OBL-REUSE-002", "evidence::reusable_bound", ``Flowtract.reusableBound, .refines, _,
    Stmt.REUSE_002, "F1"⟩,
  ⟨"OBL-LIFE-003", "lifecycle::gate_record", ``Flowtract.gateRecord, .refines, _, Stmt.LIFE_003, "F1"⟩,
  ⟨"OBL-DELTA-002", "delta::inherit_status", ``Flowtract.inheritStatus, .refines, _,
    Stmt.DELTA_002, "F1"⟩,
  ⟨"OBL-DELTA-003", "delta::inheritance_report", ``Flowtract.inheritanceReport, .refines, _,
    Stmt.DELTA_003, "F1"⟩,
  ⟨"OBL-TEST-001", "release::test_replaceable", ``Flowtract.testReplaceable, .refines, _,
    Stmt.TEST_001, "F1"⟩,
  ⟨"OBL-TEST-002", "release::covers_success", ``Flowtract.coversSuccess, .refines, _,
    Stmt.TEST_002, "F1"⟩,
  ⟨"OBL-BOUND-008", "gate::core_request", ``Flowtract.BoundRequest.core, .refines, _,
    Stmt.BOUND_008, "F1"⟩,
  ⟨"OBL-BOUND-009", "gate::core_release_request", ``Flowtract.BoundReleaseRequest.core, .refines, _,
    Stmt.BOUND_009, "F1"⟩,
  ⟨"OBL-BOUND-010", "evidence::declared_bound_goal", ``Flowtract.BoundEvidence.declared, .refines, _,
    Stmt.BOUND_010, "F1"⟩,
  ⟨"OBL-LIFE-004", "lifecycle::state_of_history", ``Flowtract.lifecycleState, .refines, _,
    Stmt.LIFE_004, "F1"⟩,
  ⟨"OBL-DELTA-004", "delta::inherited_ok", ``Flowtract.inheritedOk, .refines, _,
    Stmt.DELTA_004, "F1"⟩
]

/-- Obligation identifiers are unique. -/
theorem ids_unique : (catalog.map (·.id)).Nodup := by decide

/-! ## Refinement implies the gate's soundness -/

theorem gate_refines_sound (f : Checkers → Request → Bool) (h : Stmt.GATE_001 f)
    (c : Checkers) : GateSound c (f c) :=
  fun r hr => gate_sound c r ((h c r).symm ▸ hr)

theorem releaseGate_refines_sound (f : Checkers → ReleaseRequest → Bool)
    (h : Stmt.GATE_002 f) (c : Checkers) : ReleaseSound c (f c) :=
  fun r hr => releaseGate_sound c r ((h c r).symm ▸ hr)

theorem boundGate_refines_sound (f : BoundCheckers → BoundRequest → Bool)
    (h : Stmt.BOUND_001 f) (c : BoundCheckers) : BoundGateSound c (f c) :=
  fun r hr => boundGate_isSound c r ((h c r).symm ▸ hr)

theorem boundReleaseGate_refines_sound (f : BoundCheckers → BoundReleaseRequest → Bool)
    (h : Stmt.BOUND_002 f) (c : BoundCheckers) : BoundReleaseSound c (f c) :=
  fun r hr => boundReleaseGate_isSound c r ((h c r).symm ▸ hr)

end Flowtract.Obligations
