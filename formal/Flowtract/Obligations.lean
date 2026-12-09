import Flowtract.Gate
import Flowtract.Pipeline
import Flowtract.Sql.Lowering
import Flowtract.Lifecycle
import Flowtract.Assumption

/-!
# Flowtract.Obligations — Rust obligation catalog (F0; CP-04, CP-05, F0-RV-05..07)

Every Lean reference definition that the product will implement in Rust gets an
obligation: a proposition about a *candidate implementation* `f : Impl`, given as a
**named statement definition** in `Flowtract.Obligations.Stmt`. Forms:
* `refines`: `f` computes the same value as the Lean reference on all inputs;
* `soundFor`: whenever `f` accepts, the Lean acceptance condition holds;
* `completeFor`, `effectBounded` (F4) as needed.

**Registration completeness is computed, not listed (F0-RV-05).**
`scripts/ObligationCheck.lean` classifies every definition of the specification modules
(generated, type former, predicate, computable) and requires every computable definition
to be registered here, covered by the dependency closure of a registered reference, or
exempted in `exemptions` with a reason category; stale exemptions are rejected.

**Evidence (F0-RV-06, RV-07)** lives in the append-only ledger `obligations/evidence.tsv`.
A formal proof counts only if the checker verifies the artifact: the named theorem exists,
uses allowed axioms only and has exactly the type `Stmt.X impl` of its obligation, where
`impl` is declared in the module of the recorded translation artifact and does not depend
on the reference definition. Each piece of evidence is bound (`Binding`) to the transitive
fingerprints of the reference definition and of the statement, the proof theorem's
fingerprint, the digests of the Rust sources and of the translation artifact, and the tool
versions; the checker recomputes all of them and any difference makes the evidence stale.
Unverified or stale evidence never yields `proved` (theorems below). Faithfulness of the
translation (Charon/Aeneas) and of the build to the recorded sources are external
obligations (`externalObligations`), reported as unverified.
-/

namespace Flowtract.Obligations

open Flowtract Flowtract.Sql

inductive Form where
  | refines
  | soundFor
  | completeFor
  | effectBounded
  deriving DecidableEq, Repr

inductive AssuranceLevel where
  | formalProof
  | differentialTest
  | manualReview
  deriving DecidableEq, Repr

structure Obligation where
  id : String
  rustItem : String
  leanRef : Lean.Name
  form : Form
  Impl : Type
  /-- Must be a constant of `Stmt` (checked by `ObligationCheck`). -/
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
  ⟨"OBL-REUSE-001", "evidence::reusable", ``Flowtract.reusable, .refines, _, Stmt.REUSE_001, "F0"⟩
]

/-- Obligation identifiers are unique. -/
theorem ids_unique : (catalog.map (·.id)).Nodup := by decide

/-! ## Exemptions (F0-RV-05): computable definitions that are not implemented in Rust

Every entry names a definition and a reason category; `ObligationCheck` rejects an entry
that is not a computable definition of the specification, or that is registered or covered
(stale). Whole modules may be exempted only with the categories `example` or `regression`. -/

inductive ExemptReason where
  /-- Semantics of the target engine or pipeline execution (BigQuery executes it; Flowtract
  only reasons about it). -/
  | referenceSemantics
  /-- Concrete data used by examples and theorems. -/
  | example
  /-- Frozen copies and regression fixtures. -/
  | regression
  /-- Used only to state properties (projection of a model, not a product function). -/
  | specificationOnly
  deriving DecidableEq, Repr

def exemptModules : List (Lean.Name × ExemptReason) := [
  (`Flowtract.Core.Examples, .example),
  (`Flowtract.Sql.Examples, .example),
  (`Flowtract.Regression, .regression),
  -- the obligation/evidence model itself is evaluated by the verification tooling
  (`Flowtract.Obligations, .specificationOnly)]

def exemptions : List (Lean.Name × ExemptReason) := [
  -- execution semantics (engine side)
  (``Flowtract.Sql.srcSem, .referenceSemantics), (``Flowtract.Sql.srcCore, .referenceSemantics),
  (``Flowtract.Sql.runRows, .referenceSemantics), (``Flowtract.Sql.evalSelect, .referenceSemantics),
  (``Flowtract.Sql.Query.runStrict, .referenceSemantics),
  (``Flowtract.Sql.Query.runLenient, .referenceSemantics),
  (``Flowtract.Sql.Expr.eval, .referenceSemantics), (``Flowtract.Sql.Expr.fails, .referenceSemantics),
  (``Flowtract.Sql.Cond.evalStrict, .referenceSemantics),
  (``Flowtract.Sql.Cond.evalLenient, .referenceSemantics),
  (``Flowtract.Sql.Cond.anyErr, .referenceSemantics),
  (``Flowtract.Sql.IR.irSem, .referenceSemantics), (``Flowtract.Sql.IR.rows, .referenceSemantics),
  (``Flowtract.Sql.IR.project, .referenceSemantics),
  (``Flowtract.Sql.IR.Plan.runStrict, .referenceSemantics),
  (``Flowtract.Sql.IR.Plan.runLenient, .referenceSemantics),
  (``Flowtract.Sql.IR.IExpr.eval, .referenceSemantics),
  (``Flowtract.Sql.IR.IExpr.errs, .referenceSemantics),
  (``Flowtract.Sql.IR.IPred.evalStrict, .referenceSemantics),
  (``Flowtract.Sql.IR.IPred.evalLenient, .referenceSemantics),
  (``Flowtract.Sql.IR.IPred.anyErr, .referenceSemantics),
  (``Flowtract.Sql.IR.obAnd, .referenceSemantics), (``Flowtract.Sql.IR.obOr, .referenceSemantics),
  (``Flowtract.Sql.IR.CmpOp.test, .referenceSemantics),
  (``Flowtract.Sql.Truth.and, .referenceSemantics), (``Flowtract.Sql.Truth.or, .referenceSemantics),
  (``Flowtract.Sql.Truth.not, .referenceSemantics),
  (``Flowtract.Sql.int64Max, .referenceSemantics), (``Flowtract.Sql.int64Min, .referenceSemantics),
  (``Flowtract.Sql.instDecidableInInt64, .referenceSemantics),
  (``Flowtract.Sql.toOpt, .specificationOnly),
  (``Flowtract.Sql.addValue, .referenceSemantics), (``Flowtract.Sql.cmpValue, .referenceSemantics),
  (``Flowtract.Sql.bagObs, .referenceSemantics), (``Flowtract.Sql.rowResult, .referenceSemantics),
  (``Flowtract.Pipeline.dagSem, .referenceSemantics),
  (``Flowtract.Pipeline.runExact, .referenceSemantics),
  (``Flowtract.Pipeline.stepExact, .referenceSemantics),
  (``Flowtract.Pipeline.output, .referenceSemantics),
  (``Flowtract.Pipeline.setTable, .referenceSemantics),
  (``Flowtract.Outcome.map, .referenceSemantics),
  (``Flowtract.Lifecycle.run, .specificationOnly),
  (``Flowtract.presObs, .specificationOnly), (``Flowtract.project, .specificationOnly),
  (``Flowtract.versionSem, .specificationOnly),
  -- examples inside specification modules
  (``Flowtract.buggy, .example), (``Flowtract.engineNew, .example), (``Flowtract.engineOld, .example),
  (``Flowtract.idRun, .example), (``Flowtract.mayFail, .example), (``Flowtract.newPair, .example),
  (``Flowtract.oldPair, .example), (``Flowtract.overModel, .example),
  (``Flowtract.twoOutcomes, .example),
  (``Flowtract.Dependency.exGraph, .example), (``Flowtract.Dependency.incSales, .example),
  (``Flowtract.Dependency.ordersNode, .example), (``Flowtract.Dependency.salesNode, .example),
  (``Flowtract.Dependency.selfTable, .example),
  (``Flowtract.Pipeline.env₀, .example), (``Flowtract.Pipeline.newDag, .example),
  (``Flowtract.Pipeline.oldDag, .example), (``Flowtract.Pipeline.qMartNew, .example),
  (``Flowtract.Pipeline.qMartOld, .example), (``Flowtract.Pipeline.qStg, .example),
  (``Flowtract.Repository.chg, .example), (``Flowtract.Repository.e1, .example),
  (``Flowtract.Repository.e1', .example), (``Flowtract.Repository.e2, .example),
  (``Flowtract.Repository.e3, .example), (``Flowtract.Repository.tr, .example)]

/-! ## External obligations (not verified here; never shown as verified) -/

def externalObligations : List (String × String) := [
  ("EXT-AUTH-01", "approval lines in baselines/approvals.tsv are written by the owner (authentication)"),
  ("EXT-REPO-01", "git history of the ledgers is protected (no rewrite / force-push of main)"),
  ("EXT-TRANS-01", "the translation artifact is the Charon/Aeneas output of the recorded Rust sources"),
  ("EXT-BUILD-01", "the released binary is built from the recorded Rust sources with the recorded tools"),
  ("EXT-TOOL-01", "Lean kernel, leanchecker, nanoda and the SHA-256 tooling are trusted (cross-checked)")]

/-! ## Assurance, binding and staleness (CP-04, CP-05, F0-RV-06, RV-07) -/

/-- Everything a piece of evidence is bound to (all digests). -/
structure Binding where
  obligation : String
  /-- transitive fingerprint of the reference definition -/
  leanRef : String
  /-- transitive fingerprint of the obligation statement -/
  statement : String
  /-- fingerprint (statement and dependencies) of the proof theorem, or the report digest -/
  artifact : String
  /-- digest of the Rust source files (path and SHA-256 of each) -/
  rustSources : String
  /-- digest of the translation artifact (formal proofs) -/
  translation : String
  /-- tool versions (lean, rustc, charon, aeneas) -/
  tools : String
  deriving DecidableEq, Repr

structure Evidence where
  level : AssuranceLevel
  /-- as recorded in the ledger when the evidence was produced -/
  recorded : Binding
  deriving DecidableEq, Repr

/-- Evidence after the mechanical check: `current` is recomputed from the artifacts now and
`verified` is the result of the artifact check (for formal proofs: the theorem exists, has
the exact statement type and allowed axioms). Neither is taken from the ledger. -/
structure Checked where
  ev : Evidence
  current : Binding
  verified : Bool
  deriving DecidableEq, Repr

def Checked.counts (c : Checked) : Bool := c.ev.recorded == c.current && c.verified

inductive Status where
  | proved
  | testedOnly
  | reviewedOnly
  | stale
  | open
  deriving DecidableEq, Repr

def status (cs : List Checked) : Status :=
  let valid := cs.filter Checked.counts
  if valid.any (·.ev.level == .formalProof) then .proved
  else if valid.any (·.ev.level == .differentialTest) then .testedOnly
  else if valid.any (·.ev.level == .manualReview) then .reviewedOnly
  else if cs.isEmpty then .open
  else .stale

theorem status_proved_iff (cs : List Checked) :
    status cs = .proved ↔
      ∃ c ∈ cs, c.ev.recorded = c.current ∧ c.verified = true ∧ c.ev.level = .formalProof := by
  unfold status
  by_cases h : (cs.filter Checked.counts).any (·.ev.level == .formalProof) = true
  · simp only [h, ↓reduceIte, true_iff]
    simp only [List.any_eq_true, List.mem_filter, beq_iff_eq, Checked.counts,
      Bool.and_eq_true] at h
    obtain ⟨c, ⟨hc, hb, hv⟩, hl⟩ := h
    exact ⟨c, hc, hb, hv, hl⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h'
      split at h' <;> (try split at h') <;> (try split at h') <;> cases h'
    · rintro ⟨c, hc, hb, hv, hl⟩
      exact absurd (by
        simp only [List.any_eq_true, List.mem_filter, beq_iff_eq, Checked.counts,
          Bool.and_eq_true]
        exact ⟨c, ⟨hc, hb, hv⟩, hl⟩) h

/-- CP-04: differential tests and reviews never make an obligation proved. -/
theorem tests_never_prove (cs : List Checked) (h : ∀ c ∈ cs, c.ev.level ≠ .formalProof) :
    status cs ≠ .proved := by
  intro hp
  obtain ⟨c, hc, _, _, hl⟩ := (status_proved_iff cs).1 hp
  exact h c hc hl

/-- F0-RV-06: a formal proof that the checker did not verify (missing theorem, wrong
statement, disallowed axioms, implementation not from the translation) never counts. -/
theorem unverified_never_proves (cs : List Checked) (h : ∀ c ∈ cs, c.verified = false) :
    status cs ≠ .proved := by
  intro hp
  obtain ⟨c, hc, _, hv, _⟩ := (status_proved_iff cs).1 hp
  rw [h c hc] at hv
  cases hv

/-- CP-05 / F0-RV-07: evidence whose binding differs from the current one in **any**
component (reference, statement, proof, Rust sources, translation, tools) never counts. -/
theorem stale_never_proves (cs : List Checked) (h : ∀ c ∈ cs, c.ev.recorded ≠ c.current) :
    status cs ≠ .proved := by
  intro hp
  obtain ⟨c, hc, hb, _, _⟩ := (status_proved_iff cs).1 hp
  exact h c hc hb

theorem component_change_stale (c : Checked)
    (h : c.ev.recorded.leanRef ≠ c.current.leanRef ∨ c.ev.recorded.statement ≠ c.current.statement ∨
      c.ev.recorded.artifact ≠ c.current.artifact ∨ c.ev.recorded.rustSources ≠ c.current.rustSources ∨
      c.ev.recorded.translation ≠ c.current.translation ∨ c.ev.recorded.tools ≠ c.current.tools) :
    c.ev.recorded ≠ c.current := by
  intro he
  rcases h with h | h | h | h | h | h <;> exact h (by rw [he])

/-- Before F0-RV-06 an arbitrary self-declared `formalProof` record counted; now it does
not unless the artifact check succeeded. -/
example :
    let b : Binding := ⟨"OBL-GATE-001", "r", "s", "a", "src", "tr", "tools"⟩
    status [⟨⟨.formalProof, b⟩, b, false⟩] = .stale ∧ status [⟨⟨.formalProof, b⟩, b, true⟩] = .proved := by
  decide

/-- F0-RV-07: changing only the Rust sources (or only the tools) makes the proof stale. -/
example :
    let b : Binding := ⟨"OBL-GATE-001", "r", "s", "a", "src", "tr", "tools"⟩
    status [⟨⟨.formalProof, b⟩, { b with rustSources := "src2" }, true⟩] = .stale ∧
    status [⟨⟨.formalProof, b⟩, { b with tools := "tools2" }, true⟩] = .stale ∧
    status [⟨⟨.differentialTest, b⟩, b, true⟩] = .testedOnly := by
  decide

/-! ## Refinement implies the gate's soundness -/

theorem gate_refines_sound (f : Checkers → Request → Bool) (h : Stmt.GATE_001 f)
    (c : Checkers) : GateSound c (f c) :=
  fun r hr => gate_sound c r ((h c r).symm ▸ hr)

theorem releaseGate_refines_sound (f : Checkers → ReleaseRequest → Bool)
    (h : Stmt.GATE_002 f) (c : Checkers) : ReleaseSound c (f c) :=
  fun r hr => releaseGate_sound c r ((h c r).symm ▸ hr)

end Flowtract.Obligations
