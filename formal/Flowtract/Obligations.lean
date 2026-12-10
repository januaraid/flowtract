import Flowtract.GateRejections
import Flowtract.Pipeline
import Flowtract.Sql.Lowering
import Flowtract.Sql.Exact
import Flowtract.Assumption
import Flowtract.Inheritance
import Flowtract.TestOmission
import Flowtract.ReviewModel
import Flowtract.Report
import Flowtract.Adapter
import Flowtract.Bundle
import Flowtract.Html
import Flowtract.Assist
import Flowtract.Catalog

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
def REQ_003 (f : List PropSpec → List PropSpec → List PropSpec) : Prop :=
  ∀ old new, f old new = Repository.deltaEntries old new
def SQL_001 (f : Registry → Query → Option IR.Plan) : Prop := ∀ g q, f g q = lowerQ g q
def SQL_002 (f : Registry → List (String × Query) → Option (List (String × IR.Plan))) : Prop :=
  ∀ g n, f g n = Pipeline.lowerDag g n
def SQL_003 (v : Registry → Query → IR.Plan → Bool) : Prop :=
  ∀ env : Env, ValidatorSound (v env.reg) (srcSem env) (IR.irSem env)
def SQL_004 (f : Registry → Pipeline.Catalog → List (String × Query) → Bool) : Prop :=
  ∀ g e n, f g e n = Pipeline.exactDag g e n
/-- Type checker of expressions. -/
def TYPE_001 (f : Registry → Schema → Expr → Option SqlType) : Prop :=
  ∀ g s e, f g s e = e.typeOf g s
/-- Evaluator of expressions of the exact fragment. -/
def EVAL_001 (f : Registry → Row → Expr → Option Value) : Prop := ∀ g r e, f g r e = e.evalX g r
/-- Registry lookup. -/
def REG_001 (f : Registry → FnId → Option FnSpec) : Prop := ∀ g i, f g i = g.find i
/-- Registry consistency checker: acceptance implies the consistency obligations. -/
def REG_002 (f : Registry → Bool) : Prop := ∀ g, f g = true → g.Consistent
/-- Support table (REQ-33). -/
def REG_003 (f : Registry → List SupportRecord) : Prop := ∀ g, f g = g.supportTable
/-- Resolution of a call to the entry for its resolved signature. -/
def REG_005 (f : Registry → List FnSupport) : Prop := ∀ g, f g = g.functionTable
def REG_004 (f : Registry → FnRef → Signature → Option SigSpec) : Prop := ∀ g r o, f g r o = g.entry r o
/-- IR type checker. -/
def TYPE_002 (f : Registry → Schema → IR.IExpr → Option SqlType) : Prop :=
  ∀ g s e, f g s e = e.typeOf g s
/-- Type check of a whole closure against the catalog. -/
def SQL_007 (f : Registry → Pipeline.Catalog → List (String × Query) → Option Pipeline.Catalog) :
    Prop := ∀ g c ns, f g c ns = Pipeline.typeDag g c ns
/-- Whole-closure support (G0-RV-01): status, gate condition, reported verdict. -/
def GATE_008 (f : Checkers → VersionIdentity → ClosureStatus) : Prop := ∀ c v, f c v = closureStatus c v
def GATE_009 (f : Checkers → Request → Bool) : Prop := ∀ c r, f c r = supportOk c r
def GATE_010 (f : Checkers → Request → PropSpec → ProofEvidence → Verdict) : Prop :=
  ∀ c r p e, f c r p e = requirementVerdict c r p e
def SQL_005 (f : Checkers → Request → VersionIdentity → Bool) : Prop :=
  ∀ c r b, f c r b = exactOk c r b
def SQL_006 (f : (Digest → Option Query) → List (String × Digest) → Option (List (String × Query))) :
    Prop := ∀ r c, f r c = Pipeline.pipelineNodes r c
def DELTA_001 (f : Checkers → Request → VersionIdentity → Digest → PropSpec → List CoverageGap) :
    Prop := ∀ c r b st p, f c r b st p = coverageGaps c r b st p
def REL_001 (f : Checkers → ReleaseRequest → Bool) : Prop := ∀ c r, f c r = snapshotOk c r
def REL_002 (f : Checkers → ReleaseRequest → (String × Digest) → CheckRecord → Bool) : Prop :=
  ∀ c r a k, f c r a k = checkRel c r a k
def REUSE_001 (f : ProofEvidence → (String × ObligationKind) → Goal → EvidenceBinding → Bool) :
    Prop := ∀ e k g b, f e k g b = reusable e k g b

/-! Parts of the gates added in F1: provenance, catalog conformance. -/
def GATE_004 (f : Request → Bool) : Prop := ∀ r, f r = bindingsOk r
def GATE_005 (f : Checkers → Request → Bool) : Prop := ∀ c r, f c r = examplesOk c r
def GATE_007 (f : Checkers → Request → Bool) : Prop := ∀ c r, f c r = conformanceOk c r
def DELTA_002 (f : Checkers → ReleaseRequest → PropSpec → InheritStatus) : Prop :=
  ∀ c r p, f c r p = inheritStatus c r p
def DELTA_003 (f : Checkers → ReleaseRequest → List (PropSpec × InheritStatus)) : Prop :=
  ∀ c r, f c r = inheritanceReport c r
def DELTA_004 (f : Checkers → ReleaseRequest → PropSpec → Bool) : Prop :=
  ∀ c r p, f c r p = inheritedOk c r p
def TEST_001 (f : Checkers → ReleaseRequest → TestSpec → Bool) : Prop :=
  ∀ c r t, f c r t = testOmittable c r t
def TEST_002 (f : TestSpec → PropSpec → Bool) : Prop := ∀ t q, f t q = coversSuccess t q

/-! Examples and review display (F2). -/
/-- The examples of a request that are not what they claim to be. -/
def AUTH_002 (f : Checkers → Request → List Authoring.Example) : Prop :=
  ∀ c r, f c r = rejectedExamples c r
/-- What follows from one requirement, as shown on its page. -/
def VIEW_001 (f : SpecIdentity → List Authoring.Example → Review.Canonical) : Prop :=
  ∀ s x, f s x = Review.canonicalOf s x
/-- Status shown to the reviewer. -/
def VIEW_003 (f : Checkers → Request → Review.Status) : Prop := ∀ c r, f c r = Review.statusOf c r
/-- Validated counterexamples shown to the reviewer. -/
def VIEW_004 (f : Checkers → Request → List Review.Refutation) : Prop :=
  ∀ c r, f c r = Review.refutations c r
def REPORT_001 (f : Checkers → GateSelection → ReleaseRequest → List TestSpec → Report) : Prop :=
  ∀ c sel rr ts, f c sel rr ts = mkReport c sel rr ts
/-- Parsing of the command line. -/
def CLI_001 (f : Cli.Raw → Except Cli.UsageError Cli.Invocation) : Prop := ∀ raw, f raw = Cli.parse raw
/-- Exit code of an outcome. -/
def CLI_002 (f : Cli.Outcome → Nat) : Prop := ∀ o, f o = Cli.exitCode o
/-- Resolution of the target name. -/
def CLI_003 (f : Dependency.Graph → String → Except Cli.TargetError String) : Prop :=
  ∀ g n, f g n = Cli.resolveTarget g n
/-- Self-description of the command line. -/
def CLI_004 (f : List Cli.OperationDoc) : Prop := f = Cli.describe
/-- From an extraction to the common graph. -/
def ADAPT_001 (f : (String → Digest) → Adapter.Extraction →
    Except Adapter.AdapterError Dependency.Graph) : Prop :=
  ∀ h e, f h e = Adapter.normalize h e
/-- Selection of shared evidence for the present run. -/
def BUNDLE_001 (f : SpecIdentity → ImplIdentity → Bundle.Store → List ProofEvidence) : Prop :=
  ∀ s i st, f s i st = Bundle.select s i st
/-- Escaping of text placed into HTML. -/
def HTML_001 (f : String → String) : Prop := ∀ s, f s = Html.escape s
/-- The permission of effects. -/
def EFFECT_001 (f : Effects.Grant → Effects.Effect → Bool) : Prop :=
  ∀ g e, f g e = Effects.allowed g e
/-- Every effect an operation performs is permitted. `f` gives the effects of a run with
the given grant and inputs of type `ι`. -/
def EFFECT_002 {ι : Type} (f : Effects.Grant → ι → List Effects.Effect) : Prop :=
  ∀ g x, Effects.Permitted g (f g x)
/-- The grant of an invocation about a request. -/
def EFFECT_003 (f : Cli.Invocation → Request →
    ((String × Digest) → Option Assumption.Assumption) → Effects.Grant) : Prop :=
  ∀ inv r decode, f inv r decode = Effects.grantOf inv r decode
/-- The work package of a task. -/
def ASSIST_001 (f : Checkers → Assist.Context → Assist.Work → Assist.Package) : Prop :=
  ∀ c ctx w, f c ctx w = Assist.package c ctx w
/-- The problems of a product. -/
def ASSIST_002 (f : Checkers → Assist.Subject → Assist.Product → List Assist.Diagnostic) :
    Prop := ∀ c s p, f c s p = Assist.diagnose c s p
/-- The structural check of a requirement draft. -/
def ASSIST_003 (f : Checkers → String → Assist.Requirement → List Assist.DraftProblem) :
    Prop := ∀ c t d, f c t d = Assist.draftProblems c t d
/-- Placing untrusted text into a position of an HTML document. -/
def HTML_002 (f : Html.Position → String → Option String) : Prop := ∀ p s, f p s = Html.place p s
/-- The logical structure of a statement. -/
def CAT_001 (f : Catalog.Tm → Catalog.Node) : Prop := ∀ t, f t = Catalog.ofTm t
/-- A statement as shown: text, structure, references, dependencies. -/
def CAT_002 (f : Nat → Catalog.Project → Digest → Catalog.StatementView) : Prop :=
  ∀ n p d, f n p d = Catalog.statementView n p d
/-- Following dependencies to the end: used by the catalog and by the work packages. -/
def REACH_001 (f : (Digest → Option (List Digest)) → Nat → List Digest →
    List (Digest × List Digest) → Option (List (Digest × List Digest))) : Prop :=
  ∀ deps n roots acc, f deps n roots acc = Reach.reach deps n roots acc
/-- The requirement catalog of a project. -/
def CAT_003 (f : Nat → Catalog.Project → List Report → (String → Option ImplIdentity) →
    Option Catalog.Project → Catalog.Catalog) : Prop :=
  ∀ n p res impl b, f n p res impl b = Catalog.catalog n p res impl b
/-- The comparison of two given sets of requirement artifacts. -/
def CAT_004 (f : Nat → Catalog.Project → Catalog.Project → Catalog.Diff) : Prop :=
  ∀ n old new, f n old new = Catalog.diff n old new

end Stmt

def catalog : List Obligation := [
  ⟨"OBL-GATE-001", "gate::proof_gate", ``Flowtract.gate, .refines, _, Stmt.GATE_001, "F0"⟩,
  ⟨"OBL-GATE-002", "gate::release_gate", ``Flowtract.releaseGate, .refines, _, Stmt.GATE_002, "F0"⟩,
  ⟨"OBL-GATE-003", "gate::ci_decision", ``Flowtract.ciDecision, .refines, _, Stmt.GATE_003, "F0"⟩,
  ⟨"OBL-VERDICT-004", "verdict::kernel_checked", ``Flowtract.kernelChecked, .refines, _,
    Stmt.VERDICT_004, "F0"⟩,
  ⟨"OBL-ASSUME-001", "assumption::check_query", ``Flowtract.Assumption.Assumption.checkQuery,
    .refines, _, Stmt.ASSUME_001, "F0"⟩,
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
  ⟨"OBL-REQ-003", "requirements::delta_entries", ``Flowtract.Repository.deltaEntries, .refines, _,
    Stmt.REQ_003, "F0"⟩,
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
  ⟨"OBL-REUSE-001", "evidence::reusable", ``Flowtract.reusable, .refines, _, Stmt.REUSE_001, "F0"⟩,
  ⟨"OBL-GATE-004", "evidence::bindings_ok", ``Flowtract.bindingsOk, .refines, _, Stmt.GATE_004, "F1"⟩,
  ⟨"OBL-GATE-005", "authoring::examples_ok", ``Flowtract.examplesOk, .refines, _, Stmt.GATE_005, "F2"⟩,
  ⟨"OBL-GATE-007", "gate::conformance_ok", ``Flowtract.conformanceOk, .refines, _,
    Stmt.GATE_007, "F1"⟩,
  ⟨"OBL-DELTA-002", "delta::inherit_status", ``Flowtract.inheritStatus, .refines, _,
    Stmt.DELTA_002, "F1"⟩,
  ⟨"OBL-DELTA-003", "delta::inheritance_report", ``Flowtract.inheritanceReport, .refines, _,
    Stmt.DELTA_003, "F1"⟩,
  ⟨"OBL-DELTA-004", "delta::inherited_ok", ``Flowtract.inheritedOk, .refines, _,
    Stmt.DELTA_004, "F1"⟩,
  ⟨"OBL-TEST-001", "release::test_omittable", ``Flowtract.testOmittable, .refines, _,
    Stmt.TEST_001, "F1"⟩,
  ⟨"OBL-TEST-002", "release::covers_success", ``Flowtract.coversSuccess, .refines, _,
    Stmt.TEST_002, "F1"⟩,
  ⟨"OBL-TYPE-001", "sql::type_of", ``Flowtract.Sql.Expr.typeOf, .refines, _, Stmt.TYPE_001, "G0"⟩,
  ⟨"OBL-EVAL-001", "sql::eval_exact", ``Flowtract.Sql.Expr.evalX, .refines, _, Stmt.EVAL_001, "G0"⟩,
  ⟨"OBL-REG-001", "registry::find", ``Flowtract.Sql.Registry.find, .refines, _, Stmt.REG_001, "G0"⟩,
  ⟨"OBL-REG-002", "registry::check_consistent", ``Flowtract.Sql.Registry.Consistent, .soundFor, _,
    Stmt.REG_002, "G0"⟩,
  ⟨"OBL-REG-003", "registry::support_table", ``Flowtract.Sql.Registry.supportTable, .refines, _,
    Stmt.REG_003, "G0"⟩,
  ⟨"OBL-REG-004", "registry::entry", ``Flowtract.Sql.Registry.entry, .refines, _, Stmt.REG_004, "G0"⟩,
  ⟨"OBL-REG-005", "registry::function_table", ``Flowtract.Sql.Registry.functionTable, .refines, _,
    Stmt.REG_005, "F3"⟩,
  ⟨"OBL-REPORT-001", "report::make_report", ``Flowtract.mkReport, .refines, _, Stmt.REPORT_001, "F3"⟩,
  ⟨"OBL-TYPE-002", "ir::type_of", ``Flowtract.Sql.IR.IExpr.typeOf, .refines, _, Stmt.TYPE_002, "G0"⟩,
  ⟨"OBL-SQL-007", "sql::type_dag", ``Flowtract.Pipeline.typeDag, .refines, _, Stmt.SQL_007, "G0"⟩,
  ⟨"OBL-GATE-008", "gate::closure_status", ``Flowtract.closureStatus, .refines, _,
    Stmt.GATE_008, "G0"⟩,
  ⟨"OBL-GATE-009", "gate::support_ok", ``Flowtract.supportOk, .refines, _, Stmt.GATE_009, "G0"⟩,
  ⟨"OBL-GATE-010", "gate::requirement_verdict", ``Flowtract.requirementVerdict, .refines, _,
    Stmt.GATE_010, "G0"⟩,
  ⟨"OBL-AUTH-002", "authoring::rejected_examples", ``Flowtract.rejectedExamples, .refines, _,
    Stmt.AUTH_002, "F2"⟩,
  ⟨"OBL-VIEW-001", "review::canonical_view", ``Flowtract.Review.canonicalOf, .refines, _,
    Stmt.VIEW_001, "F2"⟩,
  ⟨"OBL-VIEW-003", "review::status", ``Flowtract.Review.statusOf, .refines, _, Stmt.VIEW_003, "F2"⟩,
  ⟨"OBL-VIEW-004", "review::refutations", ``Flowtract.Review.refutations, .refines, _,
    Stmt.VIEW_004, "F2"⟩,
  ⟨"OBL-CLI-001", "cli::parse", ``Flowtract.Cli.parse, .refines, _, Stmt.CLI_001, "F4"⟩,
  ⟨"OBL-CLI-002", "cli::exit_code", ``Flowtract.Cli.exitCode, .refines, _, Stmt.CLI_002, "F4"⟩,
  ⟨"OBL-CLI-003", "cli::resolve_target", ``Flowtract.Cli.resolveTarget, .refines, _,
    Stmt.CLI_003, "F4"⟩,
  ⟨"OBL-CLI-004", "cli::describe", ``Flowtract.Cli.describe, .refines, _, Stmt.CLI_004, "F4"⟩,
  ⟨"OBL-ADAPT-001", "adapter::normalize", ``Flowtract.Adapter.normalize, .refines, _,
    Stmt.ADAPT_001, "F4"⟩,
  ⟨"OBL-BUNDLE-001", "bundle::select", ``Flowtract.Bundle.select, .refines, _,
    Stmt.BUNDLE_001, "F4"⟩,
  ⟨"OBL-HTML-001", "html::escape", ``Flowtract.Html.escape, .refines, _, Stmt.HTML_001, "F4"⟩,
  ⟨"OBL-EFFECT-001", "effects::allowed", ``Flowtract.Effects.allowed, .refines, _,
    Stmt.EFFECT_001, "F4"⟩,
  ⟨"OBL-EFFECT-002", "effects::run", ``Flowtract.Effects.Permitted, .effectBounded,
    Effects.Grant → Unit → List Effects.Effect, Stmt.EFFECT_002, "F4"⟩,
  ⟨"OBL-EFFECT-003", "effects::grant_of", ``Flowtract.Effects.grantOf, .refines, _,
    Stmt.EFFECT_003, "F4"⟩,
  ⟨"OBL-ASSIST-001", "assist::package", ``Flowtract.Assist.package, .refines, _,
    Stmt.ASSIST_001, "F4"⟩,
  ⟨"OBL-ASSIST-002", "assist::diagnose", ``Flowtract.Assist.diagnose, .refines, _,
    Stmt.ASSIST_002, "F4"⟩,
  ⟨"OBL-ASSIST-003", "assist::draft_problems", ``Flowtract.Assist.draftProblems, .refines, _,
    Stmt.ASSIST_003, "F4"⟩,
  ⟨"OBL-HTML-002", "html::place", ``Flowtract.Html.place, .refines, _, Stmt.HTML_002, "F4"⟩,
  ⟨"OBL-CAT-001", "catalog::structure", ``Flowtract.Catalog.ofTm, .refines, _, Stmt.CAT_001, "F4"⟩,
  ⟨"OBL-CAT-002", "catalog::statement_view", ``Flowtract.Catalog.statementView, .refines, _,
    Stmt.CAT_002, "F4"⟩,
  ⟨"OBL-CAT-003", "catalog::catalog", ``Flowtract.Catalog.catalog, .refines, _, Stmt.CAT_003, "F4"⟩,
  ⟨"OBL-CAT-004", "catalog::diff", ``Flowtract.Catalog.diff, .refines, _, Stmt.CAT_004, "F4"⟩,
  ⟨"OBL-REACH-001", "reach::reach", ``Flowtract.Reach.reach, .refines, _, Stmt.REACH_001, "F4"⟩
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

/-- An implementation that refines the structure extraction loses nothing: the term is
recovered from what it shows. -/
theorem structure_refines (f : Catalog.Tm → Catalog.Node) (h : Stmt.CAT_001 f) (t : Catalog.Tm) :
    (f t).toTm = t := by
  rw [h]
  exact Catalog.toTm_ofTm t

/-- An implementation that refines the catalog shows the same requirements whatever
verification results it is given. -/
theorem catalog_refines (f : Nat → Catalog.Project → List Report →
    (String → Option ImplIdentity) → Option Catalog.Project → Catalog.Catalog)
    (h : Stmt.CAT_003 f) (n : Nat) (p : Catalog.Project) (res : List Report)
    (impl : String → Option ImplIdentity) (b : Option Catalog.Project) :
    (f n p res impl b).pages.map (fun x => (x.group, x.view, x.statements)) =
      (f n p [] (fun _ => none) b).pages.map (fun x => (x.group, x.view, x.statements)) := by
  rw [h, h]
  exact (Catalog.catalog_without_results n p res impl b).1

/-- An implementation that refines the example check rejects no example exactly if every
example is what it claims to be. -/
theorem rejected_refines_sound (f : Checkers → Request → List Authoring.Example)
    (h : Stmt.AUTH_002 f) (c : Checkers) (r : Request) :
    f c r = [] ↔ ∀ e ∈ r.examples, ExampleOk c r.spec e := by
  rw [h]
  exact Authoring.rejected_eq_nil_iff _ _

/-- An implementation that refines `mkReport` produces reports whose decision is the
decision of the gate. -/
theorem report_refines_decision (f : Checkers → GateSelection → ReleaseRequest → List TestSpec →
    Report) (h : Stmt.REPORT_001 f) (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (ts : List TestSpec) : (f c sel rr ts).decision = ciDecision c sel rr := by
  rw [h]
  exact mkReport_decision c sel rr ts

/-- An implementation that refines the parser accepts exactly the well-formed inputs. -/
theorem parse_refines (f : Cli.Raw → Except Cli.UsageError Cli.Invocation) (h : Stmt.CLI_001 f)
    (raw : Cli.Raw) (inv : Cli.Invocation) :
    f raw = .ok inv ↔ raw.operation = inv.operation.name ∧
      raw.options = inv.options.map (fun x => (x.1.name, x.2)) ∧ Cli.WellFormed inv := by
  rw [h]
  exact Cli.parse_ok_iff raw inv

/-- An implementation whose effects are bounded by the permission makes no external
transmission and changes nothing on BigQuery, whatever its inputs are. -/
theorem effects_bounded_safe {ι : Type} (f : Effects.Grant → ι → List Effects.Effect)
    (h : Stmt.EFFECT_002 f) (g : Effects.Grant) (x : ι) :
    ∀ e ∈ f g x, e.cls ≠ .externalCommunication ∧ ∀ s, e ≠ .bigQueryWrite s :=
  Effects.permitted_safe g (f g x) (h g x)

/-- An implementation that refines the escaping writes no markup and loses nothing. -/
theorem escape_refines (f : String → String) (h : Stmt.HTML_001 f) (s : String) :
    Html.unescape (f s) = s ∧
    ∀ d ∈ (f s).toList, d ≠ '<' ∧ d ≠ '>' ∧ d ≠ '"' ∧ d ≠ '\'' := by
  rw [h]
  exact ⟨Html.unescape_escape s, Html.escape_no_markup s⟩

end Flowtract.Obligations
