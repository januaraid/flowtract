import Flowtract.Effects

/-!
# Flowtract.Assist — the work interface for external AI
(D05, REQ-01, REQ-02, REQ-18, REQ-20)

Flowtract calls no AI. An external AI — any product, any model — operates Flowtract
through the command line; usability for AI is the job of the machine-readable command
line. This module fixes what the command line gives an AI for each kind of work, and
what is guaranteed about it.

For a task (`Cli.Task`) the operation `instruct` delivers a **work package**
(`package`): the rules of the task (`Directive`), the inputs, the definitions and the
supported GoogleSQL that may be used, the generated proof goals, the kinds of product
with their schema and destination, the operation that checks a product, what Flowtract
does not judge, and the steps of the work. A person neither writes a prompt nor looks up
Lean definitions.

| task | inputs | product | checked by |
|---|---|---|---|
| formalize | source text, definitions, support | requirement (specification and record) | the gate's conditions about the requirement, and acceptance of the record |
| amend | source text, current statements and record, definitions, support | requirement | the same |
| prove | generated goals, definitions, support, closure | proof evidence | kernel check, audit and provenance (`evidenceVerdict`) |
| repair | the product, its diagnostics, definitions, support | the corrected product | as for the product |

Not part of Flowtract: translating Lean statements back into natural language,
explaining them, and reviewing them. People do that with the generated catalog and, if
they wish, with an AI that reads the repository — outside Flowtract. Flowtract neither
produces nor stores nor checks such explanations. It records no approval either.

Guaranteed:

* **Deterministic and current.** `package` is a function of the tool, its registry and
  the selected request; it carries the tool and semantics versions and the support table
  of exactly that tool (`package_current`).
* **Products are untrusted input.** A product is accepted by the same checks as anything
  else, never because of who or what produced it: `diagnose` reports no problem exactly
  if the requirement meets the gate's conditions about requirements and its record is
  accepted, or the proof is for a proposition of the specification, was produced for this
  run and is verified (`diagnose_nil_iff`). The exit code of the check is 0 exactly then
  (`exit_check`).
* **A proof cannot change what is to be proved.** Submitting a proof leaves the
  specification, the record and the implementation identity as they are
  (`proof_keeps_requirement`).

**Not established by proof.** That an AI understands the rendered instruction and
follows it cannot be proved and is not claimed. The guarantee is the other way round:
whatever an AI produces is checked, and only what passes is used. Whether a requirement
that passes the check says what its source text means is judged by people.
-/

namespace Flowtract.Assist

open Flowtract Flowtract.Cli Flowtract.Authoring Flowtract.Review Flowtract.Sql

/-! ## What a task consists of -/

inductive InputKind where
  /-- The whole natural-language source text and its division into clauses. -/
  | sourceText
  /-- The current Lean statements with their keys and stated assumptions. -/
  | statements
  /-- The Lean definitions and types that may be used. -/
  | definitions
  /-- The supported GoogleSQL: functions and signatures with their levels. -/
  | support
  /-- The current formalization record. -/
  | record
  /-- The generated proof goals. -/
  | goals
  /-- The dependency closure (node names and digests of the compiled SQL). -/
  | closure
  /-- The product to correct. -/
  | product
  /-- The machine-readable problems reported for the product. -/
  | diagnostics
  deriving DecidableEq, Repr

inductive ProductKind where
  /-- A specification with its formalization record. -/
  | requirement
  | proof
  deriving DecidableEq, Repr

/-- The rules of a task. The instruction text is rendered from them; the rules themselves
are fixed here. -/
inductive Directive where
  /-- Use only the listed definitions and types. -/
  | useListedDefinitions
  /-- What is outside the supported fragment is reported as unsupported, not worked
  around. -/
  | stayWithinSupport
  /-- Every clause of the source text is linked to an item or excluded with a reason. -/
  | coverEveryClause
  /-- An ambiguity is recorded as an open question; it is not resolved by choosing a
  reading. -/
  | raiseQuestions
  /-- Requirements that are not being changed keep their keys, statements and
  assumptions. -/
  | keepUnchangedRequirements
  /-- Prove the generated goal as given; do not restate it. -/
  | proveGivenGoal
  /-- No placeholder for a missing proof, no additional axiom, no evaluation that
  bypasses the kernel: the proof must pass the kernel check and the axiom audit. -/
  | noProofShortcut
  /-- Write only into the destination of the product. -/
  | writeToDestination
  /-- Run the check on the product and correct it from the reported problems before
  reporting. -/
  | checkBeforeReporting
  /-- Report what Flowtract does not judge, so that people can review it. -/
  | reportOpenItems
  deriving DecidableEq, Repr

/-- The rules of every task. -/
def commonDirectives : List Directive :=
  [.writeToDestination, .checkBeforeReporting, .reportOpenItems]

def taskInputs : Task → List InputKind
  | .formalize => [.sourceText, .definitions, .support]
  | .amend => [.sourceText, .statements, .record, .definitions, .support]
  | .prove => [.goals, .definitions, .support, .closure]
  | .repair => [.product, .diagnostics, .definitions, .support]

def taskProducts : Task → List ProductKind
  | .formalize => [.requirement]
  | .amend => [.requirement]
  | .prove => [.proof]
  | .repair => [.requirement, .proof]

def taskDirectives : Task → List Directive
  | .formalize =>
    [.useListedDefinitions, .stayWithinSupport, .coverEveryClause, .raiseQuestions] ++
      commonDirectives
  | .amend =>
    [.useListedDefinitions, .stayWithinSupport, .coverEveryClause, .raiseQuestions,
     .keepUnchangedRequirements] ++ commonDirectives
  | .prove =>
    [.proveGivenGoal, .noProofShortcut, .useListedDefinitions, .stayWithinSupport] ++
      commonDirectives
  | .repair => [.noProofShortcut, .raiseQuestions] ++ commonDirectives

/-- Every task carries the common rules. -/
theorem directives_common (t : Task) (d : Directive) (hd : d ∈ commonDirectives) :
    d ∈ taskDirectives t := by
  cases t <;> simp [taskDirectives, hd]

/-- What Flowtract does not judge. A product that passes the check is silent about
these; people review them. -/
inductive NotJudged where
  /-- Whether the statements say what the source text means. -/
  | fidelity
  /-- Whether the source text is the right requirement. -/
  | validity
  /-- Whether the division of the source text into clauses is appropriate. -/
  | clauseDivision
  /-- Whether an exclusion and its reason are acceptable. -/
  | exclusion
  /-- Whether an assumption is acceptable. -/
  | assumption
  /-- How an open question is to be decided. -/
  | questionDecision
  /-- Whether the AI followed the rules of the task: its products are checked instead. -/
  | rulesFollowed
  deriving DecidableEq, Repr

def notJudged : List NotJudged :=
  [.fidelity, .validity, .clauseDivision, .exclusion, .assumption, .questionDecision,
   .rulesFollowed]

/-- The directory, below the output directory, a product is written to. -/
def ProductKind.destination : ProductKind → String
  | .requirement => "requirement"
  | .proof => "proof"

/-- The structures of the specification a product must be an instance of; the
machine-readable schema is generated from them. -/
def ProductKind.schema : ProductKind → List Lean.Name
  | .requirement => [``SpecIdentity, ``Authoring.Formalization]
  | .proof => [``ProofEvidence]

/-- Destinations are plain names: a product is written inside the output directory. -/
theorem destination_safe (k : ProductKind) : Effects.safeName k.destination = true := by
  cases k <;> decide

/-- The steps of the work, in order. -/
inductive Step where
  | getInstructions
  | getInputs
  | produce
  | check
  | correct
  | reportOpenItems
  | generateCatalog
  deriving DecidableEq, Repr

def workflow : List Step :=
  [.getInstructions, .getInputs, .produce, .check, .correct, .reportOpenItems,
   .generateCatalog]

/-- The operation of the command line a step uses; `none` for the AI's own work. Every
operation is described by `Cli.describe` (`Cli.describe_complete`). -/
def Step.operation : Step → Option Operation
  | .getInstructions => some .instruct
  | .getInputs => some .instruct
  | .produce => none
  | .check => some .check
  | .correct => some .instruct
  | .reportOpenItems => none
  | .generateCatalog => some .docs

/-! ## The work package -/

/-- What the running tool knows. -/
structure Context where
  toolVersions : List (String × String)
  semanticsVersion : String
  registry : Registry
  /-- The definitions and types of the Lean library of this tool version that may be
  used. -/
  library : List Digest
  /-- The pipeline and requirement revision the work is about, if one is selected. -/
  request : Option Request

/-- A statement of the current specification. -/
structure StatementInput where
  key : String × ObligationKind
  statement : Digest
  assumptions : AssumptionSet
  deriving DecidableEq, Repr

def statementsOf (s : SpecIdentity) : List StatementInput :=
  s.propositions.map fun p => ⟨p.key, p.statement, s.statedFor p⟩

/-- The generated goals of a request: one per proposition, with the stated assumptions,
and the preservation goal in delta and equivalence mode. A proof may use fewer
assumptions; the gate compares the goal it declares with the generated one. -/
def goalsOf (r : Request) : List Goal :=
  r.spec.propositions.map (fun p => genGoal r.spec r.impl.version p (r.spec.statedFor p)) ++
    match r.impl.baseline, r.spec.observationScope, r.spec.preservationStatement with
    | some b, some sc, some st =>
      [genPresGoal r.spec r.impl.version b sc st r.spec.preservationAssumptions]
    | _, _, _ => []

structure ProductSpec where
  kind : ProductKind
  destination : String
  schema : List Lean.Name

structure Package where
  task : Task
  toolVersions : List (String × String)
  semanticsVersion : String
  directives : List Directive
  inputs : List InputKind
  /-- Source text and clauses — only for tasks whose inputs include the source text. -/
  source : Option (String × List Clause)
  statements : List StatementInput
  record : Option Formalization
  definitions : List Digest
  functions : List FnSupport
  signatures : List SupportRecord
  goals : List Goal
  closure : List (String × Digest)
  products : List ProductSpec
  /-- The operation that checks a product. -/
  check : Operation
  notJudged : List NotJudged
  workflow : List Step

/-- A value of the request, only if the task takes that kind of input. -/
def provide {α : Type} (t : Task) (k : InputKind) (ctx : Context) (f : Request → α) :
    Option α :=
  if k ∈ taskInputs t then ctx.request.map f else none

/-- **The work package of a task.** -/
def package (ctx : Context) (t : Task) : Package :=
  { task := t
    toolVersions := ctx.toolVersions
    semanticsVersion := ctx.semanticsVersion
    directives := taskDirectives t
    inputs := taskInputs t
    source := provide t .sourceText ctx fun r => (r.record.source, r.record.clauses)
    statements := (provide t .statements ctx fun r => statementsOf r.spec).getD []
    record := provide t .record ctx (·.record)
    definitions := ctx.library ++ (ctx.request.map (·.record.definitions)).getD []
    functions := ctx.registry.functionTable
    signatures := ctx.registry.supportTable
    goals := (provide t .goals ctx goalsOf).getD []
    closure := (provide t .closure ctx (·.impl.closure)).getD []
    products := (taskProducts t).map fun k => ⟨k, k.destination, k.schema⟩
    check := .check
    notJudged := notJudged
    workflow := workflow }

/-- **The package is that of the running tool**: its versions and its support table,
and the rules, inputs and products of the task. It also states, for every task, what
Flowtract does not judge. -/
theorem package_current (ctx : Context) (t : Task) :
    (package ctx t).toolVersions = ctx.toolVersions ∧
    (package ctx t).semanticsVersion = ctx.semanticsVersion ∧
    (package ctx t).functions = ctx.registry.functionTable ∧
    (package ctx t).signatures = ctx.registry.supportTable ∧
    (package ctx t).directives = taskDirectives t ∧
    (package ctx t).inputs = taskInputs t ∧
    (package ctx t).notJudged = notJudged :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Products are checked, whoever made them -/

inductive Product where
  /-- A specification with its formalization record: a new requirement or an amended
  one. -/
  | requirement (s : SpecIdentity) (f : Formalization)
  | proof (ev : ProofEvidence)
  deriving DecidableEq, Repr

def Product.kind : Product → ProductKind
  | .requirement .. => .requirement
  | .proof _ => .proof

/-- Taking a product into a request. -/
def submit (r : Request) : Product → Request
  | .requirement s f => { r with spec := s, record := f }
  | .proof ev => { r with evidence := r.evidence ++ [ev] }

/-- The conditions of the proof gate that are about the requirement alone. -/
def requirementConditions : List GateCondition :=
  [.wellFormed, .target, .nonempty, .requirements, .types]

inductive Diagnostic where
  /-- A condition of the gate about the requirement does not hold. -/
  | condition (c : GateCondition)
  /-- The record is not accepted for this reason. -/
  | record (b : Blocker)
  /-- The evidence was not produced for this requirement revision and these tools. -/
  | foreignProvenance (key : String × ObligationKind)
  /-- The evidence does not establish a proposition of the specification: the verdicts
  for the propositions with its key (none if there is no such proposition). -/
  | notProved (key : String × ObligationKind) (verdicts : List Verdict)
  deriving DecidableEq, Repr

/-- The problem is not removed by correcting the product mechanically: the question has
to be decided by the people who own the requirement. -/
def Diagnostic.needsDecision : Diagnostic → Bool
  | .record (.questionNotClosed _) => true
  | _ => false

/-- The evidence is verified for a proposition of the specification. -/
def Establishes (c : Checkers) (r : Request) (ev : ProofEvidence) : Prop :=
  ∃ p ∈ r.spec.propositions, p.key = ev.key ∧
    evidenceVerdict c r.spec r.impl.version p ev = .proved

instance (c : Checkers) (r : Request) (ev : ProofEvidence) : Decidable (Establishes c r ev) :=
  inferInstanceAs (Decidable (∃ p ∈ r.spec.propositions, p.key = ev.key ∧
    evidenceVerdict c r.spec r.impl.version p ev = .proved))

/-- The failed conditions about the requirement. -/
def failedRequirementConditions (c : Checkers) (r : Request) : List GateCondition :=
  ((gateConditions c r).filter fun x => requirementConditions.contains x.1 && !x.2).map (·.1)

/-- **The problems of a product**, machine-readable. -/
def diagnose (c : Checkers) (r : Request) : Product → List Diagnostic
  | .requirement s f =>
    (failedRequirementConditions c (submit r (.requirement s f))).map .condition ++
    (blockers s c.dependencies (ExampleOk c s) f).map .record
  | .proof ev =>
    (if ev.binding = genBinding r.spec r.impl then [] else [.foreignProvenance ev.key]) ++
    (if Establishes c r ev then []
     else [.notProved ev.key
       ((r.spec.propositions.filter fun p => p.key == ev.key).map fun p =>
         evidenceVerdict c r.spec r.impl.version p ev)])

/-- What it means that a product is acceptable. -/
def Acceptable (c : Checkers) (r : Request) : Product → Prop
  | .requirement s f =>
    (∀ x ∈ gateConditions c (submit r (.requirement s f)),
      x.1 ∈ requirementConditions → x.2 = true) ∧
    Accepted s c.dependencies (ExampleOk c s) f
  | .proof ev => ev.binding = genBinding r.spec r.impl ∧ Establishes c r ev

/-- **No problem is reported exactly for acceptable products.** A requirement must meet
the gate's own conditions about requirements — well-formed, for the target, not empty,
the required set, typed against the target — and its record must be accepted like any
record; a proof must be for this run and pass the kernel check and the audit. Nothing
depends on who made the product. -/
theorem diagnose_nil_iff (c : Checkers) (r : Request) (p : Product) :
    diagnose c r p = [] ↔ Acceptable c r p := by
  cases p with
  | requirement s f =>
    simp only [diagnose, Acceptable, failedRequirementConditions, List.append_eq_nil_iff,
      List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.and_eq_true, List.contains_iff_mem,
      Bool.not_eq_true', not_and, Bool.not_eq_false]
    exact and_congr Iff.rfl (blockers_eq_nil_iff _ _ _ _)
  | proof ev =>
    simp only [diagnose, Acceptable, List.append_eq_nil_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · by_cases hb : ev.binding = genBinding r.spec r.impl
        · exact hb
        · simp [hb] at h1
      · by_cases he : Establishes c r ev
        · exact he
        · simp [he] at h2
    · rintro ⟨h1, h2⟩
      simp [h1, h2]

/-- The outcome of checking a product. -/
def checkOutcome (c : Checkers) (r : Request) (p : Product) : Cli.Outcome :=
  .checked (diagnose c r p).length

/-- **The check exits with 0 exactly for acceptable products.** -/
theorem exit_check (c : Checkers) (r : Request) (p : Product) :
    exitCode (checkOutcome c r p) = 0 ↔ Acceptable c r p := by
  rw [← diagnose_nil_iff]
  simp only [checkOutcome, exitCode]
  cases diagnose c r p <;> simp

/-- An undecided question is reported, marked as needing a decision. -/
theorem open_question_reported (c : Checkers) (r : Request) (s : SpecIdentity)
    (f : Formalization) (q : Question) (hq : q ∈ f.questions) (ho : q.status.closed = false) :
    ∃ d ∈ diagnose c r (.requirement s f), d = .record (.questionNotClosed q.id) ∧
      d.needsDecision = true := by
  refine ⟨_, ?_, rfl, rfl⟩
  simp only [diagnose, List.mem_append, List.mem_map]
  exact Or.inr ⟨_, mem_blockers_questionNotClosed _ _ _ _ q hq ho, rfl⟩

/-- **A proof cannot change what is to be proved**: submitting evidence leaves the
specification, the record, the implementation identity and the target as they are. -/
theorem proof_keeps_requirement (r : Request) (ev : ProofEvidence) :
    (submit r (.proof ev)).spec = r.spec ∧ (submit r (.proof ev)).record = r.record ∧
    (submit r (.proof ev)).impl = r.impl ∧ (submit r (.proof ev)).target = r.target :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A requirement product changes neither the implementation identity nor the evidence:
proofs for the previous statements are not silently carried over — they are evidence for
the goals they declare, and the gate compares those with the goals of the new
specification. -/
theorem requirement_keeps_implementation (r : Request) (s : SpecIdentity) (f : Formalization) :
    (submit r (.requirement s f)).impl = r.impl ∧
    (submit r (.requirement s f)).evidence = r.evidence :=
  ⟨rfl, rfl⟩

end Flowtract.Assist
