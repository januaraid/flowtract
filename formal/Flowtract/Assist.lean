import Flowtract.Effects

/-!
# Flowtract.Assist — the work interface for external AI
(D05, REQ-01–REQ-04, REQ-18, REQ-20; AI-1–AI-8, AC-1–AC-9)

Flowtract calls no AI. An external AI — any product, any model — operates Flowtract
through the command line. Usability for people is the job of the review view; usability
for AI is the job of the command line. This module fixes what the command line gives an AI
for each kind of work, and what is guaranteed about it.

For a task (`Cli.Task`) the operation `instruct` delivers a **work package**
(`package`): the rules of the task (`Directive`), the inputs, the definitions and the
supported GoogleSQL that may be used, the generated proof goals, the kinds of product
with their schema and destination, the operation that checks a product, what must be
reported to a person instead of being decided, the limits of the interface, and the
steps of the work. A person neither writes a prompt nor looks up Lean definitions.

| task | inputs | product | checked by |
|---|---|---|---|
| formalize | source text, definitions, support | formalization record | acceptance of the record (`Authoring.blockers`) |
| back-translate | statements, definitions — **no source text** | annotation (back-translation) | currency of the annotation |
| review | source text, statements, definitions, record | annotation (difference, review) | currency of the annotation |
| prove | generated goals, definitions, support, closure | proof evidence | kernel check, audit and provenance (`evidenceVerdict`) |
| repair | the product, its diagnostics, definitions, support | the corrected product | as for the product |

Guaranteed:

* **Deterministic and current.** `package` is a function of the tool, its registry and
  the selected request; it carries the tool and semantics versions and the support table
  of exactly that tool (`package_current`).
* **Blind back-translation.** The package for back-translation contains no source text,
  no clause and nothing derived from them, and is the same for every formalization
  record with the same shown definitions (`backTranslate_blind`). Whether the AI has seen
  the source text elsewhere is **not** established; the package says so
  (`limits_stated`).
* **Products are untrusted input.** A product is accepted by the same checks as anything
  else, never because of who or what produced it: `diagnose` reports no problem exactly
  if the record is accepted, the annotation explains what is shown now, or the proof is
  for a proposition of the specification, was produced for this run and is verified
  (`diagnose_nil_iff`). The exit code of the check is 0 exactly then (`exit_check`).
* **No approval, no decision.** There is no product that approves or decides. Submitting
  a product never changes the approval history or the specification
  (`submit_keeps_approval`); a request is approved after a submission only if a human
  approval is in its history (`approval_needs_human`); a changed record makes an
  approval lapse (`changed_record_lapses`). Open questions are closed by people only
  (`Authoring.closed_requires_human`).
* **Explanations change nothing.** Submitting an annotation leaves the request, hence
  every gate decision and every report, unchanged (`annotation_changes_nothing`).
  Directives are data of the package and are read by no gate.

**Not established by proof.** That an AI understands the rendered instruction and
follows it cannot be proved and is not claimed. The guarantee is the other way round:
whatever an AI produces is checked, and only what passes is used. The wording of the
instructions rendered from the directives, and its suitability, are judged by people.
-/

namespace Flowtract.Assist

open Flowtract Flowtract.Cli Flowtract.Authoring Flowtract.Review Flowtract.Sql

/-! ## What a task consists of -/

inductive InputKind where
  /-- The whole natural-language source text and its division into clauses. -/
  | sourceText
  /-- The Lean statements with their keys and approved assumptions. -/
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
  | formalization
  | backTranslation
  | reviewNotes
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
  /-- An ambiguity is raised as a question; it is not resolved by choosing a reading. -/
  | raiseQuestions
  /-- Do not consult the source text; declare truthfully whether it was seen. -/
  | workWithoutSource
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
  /-- Never record an approval. -/
  | neverApprove
  /-- Never decide or withdraw an open question. -/
  | neverDecideQuestions
  /-- Report to a person what only a person can judge. -/
  | reportHumanItems
  deriving DecidableEq, Repr

/-- The rules of every task. -/
def commonDirectives : List Directive :=
  [.writeToDestination, .checkBeforeReporting, .neverApprove, .neverDecideQuestions,
   .reportHumanItems]

def taskInputs : Task → List InputKind
  | .formalize => [.sourceText, .definitions, .support]
  | .backTranslate => [.statements, .definitions]
  | .review => [.sourceText, .statements, .definitions, .record]
  | .prove => [.goals, .definitions, .support, .closure]
  | .repair => [.product, .diagnostics, .definitions, .support]

def taskProducts : Task → List ProductKind
  | .formalize => [.formalization]
  | .backTranslate => [.backTranslation]
  | .review => [.reviewNotes]
  | .prove => [.proof]
  | .repair => [.formalization, .backTranslation, .reviewNotes, .proof]

def taskDirectives : Task → List Directive
  | .formalize =>
    [.useListedDefinitions, .stayWithinSupport, .coverEveryClause, .raiseQuestions] ++
      commonDirectives
  | .backTranslate => [.workWithoutSource, .useListedDefinitions] ++ commonDirectives
  | .review => [.raiseQuestions] ++ commonDirectives
  | .prove =>
    [.proveGivenGoal, .noProofShortcut, .useListedDefinitions, .stayWithinSupport] ++
      commonDirectives
  | .repair => [.noProofShortcut, .raiseQuestions] ++ commonDirectives

/-- Every task carries the rules that keep approval and decisions with people. -/
theorem directives_common (t : Task) (d : Directive) (hd : d ∈ commonDirectives) :
    d ∈ taskDirectives t := by
  cases t <;> simp [taskDirectives, hd]

/-- What only a person can judge. The AI reports these; it does not settle them. -/
inductive HumanItem where
  /-- Approval of the specification and its formalization record. -/
  | approval
  /-- Decision or withdrawal of an open question. -/
  | questionDecision
  /-- Whether the division of the source text into clauses is appropriate. -/
  | clauseDivision
  /-- Whether the statements say what the source text means. -/
  | fidelity
  /-- Whether an exclusion and its reason are acceptable. -/
  | exclusion
  /-- Whether an assumption is acceptable. -/
  | assumption
  deriving DecidableEq, Repr

def humanItems : List HumanItem :=
  [.approval, .questionDecision, .clauseDivision, .fidelity, .exclusion, .assumption]

/-- What the interface does not establish. -/
inductive Limit where
  /-- Whether the AI followed the rules is not verified; its products are checked
  instead. -/
  | rulesNotVerified
  /-- A back-translation package contains no source text, but whether the AI has seen the
  source text elsewhere is not verified. -/
  | independenceNotVerified
  /-- A product that passes the check is not thereby a faithful formalization or a valid
  requirement: that is judged by people. -/
  | meaningNotVerified
  deriving DecidableEq, Repr

def taskLimits : Task → List Limit
  | .backTranslate => [.rulesNotVerified, .independenceNotVerified, .meaningNotVerified]
  | _ => [.rulesNotVerified, .meaningNotVerified]

/-- The directory, below the output directory, a product is written to. -/
def ProductKind.destination : ProductKind → String
  | .formalization => "formalization"
  | .backTranslation => "back-translation"
  | .reviewNotes => "review-notes"
  | .proof => "proof"

/-- The structure of the specification a product must be an instance of; the
machine-readable schema is generated from it. -/
def ProductKind.schema : ProductKind → Lean.Name
  | .formalization => ``Authoring.Formalization
  | .backTranslation => ``Review.Annotation
  | .reviewNotes => ``Review.Annotation
  | .proof => ``ProofEvidence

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
  | reportToHuman
  | makeReviewView
  deriving DecidableEq, Repr

def workflow : List Step :=
  [.getInstructions, .getInputs, .produce, .check, .correct, .reportToHuman, .makeReviewView]

/-- The operation of the command line a step uses; `none` for the AI's own work. Every
operation is described by `Cli.describe` (`Cli.describe_complete`). -/
def Step.operation : Step → Option Operation
  | .getInstructions => some .instruct
  | .getInputs => some .instruct
  | .produce => none
  | .check => some .check
  | .correct => some .instruct
  | .reportToHuman => none
  | .makeReviewView => some .review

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

/-- A statement as given for back-translation and review. -/
structure StatementInput where
  key : String × ObligationKind
  statement : Digest
  assumptions : AssumptionSet
  deriving DecidableEq, Repr

def statementsOf (s : SpecIdentity) : List StatementInput :=
  s.propositions.map fun p => ⟨p.key, p.statement, s.approvedFor p⟩

/-- The generated goals of a request: one per proposition, with the approved assumptions,
and the preservation goal in delta and equivalence mode. A proof may use fewer
assumptions; the gate compares the goal it declares with the generated one. -/
def goalsOf (r : Request) : List Goal :=
  r.spec.propositions.map (fun p => genGoal r.spec r.impl.version p (r.spec.approvedFor p)) ++
    match r.impl.baseline, r.spec.observationScope, r.spec.preservationStatement with
    | some b, some sc, some st =>
      [genPresGoal r.spec r.impl.version b sc st r.spec.preservationAssumptions]
    | _, _, _ => []

structure ProductSpec where
  kind : ProductKind
  destination : String
  schema : Lean.Name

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
  humanItems : List HumanItem
  limits : List Limit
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
    humanItems := humanItems
    limits := taskLimits t
    workflow := workflow }

/-- **The package is that of the running tool**: its versions and its support table,
and the rules, inputs and products of the task. -/
theorem package_current (ctx : Context) (t : Task) :
    (package ctx t).toolVersions = ctx.toolVersions ∧
    (package ctx t).semanticsVersion = ctx.semanticsVersion ∧
    (package ctx t).functions = ctx.registry.functionTable ∧
    (package ctx t).signatures = ctx.registry.supportTable ∧
    (package ctx t).directives = taskDirectives t ∧
    (package ctx t).inputs = taskInputs t :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Blind back-translation**: the package contains neither the source text nor the
record, and it is the same for all requests with the same specification and the same
shown definitions — whatever their source text, clauses, links, exclusions, examples
and questions are. -/
theorem backTranslate_blind (ctx : Context) (r r' : Request) (hs : r.spec = r'.spec)
    (hd : r.record.definitions = r'.record.definitions) :
    (package { ctx with request := some r } .backTranslate).source = none ∧
    (package { ctx with request := some r } .backTranslate).record = none ∧
    package { ctx with request := some r } .backTranslate =
      package { ctx with request := some r' } .backTranslate := by
  refine ⟨rfl, rfl, ?_⟩
  simp [package, provide, taskInputs, hs, hd]

/-- The source text is given only to tasks that take it. -/
theorem source_only_if_input (ctx : Context) (t : Task)
    (h : InputKind.sourceText ∉ taskInputs t) :
    (package ctx t).source = none ∧ (package ctx t).record = none := by
  cases t <;> first | exact ⟨rfl, rfl⟩ | exact absurd (by simp [taskInputs]) h

/-- Every package states that following the rules is not verified and that passing the
check does not establish the meaning; the back-translation package also states that
independence from the source text is not verified. -/
theorem limits_stated (ctx : Context) (t : Task) :
    Limit.rulesNotVerified ∈ (package ctx t).limits ∧
    Limit.meaningNotVerified ∈ (package ctx t).limits ∧
    Limit.independenceNotVerified ∈ (package ctx .backTranslate).limits := by
  refine ⟨?_, ?_, by simp [package, taskLimits]⟩ <;> cases t <;> simp [package, taskLimits]

/-! ## Products are checked, whoever made them -/

inductive Product where
  | formalization (f : Formalization)
  /-- A back-translation, a reported difference or a review note. -/
  | annotation (a : Annotation)
  | proof (ev : ProofEvidence)
  deriving DecidableEq, Repr

def Product.kind : Product → ProductKind
  | .formalization _ => .formalization
  | .annotation a =>
    match a.kind with
    | .backTranslation _ => .backTranslation
    | _ => .reviewNotes
  | .proof _ => .proof

inductive Diagnostic where
  /-- The record is not accepted for this reason. -/
  | record (b : Blocker)
  /-- The annotation does not explain what is shown now. -/
  | annotationNotCurrent
  /-- The evidence was not produced for this requirement revision and these tools. -/
  | foreignProvenance (key : String × ObligationKind)
  /-- The evidence does not establish a proposition of the specification: the verdicts
  for the propositions with its key (none if there is no such proposition). -/
  | notProved (key : String × ObligationKind) (verdicts : List Verdict)
  deriving DecidableEq, Repr

/-- The problem cannot be removed by correcting the product: a person has to act. -/
def Diagnostic.needsHuman : Diagnostic → Bool
  | .record (.questionNotClosed _) => true
  | _ => false

/-- The evidence is verified for a proposition of the specification. -/
def Establishes (c : Checkers) (r : Request) (ev : ProofEvidence) : Prop :=
  ∃ p ∈ r.spec.propositions, p.key = ev.key ∧
    evidenceVerdict c r.spec r.impl.version p ev = .proved

instance (c : Checkers) (r : Request) (ev : ProofEvidence) : Decidable (Establishes c r ev) :=
  inferInstanceAs (Decidable (∃ p ∈ r.spec.propositions, p.key = ev.key ∧
    evidenceVerdict c r.spec r.impl.version p ev = .proved))

/-- **The problems of a product**, machine-readable. -/
def diagnose (c : Checkers) (r : Request) : Product → List Diagnostic
  | .formalization f =>
    (blockers r.spec c.dependencies (ExampleOk c r.spec) f).map .record
  | .annotation a => if a.Current r.spec r.record then [] else [.annotationNotCurrent]
  | .proof ev =>
    (if ev.binding = genBinding r.spec r.impl then [] else [.foreignProvenance ev.key]) ++
    (if Establishes c r ev then []
     else [.notProved ev.key
       ((r.spec.propositions.filter fun p => p.key == ev.key).map fun p =>
         evidenceVerdict c r.spec r.impl.version p ev)])

/-- What it means that a product is acceptable. -/
def Acceptable (c : Checkers) (r : Request) : Product → Prop
  | .formalization f => Accepted r.spec c.dependencies (ExampleOk c r.spec) f
  | .annotation a => a.Current r.spec r.record
  | .proof ev => ev.binding = genBinding r.spec r.impl ∧ Establishes c r ev

/-- **No problem is reported exactly for acceptable products.** A record must be accepted
like any record; an annotation must explain what is shown now; a proof must be for this
run and pass the kernel check and the audit. Nothing depends on who made the product. -/
theorem diagnose_nil_iff (c : Checkers) (r : Request) (p : Product) :
    diagnose c r p = [] ↔ Acceptable c r p := by
  cases p with
  | formalization f =>
    simp only [diagnose, Acceptable, List.map_eq_nil_iff]
    exact blockers_eq_nil_iff _ _ _ _
  | annotation a =>
    simp only [diagnose, Acceptable]
    split <;> simp_all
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

/-- An unclosed question is reported as needing a person. -/
theorem open_question_needs_human (id : String) :
    (Diagnostic.record (.questionNotClosed id)).needsHuman = true := rfl

/-! ## Products never approve and never decide -/

/-- Taking a product into a request. -/
def submit (r : Request) : Product → Request
  | .formalization f => { r with record := f }
  | .annotation _ => r
  | .proof ev => { r with evidence := r.evidence ++ [ev] }

/-- **No product changes the approval history, the specification or the
implementation identity.** There is no product that approves. -/
theorem submit_keeps_approval (r : Request) (p : Product) :
    (submit r p).history = r.history ∧ (submit r p).initialContent = r.initialContent ∧
    (submit r p).spec = r.spec ∧ (submit r p).impl = r.impl ∧
    (submit r p).target = r.target := by
  cases p <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **After a submission a request is approved only if a person approved it**: the
history, which no product changes, contains a human approval. -/
theorem approval_needs_human (c : Checkers) (r : Request) (p : Product)
    (h : approvalOk c (submit r p) = true) : ∃ e ∈ r.history, Lifecycle.IsHumanApproval e := by
  have hh : (submit r p).history = r.history := (submit_keeps_approval r p).1
  have ha := ((approvalOk_iff c (submit r p)).1 h).2
  simp only [lifecycleState, hh] at ha
  refine Classical.byContradiction fun hno => ?_
  have hno' : ∀ e ∈ r.history, ¬ Lifecycle.IsHumanApproval e := fun e he hi => hno ⟨e, he, hi⟩
  rw [Lifecycle.approved_stable _ r.history hno'] at ha
  cases ha

/-- **A changed record makes the approval lapse**: if the submitted record changes the
approval subject, the request is no longer approved until a person approves again. -/
theorem changed_record_lapses (c : Checkers) (r : Request) (f : Formalization)
    (ha : approvalOk c r = true) (hne : c.subject r.spec f ≠ c.subject r.spec r.record) :
    approvalOk c (submit r (.formalization f)) = false := by
  cases hb : approvalOk c (submit r (.formalization f)) with
  | false => rfl
  | true =>
    have h1 := ((approvalOk_iff c r).1 ha).1
    have h2 := ((approvalOk_iff c _).1 hb).1
    simp only [submit, lifecycleState] at h1 h2
    exact absurd (h2.symm.trans h1) hne

/-- **Explanations change nothing**: submitting an annotation leaves the request — and
with it every gate decision and every report — as it was. -/
theorem annotation_changes_nothing (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (a : Annotation) (tests : List TestSpec) :
    submit rr.proof (.annotation a) = rr.proof ∧
    mkReport c sel { rr with proof := submit rr.proof (.annotation a) } tests =
      mkReport c sel rr tests :=
  ⟨rfl, rfl⟩

/-- A proof product does not change whether the requirement is approved. -/
theorem proof_keeps_approval (c : Checkers) (r : Request) (ev : ProofEvidence) :
    approvalOk c (submit r (.proof ev)) = approvalOk c r := rfl

end Flowtract.Assist
