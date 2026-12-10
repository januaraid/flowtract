import Flowtract.GateRejections

/-!
# Flowtract.ReviewModel — what the reviewer is shown (REQ-01, REQ-02, REQ-03, REQ-11, D07)

The review viewer shows a **view**. This file defines the view as a function of stored
data and proves that it is complete and faithful. Rendering (HTML, layout, wording of
labels) is not part of the model.

A view has two parts, kept apart by type:

* `Canonical` — **derived mechanically** from the approval subject (specification and
  formalization record) and from nothing else. It contains the subject itself and
  indices over it: per proposition (statement, approved assumptions, source clauses,
  examples, questions, whether success is required), per clause (formal items, exclusion,
  questions), per assumption (source clauses), the list of what is *not guaranteed*, and
  every question with its status.
* `Commentary` — **explanations supplied from outside**: back-translations, reported
  differences, review notes, each with its author. An annotation is shown with a
  proposition only if it was written for the statement and the clause wording shown now;
  otherwise it is listed as stale.

Theorems:
* the canonical part does not depend on the annotations (`viewOf_canonical`), and
  determines the approval subject (`canonicalOf_inj`);
* the indices are complete and sound (`proposition_shown`, `shown_proposition`,
  `mem_sourcesOf`, `mem_clauseView_items`, `mem_notGuaranteed_excluded`, ...);
* every annotation is shown exactly once, with its proposition or as stale
  (`annotation_placed`, `shown_annotation_current`, `mem_stale`);
* when the gate passes, what the view shows as a proposition with its assumptions is what
  was proved, and the subject the view contains is what was approved (`shown_is_proved`,
  `shown_is_approved`);
* the status shown (`statusOf`) is "no blocker, approved, stored" exactly when the record
  and approval conditions of the gate hold (`status_ready_iff`);
* a counterexample is shown only if it was validated against the generated goal under the
  approved assumptions (`refutation_sound`), and every validated one is shown
  (`refutation_complete`).

**What this file does not establish.** That a back-translation or a review note is
correct; that an annotation declared as written without the source text really was; that
the text a digest stands for is displayed correctly. The first two are judgments of the
reviewer, the third is the trust boundary of the viewer implementation.
-/

namespace Flowtract.Review

open Flowtract Flowtract.Authoring

/-! ## Canonical part: derived from the approval subject -/

/-- Clauses of the record that are linked to the item. -/
def sourcesOf (f : Formalization) (i : Item) : List Clause :=
  f.clauses.filter fun c => decide ((⟨c.id, i⟩ : Link) ∈ f.links)

theorem mem_sourcesOf (f : Formalization) (i : Item) (c : Clause) :
    c ∈ sourcesOf f i ↔ c ∈ f.clauses ∧ (⟨c.id, i⟩ : Link) ∈ f.links := by
  simp [sourcesOf]

/-- Questions that are about one of the given clauses. -/
def questionsAbout (f : Formalization) (cs : List Clause) : List Question :=
  f.questions.filter fun q => decide (∃ c ∈ cs, c.id ∈ q.clauses)

/-- The specification requires the run to succeed for the requirement `id`: it contains
a success obligation with this identifier. -/
def SuccessRequired (s : SpecIdentity) (id : String) : Prop :=
  ∃ q ∈ s.propositions, q.key = (id, .success)

instance (s : SpecIdentity) (id : String) : Decidable (SuccessRequired s id) :=
  inferInstanceAs (Decidable (∃ q ∈ s.propositions, q.key = (id, .success)))

/-- One required proposition, as shown. -/
structure PropView where
  key : String × ObligationKind
  /-- The Lean statement that is proved. -/
  statement : Digest
  /-- The assumptions approved for it: common and proposition-specific. -/
  assumptions : AssumptionSet
  /-- The clauses of the source text it formalizes. -/
  sources : List Clause
  examples : List Example
  /-- Questions about its source clauses. -/
  questions : List Question
  /-- `false`: nothing is guaranteed when the run fails. -/
  successRequired : Bool
  hasSatisfyingExample : Bool
  hasViolatingExample : Bool
  deriving DecidableEq, Repr

def propView (s : SpecIdentity) (f : Formalization) (p : PropSpec) : PropView :=
  { key := p.key
    statement := p.statement
    assumptions := s.approvedFor p
    sources := sourcesOf f (.proposition p.key)
    examples := f.examples.filter fun e => decide (e.proposition = p.key)
    questions := questionsAbout f (sourcesOf f (.proposition p.key))
    successRequired := decide (SuccessRequired s p.id)
    hasSatisfyingExample :=
      decide (∃ e ∈ f.examples, e.proposition = p.key ∧ e.kind = .satisfies)
    hasViolatingExample :=
      decide (∃ e ∈ f.examples, e.proposition = p.key ∧ e.kind = .violates) }

/-- One clause of the source text, as shown. -/
structure ClauseView where
  clause : Clause
  /-- The formal items that formalize it. -/
  items : List Item
  /-- Reasons of exclusion, if the clause is excluded. -/
  exclusions : List Digest
  questions : List Question
  deriving DecidableEq, Repr

def clauseView (f : Formalization) (c : Clause) : ClauseView :=
  { clause := c
    items := (f.links.filter fun l => decide (l.clause = c.id)).map (·.item)
    exclusions := (f.exclusions.filter fun x => decide (x.clause = c.id)).map (·.reason)
    questions := f.questions.filter fun q => decide (c.id ∈ q.clauses) }

theorem mem_clauseView_items (f : Formalization) (c : Clause) (i : Item) :
    i ∈ (clauseView f c).items ↔ (⟨c.id, i⟩ : Link) ∈ f.links := by
  simp only [clauseView, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨cl, it⟩, ⟨hl, hc⟩, hi⟩
    simp only at hc hi
    rw [← hc, ← hi]
    exact hl
  · exact fun h => ⟨_, ⟨h, rfl⟩, rfl⟩

theorem mem_clauseView_exclusions (f : Formalization) (c : Clause) (r : Digest) :
    r ∈ (clauseView f c).exclusions ↔ (⟨c.id, r⟩ : Exclusion) ∈ f.exclusions := by
  simp only [clauseView, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨cl, rs⟩, ⟨hx, hc⟩, hr⟩
    simp only at hc hr
    rw [← hc, ← hr]
    exact hx
  · exact fun h => ⟨_, ⟨h, rfl⟩, rfl⟩

/-- One approved assumption with its source clauses. -/
structure AssumptionView where
  assumption : String × Digest
  sources : List Clause
  deriving DecidableEq, Repr

/-- What is **not** guaranteed, as far as it follows from the approval subject. -/
inductive NotGuaranteed where
  /-- A clause of the source text was deliberately not formalized. -/
  | excluded (clause : Clause) (reason : Digest)
  /-- The requirement has a postcondition but no success obligation: a failing run
  satisfies it. -/
  | successNotRequired (id : String)
  deriving DecidableEq, Repr

def notGuaranteed (s : SpecIdentity) (f : Formalization) : List NotGuaranteed :=
  (f.clauses.flatMap fun c =>
    (f.exclusions.filter fun x => decide (x.clause = c.id)).map fun x => .excluded c x.reason) ++
  (s.propositions.filter fun p => decide (p.kind = .post ∧ ¬ SuccessRequired s p.id)).map
    fun p => .successNotRequired p.id

/-- Every exclusion of a clause is listed, and nothing else is listed as an exclusion. -/
theorem mem_notGuaranteed_excluded (s : SpecIdentity) (f : Formalization) (c : Clause)
    (r : Digest) :
    .excluded c r ∈ notGuaranteed s f ↔ c ∈ f.clauses ∧ (⟨c.id, r⟩ : Exclusion) ∈ f.exclusions := by
  simp only [notGuaranteed, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq, NotGuaranteed.excluded.injEq, reduceCtorEq, and_false, exists_false,
    or_false]
  constructor
  · rintro ⟨c', hc', ⟨cl, rs⟩, ⟨hx, hid⟩, rfl, rfl⟩
    simp only at hid
    exact ⟨hc', by rw [← hid]; exact hx⟩
  · exact fun ⟨hc, hx⟩ => ⟨c, hc, _, ⟨hx, rfl⟩, rfl, rfl⟩

/-- A missing success guarantee is listed exactly for the requirements that have a
postcondition and no success obligation. -/
theorem mem_notGuaranteed_success (s : SpecIdentity) (f : Formalization) (id : String) :
    .successNotRequired id ∈ notGuaranteed s f ↔
      (∃ p ∈ s.propositions, p.key = (id, .post)) ∧ ¬ SuccessRequired s id := by
  simp only [notGuaranteed, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq, reduceCtorEq, and_false, exists_false, false_or,
    NotGuaranteed.successNotRequired.injEq]
  constructor
  · rintro ⟨p, ⟨hp, hk, hn⟩, rfl⟩
    exact ⟨⟨p, hp, by simp [PropSpec.key, hk]⟩, hn⟩
  · rintro ⟨⟨p, hp, hk⟩, hn⟩
    simp only [PropSpec.key, Prod.mk.injEq] at hk
    exact ⟨p, ⟨hp, hk.2, by rw [hk.1]; exact hn⟩, hk.1⟩

/-- The canonical part of a view. -/
structure Canonical where
  /-- The approval subject itself, in full. -/
  spec : SpecIdentity
  record : Formalization
  propositions : List PropView
  assumptions : List AssumptionView
  /-- Source clauses of the preservation statement (delta / equivalence). -/
  preservationSources : List Clause
  clauses : List ClauseView
  /-- Every question with its present status. -/
  questions : List (Question × QStatus)
  notGuaranteed : List NotGuaranteed
  deriving DecidableEq, Repr

def canonicalOf (s : SpecIdentity) (f : Formalization) : Canonical :=
  { spec := s
    record := f
    propositions := s.propositions.map (propView s f)
    assumptions := s.allAssumptions.map fun a => ⟨a, sourcesOf f (.assumption a)⟩
    preservationSources := sourcesOf f .preservation
    clauses := f.clauses.map (clauseView f)
    questions := f.questions.map fun q => (q, q.status)
    notGuaranteed := notGuaranteed s f }

/-- The canonical part determines the approval subject: two different subjects are never
shown alike. -/
theorem canonicalOf_inj {s s' : SpecIdentity} {f f' : Formalization}
    (h : canonicalOf s f = canonicalOf s' f') : s = s' ∧ f = f' :=
  ⟨congrArg Canonical.spec h, congrArg Canonical.record h⟩

/-- Completeness: every required proposition is shown, with its statement and exactly the
assumptions approved for it. -/
theorem proposition_shown (s : SpecIdentity) (f : Formalization) (p : PropSpec)
    (hp : p ∈ s.propositions) :
    ∃ v ∈ (canonicalOf s f).propositions,
      v.key = p.key ∧ v.statement = p.statement ∧ v.assumptions = s.approvedFor p :=
  ⟨propView s f p, List.mem_map.2 ⟨p, hp, rfl⟩, rfl, rfl, rfl⟩

/-- Soundness: every proposition shown is a required proposition of the specification. -/
theorem shown_proposition (s : SpecIdentity) (f : Formalization) (v : PropView)
    (hv : v ∈ (canonicalOf s f).propositions) : ∃ p ∈ s.propositions, v = propView s f p := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
  exact ⟨p, hp, rfl⟩

/-- The clauses are shown in full and in order. -/
theorem clauses_shown (s : SpecIdentity) (f : Formalization) :
    (canonicalOf s f).clauses.map (·.clause) = f.clauses := by
  simp [canonicalOf, clauseView, Function.comp_def]

/-- Every approved assumption — common, proposition-specific, of the preservation — is
shown. -/
theorem assumptions_shown (s : SpecIdentity) (f : Formalization) :
    (canonicalOf s f).assumptions.map (·.assumption) = s.allAssumptions := by
  simp [canonicalOf, Function.comp_def]

/-- Every question is shown with its status, decided or not. -/
theorem question_shown (s : SpecIdentity) (f : Formalization) (q : Question)
    (hq : q ∈ f.questions) : (q, q.status) ∈ (canonicalOf s f).questions :=
  List.mem_map.2 ⟨q, hq, rfl⟩

/-- A proposition is shown with every example given for it. -/
theorem mem_propView_examples (s : SpecIdentity) (f : Formalization) (p : PropSpec)
    (e : Example) : e ∈ (propView s f p).examples ↔ e ∈ f.examples ∧ e.proposition = p.key := by
  simp [propView]

/-- A proposition is shown with every question about one of its source clauses. -/
theorem mem_propView_questions (s : SpecIdentity) (f : Formalization) (p : PropSpec)
    (q : Question) :
    q ∈ (propView s f p).questions ↔
      q ∈ f.questions ∧ ∃ c ∈ sourcesOf f (.proposition p.key), c.id ∈ q.clauses := by
  simp [propView, questionsAbout]

/-! ## Commentary: explanations supplied from outside -/

inductive AnnotationKind where
  /-- A restatement of the Lean statement in natural language. `sawSource` is the
  producer's declaration whether the source text was available when writing it. -/
  | backTranslation (sawSource : Bool)
  /-- A reported difference between the source text and the statement. -/
  | difference
  | review
  deriving DecidableEq, Repr

/-- An explanation by a person, an AI or a tool. It is bound to the content it was
written for. -/
structure Annotation where
  author : Lifecycle.Principal
  kind : AnnotationKind
  proposition : String × ObligationKind
  /-- The statement the annotation was written for. -/
  statement : Digest
  /-- The clauses, with their wording, it refers to. -/
  clauses : List Clause
  text : Digest
  deriving DecidableEq, Repr

/-- The annotation is about a statement and clause wording that are shown now. -/
def Annotation.Current (s : SpecIdentity) (f : Formalization) (a : Annotation) : Prop :=
  (∃ p ∈ s.propositions, p.key = a.proposition ∧ p.statement = a.statement) ∧
  ∀ c ∈ a.clauses, c ∈ f.clauses

instance (s : SpecIdentity) (f : Formalization) (a : Annotation) : Decidable (a.Current s f) :=
  inferInstanceAs (Decidable ((∃ p ∈ s.propositions, p.key = a.proposition ∧
    p.statement = a.statement) ∧ ∀ c ∈ a.clauses, c ∈ f.clauses))

structure PropCommentary where
  key : String × ObligationKind
  annotations : List Annotation
  /-- A back-translation declared as written without the source text is present. -/
  independentBackTranslation : Bool
  deriving DecidableEq, Repr

def propCommentary (s : SpecIdentity) (f : Formalization) (as : List Annotation) (p : PropSpec) :
    PropCommentary :=
  { key := p.key
    annotations := as.filter fun a => decide (a.proposition = p.key ∧ a.Current s f)
    independentBackTranslation :=
      decide (∃ a ∈ as, (a.proposition = p.key ∧ a.Current s f) ∧
        a.kind = .backTranslation false) }

structure Commentary where
  propositions : List PropCommentary
  /-- Annotations written for other content than what is shown. -/
  stale : List Annotation
  deriving DecidableEq, Repr

structure View where
  canonical : Canonical
  commentary : Commentary
  deriving DecidableEq, Repr

def viewOf (s : SpecIdentity) (f : Formalization) (as : List Annotation) : View :=
  { canonical := canonicalOf s f
    commentary :=
      { propositions := s.propositions.map (propCommentary s f as)
        stale := as.filter fun a => decide (¬ a.Current s f) } }

/-- **Annotations never change what is shown as derived from the subject**: the canonical
part is the same for every list of annotations. -/
theorem viewOf_canonical (s : SpecIdentity) (f : Formalization) (as : List Annotation) :
    (viewOf s f as).canonical = canonicalOf s f := rfl

/-- An annotation is shown with a proposition only if it was written for that proposition,
for the statement shown and for clause wording shown. -/
theorem shown_annotation_current (s : SpecIdentity) (f : Formalization) (as : List Annotation)
    (pc : PropCommentary) (hpc : pc ∈ (viewOf s f as).commentary.propositions) (a : Annotation)
    (ha : a ∈ pc.annotations) :
    a ∈ as ∧ a.proposition = pc.key ∧
      (∃ p ∈ s.propositions, p.key = pc.key ∧ p.statement = a.statement) ∧
      ∀ c ∈ a.clauses, c ∈ f.clauses := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hpc
  simp only [propCommentary, List.mem_filter, decide_eq_true_eq] at ha
  obtain ⟨hin, hk, ⟨q, hq, hqk, hqs⟩, hcl⟩ := ha
  exact ⟨hin, hk, ⟨q, hq, hqk.trans hk, hqs⟩, hcl⟩

theorem mem_stale (s : SpecIdentity) (f : Formalization) (as : List Annotation) (a : Annotation) :
    a ∈ (viewOf s f as).commentary.stale ↔ a ∈ as ∧ ¬ a.Current s f := by
  simp [viewOf]

/-- No annotation is dropped: each one is shown with its proposition or as stale. -/
theorem annotation_placed (s : SpecIdentity) (f : Formalization) (as : List Annotation)
    (a : Annotation) (ha : a ∈ as) :
    a ∈ (viewOf s f as).commentary.stale ∨
      ∃ pc ∈ (viewOf s f as).commentary.propositions, pc.key = a.proposition ∧
        a ∈ pc.annotations := by
  by_cases hc : a.Current s f
  · obtain ⟨⟨p, hp, hk, _⟩, _⟩ := id hc
    refine Or.inr ⟨propCommentary s f as p, List.mem_map.2 ⟨p, hp, rfl⟩, hk, ?_⟩
    simp only [propCommentary, List.mem_filter, decide_eq_true_eq]
    exact ⟨ha, hk.symm, hc⟩
  · exact Or.inl ((mem_stale s f as a).2 ⟨ha, hc⟩)

/-- The mark "independent back-translation present" is set exactly when a current
back-translation declared as written without the source text is shown. -/
theorem independent_iff (s : SpecIdentity) (f : Formalization) (as : List Annotation)
    (p : PropSpec) :
    (propCommentary s f as p).independentBackTranslation = true ↔
      ∃ a ∈ (propCommentary s f as p).annotations, a.kind = .backTranslation false := by
  simp only [propCommentary, decide_eq_true_eq, List.mem_filter]
  constructor
  · rintro ⟨a, ha, hc, hk⟩
    exact ⟨a, ⟨ha, hc⟩, hk⟩
  · rintro ⟨a, ⟨ha, hc⟩, hk⟩
    exact ⟨a, ha, hc, hk⟩

/-! ## The view and the gate -/

/-- **What is shown is what is proved.** When the gate passes (with sound checkers), every
proposition shown is a required proposition; the generated goal for the statement shown,
under the assumptions shown, holds for the verified version; those assumptions are
satisfiable; and the proposition has a source clause. -/
theorem shown_is_proved (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : Request → Bool) (hg : GateSound c g) (r : Request) (h : g r = true) (v : PropView)
    (hv : v ∈ (canonicalOf r.spec r.record).propositions) :
    ∃ p ∈ r.spec.propositions, v = propView r.spec r.record p ∧ p.statement = v.statement ∧
      (genGoal r.spec r.impl.version p v.assumptions).denote σ.E ∧
      satDenote σ.E v.assumptions ∧ v.sources ≠ [] := by
  obtain ⟨p, hp, rfl⟩ := shown_proposition _ _ v hv
  obtain ⟨_, hsem, _⟩ := gate_semantic_sound σ c hc g hg r h
  obtain ⟨cl, hcl, hl⟩ := (hg r h).record.1.proposition_source p hp
  refine ⟨p, hp, rfl, rfl, (hsem p hp).1, (hsem p hp).2, ?_⟩
  exact List.ne_nil_of_mem ((mem_sourcesOf _ _ cl).2 ⟨hcl, hl⟩)

/-- **What is shown is what is approved.** When the gate passes, the human approval in the
history is of the digest of exactly the subject the view contains. -/
theorem shown_is_approved (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) (as : List Annotation) :
    (lifecycleState r).approved =
      some (c.subject (viewOf r.spec r.record as).canonical.spec
        (viewOf r.spec r.record as).canonical.record) :=
  (hg r h).approved.2

/-! ## Status shown to the reviewer -/

inductive ApprovalState where
  | notApproved
  /-- A human approved exactly the present subject, and nothing was edited since. -/
  | approved
  /-- A human approved, but not the present subject: the approval has lapsed. -/
  | lapsed
  deriving DecidableEq, Repr

def approvalState (c : Checkers) (r : Request) : ApprovalState :=
  match (lifecycleState r).approved with
  | none => .notApproved
  | some d =>
    if d = c.subject r.spec r.record ∧ (lifecycleState r).content = c.subject r.spec r.record
    then .approved else .lapsed

theorem approvalState_approved_iff (c : Checkers) (r : Request) :
    approvalState c r = .approved ↔ ApprovalValid c r := by
  unfold approvalState ApprovalValid
  cases hap : (lifecycleState r).approved with
  | none => simp
  | some d =>
    simp only [Option.some.injEq]
    split
    · rename_i hd
      simp [hd.1, hd.2]
    · rename_i hd
      simp only [reduceCtorEq, false_iff]
      exact fun ⟨h1, h2⟩ => hd ⟨h2, h1⟩

structure Status where
  /-- Why the formalization record is not accepted. -/
  blockers : List Blocker
  /-- The record is the one stored with the requirement commit. -/
  stored : Bool
  approval : ApprovalState
  deriving DecidableEq, Repr

def statusOf (c : Checkers) (r : Request) : Status :=
  { blockers := recordBlockers c r
    stored := c.recordStore r.spec.reqCommit r.spec.target == some r.record
    approval := approvalState c r }

/-- The status shows "no blocker, stored, approved" exactly when the record and approval
conditions of the gate hold. -/
theorem status_ready_iff (c : Checkers) (r : Request) :
    statusOf c r = ⟨[], true, .approved⟩ ↔ RecordValid c r ∧ ApprovalValid c r := by
  simp only [statusOf, Status.mk.injEq, beq_iff_eq, approvalState_approved_iff, RecordValid,
    recordBlockers, blockers_eq_nil_iff, and_assoc]

/-- A passing gate is never shown with a blocker or without a valid approval. -/
theorem gate_status (c : Checkers) (g : Request → Bool) (hg : GateSound c g) (r : Request)
    (h : g r = true) : statusOf c r = ⟨[], true, .approved⟩ :=
  (status_ready_iff c r).2 ⟨(hg r h).record, (hg r h).approved⟩

/-! ## Counterexamples (REQ-11) -/

/-- A validated counterexample, as shown: the proposition, its statement, the approved
assumptions the counterexample satisfies, and the stored witness. -/
structure Refutation where
  key : String × ObligationKind
  statement : Digest
  assumptions : AssumptionSet
  witness : Digest
  deriving DecidableEq, Repr

def refutationOf (c : Checkers) (r : Request) (p : PropSpec) (e : ProofEvidence) :
    Option Refutation :=
  match e.artifact with
  | .counterexample w =>
    if e.key = p.key ∧ evidenceVerdict c r.spec r.impl.version p e = .refuted
    then some ⟨p.key, p.statement, r.spec.approvedFor p, w⟩ else none
  | _ => none

def refutations (c : Checkers) (r : Request) : List Refutation :=
  r.spec.propositions.flatMap fun p => r.evidence.filterMap (refutationOf c r p)

/-- A counterexample is shown only if the checkers validated it: the generated goal for
the proposition, under the approved assumptions, is false for the verified version. -/
theorem refutation_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c) (r : Request)
    (x : Refutation) (hx : x ∈ refutations c r) :
    ∃ p ∈ r.spec.propositions, x.key = p.key ∧ x.statement = p.statement ∧
      x.assumptions = r.spec.approvedFor p ∧
      ¬ (genGoal r.spec r.impl.version p (r.spec.approvedFor p)).denote σ.E := by
  simp only [refutations, List.mem_flatMap, List.mem_filterMap] at hx
  obtain ⟨p, hp, e, _, hx⟩ := hx
  unfold refutationOf at hx
  split at hx
  · split at hx
    · rename_i hv
      cases hx
      obtain ⟨w', _, hw⟩ := observeWith_refuted hv.2
      exact ⟨p, hp, rfl, rfl, rfl, hc.counterexample _ _ hw⟩
    · cases hx
  · cases hx

/-- Every validated counterexample in the evidence is shown. -/
theorem refutation_complete (c : Checkers) (r : Request) (p : PropSpec)
    (hp : p ∈ r.spec.propositions) (e : ProofEvidence) (he : e ∈ r.evidence)
    (hk : e.key = p.key) (hv : evidenceVerdict c r.spec r.impl.version p e = .refuted) :
    ∃ x ∈ refutations c r, x.key = p.key ∧ x.statement = p.statement := by
  obtain ⟨w, hw, _⟩ := observeWith_refuted hv
  refine ⟨⟨p.key, p.statement, r.spec.approvedFor p, w⟩, ?_, rfl, rfl⟩
  simp only [refutations, List.mem_flatMap, List.mem_filterMap]
  refine ⟨p, hp, e, he, ?_⟩
  simp [refutationOf, hw, hk, hv]

end Flowtract.Review
