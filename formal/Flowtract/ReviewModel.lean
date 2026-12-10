import Flowtract.GateRejections

/-!
# Flowtract.ReviewModel — the mechanical view of one requirement
(REQ-01, REQ-02, REQ-03, REQ-11, D07)

What is shown about one requirement artifact — a specification with its formalization
record — is **derived mechanically** from that artifact and from nothing else
(`canonicalOf`). It contains the artifact itself, with the whole source text, and indices
over it: per proposition (kind of guarantee, statement, assumptions, source clauses,
examples, questions, the success obligations of the same requirement with *their*
statements and assumptions), per clause (position range in the source text, formal items,
exclusion, questions), per assumption (source clauses), the list of what is *not
guaranteed*, and every question with its state. Rendering (HTML, layout, wording of
labels) is not part of the model; the catalog of a whole project is `Flowtract.Catalog`.

There is no explanation, back-translation or review note in the view: Flowtract shows
the formal specification, it does not interpret it. Explanations by people or by AI are
made and kept outside Flowtract.

Theorems:
* the view determines the artifact (`canonicalOf_inj`);
* the indices are complete and sound (`proposition_shown`, `shown_proposition`,
  `mem_sourcesOf`, `mem_clauseView_items`, `mem_notGuaranteed_excluded`, ...); the clauses
  are shown with ranges that tile the whole source text (`clauses_shown`,
  `shown_ranges_cover_source`);
* a success guarantee is shown as covering a postcondition only where that follows:
  same statement, assumptions included (`SuccessCovers`, `success_covered_sound`);
* when the gate passes, what the view shows as a proposition with its assumptions is what
  was proved (`shown_is_proved`);
* the state of the record shown (`statusOf`) is "no blocker, stored" exactly when the
  record condition of the gate holds (`status_ready_iff`);
* a counterexample is shown only if it was validated against the generated goal under the
  stated assumptions (`refutation_sound`), and every validated one is shown
  (`refutation_complete`).

**What this file does not establish.** Whether a statement means what its source clause
says, and whether the text a digest stands for is displayed correctly. The first is
judged by the people who review the requirement; the second is the trust boundary of the
viewer implementation.
-/

namespace Flowtract.Review

open Flowtract Flowtract.Authoring

/-! ## The view: derived from the requirement artifact -/

/-- Clauses of the record that are linked to the item. -/
def sourcesOf (f : Formalization) (i : Item) : List Clause :=
  f.clauses.filter fun c => decide ((⟨c.id, i⟩ : Link) ∈ f.links)

theorem mem_sourcesOf (f : Formalization) (i : Item) (c : Clause) :
    c ∈ sourcesOf f i ↔ c ∈ f.clauses ∧ (⟨c.id, i⟩ : Link) ∈ f.links := by
  simp [sourcesOf]

/-- Questions that are about one of the given clauses. -/
def questionsAbout (f : Formalization) (cs : List Clause) : List Question :=
  f.questions.filter fun q => decide (∃ c ∈ cs, c.id ∈ q.clauses)

/-- The success obligation `q` covers the proposition `p`: it belongs to the same
requirement, has the **same statement**, and every assumption stated for it is stated
for `p`. Then, wherever the assumptions of `p` hold, the run is guaranteed to succeed with
an output that satisfies the statement of `p` (`success_covered_sound`). A success
obligation with another statement or with further assumptions does not cover `p`. -/
def SuccessCovers (s : SpecIdentity) (p q : PropSpec) : Prop :=
  q.key = (p.id, .success) ∧ q.statement = p.statement ∧
    ∀ a ∈ s.statedFor q, a ∈ s.statedFor p

instance (s : SpecIdentity) (p q : PropSpec) : Decidable (SuccessCovers s p q) :=
  inferInstanceAs (Decidable (q.key = (p.id, .success) ∧ q.statement = p.statement ∧
    ∀ a ∈ s.statedFor q, a ∈ s.statedFor p))

/-- Some success obligation of the specification covers `p`. -/
def SuccessCovered (s : SpecIdentity) (p : PropSpec) : Prop :=
  ∃ q ∈ s.propositions, SuccessCovers s p q

instance (s : SpecIdentity) (p : PropSpec) : Decidable (SuccessCovered s p) :=
  inferInstanceAs (Decidable (∃ q ∈ s.propositions, SuccessCovers s p q))

/-- A success obligation, as shown: its own statement and its own assumptions. -/
structure SuccessView where
  key : String × ObligationKind
  statement : Digest
  assumptions : AssumptionSet
  deriving DecidableEq, Repr

/-- One required proposition, as shown. -/
structure PropView where
  /-- Identifier and **kind of guarantee**: `post` — every successful run yields an output
  that satisfies the statement; `success` — the run succeeds, with such an output. -/
  key : String × ObligationKind
  /-- The Lean statement that is proved. -/
  statement : Digest
  /-- The assumptions stated for it: common and proposition-specific. -/
  assumptions : AssumptionSet
  /-- The clauses of the source text it formalizes. -/
  sources : List Clause
  examples : List Example
  /-- Questions about its source clauses. -/
  questions : List Question
  /-- The success obligations with the same requirement identifier, each with its own
  statement and assumptions. They need not agree with this proposition's. -/
  successObligations : List SuccessView
  /-- `true` only if one of them covers this proposition (`SuccessCovers`). `false`: under
  this proposition's assumptions, success of the run is not established. -/
  successCovered : Bool
  hasSatisfyingExample : Bool
  hasViolatingExample : Bool
  deriving DecidableEq, Repr

def propView (s : SpecIdentity) (f : Formalization) (p : PropSpec) : PropView :=
  { key := p.key
    statement := p.statement
    assumptions := s.statedFor p
    sources := sourcesOf f (.proposition p.key)
    examples := f.examples.filter fun e => decide (e.proposition = p.key)
    questions := questionsAbout f (sourcesOf f (.proposition p.key))
    successObligations :=
      (s.propositions.filter fun q => decide (q.key = (p.id, .success))).map
        fun q => ⟨q.key, q.statement, s.statedFor q⟩
    successCovered := decide (SuccessCovered s p)
    hasSatisfyingExample :=
      decide (∃ e ∈ f.examples, e.proposition = p.key ∧ e.kind = .satisfies)
    hasViolatingExample :=
      decide (∃ e ∈ f.examples, e.proposition = p.key ∧ e.kind = .violates) }

/-- One clause of the source text, as shown. -/
structure ClauseView where
  clause : Clause
  /-- Position range of the clause in the source text: start and end (exclusive). -/
  start : Nat
  stop : Nat
  /-- The formal items that formalize it. -/
  items : List Item
  /-- Reasons of exclusion, if the clause is excluded. -/
  exclusions : List Digest
  questions : List Question
  deriving DecidableEq, Repr

def clauseView (f : Formalization) (x : Clause × Nat × Nat) : ClauseView :=
  let c := x.1
  { clause := c
    start := x.2.1
    stop := x.2.2
    items := (f.links.filter fun l => decide (l.clause = c.id)).map (·.item)
    exclusions := (f.exclusions.filter fun x => decide (x.clause = c.id)).map (·.reason)
    questions := f.questions.filter fun q => decide (c.id ∈ q.clauses) }

theorem mem_clauseView_items (f : Formalization) (c : Clause) (a b : Nat) (i : Item) :
    i ∈ (clauseView f (c, a, b)).items ↔ (⟨c.id, i⟩ : Link) ∈ f.links := by
  simp only [clauseView, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨cl, it⟩, ⟨hl, hc⟩, hi⟩
    simp only at hc hi
    rw [← hc, ← hi]
    exact hl
  · exact fun h => ⟨_, ⟨h, rfl⟩, rfl⟩

theorem mem_clauseView_exclusions (f : Formalization) (c : Clause) (a b : Nat) (r : Digest) :
    r ∈ (clauseView f (c, a, b)).exclusions ↔ (⟨c.id, r⟩ : Exclusion) ∈ f.exclusions := by
  simp only [clauseView, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨cl, rs⟩, ⟨hx, hc⟩, hr⟩
    simp only at hc hr
    rw [← hc, ← hr]
    exact hx
  · exact fun h => ⟨_, ⟨h, rfl⟩, rfl⟩

/-- One stated assumption with its source clauses. -/
structure AssumptionView where
  assumption : String × Digest
  sources : List Clause
  deriving DecidableEq, Repr

/-- What is **not** guaranteed, as far as it follows from the requirement artifact. -/
inductive NotGuaranteed where
  /-- A clause of the source text was deliberately not formalized. -/
  | excluded (clause : Clause) (reason : Digest)
  /-- The postcondition is not covered by a success obligation (`SuccessCovers`): under
  its assumptions, a failing run is not excluded. -/
  | successNotCovered (key : String × ObligationKind)
  deriving DecidableEq, Repr

def notGuaranteed (s : SpecIdentity) (f : Formalization) : List NotGuaranteed :=
  (f.clauses.flatMap fun c =>
    (f.exclusions.filter fun x => decide (x.clause = c.id)).map fun x => .excluded c x.reason) ++
  (s.propositions.filter fun p => decide (p.kind = .post ∧ ¬ SuccessCovered s p)).map
    fun p => .successNotCovered p.key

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

/-- A missing success guarantee is listed for every postcondition that no success
obligation covers — also when a success obligation with the same identifier exists but
has another statement or further assumptions — and for nothing else. -/
theorem mem_notGuaranteed_success (s : SpecIdentity) (f : Formalization)
    (k : String × ObligationKind) :
    .successNotCovered k ∈ notGuaranteed s f ↔
      ∃ p ∈ s.propositions, p.key = k ∧ p.kind = .post ∧ ¬ SuccessCovered s p := by
  simp only [notGuaranteed, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq, reduceCtorEq, and_false, exists_false, false_or,
    NotGuaranteed.successNotCovered.injEq]
  constructor
  · rintro ⟨p, ⟨hp, hk, hn⟩, rfl⟩
    exact ⟨p, hp, rfl, hk, hn⟩
  · rintro ⟨p, hp, rfl, hk, hn⟩
    exact ⟨p, ⟨hp, hk, hn⟩, rfl⟩

/-- The canonical part of a view. -/
structure Canonical where
  /-- The requirement artifact itself, in full. -/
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
    clauses := (ranges f.clauses 0).map (clauseView f)
    questions := f.questions.map fun q => (q, q.status)
    notGuaranteed := notGuaranteed s f }

/-- The view determines the requirement artifact: two different artifacts are never
shown alike. -/
theorem canonicalOf_inj {s s' : SpecIdentity} {f f' : Formalization}
    (h : canonicalOf s f = canonicalOf s' f') : s = s' ∧ f = f' :=
  ⟨congrArg Canonical.spec h, congrArg Canonical.record h⟩

/-- Completeness: every required proposition is shown, with its statement and exactly the
assumptions stated for it. -/
theorem proposition_shown (s : SpecIdentity) (f : Formalization) (p : PropSpec)
    (hp : p ∈ s.propositions) :
    ∃ v ∈ (canonicalOf s f).propositions,
      v.key = p.key ∧ v.statement = p.statement ∧ v.assumptions = s.statedFor p :=
  ⟨propView s f p, List.mem_map.2 ⟨p, hp, rfl⟩, rfl, rfl, rfl⟩

/-- Soundness: every proposition shown is a required proposition of the specification. -/
theorem shown_proposition (s : SpecIdentity) (f : Formalization) (v : PropView)
    (hv : v ∈ (canonicalOf s f).propositions) : ∃ p ∈ s.propositions, v = propView s f p := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
  exact ⟨p, hp, rfl⟩

/-- The clauses are shown in full and in order. -/
theorem clauses_shown (s : SpecIdentity) (f : Formalization) :
    (canonicalOf s f).clauses.map (·.clause) = f.clauses := by
  simp only [canonicalOf, List.map_map]
  exact ranges_clauses f.clauses 0

/-- The whole source text is shown, unchanged. -/
theorem source_shown (s : SpecIdentity) (f : Formalization) :
    (canonicalOf s f).record.source = f.source := rfl

/-- **The clauses shown make up the whole source text.** For an accepted record, the
source text is, at every clause shown, the wording of the clauses before it, its own
wording and the wording of the clauses after it; and the clause is shown with the range
that starts where the preceding wording ends. No part of the source text lies outside the
ranges shown. -/
theorem shown_ranges_cover_source {s : SpecIdentity} {deps : Digest → Option (List Digest)}
    {ExOk : Example → Prop} {f : Formalization} (h : Accepted s deps ExOk f)
    (pre : List Clause) (c : Clause) (post : List Clause) (hsplit : f.clauses = pre ++ c :: post) :
    f.source = concat pre ++ (c.text ++ concat post) ∧
      ∃ v ∈ (canonicalOf s f).clauses, v.clause = c ∧ v.start = (concat pre).length ∧
        v.stop = (concat pre).length + c.text.length := by
  obtain ⟨hsrc, hr⟩ := h.clause_range pre c post hsplit
  exact ⟨hsrc, clauseView f _, List.mem_map.2 ⟨_, hr, rfl⟩, rfl, rfl, rfl⟩

/-- Every stated assumption — common, proposition-specific, of the preservation — is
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
  obtain ⟨hsem, _⟩ := gate_semantic_sound σ c hc g hg r h
  obtain ⟨cl, hcl, hl⟩ := (hg r h).record.1.proposition_source p hp
  refine ⟨p, hp, rfl, rfl, (hsem p hp).1, (hsem p hp).2, ?_⟩
  exact List.ne_nil_of_mem ((mem_sourcesOf _ _ cl).2 ⟨hcl, hl⟩)

/-- **When a success guarantee is shown as covering a postcondition, it does.** If the
gate passes (with sound checkers) and the proposition `p` is covered (`SuccessCovered`),
there is a success obligation with the statement of `p` whose generated goal holds under
the assumptions of `p`: wherever those assumptions hold, the run succeeds with an output
satisfying that statement. -/
theorem success_covered_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : Request → Bool) (hg : GateSound c g) (r : Request) (h : g r = true) (p : PropSpec)
    (hcov : SuccessCovered r.spec p) :
    ∃ q ∈ r.spec.propositions, q.kind = .success ∧ q.statement = p.statement ∧
      (genGoal r.spec r.impl.version q (r.spec.statedFor p)).denote σ.E := by
  obtain ⟨q, hq, hk, hst, hsub⟩ := hcov
  obtain ⟨hsem, _⟩ := gate_semantic_sound σ c hc g hg r h
  refine ⟨q, hq, ?_, hst, ?_⟩
  · simpa [PropSpec.key] using (congrArg Prod.snd hk)
  · exact denote_weaken σ.E _ (r.spec.statedFor p) hsub (hsem q hq).1

/-- The mark "covered by a success obligation" is shown exactly when it holds. -/
theorem successCovered_iff (s : SpecIdentity) (f : Formalization) (p : PropSpec) :
    (propView s f p).successCovered = true ↔ SuccessCovered s p := by
  simp [propView]

/-- Every success obligation of the same requirement is shown with its **own** statement
and its **own** assumptions. -/
theorem mem_successObligations (s : SpecIdentity) (f : Formalization) (p : PropSpec)
    (v : SuccessView) :
    v ∈ (propView s f p).successObligations ↔
      ∃ q ∈ s.propositions, q.key = (p.id, .success) ∧
        v = ⟨q.key, q.statement, s.statedFor q⟩ := by
  simp only [propView, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨q, ⟨hq, hk⟩, rfl⟩
    exact ⟨q, hq, hk, rfl⟩
  · rintro ⟨q, hq, hk, rfl⟩
    exact ⟨q, ⟨hq, hk⟩, rfl⟩

/-! ## State of the record -/

structure Status where
  /-- Why the formalization record is not accepted. -/
  blockers : List Blocker
  /-- The record is the one stored with the requirement revision. -/
  stored : Bool
  deriving DecidableEq, Repr

def statusOf (c : Checkers) (r : Request) : Status :=
  { blockers := recordBlockers c r
    stored := c.recordStore r.spec.reqRevision r.spec.target == some r.record }

/-- The state shows "no blocker, stored" exactly when the record condition of the gate
holds. -/
theorem status_ready_iff (c : Checkers) (r : Request) :
    statusOf c r = ⟨[], true⟩ ↔ RecordValid c r := by
  simp only [statusOf, Status.mk.injEq, beq_iff_eq, RecordValid, recordBlockers,
    blockers_eq_nil_iff]

/-- A passing gate is never shown with a blocker. -/
theorem gate_status (c : Checkers) (g : Request → Bool) (hg : GateSound c g) (r : Request)
    (h : g r = true) : statusOf c r = ⟨[], true⟩ :=
  (status_ready_iff c r).2 (hg r h).record

/-! ## Counterexamples (REQ-11) -/

/-- What is established about the size of a counterexample. The specification defines no
notion of a minimal counterexample, so there is **no** constructor for "minimal": a
counterexample can never be shown as the smallest one. -/
inductive Minimality where
  | notEstablished
  deriving DecidableEq, Repr

/-- What a counterexample is a counterexample **of**.

* `formalModel` — the generated goal is false in the formal semantics: some outcome the
  model permits violates the statement. The model over-approximates the engine (permitted
  results of nondeterministic functions, errors that may or may not surface), so such an
  outcome need not be one the real engine can produce.
* `realizable` — the violation occurs in the real environment. Showing this requires a
  theorem that transfers the model counterexample to real runs. The specification has no
  such theorem, and nothing is ever shown with this scope (`refutation_formal_only`).

A violation **observed on real data** is neither: it is the result of a data check
(`CheckStatus.violated` in the verification report), a different kind of result. -/
inductive RefutationScope where
  | formalModel
  | realizable
  deriving DecidableEq, Repr

/-- A validated counterexample, as shown: the proposition, its statement, the stated
assumptions the counterexample satisfies, the stored witness, its scope, and the **target
table** whose output violates the statement.

`closure` is the whole dependency closure of the verified version — the pipeline the
counterexample runs through. It is context, **not a diagnosis**: it does not say which
node causes the violation. Rows, columns and the faulty node are not identified. -/
structure Refutation where
  key : String × ObligationKind
  statement : Digest
  assumptions : AssumptionSet
  witness : Digest
  scope : RefutationScope
  target : String
  closure : List (String × Digest)
  minimality : Minimality
  deriving DecidableEq, Repr

/-- A counterexample is shown only for a version whose whole closure has formal semantics
(`requirementVerdict`): for an unsupported construct the semantics permits every outcome,
and a counterexample against it would say nothing about the real pipeline. -/
def refutationOf (c : Checkers) (r : Request) (p : PropSpec) (e : ProofEvidence) :
    Option Refutation :=
  match e.artifact with
  | .counterexample w =>
    if e.key = p.key ∧ requirementVerdict c r p e = .refuted
    then some ⟨p.key, p.statement, r.spec.statedFor p, w, .formalModel, r.spec.target,
      r.impl.version.closure, .notEstablished⟩ else none
  | _ => none

def refutations (c : Checkers) (r : Request) : List Refutation :=
  r.spec.propositions.flatMap fun p => r.evidence.filterMap (refutationOf c r p)

theorem requirementVerdict_refuted {c : Checkers} {r : Request} {p : PropSpec}
    {e : ProofEvidence} (h : requirementVerdict c r p e = .refuted) :
    closureStatus c r.impl.version = .supported ∧
      evidenceVerdict c r.spec r.impl.version p e = .refuted := by
  by_cases hs : closureStatus c r.impl.version = .supported
  · exact ⟨hs, by rwa [requirementVerdict_supported c r p e hs] at h⟩
  · rw [requirementVerdict_unsupported c r p e hs] at h
    cases h

/-- A counterexample is shown only if the checkers validated it: the generated goal for
the proposition, under the stated assumptions, is false **in the formal semantics** of
the verified version, whose closure has formal semantics. The target and the closure
shown are those of that version. Nothing is claimed about real runs. -/
theorem refutation_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c) (r : Request)
    (x : Refutation) (hx : x ∈ refutations c r) :
    ∃ p ∈ r.spec.propositions, x.key = p.key ∧ x.statement = p.statement ∧
      x.assumptions = r.spec.statedFor p ∧ x.target = r.spec.target ∧
      x.closure = r.impl.version.closure ∧ closureStatus c r.impl.version = .supported ∧
      ¬ (genGoal r.spec r.impl.version p (r.spec.statedFor p)).denote σ.E := by
  simp only [refutations, List.mem_flatMap, List.mem_filterMap] at hx
  obtain ⟨p, hp, e, _, hx⟩ := hx
  unfold refutationOf at hx
  split at hx
  · split at hx
    · rename_i hv
      cases hx
      obtain ⟨hsup, hev⟩ := requirementVerdict_refuted hv.2
      obtain ⟨w', _, hw⟩ := observeWith_refuted hev
      exact ⟨p, hp, rfl, rfl, rfl, rfl, rfl, hsup, hc.counterexample _ _ hw⟩
    · cases hx
  · cases hx

/-- Every validated counterexample in the evidence is shown. -/
theorem refutation_complete (c : Checkers) (r : Request) (p : PropSpec)
    (hp : p ∈ r.spec.propositions) (e : ProofEvidence) (he : e ∈ r.evidence)
    (hk : e.key = p.key) (hv : requirementVerdict c r p e = .refuted) :
    ∃ x ∈ refutations c r, x.key = p.key ∧ x.statement = p.statement := by
  obtain ⟨w, hw, _⟩ := observeWith_refuted (requirementVerdict_refuted hv).2
  refine ⟨⟨p.key, p.statement, r.spec.statedFor p, w, .formalModel, r.spec.target,
    r.impl.version.closure, .notEstablished⟩, ?_, rfl, rfl⟩
  simp only [refutations, List.mem_flatMap, List.mem_filterMap]
  refine ⟨p, hp, e, he, ?_⟩
  simp [refutationOf, hw, hk, hv]

/-- No counterexample is shown as minimal. -/
theorem refutation_not_minimal (x : Refutation) : x.minimality = .notEstablished := by
  cases x with
  | mk _ _ _ _ _ _ _ m => cases m; rfl

/-- **Every counterexample shown is a counterexample of the formal model**, never shown as
realizable in the real environment. -/
theorem refutation_formal_only (c : Checkers) (r : Request) (x : Refutation)
    (hx : x ∈ refutations c r) : x.scope = .formalModel := by
  simp only [refutations, List.mem_flatMap, List.mem_filterMap] at hx
  obtain ⟨p, _, e, _, hx⟩ := hx
  unfold refutationOf at hx
  split at hx
  · split at hx
    · cases hx
      rfl
    · cases hx
  · cases hx

end Flowtract.Review
