import Flowtract.GateRejections

/-!
# Flowtract.ReviewModel — the mechanical view of one requirement
(REQ-03, REQ-11, D07)

What is shown about one requirement — a specification written in Lean, with its
examples if there are any — is **derived mechanically** from it and from nothing else
(`canonicalOf`). It contains the specification itself and indices over it: per
proposition the kind of guarantee, the statement, the assumptions stated for it, its
examples, and the success obligations of the same requirement with *their* statements
and assumptions; every stated assumption; and the list of what is *not guaranteed* as
far as the specification itself shows it. Rendering is not part of the model; the
catalog of a whole project, with the Lean text, its logical structure and its
documentation comments, is `Flowtract.Catalog`.

There is no explanation, back-translation or review note in the view, and no
natural-language requirement text: the Lean specification is the only source of truth.

Theorems:
* the view determines the requirement (`canonicalOf_inj`);
* the indices are complete and sound (`proposition_shown`, `shown_proposition`,
  `assumptions_shown`, `mem_propView_examples`);
* a success guarantee is shown as covering a postcondition only where that follows:
  same statement, assumptions included (`SuccessCovers`, `success_covered_sound`);
* when the gate passes, what the view shows as a proposition with its assumptions is what
  was proved (`shown_is_proved`);
* the state of the examples shown (`statusOf`) is "none rejected, stored" exactly when
  the example condition of the gate holds (`status_ready_iff`);
* a counterexample is shown only if it was validated against the generated goal under the
  stated assumptions (`refutation_sound`), and every validated one is shown
  (`refutation_complete`).

**What this file does not establish.** Whether the propositions are the right
requirement, whether one is missing, and whether a statement says what was intended.
People find that by reading the catalog, and correct the Lean source.
-/

namespace Flowtract.Review

open Flowtract Flowtract.Authoring

/-! ## The view: derived from the requirement -/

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
  /-- The examples given for it; possibly none. -/
  examples : List Example
  /-- The success obligations with the same requirement identifier, each with its own
  statement and assumptions. They need not agree with this proposition's. -/
  successObligations : List SuccessView
  /-- `true` only if one of them covers this proposition (`SuccessCovers`). `false`: under
  this proposition's assumptions, success of the run is not established. -/
  successCovered : Bool
  deriving DecidableEq, Repr

def propView (s : SpecIdentity) (examples : List Example) (p : PropSpec) : PropView :=
  { key := p.key
    statement := p.statement
    assumptions := s.statedFor p
    examples := examples.filter fun e => decide (e.proposition = p.key)
    successObligations :=
      (s.propositions.filter fun q => decide (q.key = (p.id, .success))).map
        fun q => ⟨q.key, q.statement, s.statedFor q⟩
    successCovered := decide (SuccessCovered s p) }

/-- What is **not** guaranteed, as far as it follows from the specification itself. A
requirement that was never written down is not in this list: it cannot be. -/
inductive NotGuaranteed where
  /-- The postcondition is not covered by a success obligation (`SuccessCovers`): under
  its assumptions, a failing run is not excluded. -/
  | successNotCovered (key : String × ObligationKind)
  deriving DecidableEq, Repr

def notGuaranteed (s : SpecIdentity) : List NotGuaranteed :=
  (s.propositions.filter fun p => decide (p.kind = .post ∧ ¬ SuccessCovered s p)).map
    fun p => .successNotCovered p.key

/-- A missing success guarantee is listed for every postcondition that no success
obligation covers — also when a success obligation with the same identifier exists but
has another statement or further assumptions — and for nothing else. -/
theorem mem_notGuaranteed_success (s : SpecIdentity) (k : String × ObligationKind) :
    .successNotCovered k ∈ notGuaranteed s ↔
      ∃ p ∈ s.propositions, p.key = k ∧ p.kind = .post ∧ ¬ SuccessCovered s p := by
  simp only [notGuaranteed, List.mem_map, List.mem_filter, decide_eq_true_eq,
    NotGuaranteed.successNotCovered.injEq]
  constructor
  · rintro ⟨p, ⟨hp, hk, hn⟩, rfl⟩
    exact ⟨p, hp, rfl, hk, hn⟩
  · rintro ⟨p, hp, rfl, hk, hn⟩
    exact ⟨p, ⟨hp, hk, hn⟩, rfl⟩

/-- The canonical part of a view. -/
structure Canonical where
  /-- The requirement itself, in full. -/
  spec : SpecIdentity
  examples : List Example
  propositions : List PropView
  /-- Every stated assumption: common, proposition-specific, of the preservation. -/
  assumptions : AssumptionSet
  notGuaranteed : List NotGuaranteed
  deriving DecidableEq, Repr

def canonicalOf (s : SpecIdentity) (examples : List Example) : Canonical :=
  { spec := s
    examples := examples
    propositions := s.propositions.map (propView s examples)
    assumptions := s.allAssumptions
    notGuaranteed := notGuaranteed s }

/-- The view determines the requirement: two different requirements are never shown
alike. -/
theorem canonicalOf_inj {s s' : SpecIdentity} {x x' : List Example}
    (h : canonicalOf s x = canonicalOf s' x') : s = s' ∧ x = x' :=
  ⟨congrArg Canonical.spec h, congrArg Canonical.examples h⟩

/-- Completeness: every required proposition is shown, with its statement and exactly the
assumptions stated for it. -/
theorem proposition_shown (s : SpecIdentity) (x : List Example) (p : PropSpec)
    (hp : p ∈ s.propositions) :
    ∃ v ∈ (canonicalOf s x).propositions,
      v.key = p.key ∧ v.statement = p.statement ∧ v.assumptions = s.statedFor p :=
  ⟨propView s x p, List.mem_map.2 ⟨p, hp, rfl⟩, rfl, rfl, rfl⟩

/-- Soundness: every proposition shown is a required proposition of the specification. -/
theorem shown_proposition (s : SpecIdentity) (x : List Example) (v : PropView)
    (hv : v ∈ (canonicalOf s x).propositions) : ∃ p ∈ s.propositions, v = propView s x p := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
  exact ⟨p, hp, rfl⟩

/-- Every stated assumption — common, proposition-specific, of the preservation — is
shown. -/
theorem assumptions_shown (s : SpecIdentity) (x : List Example) :
    (canonicalOf s x).assumptions = s.allAssumptions := rfl

/-- A proposition is shown with every example given for it. -/
theorem mem_propView_examples (s : SpecIdentity) (x : List Example) (p : PropSpec)
    (e : Example) : e ∈ (propView s x p).examples ↔ e ∈ x ∧ e.proposition = p.key := by
  simp [propView]

/-! ## The view and the gate -/

/-- **What is shown is what is proved.** When the gate passes (with sound checkers), every
proposition shown is a required proposition; the generated goal for the statement shown,
under the assumptions shown, holds for the verified version; and those assumptions are
satisfiable. -/
theorem shown_is_proved (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : Request → Bool) (hg : GateSound c g) (r : Request) (h : g r = true) (v : PropView)
    (hv : v ∈ (canonicalOf r.spec r.examples).propositions) :
    ∃ p ∈ r.spec.propositions, v = propView r.spec r.examples p ∧ p.statement = v.statement ∧
      (genGoal r.spec r.impl.version p v.assumptions).denote σ.E ∧
      satDenote σ.E v.assumptions := by
  obtain ⟨p, hp, rfl⟩ := shown_proposition _ _ v hv
  obtain ⟨hsem, _⟩ := gate_semantic_sound σ c hc g hg r h
  exact ⟨p, hp, rfl, rfl, (hsem p hp).1, (hsem p hp).2⟩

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
theorem successCovered_iff (s : SpecIdentity) (x : List Example) (p : PropSpec) :
    (propView s x p).successCovered = true ↔ SuccessCovered s p := by
  simp [propView]

/-- Every success obligation of the same requirement is shown with its **own** statement
and its **own** assumptions. -/
theorem mem_successObligations (s : SpecIdentity) (x : List Example) (p : PropSpec)
    (v : SuccessView) :
    v ∈ (propView s x p).successObligations ↔
      ∃ q ∈ s.propositions, q.key = (p.id, .success) ∧
        v = ⟨q.key, q.statement, s.statedFor q⟩ := by
  simp only [propView, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨q, ⟨hq, hk⟩, rfl⟩
    exact ⟨q, hq, hk, rfl⟩
  · rintro ⟨q, hq, hk, rfl⟩
    exact ⟨q, ⟨hq, hk⟩, rfl⟩

/-! ## State of the examples -/

structure Status where
  /-- The examples that are not what they claim to be. -/
  rejected : List Example
  /-- The examples are the ones stored with the requirement revision. -/
  stored : Bool
  deriving DecidableEq, Repr

def statusOf (c : Checkers) (r : Request) : Status :=
  { rejected := rejectedExamples c r
    stored := c.exampleStore r.spec.reqRevision r.spec.target == some r.examples }

/-- The state shows "none rejected, stored" exactly when the example condition of the
gate holds. -/
theorem status_ready_iff (c : Checkers) (r : Request) :
    statusOf c r = ⟨[], true⟩ ↔ ExamplesValid c r := by
  simp only [statusOf, Status.mk.injEq, beq_iff_eq, ExamplesValid, rejectedExamples,
    rejected_eq_nil_iff]

/-- A passing gate is never shown with a rejected example. -/
theorem gate_status (c : Checkers) (g : Request → Bool) (hg : GateSound c g) (r : Request)
    (h : g r = true) : statusOf c r = ⟨[], true⟩ :=
  (status_ready_iff c r).2 (hg r h).examples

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
