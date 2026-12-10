import Flowtract.Obligation
import Flowtract.Lifecycle

/-!
# Flowtract.Authoring — the formalization record of a requirement (REQ-01, REQ-02, D07)

A requirement is written in natural language and formalized as Lean propositions. The
**formalization record** (`Formalization`) is the reviewable link between the two. It is
stored with the specification, and the pair (specification, record) is what the human
owner approves (`Flowtract.Gate`).

The record holds
* the **source text** as a whole, as written before it was divided;
* the **clauses** — the consecutive pieces the source text is divided into, the unit of
  coverage. Their wording, joined in order, must be the source text (`sourceCovered`), so
  no part of the text disappears in the division, and every clause has a position range
  in the text (`ranges`, `Accepted.clause_range`);
* **links** from clauses to the formal items that formalize them: required propositions,
  approved assumptions, shown definitions, the preservation statement;
* **exclusions**: clauses that are deliberately not formalized, with a reason. What an
  excluded clause says is *not guaranteed*;
* the **definitions** shown to the reviewer (every definition a statement depends on);
* **examples**: stored data that satisfies a proposition, violates it, or lies outside the
  approved assumptions, each with a checked proof of that fact;
* **questions**: undecided or ambiguous points, with their history.

`Accepted` is the acceptance condition; `blockers` computes the reasons why a record is
not accepted, and `blockers_eq_nil_iff` shows that the list is empty exactly for accepted
records. Only a human closes a question (`closed_requires_human`).

**What this file does not establish.** Whether a clause *means* what the proposition it is
linked to says, whether the source text is the right requirement, and whether the text is
divided at sensible places, are not mechanical facts. (That the division loses no text
*is* mechanical.) The record makes
them reviewable; an independent review and the approval of a human decide them.
-/

namespace Flowtract.Authoring

open Flowtract Flowtract.Sql

/-! ## The record -/

/-- One clause of the natural-language source: a consecutive piece of the source text.
`text` is its wording, exactly as in the source (including any separating white space). -/
structure Clause where
  id : String
  text : String
  deriving DecidableEq, Repr

/-- The wording of the clauses, joined in order. -/
def concat (cs : List Clause) : String := cs.foldr (fun c acc => c.text ++ acc) ""

/-- Position ranges of the clauses when they are laid out one after the other from
position `n`: each clause with its start and its end (exclusive), counted in characters. -/
def ranges : List Clause → Nat → List (Clause × Nat × Nat)
  | [], _ => []
  | c :: cs, n => (c, n, n + c.text.length) :: ranges cs (n + c.text.length)

theorem concat_append (a b : List Clause) : concat (a ++ b) = concat a ++ concat b := by
  induction a with
  | nil => simp [concat]
  | cons c cs ih =>
    simp only [concat, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, String.append_assoc]

/-- The ranges list the clauses themselves, in order. -/
theorem ranges_clauses (cs : List Clause) : ∀ n, (ranges cs n).map (·.1) = cs := by
  induction cs with
  | nil => intro n; rfl
  | cons c cs ih => intro n; simp [ranges, ih]

/-- The range of a clause starts where the wording of the clauses before it ends, and is
as long as its own wording. -/
theorem mem_ranges (pre : List Clause) (c : Clause) (post : List Clause) :
    ∀ n, (c, n + (concat pre).length, n + (concat pre).length + c.text.length) ∈
      ranges (pre ++ c :: post) n := by
  induction pre with
  | nil => intro n; simp [ranges, concat]
  | cons d ds ih =>
    intro n
    have h := ih (n + d.text.length)
    simp only [concat, List.foldr_cons, String.length_append, List.cons_append, ranges,
      List.mem_cons] at h ⊢
    exact Or.inr (by simpa [Nat.add_assoc] using h)

/-- A formal item that formalizes a clause. -/
inductive Item where
  /-- A required proposition of the specification. -/
  | proposition (key : String × ObligationKind)
  /-- An approved assumption (common, proposition-specific or of the preservation). -/
  | assumption (a : String × Digest)
  /-- A definition shown to the reviewer. -/
  | definition (d : Digest)
  /-- The preservation statement with its observation scope (delta / equivalence). -/
  | preservation
  deriving DecidableEq, Repr

structure Link where
  clause : String
  item : Item
  deriving DecidableEq, Repr

/-- A clause that is deliberately not formalized. Nothing is guaranteed about it. -/
structure Exclusion where
  clause : String
  reason : Digest
  deriving DecidableEq, Repr

inductive ExampleKind where
  /-- Admissible input and an output that satisfies the proposition. -/
  | satisfies
  /-- Admissible input and an output that violates the proposition. -/
  | violates
  /-- Input that violates the approved assumptions: nothing is guaranteed for it. -/
  | outOfScope
  deriving DecidableEq, Repr

structure Example where
  id : String
  proposition : String × ObligationKind
  kind : ExampleKind
  /-- Stored input database and output table. -/
  data : Digest
  /-- Proof artifact that the data is of the stated kind. -/
  proof : Digest
  deriving DecidableEq, Repr

/-! ## Questions (REQ-02)

An undecided or ambiguous point is recorded as a question. Anyone — a person, an AI, a
tool — may raise one, propose an answer or reopen it. Only a human closes it, by a
decision or by withdrawing it. A proposed answer is not a decision. -/

inductive QStatus where
  | open
  | proposed (answer : Digest)
  | resolved (decision : Digest)
  | withdrawn (reason : Digest)
  deriving DecidableEq, Repr

def QStatus.closed : QStatus → Bool
  | .resolved _ => true
  | .withdrawn _ => true
  | _ => false

inductive QEvent where
  | propose (by_ : Lifecycle.Principal) (answer : Digest)
  | resolve (by_ : Lifecycle.Principal) (decision : Digest)
  | withdraw (by_ : Lifecycle.Principal) (reason : Digest)
  | reopen (by_ : Lifecycle.Principal)
  deriving DecidableEq, Repr

def qStep (s : QStatus) : QEvent → QStatus
  | .propose _ a => if s.closed then s else .proposed a
  | .resolve p d =>
    match p with
    | .human _ => .resolved d
    | _ => s
  | .withdraw p r =>
    match p with
    | .human _ => .withdrawn r
    | _ => s
  | .reopen _ => .open

structure Question where
  id : String
  raisedBy : Lifecycle.Principal
  text : Digest
  /-- The clauses the question is about. -/
  clauses : List String
  log : List QEvent
  deriving DecidableEq, Repr

def Question.status (q : Question) : QStatus := q.log.foldl qStep .open

/-- A decision or withdrawal by a human. -/
def IsHumanDecision : QEvent → Prop
  | .resolve (.human _) _ => True
  | .withdraw (.human _) _ => True
  | _ => False

theorem closed_foldl (es : List QEvent) :
    ∀ s : QStatus, (es.foldl qStep s).closed = true →
      s.closed = true ∨ ∃ e ∈ es, IsHumanDecision e := by
  induction es with
  | nil => exact fun s h => Or.inl h
  | cons e es ih =>
    intro s h
    rcases ih (qStep s e) h with h' | ⟨e', he', hd⟩
    · cases e with
      | propose p a =>
        simp only [qStep] at h'
        split at h'
        · exact Or.inl h'
        · cases h'
      | resolve p d =>
        cases p with
        | human n => exact Or.inr ⟨_, List.mem_cons_self, trivial⟩
        | ai n => exact Or.inl h'
        | tool n => exact Or.inl h'
      | withdraw p r =>
        cases p with
        | human n => exact Or.inr ⟨_, List.mem_cons_self, trivial⟩
        | ai n => exact Or.inl h'
        | tool n => exact Or.inl h'
      | reopen p => cases h'
    · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hd⟩

/-- REQ-02: a closed question was decided or withdrawn by a human. Proposals, decisions
and withdrawals by an AI or a tool never close a question. -/
theorem closed_requires_human (q : Question) (h : q.status.closed = true) :
    ∃ e ∈ q.log, IsHumanDecision e := by
  rcases closed_foldl q.log .open h with h' | h'
  · cases h'
  · exact h'

/-- Reopening always returns a question to the undecided state. -/
theorem reopen_opens (q : Question) (p : Lifecycle.Principal) :
    { q with log := q.log ++ [QEvent.reopen p] }.status = .open := by
  simp [Question.status, List.foldl_append, qStep]

/-! ## The formalization record and its acceptance -/

structure Formalization where
  /-- The whole natural-language source text, as written before it was divided. -/
  source : String
  /-- The consecutive pieces the source text is divided into. -/
  clauses : List Clause
  links : List Link
  exclusions : List Exclusion
  /-- Definitions shown to the reviewer. -/
  definitions : List Digest
  examples : List Example
  questions : List Question
  deriving DecidableEq, Repr

namespace Formalization

def HasClause (f : Formalization) (id : String) : Prop := ∃ c ∈ f.clauses, c.id = id

def Linked (f : Formalization) (id : String) : Prop := ∃ l ∈ f.links, l.clause = id

def Excluded (f : Formalization) (id : String) : Prop := ∃ x ∈ f.exclusions, x.clause = id

/-- Some clause of the record is linked to the item: the item has a source. -/
def Sourced (f : Formalization) (i : Item) : Prop :=
  ∃ l ∈ f.links, l.item = i ∧ f.HasClause l.clause

instance (f : Formalization) (id : String) : Decidable (f.HasClause id) :=
  inferInstanceAs (Decidable (∃ c ∈ f.clauses, c.id = id))
instance (f : Formalization) (id : String) : Decidable (f.Linked id) :=
  inferInstanceAs (Decidable (∃ l ∈ f.links, l.clause = id))
instance (f : Formalization) (id : String) : Decidable (f.Excluded id) :=
  inferInstanceAs (Decidable (∃ x ∈ f.exclusions, x.clause = id))
instance (f : Formalization) (i : Item) : Decidable (f.Sourced i) :=
  inferInstanceAs (Decidable (∃ l ∈ f.links, l.item = i ∧ f.HasClause l.clause))

end Formalization

/-- The item exists in the specification (or, for a definition, among those shown). -/
def ItemIn (s : SpecIdentity) (f : Formalization) : Item → Prop
  | .proposition k => ∃ p ∈ s.propositions, p.key = k
  | .assumption a => a ∈ s.allAssumptions
  | .definition d => d ∈ f.definitions
  | .preservation => s.preservationStatement ≠ none

instance (s : SpecIdentity) (f : Formalization) : (i : Item) → Decidable (ItemIn s f i)
  | .proposition k => inferInstanceAs (Decidable (∃ p ∈ s.propositions, p.key = k))
  | .assumption a => inferInstanceAs (Decidable (a ∈ s.allAssumptions))
  | .definition d => inferInstanceAs (Decidable (d ∈ f.definitions))
  | .preservation => inferInstanceAs (Decidable (s.preservationStatement ≠ none))

/-- Digests of every formal statement of the specification: required propositions,
assumption definitions, preservation statement. -/
def statements (s : SpecIdentity) : List Digest :=
  s.propositions.map (·.statement) ++ s.allAssumptions.map (·.2) ++ s.preservationStatement.toList

/-- Every definition the statement depends on is among those shown. `deps` is the
trusted reader of the dependencies of a statement; an unreadable statement fails. -/
def DepsShown (deps : Digest → Option (List Digest)) (f : Formalization) (st : Digest) : Prop :=
  match deps st with
  | some ds => ∀ d ∈ ds, d ∈ f.definitions
  | none => False

instance (deps : Digest → Option (List Digest)) (f : Formalization) (st : Digest) :
    Decidable (DepsShown deps f st) := by
  unfold DepsShown
  cases deps st <;> infer_instance

/-- **Acceptance of a formalization record** against a specification. `deps` reads the
dependencies of a statement, `ExOk` is the check of one example. -/
structure Accepted (s : SpecIdentity) (deps : Digest → Option (List Digest))
    (ExOk : Example → Prop) (f : Formalization) : Prop where
  /-- **Nothing of the source text is lost in the division**: the wording of the clauses,
  joined in order, is the source text. -/
  sourceCovered : concat f.clauses = f.source
  /-- Clause identifiers are unique. -/
  clauseIds : (f.clauses.map (·.id)).Nodup
  /-- Every link joins a clause of the record and an item that exists. -/
  links : ∀ l ∈ f.links, f.HasClause l.clause ∧ ItemIn s f l.item
  exclusions : ∀ x ∈ f.exclusions, f.HasClause x.clause
  /-- **Coverage of the source**: every clause is formalized or explicitly excluded … -/
  covered : ∀ c ∈ f.clauses, f.Linked c.id ∨ f.Excluded c.id
  /-- … and never both. -/
  exclusive : ∀ c ∈ f.clauses, ¬ (f.Linked c.id ∧ f.Excluded c.id)
  /-- **No formal item without a source**: every required proposition … -/
  propositions : ∀ p ∈ s.propositions, f.Sourced (.proposition p.key)
  /-- … every approved assumption … -/
  assumptions : ∀ a ∈ s.allAssumptions, f.Sourced (.assumption a)
  /-- … and the preservation statement come from a clause. -/
  preservation : s.preservationStatement ≠ none → f.Sourced .preservation
  /-- Every definition a statement depends on is shown. -/
  dependencies : ∀ st ∈ statements s, DepsShown deps f st
  /-- Every example is what it claims to be. -/
  examples : ∀ e ∈ f.examples, ExOk e
  /-- No question is undecided. -/
  questionsClosed : ∀ q ∈ f.questions, q.status.closed = true
  questionsRefer : ∀ q ∈ f.questions, ∀ c ∈ q.clauses, f.HasClause c

/-- Why a record is not accepted. Shown to the author and the reviewer. -/
inductive Blocker where
  | sourceNotCovered
  | duplicateClauseIds
  | danglingLink (l : Link)
  | danglingExclusion (x : Exclusion)
  | clauseUncovered (clause : String)
  | clauseLinkedAndExcluded (clause : String)
  | propositionWithoutSource (key : String × ObligationKind)
  | assumptionWithoutSource (a : String × Digest)
  | preservationWithoutSource
  | dependencyNotShown (statement : Digest)
  | exampleNotAccepted (id : String)
  | questionNotClosed (id : String)
  | danglingQuestion (id : String)
  deriving DecidableEq, Repr

/-- One blocker for every element with the defect. -/
def flag {α : Type} (xs : List α) (Bad : α → Prop) [DecidablePred Bad] (mk : α → Blocker) :
    List Blocker :=
  (xs.filter fun x => decide (Bad x)).map mk

def flagIf (Bad : Prop) [Decidable Bad] (b : Blocker) : List Blocker := if Bad then [b] else []

theorem flag_eq_nil {α : Type} (xs : List α) (Bad : α → Prop) [DecidablePred Bad]
    (mk : α → Blocker) : flag xs Bad mk = [] ↔ ∀ x ∈ xs, ¬ Bad x := by
  simp [flag, List.filter_eq_nil_iff]

theorem mem_flag {α : Type} (xs : List α) (Bad : α → Prop) [DecidablePred Bad]
    (mk : α → Blocker) (b : Blocker) : b ∈ flag xs Bad mk ↔ ∃ x ∈ xs, Bad x ∧ mk x = b := by
  simp [flag, and_assoc]

theorem flagIf_eq_nil (Bad : Prop) [Decidable Bad] (b : Blocker) : flagIf Bad b = [] ↔ ¬ Bad := by
  unfold flagIf
  split <;> simp_all

/-- The reasons why the record is not accepted; empty exactly for accepted records
(`blockers_eq_nil_iff`). -/
def blockers (s : SpecIdentity) (deps : Digest → Option (List Digest)) (ExOk : Example → Prop)
    [DecidablePred ExOk] (f : Formalization) : List Blocker :=
  flagIf (¬ concat f.clauses = f.source) .sourceNotCovered ++
  flagIf (¬ (f.clauses.map (·.id)).Nodup) .duplicateClauseIds ++
  flag f.links (fun l => ¬ (f.HasClause l.clause ∧ ItemIn s f l.item)) .danglingLink ++
  flag f.exclusions (fun x => ¬ f.HasClause x.clause) .danglingExclusion ++
  flag f.clauses (fun c => ¬ (f.Linked c.id ∨ f.Excluded c.id)) (fun c => .clauseUncovered c.id) ++
  flag f.clauses (fun c => f.Linked c.id ∧ f.Excluded c.id)
    (fun c => .clauseLinkedAndExcluded c.id) ++
  flag s.propositions (fun p => ¬ f.Sourced (.proposition p.key))
    (fun p => .propositionWithoutSource p.key) ++
  flag s.allAssumptions (fun a => ¬ f.Sourced (.assumption a)) .assumptionWithoutSource ++
  flagIf (s.preservationStatement ≠ none ∧ ¬ f.Sourced .preservation) .preservationWithoutSource ++
  flag (statements s) (fun st => ¬ DepsShown deps f st) .dependencyNotShown ++
  flag f.examples (fun e => ¬ ExOk e) (fun e => .exampleNotAccepted e.id) ++
  flag f.questions (fun q => ¬ q.status.closed = true) (fun q => .questionNotClosed q.id) ++
  flag f.questions (fun q => ¬ ∀ c ∈ q.clauses, f.HasClause c) (fun q => .danglingQuestion q.id)

/-- The acceptance check is sound and complete: no blocker ⇔ accepted. -/
theorem blockers_eq_nil_iff (s : SpecIdentity) (deps : Digest → Option (List Digest))
    (ExOk : Example → Prop) [DecidablePred ExOk] (f : Formalization) :
    blockers s deps ExOk f = [] ↔ Accepted s deps ExOk f := by
  simp only [blockers, List.append_eq_nil_iff, flag_eq_nil, flagIf_eq_nil, Decidable.not_not]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7,
      fun hp => Decidable.of_not_not fun hn => h8 ⟨hp, hn⟩, h9, h10, h11, h12⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.sourceCovered, h.clauseIds⟩, h.links⟩, h.exclusions⟩, h.covered⟩, h.exclusive⟩,
      h.propositions⟩, h.assumptions⟩, fun hp => hp.2 (h.preservation hp.1)⟩, h.dependencies⟩,
      h.examples⟩, h.questionsClosed⟩, h.questionsRefer⟩

/-- Each undecided question is reported by its identifier. -/
theorem mem_blockers_questionNotClosed (s : SpecIdentity) (deps : Digest → Option (List Digest))
    (ExOk : Example → Prop) [DecidablePred ExOk] (f : Formalization) (q : Question)
    (hq : q ∈ f.questions) (ho : q.status.closed = false) :
    .questionNotClosed q.id ∈ blockers s deps ExOk f := by
  simp only [blockers, List.mem_append, mem_flag]
  exact Or.inl (Or.inr ⟨q, hq, by simp [ho], rfl⟩)

/-- Each clause that is neither formalized nor excluded is reported. -/
theorem mem_blockers_clauseUncovered (s : SpecIdentity) (deps : Digest → Option (List Digest))
    (ExOk : Example → Prop) [DecidablePred ExOk] (f : Formalization) (c : Clause)
    (hc : c ∈ f.clauses) (hl : ¬ f.Linked c.id) (hx : ¬ f.Excluded c.id) :
    .clauseUncovered c.id ∈ blockers s deps ExOk f := by
  simp only [blockers, List.mem_append, mem_flag]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
    ⟨c, hc, fun h => h.elim hl hx, rfl⟩))))))))

/-! ### Consequences of acceptance -/

/-- **The division loses no text, and every clause has its place in the source.** For
every clause of an accepted record, the source text is the wording of the clauses before
it, then its own wording, then the wording of the clauses after it; and its range — from
the length of what precedes it, as long as its wording — is among the ranges shown. -/
theorem Accepted.clause_range {s : SpecIdentity} {deps : Digest → Option (List Digest)}
    {ExOk : Example → Prop} {f : Formalization} (h : Accepted s deps ExOk f)
    (pre : List Clause) (c : Clause) (post : List Clause) (hsplit : f.clauses = pre ++ c :: post) :
    f.source = concat pre ++ (c.text ++ concat post) ∧
      (c, (concat pre).length, (concat pre).length + c.text.length) ∈ ranges f.clauses 0 := by
  refine ⟨?_, ?_⟩
  · rw [← h.sourceCovered, hsplit, concat_append]
    rfl
  · rw [hsplit]
    simpa using mem_ranges pre c post 0

/-- A record whose clauses do not make up the whole source text is not accepted, whatever
else it contains: text cannot be dropped silently. -/
theorem not_accepted_of_text_lost {s : SpecIdentity} {deps : Digest → Option (List Digest)}
    {ExOk : Example → Prop} {f : Formalization} (hne : concat f.clauses ≠ f.source) :
    ¬ Accepted s deps ExOk f :=
  fun h => hne h.sourceCovered

/-- **Coverage of the source text**: every clause of an accepted record is formalized by
an item that exists in the specification, or it is excluded with a stated reason. -/
theorem Accepted.clause_cases {s : SpecIdentity} {deps : Digest → Option (List Digest)}
    {ExOk : Example → Prop} {f : Formalization} (h : Accepted s deps ExOk f) (c : Clause)
    (hc : c ∈ f.clauses) :
    (∃ i, ⟨c.id, i⟩ ∈ f.links ∧ ItemIn s f i) ∨ (∃ r, ⟨c.id, r⟩ ∈ f.exclusions) := by
  rcases h.covered c hc with ⟨l, hl, hid⟩ | ⟨x, hx, hid⟩
  · refine Or.inl ⟨l.item, ?_, (h.links l hl).2⟩
    rw [← hid]
    exact hl
  · refine Or.inr ⟨x.reason, ?_⟩
    rw [← hid]
    exact hx

/-- **No proposition without a source**: every required proposition of an accepted record
is linked from a clause of the source text. -/
theorem Accepted.proposition_source {s : SpecIdentity} {deps : Digest → Option (List Digest)}
    {ExOk : Example → Prop} {f : Formalization} (h : Accepted s deps ExOk f) (p : PropSpec)
    (hp : p ∈ s.propositions) :
    ∃ c ∈ f.clauses, ⟨c.id, .proposition p.key⟩ ∈ f.links := by
  obtain ⟨l, hl, hi, c, hc, hid⟩ := h.propositions p hp
  refine ⟨c, hc, ?_⟩
  rw [hid, ← hi]
  exact hl

/-- **No hidden assumption**: every approved assumption of an accepted record is linked
from a clause of the source text. -/
theorem Accepted.assumption_source {s : SpecIdentity} {deps : Digest → Option (List Digest)}
    {ExOk : Example → Prop} {f : Formalization} (h : Accepted s deps ExOk f) (a : String × Digest)
    (ha : a ∈ s.allAssumptions) :
    ∃ c ∈ f.clauses, ⟨c.id, .assumption a⟩ ∈ f.links := by
  obtain ⟨l, hl, hi, c, hc, hid⟩ := h.assumptions a ha
  refine ⟨c, hc, ?_⟩
  rw [hid, ← hi]
  exact hl

/-- Every question of an accepted record was closed by a human. -/
theorem Accepted.question_human {s : SpecIdentity} {deps : Digest → Option (List Digest)}
    {ExOk : Example → Prop} {f : Formalization} (h : Accepted s deps ExOk f) (q : Question)
    (hq : q ∈ f.questions) : ∃ e ∈ q.log, IsHumanDecision e :=
  closed_requires_human q (h.questionsClosed q hq)

/-! ## Meaning of an example -/

/-- What an example of a kind establishes, for the statement `st` under the assumptions
`as`: the stored data `d` is an input database and an output table such that
* `satisfies`: the assumptions hold and the output satisfies the statement;
* `violates`: the assumptions hold and the output violates the statement;
* `outOfScope`: the assumptions do not hold. -/
def ExampleDenote (E : Elab) (as : AssumptionSet) (st : Digest) (k : ExampleKind) (d : Digest) :
    Prop :=
  ∃ rd db t, E.lib.req st = some rd ∧ E.lib.sample d = some (db, t) ∧
    match k with
    | .satisfies => asDenote E as db ∧ rd.post db t
    | .violates => asDenote E as db ∧ ¬ rd.post db t
    | .outOfScope => ¬ asDenote E as db

/-- A satisfying example shows that the approved assumptions are satisfiable and that the
statement can hold on an admissible input: the proposition is not vacuous. -/
theorem satisfies_nonvacuous {E : Elab} {as : AssumptionSet} {st d : Digest}
    (h : ExampleDenote E as st .satisfies d) :
    satDenote E as ∧ ∃ rd db t, E.lib.req st = some rd ∧ asDenote E as db ∧ rd.post db t := by
  obtain ⟨rd, db, t, hrd, _, ha, hp⟩ := h
  exact ⟨⟨db, ha⟩, rd, db, t, hrd, ha, hp⟩

/-- A violating example shows that the statement does not follow from the approved
assumptions alone: the proposition constrains the output. -/
theorem violates_nontrivial {E : Elab} {as : AssumptionSet} {st d : Digest}
    (h : ExampleDenote E as st .violates d) :
    ∃ rd, E.lib.req st = some rd ∧ ¬ ∀ db t, asDenote E as db → rd.post db t := by
  obtain ⟨rd, db, t, hrd, _, ha, hp⟩ := h
  exact ⟨rd, hrd, fun hall => hp (hall db t ha)⟩

/-- An out-of-scope example shows an input for which nothing is guaranteed. -/
theorem outOfScope_outside {E : Elab} {as : AssumptionSet} {st d : Digest}
    (h : ExampleDenote E as st .outOfScope d) : ∃ db, ¬ asDenote E as db := by
  obtain ⟨_, db, _, _, _, ha⟩ := h
  exact ⟨db, ha⟩

end Flowtract.Authoring
