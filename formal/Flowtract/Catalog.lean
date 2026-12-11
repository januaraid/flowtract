import Flowtract.Report
import Flowtract.Reach
import Flowtract.Term

/-!
# Flowtract.Catalog — the requirement catalog (the viewer)
(REQ-03, REQ-31, REQ-43, REQ-44)

Usability for people is the job of the viewer. The viewer is a **catalog of all
requirements of a project**, generated as self-contained HTML by the command line
(`Cli.Operation.docs`), comparable to the documentation site of a data build tool: it
needs no server, no AI, no proof and no network, and it is a function of the files it is
given (`catalog`).

**The Lean specification is the only source of truth of a requirement.** The catalog
shows it **mechanically**: the Lean text as written, its logical structure, the
documentation comments if there are any, assumptions and conclusion, the kind of
guarantee, the definitions it refers to with their dependencies followed to the end,
examples if there are any, proof results, results of data checks, and the difference to
another set of requirements. It does not translate statements into natural language,
does not explain them and does not judge them, and it requires no natural-language text
for a requirement. Reading the catalog is how people find a requirement that is missing
or a proposition that does not say what was intended — and then correct the Lean source.
It has no approve button and keeps no review state.

## What it is made from

* the **requirement artifacts** of the project (`Artifact`): per final table the
  specification and its examples, with the feature they belong to;
* the **Lean library** of the project (`Project.library`, `Project.deps`): for a content
  digest the Lean text as written, its documentation comment if it has one, its
  elaborated term, and its dependencies;
* optionally, stored **verification reports** (`Report`) — without them every result is
  shown as "not performed", never as passed or failed;
* optionally, the **identity of the present implementation** of a final table — the
  catalog is generated without one just as well;
* optionally, a second set of requirement artifacts to compare with (`diff`).

## Results are shown with what they are about

Every given report about a final table is shown, none is picked (`report_shown`), and
each with its `Relation`: about this requirement revision and this implementation
(`current`), about another implementation, about this requirement revision while no
implementation was named (so the correspondence cannot be confirmed), or about another
requirement revision. A result is shown as current only if final table, requirement
revision and implementation identity all agree (`current_identified`); without a named
implementation nothing is (`no_current_without_implementation`). A conclusion or a data
check never appears under another relation than that of its report
(`conclusion_from_report`), and a data check of an assumption is shown with the snapshot
and the execution context it was run on (`check_from_report`).

## The mechanical structure of a statement

`ofTm` (`Flowtract.Term`) reads the logical structure off an elaborated term (`Tm`):
universal and existential quantification, implication, conjunction, disjunction,
negation, equivalence, equality and inequality, order relations, conditional
expressions, function application, bound variables with their types, and references to
definitions. Whatever it does not recognize stays in the tree as it is:

* **Nothing is hidden and nothing is simplified**: the term is recovered from the
  structure (`toTm_ofTm`), so two different statements never have the same structure
  (`ofTm_injective`).
* **The complete form is always there**: next to the structure a statement is shown
  with the token sequence of its term (`StatementView.complete`), from which the term is
  recovered (`statementView_complete`, `Tm.tokens_injective`). Folded arguments and
  operator symbols of a rendering are aids; the complete form is not folded.
* `telescope` gives the leading quantified variables with their types, the premises and
  the conclusion; the statement is recovered from them (`close_telescope`).
* Every definition the term refers to is listed (`mem_references`), linked to its entry
  if the library has one and shown as unresolved otherwise.
* If the library has no entry for a statement, its text and structure are shown as
  unavailable; they are not guessed (`statementView_unavailable`).

The structure is what the term **is**, not what it means for the business. A
documentation comment, if the author wrote one, is shown as written next to it
(`StatementView.doc`); none is required and none is generated.

## Comparison of two requirement sets

Flowtract keeps no history. `diff old new` compares two sets of requirement artifacts
that the user names — where the older one comes from (a Git checkout, a copy) is not
Flowtract's concern, and without a second set the catalog shows the current one only
(`catalog_without_baseline`). Compared are, per final table (`TargetDiff`):

* the propositions: added, changed, removed;
* the stated assumptions, the definitions, the mode, the preservation statement and the
  observation scope;
* the positive and negative examples (`change_empty_iff`);
* the unchanged propositions below which something differs — **transitively**: `reach`
  follows the dependencies of the statement and of its stated assumptions to the end
  (`unlisted_unaffected`, `Covers`);

and the requirements that are not about a final table (`Diff.general`,
`general_unlisted_unaffected`).

Three rules keep the comparison from saying more than it knows:

* **Unavailable is not unchanged.** If the dependencies of something reachable are not
  available in one of the sets, the proposition is listed as `unconfirmed`, not as
  unaffected (`impact_unconfirmed`).
* **Nothing is paired by taking the first match.** A final table with more than one
  requirement artifact in a set is listed as ambiguous and not compared
  (`diff_covers_new`, `uniqueArtifact_sound`); a name in a statement that several
  dependencies carry is shown with all of them (`resolve_sound`).
* **"Possibly affected" is a statement about dependencies.** It is not a claim that the
  meaning changed, and "unaffected" is not a proof that it did not: preservation of
  meaning is what delta and equivalence verification establish, with a preservation
  proof, for a named baseline.
-/

namespace Flowtract.Catalog

open Flowtract Flowtract.Authoring Flowtract.Review Flowtract.Reach

/-! ## What the catalog is made from -/

/-- What kind of declaration an entry is. -/
inductive DeclKind where
  /-- A proposition with a proof the Lean kernel accepted. -/
  | thm
  | defn
  | ind
  | struct
  | ctor
  /-- A proposition assumed without proof. -/
  | ax
  | opaque
  | recursor
  | quot
  deriving DecidableEq, Repr

/-- An entry of the Lean library of the project: one declaration. -/
structure Entry where
  name : String
  kind : DeclKind
  /-- The Lean text as written: the original that is authoritative. `none`: not
  available. -/
  source : Option String
  /-- Its documentation comment, if the author wrote one. -/
  doc : Option String
  /-- Its elaborated type: the statement of a theorem, the signature of a definition. -/
  type : Tm
  /-- Its elaborated body, if it has one that is part of its meaning: of a definition.
  The proof of a theorem is not part of the meaning of its statement and is not here. -/
  value : Option Tm
  /-- What belongs to it and makes up its meaning: the constructors of an inductive
  type. -/
  members : List String
  /-- Attributes given with the declaration, shown as they are. -/
  attributes : List (String × String)
  deriving DecidableEq, Repr

/-- The term that says what the entry means: the body of a definition, the statement of
a theorem. -/
def Entry.term (e : Entry) : Tm := e.value.getD e.type

/-- Every name the entry refers to: in its type, in its body, and its members. -/
def Entry.refs (e : Entry) : List String :=
  e.type.refs ++ ((e.value.map Tm.refs).getD [] ++ e.members)

/-- The requirement artifact of one final table. -/
structure Artifact where
  spec : SpecIdentity
  /-- The examples given with it; possibly none. -/
  examples : List Example
  /-- The feature or subject area it belongs to. -/
  group : String
  deriving DecidableEq, Repr

/-- One guarantee of a requirement, as its author divided it: a title, an explanation
(both written by the author, shown as they are) and the statements that state this
guarantee directly. -/
structure Part where
  title : String
  about : String
  statements : List Digest
  deriving DecidableEq, Repr

/-- A requirement as an index of the project lists it, with the statements that state
it. It may be filed under a verification target (`target`: a final table or view of a
pipeline) or under none — for example a requirement on Flowtract itself, established by
theorems of its own specification.

What identifies it for display is `key`: index, verification target and identifier. The
same identifier under two verification targets names two requirements. This is a filing
for reading; what a proof is about is identified by the specification identity
(`SpecIdentity`) of the requirement artifact, not by this. -/
structure GeneralItem where
  id : String
  /-- A short title, written in the Lean source next to the identifier. -/
  title : String
  group : String
  /-- Attributes given with it (for example its status), shown as they are. -/
  attributes : List (String × String)
  /-- All its statements: those that state it directly (`parts`) and the others. -/
  statements : List Digest
  /-- The category its author files it under (empty: none given). -/
  category : String := ""
  /-- What it is for, in the author's words (empty: not written). -/
  purpose : String := ""
  /-- What it is about, in the author's words (empty: not written). -/
  subject : String := ""
  /-- Its guarantees, each with the statements that state it directly. Empty: the author
  has not told the statements of the requirement itself from those that support it. -/
  parts : List Part := []
  /-- Lists of remarks the author gives with it (scope, what is not guaranteed, trust
  boundaries, ...), each under the name it has in the source. -/
  notes : List (String × List String) := []
  /-- The verification target it is filed under (empty: none). -/
  target : String := ""
  deriving DecidableEq, Repr

/-- What identifies a listed requirement for display: index, verification target,
identifier. -/
def GeneralItem.key (g : GeneralItem) : String × String × String := (g.group, g.target, g.id)

/-- The statements that state the requirement directly. -/
def GeneralItem.direct (g : GeneralItem) : List Digest := g.parts.flatMap (·.statements)

/-- The statements given with the requirement that no guarantee names: supporting and
related ones. -/
def GeneralItem.supporting (g : GeneralItem) : List Digest :=
  g.statements.filter fun d => !g.direct.contains d

/-- **Every statement of a requirement is shown in exactly one place**: with the
guarantee it states, or among the supporting ones. -/
theorem GeneralItem.direct_or_supporting (g : GeneralItem) (d : Digest)
    (h : d ∈ g.statements) : d ∈ g.direct ∨ d ∈ g.supporting := by
  by_cases hd : d ∈ g.direct
  · exact Or.inl hd
  · exact Or.inr (List.mem_filter.2 ⟨h, by simpa using hd⟩)

/-- A supporting statement is never one that states the requirement directly. -/
theorem GeneralItem.supporting_not_direct (g : GeneralItem) (d : Digest)
    (h : d ∈ g.supporting) : d ∉ g.direct := by
  simpa using (List.mem_filter.1 h).2

/-! ### Verification targets and the outline of purposes

Both are **optional** and both are **what the author says**, written in Lean as data:
they file and explain requirements, they are not propositions, and nothing is proved
from them. A purpose is not turned into a proposition, and a proved requirement never
means that the purpose above it is achieved or that the requirements below a purpose
are all the requirements it needs: that is for people to judge. Three relations are
kept apart: this outline (why a requirement is needed), the dependency graph of the
data pipeline (what a table is built from), and the dependencies of Lean declarations
(`Project.deps`: what a statement refers to). -/

/-- A verification target as the author describes it: a final table or view. -/
structure TargetInfo where
  name : String
  title : String := ""
  about : String := ""
  deriving DecidableEq, Repr

/-- A reference to a listed requirement: by verification target and identifier. -/
structure ItemRef where
  target : String := ""
  id : String
  deriving DecidableEq, Repr

def ItemRef.names (r : ItemRef) (g : GeneralItem) : Bool := g.target == r.target && g.id == r.id

/-- A purpose or goal: why requirements are needed. A goal has at most one parent; a
requirement that serves several goals is referred to by each of them and is never
copied. -/
structure Purpose where
  id : String
  title : String := ""
  about : String := ""
  /-- The identifier of its parent (empty: it is a root). -/
  parent : String := ""
  requirements : List ItemRef := []
  /-- Verification targets it is about. -/
  targets : List String := []
  /-- What the author says it is: "purpose" (what it is for), "goal" (the state to reach),
  "means" (how a goal is reached); empty: not said. It is shown as written and decides
  nothing. -/
  kind : String := ""
  deriving DecidableEq, Repr

structure Project where
  artifacts : List Artifact
  general : List GeneralItem
  /-- The library entry with a given content digest. -/
  library : Digest → Option Entry
  /-- The content digests an entry depends on. -/
  deps : Digest → Option (List Digest)
  /-- The verification targets the author describes; possibly none. -/
  targets : List TargetInfo := []
  /-- The outline of purposes; possibly none. -/
  goals : List Purpose := []

/-- Every verification target of the project: those the author describes, then those
requirements are filed under, each once. -/
def Project.targetNames (p : Project) : List String :=
  (p.targets.map (·.name) ++ (p.general.map (·.target)).filter (· != "")).eraseDups

/-! ### Structural problems of the outline

Found mechanically and reported. They never invalidate a proof: no gate looks at them. -/

inductive OutlineProblem where
  /-- Two listed requirements with the same index, verification target and identifier. -/
  | duplicateItem (group target id : String)
  /-- Two descriptions of the same verification target. -/
  | duplicateTarget (name : String)
  /-- Two goals with the same identifier. -/
  | duplicateGoal (id : String)
  /-- The parent of a goal is not a goal. -/
  | missingParent (goal parent : String)
  /-- Following the parents of the goal does not arrive at a root: a cycle, or a parent
  that is missing further up. -/
  | notRooted (goal : String)
  /-- A goal refers to a requirement that is not listed. -/
  | missingRequirement (goal : String) (r : ItemRef)
  /-- A goal refers to a requirement by a target and identifier that several listed
  requirements have: none is chosen. -/
  | ambiguousRequirement (goal : String) (r : ItemRef)
  /-- A goal names a verification target that is neither described nor used. -/
  | unknownTarget (goal target : String)
  deriving DecidableEq, Repr

/-- Following the parents arrives at a root within `n` steps. -/
def rooted (goals : List Purpose) : Nat → String → Bool
  | 0, _ => false
  | n + 1, id =>
    match goals.find? (·.id == id) with
    | none => false
    | some g => g.parent == "" || rooted goals n g.parent

def outlineProblems (p : Project) : List OutlineProblem :=
  ((p.general.filter fun g => (p.general.filter (·.key == g.key)).length != 1).map
    fun g => .duplicateItem g.group g.target g.id) ++
  ((p.targets.filter fun t => (p.targets.filter (·.name == t.name)).length != 1).map
    fun t => .duplicateTarget t.name) ++
  ((p.goals.filter fun g => (p.goals.filter (·.id == g.id)).length != 1).map
    fun g => .duplicateGoal g.id) ++
  ((p.goals.filter fun g => g.parent != "" && !p.goals.any (·.id == g.parent)).map
    fun g => .missingParent g.id g.parent) ++
  ((p.goals.filter fun g => !rooted p.goals p.goals.length g.id).map fun g => .notRooted g.id) ++
  (p.goals.flatMap fun g =>
    (g.requirements.filter fun r => (p.general.filter r.names).isEmpty).map
      fun r => .missingRequirement g.id r) ++
  (p.goals.flatMap fun g =>
    (g.requirements.filter fun r => (p.general.filter r.names).length > 1).map
      fun r => .ambiguousRequirement g.id r) ++
  (p.goals.flatMap fun g =>
    (g.targets.filter fun t => !p.targetNames.contains t).map fun t => .unknownTarget g.id t)

/-- **An outline without reported problems is well formed**: listed requirements and
goals are identified uniquely, every goal reaches a root by following its parents, and
every reference of a goal leads to exactly one listed requirement and to a known
verification target. -/
theorem outline_wellformed (p : Project) (h : outlineProblems p = []) :
    (∀ g ∈ p.general, (p.general.filter (·.key == g.key)).length = 1) ∧
    (∀ g ∈ p.goals, (p.goals.filter (·.id == g.id)).length = 1) ∧
    (∀ g ∈ p.goals, rooted p.goals p.goals.length g.id = true) ∧
    (∀ g ∈ p.goals, ∀ r ∈ g.requirements, (p.general.filter r.names).length = 1) ∧
    (∀ g ∈ p.goals, ∀ t ∈ g.targets, t ∈ p.targetNames) := by
  simp only [outlineProblems, List.append_eq_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, _⟩, h3⟩, _⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨fun g hg => ?_, fun g hg => ?_, fun g hg => ?_, fun g hg r hr => ?_, fun g hg t ht => ?_⟩
  · simpa using h1 g hg
  · simpa using h3 g hg
  · simpa using h5 g hg
  · have a := h6 g hg r hr
    have b := h7 g hg r hr
    simp only [List.isEmpty_iff, decide_eq_true_eq, gt_iff_lt, Nat.not_lt] at a b
    have : (p.general.filter r.names).length ≠ 0 := fun h0 => a (List.length_eq_zero_iff.1 h0)
    omega
  · simpa using h8 g hg t ht

/-- The goals that refer to a listed requirement. -/
def goalsOf (goals : List Purpose) (g : GeneralItem) : List String :=
  (goals.filter fun x => x.requirements.any (·.names g)).map (·.id)

/-- Listed requirements no goal refers to. -/
def unlinked (p : Project) : List GeneralItem :=
  p.general.filter fun g => (goalsOf p.goals g).isEmpty

/-- Goals without a requirement and without a goal below them. -/
def bareGoals (p : Project) : List Purpose :=
  p.goals.filter fun g => g.requirements.isEmpty && !p.goals.any (·.parent == g.id)

/-! ## A statement, as shown -/

/-- Where a name in a statement leads, among the dependencies of the statement. -/
inductive Resolution where
  /-- No dependency has this name: shown as unresolved. -/
  | unresolved
  /-- Exactly one dependency has this name. -/
  | resolved (definition : Digest)
  /-- Several different dependencies have this name: all are shown, none is chosen. -/
  | ambiguous (candidates : List Digest)
  deriving DecidableEq, Repr

structure RefView where
  name : String
  target : Resolution
  deriving DecidableEq, Repr

def resolve (p : Project) (d : Digest) (name : String) : Resolution :=
  match ((p.deps d).getD []).filter fun x => (p.library x).any (·.name == name) with
  | [] => .unresolved
  | x :: rest => if rest.all (fun y => decide (y = x)) then .resolved x else .ambiguous (x :: rest)

structure StatementView where
  digest : Digest
  /-- The Lean text as written; `none`: not available. -/
  source : Option String
  /-- Its documentation comment; `none`: not available, or not written. -/
  doc : Option String
  kind : Option DeclKind
  /-- The logical structure of its term (`Entry.term`); `none`: not available. -/
  logic : Option Node
  /-- The logical structure of its type; `none`: not available. -/
  signature : Option Node
  /-- The complete form of its term: not folded, not abbreviated. -/
  complete : Option (List Tok)
  attributes : List (String × String)
  references : List RefView
  /-- Its direct dependencies; `none`: not available. -/
  dependencies : Option (List Digest)
  /-- Everything below it, each entry with its direct dependencies; `none`: cannot be
  determined (`Reach.reach`) — shown as such, not as "no dependencies". -/
  closure : Option (List (Digest × List Digest))
  deriving DecidableEq, Repr

def statementView (limit : Nat) (p : Project) (d : Digest) : StatementView :=
  { digest := d
    source := (p.library d).bind (·.source)
    doc := (p.library d).bind (·.doc)
    kind := (p.library d).map (·.kind)
    logic := (p.library d).map fun e => ofTm e.term
    signature := (p.library d).map fun e => ofTm e.type
    complete := (p.library d).map fun e => e.term.tokens
    attributes := ((p.library d).map (·.attributes)).getD []
    references :=
      ((p.library d).map fun e => e.refs.map fun n => ⟨n, resolve p d n⟩).getD []
    dependencies := p.deps d
    closure := reach p.deps limit [d] [] }

/-- **A statement is shown as it is**: its text is the library text, its documentation
comment is the one written (or none), and its structure stands for exactly its term. -/
theorem statementView_faithful (limit : Nat) (p : Project) (d : Digest) (e : Entry)
    (h : p.library d = some e) :
    (statementView limit p d).source = e.source ∧ (statementView limit p d).doc = e.doc ∧
    (statementView limit p d).kind = some e.kind ∧
    (∃ n, (statementView limit p d).logic = some n ∧ n.toTm = e.term) ∧
    ∃ n, (statementView limit p d).signature = some n ∧ n.toTm = e.type := by
  simp [statementView, h, toTm_ofTm]

/-- **The complete form shown determines the term**: two statements shown with the same
complete form have the same term. -/
theorem statementView_complete (limit : Nat) (p : Project) (d d' : Digest) (e e' : Entry)
    (h : p.library d = some e) (h' : p.library d' = some e')
    (hc : (statementView limit p d).complete = (statementView limit p d').complete) :
    e.term = e'.term := by
  simp only [statementView, h, h', Option.map_some, Option.some.injEq] at hc
  exact Tm.tokens_injective hc

/-- **Nothing is guessed**: without a library entry, text and structure are shown as not
available. -/
theorem statementView_unavailable (limit : Nat) (p : Project) (d : Digest)
    (h : p.library d = none) :
    (statementView limit p d).source = none ∧ (statementView limit p d).doc = none ∧
    (statementView limit p d).logic = none ∧ (statementView limit p d).signature = none ∧
    (statementView limit p d).complete = none ∧
    (statementView limit p d).references = [] := by
  simp [statementView, h]

/-- **Every reference is listed**, resolved or not. -/
theorem mem_references (limit : Nat) (p : Project) (d : Digest) (e : Entry)
    (h : p.library d = some e) (n : String) (hn : n ∈ e.refs) :
    ∃ r ∈ (statementView limit p d).references, r.name = n := by
  simp only [statementView, h, Option.map_some, Option.getD_some, List.mem_map]
  exact ⟨_, ⟨n, hn, rfl⟩, rfl⟩

/-- **A reference is resolved only if it is unambiguous**: it leads to a dependency of
the statement that has that name, and every dependency with that name is that one. -/
theorem resolve_sound (p : Project) (d : Digest) (n : String) (x : Digest)
    (h : resolve p d n = .resolved x) :
    (∃ ds, p.deps d = some ds ∧ x ∈ ds) ∧ (∃ e, p.library x = some e ∧ e.name = n) ∧
    ∀ y ∈ (p.deps d).getD [], (∃ e, p.library y = some e ∧ e.name = n) → y = x := by
  unfold resolve at h
  have hmem : ∀ y, y ∈ ((p.deps d).getD []).filter (fun x => (p.library x).any (·.name == n)) ↔
      y ∈ (p.deps d).getD [] ∧ ∃ e, p.library y = some e ∧ e.name = n := by
    intro y
    simp only [List.mem_filter, and_congr_right_iff]
    intro _
    cases p.library y <;> simp
  generalize ((p.deps d).getD []).filter (fun x => (p.library x).any (·.name == n)) = l
    at h hmem
  cases l with
  | nil => cases h
  | cons z rest =>
    simp only at h
    split at h
    · rename_i hall
      cases h
      have hx := (hmem x).1 (by simp)
      refine ⟨?_, hx.2, fun y hy he => ?_⟩
      · cases hd : p.deps d with
        | none => simp [hd] at hx
        | some ds => exact ⟨ds, rfl, by simpa [hd] using hx.1⟩
      · have := (hmem y).2 ⟨hy, he⟩
        rcases List.mem_cons.1 this with rfl | hr
        · rfl
        · simpa using List.all_eq_true.1 hall y hr
    · cases h

/-! ## Results, if there are any -/

/-- What a stored verification report has to do with a requirement artifact of the
catalog and with the implementation the catalog was generated for. -/
inductive Relation where
  /-- The report is about this requirement revision and this implementation. -/
  | current
  /-- About this requirement revision, but another implementation (an earlier or a
  different one). -/
  | otherImplementation
  /-- About this requirement revision; the catalog was generated without naming an
  implementation, so whether the report is about the present one cannot be confirmed. -/
  | implementationUnconfirmed
  /-- About another revision of the requirement. -/
  | otherRequirement
  deriving DecidableEq, Repr

def relation (a : Artifact) (impl : Option ImplIdentity) (r : Report) : Relation :=
  if r.reqRevision = a.spec.reqRevision then
    match impl with
    | none => .implementationUnconfirmed
    | some i => if r.impl = i then .current else .otherImplementation
  else .otherRequirement

/-- A stored report as shown on a page: always together with its relation. -/
structure ShownResult where
  relation : Relation
  report : Report
  deriving DecidableEq, Repr

/-- The results of a requirement artifact: **every** given report about its final table,
each with its relation. The empty list is shown as "verification not performed". No
report is picked and none is dropped. -/
def resultsOf (a : Artifact) (impl : Option ImplIdentity) (reports : List Report) :
    List ShownResult :=
  (reports.filter fun r => r.target == a.spec.target).map fun r => ⟨relation a impl r, r⟩

/-- What the reports conclude about a proposition, each with the relation of its report;
empty: not performed. -/
def conclusions (rs : List ShownResult) (key : String × ObligationKind) :
    List (Relation × Conclusion) :=
  rs.flatMap fun s =>
    (s.report.obligations.filter fun o => o.key == key).map fun o => (s.relation, o.conclusion)

/-- The result of a data check of an assumption, as shown: with the snapshot it was run
on and the execution context. -/
structure ShownCheck where
  relation : Relation
  status : CheckStatus
  snapshot : Snapshot
  context : Digest
  deriving DecidableEq, Repr

def checks (rs : List ShownResult) (a : String × Digest) : List ShownCheck :=
  rs.flatMap fun s =>
    (s.report.assumptions.filter fun x => x.assumption == a).map fun x =>
      ⟨s.relation, x.status, s.report.snapshot, s.report.context⟩

/-- **A result is shown as current only if it is about this requirement and this
implementation**: the report is one of those given, its final table and requirement
revision are those of the artifact, and its implementation identity is the one the
catalog was generated for. -/
theorem current_identified (a : Artifact) (impl : Option ImplIdentity) (reports : List Report)
    (s : ShownResult) (hs : s ∈ resultsOf a impl reports) (hc : s.relation = .current) :
    s.report ∈ reports ∧ s.report.target = a.spec.target ∧
    s.report.reqRevision = a.spec.reqRevision ∧ impl = some s.report.impl := by
  simp only [resultsOf, List.mem_map, List.mem_filter, beq_iff_eq] at hs
  obtain ⟨r, ⟨hr, ht⟩, rfl⟩ := hs
  simp only [relation] at hc
  refine ⟨hr, ht, ?_⟩
  by_cases hq : r.reqRevision = a.spec.reqRevision
  · refine ⟨hq, ?_⟩
    cases impl with
    | none => simp [hq] at hc
    | some i =>
      by_cases hi : r.impl = i
      · rw [hi]
      · simp [hq, hi] at hc
  · simp [hq] at hc

/-- **Without a named implementation nothing is shown as current.** -/
theorem no_current_without_implementation (a : Artifact) (reports : List Report)
    (s : ShownResult) (hs : s ∈ resultsOf a none reports) : s.relation ≠ .current := by
  intro hc
  have := (current_identified a none reports s hs hc).2.2.2
  cases this

/-- **Every report about the final table is shown**, whatever its relation. -/
theorem report_shown (a : Artifact) (impl : Option ImplIdentity) (reports : List Report)
    (r : Report) (hr : r ∈ reports) (ht : r.target = a.spec.target) :
    ⟨relation a impl r, r⟩ ∈ resultsOf a impl reports := by
  simp only [resultsOf, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨r, ⟨hr, ht⟩, rfl⟩

/-- **A conclusion carries the relation of its report**: what a report about another
implementation or another requirement revision says is never shown under another
relation. -/
theorem conclusion_from_report (rs : List ShownResult) (key : String × ObligationKind)
    (x : Relation × Conclusion) (hx : x ∈ conclusions rs key) :
    ∃ s ∈ rs, x.1 = s.relation ∧ ∃ o ∈ s.report.obligations, o.key = key ∧
      x.2 = o.conclusion := by
  simp only [conclusions, List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq] at hx
  obtain ⟨s, hs, o, ⟨ho, hk⟩, rfl⟩ := hx
  exact ⟨s, hs, rfl, o, ho, hk, rfl⟩

/-- **A data check is shown with its snapshot and its execution context** — those of the
report it comes from — and with the relation of that report. -/
theorem check_from_report (rs : List ShownResult) (a : String × Digest) (x : ShownCheck)
    (hx : x ∈ checks rs a) :
    ∃ s ∈ rs, x.relation = s.relation ∧ x.snapshot = s.report.snapshot ∧
      x.context = s.report.context ∧
      ∃ row ∈ s.report.assumptions, row.assumption = a ∧ x.status = row.status := by
  simp only [checks, List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq] at hx
  obtain ⟨s, hs, row, ⟨hrow, ha⟩, rfl⟩ := hx
  exact ⟨s, hs, rfl, rfl, rfl, row, hrow, ha, rfl⟩

/-! ## Pages -/

/-- The digests of every Lean text a requirement artifact consists of: statements,
assumptions, preservation statement and observation scope. What they refer to is shown
with each of them (`StatementView.closure`). -/
def statementDigests (a : Artifact) : List Digest :=
  a.spec.propositions.map (·.statement) ++ a.spec.allAssumptions.map (·.2) ++
    a.spec.preservationStatement.toList ++ a.spec.observationScope.toList

/-- The page of one requirement artifact. -/
structure Page where
  group : String
  /-- The artifact in full — which also identifies what is under review — and what
  follows from it: propositions with kind of guarantee, assumptions, examples, and what
  is not guaranteed as far as the specification shows it (`Review.Canonical`). -/
  view : Canonical
  statements : List StatementView
  /-- Empty: verification not performed. -/
  results : List ShownResult
  deriving DecidableEq, Repr

def page (limit : Nat) (p : Project) (reports : List Report)
    (impl : String → Option ImplIdentity) (a : Artifact) : Page :=
  { group := a.group
    view := canonicalOf a.spec a.examples
    statements := (statementDigests a).map (statementView limit p)
    results := resultsOf a (impl a.spec.target) reports }

structure GeneralPage where
  item : GeneralItem
  statements : List StatementView
  deriving DecidableEq, Repr

/-! ## Final tables named more than once -/

def artifactsOf (p : Project) (t : String) : List Artifact :=
  p.artifacts.filter fun a => a.spec.target == t

/-- The requirement artifact of a final table, if the set has exactly one. -/
def uniqueArtifact (p : Project) (t : String) : Option Artifact :=
  match artifactsOf p t with
  | [a] => some a
  | _ => none

/-- Final tables that have more than one requirement artifact in the set. They are
shown as such; no artifact is taken to be "the" one. -/
def duplicateTargets (p : Project) : List String :=
  (p.artifacts.map (·.spec.target)).filter fun t => decide (1 < (artifactsOf p t).length)

theorem uniqueArtifact_sound (p : Project) (t : String) (a : Artifact)
    (h : uniqueArtifact p t = some a) :
    a ∈ p.artifacts ∧ a.spec.target = t ∧
    ∀ a' ∈ p.artifacts, a'.spec.target = t → a' = a := by
  unfold uniqueArtifact at h
  have hmem : ∀ x, x ∈ artifactsOf p t ↔ x ∈ p.artifacts ∧ x.spec.target = t := by
    intro x
    simp [artifactsOf]
  generalize artifactsOf p t = l at h hmem
  match l, h with
  | [x], h =>
    cases h
    have := (hmem a).1 (by simp)
    exact ⟨this.1, this.2, fun a' ha' ht => by simpa using (hmem a').2 ⟨ha', ht⟩⟩

/-! ## Comparison of two requirement sets

The comparison is of two sets of requirement artifacts that are **given**; Flowtract
keeps no earlier version. It is a comparison of what is written — texts, statements,
dependencies — and decides nothing about meaning. -/

/-- What was added to and removed from a list. An item that changed is in both. -/
structure Change (α : Type) where
  added : List α
  removed : List α
  deriving DecidableEq, Repr

def change {α : Type} [DecidableEq α] (old new : List α) : Change α :=
  ⟨new.filter fun x => !old.contains x, old.filter fun x => !new.contains x⟩

theorem mem_change_added {α : Type} [DecidableEq α] (old new : List α) (x : α) :
    x ∈ (change old new).added ↔ x ∈ new ∧ x ∉ old := by
  simp [change]

theorem mem_change_removed {α : Type} [DecidableEq α] (old new : List α) (x : α) :
    x ∈ (change old new).removed ↔ x ∈ old ∧ x ∉ new := by
  simp [change]

/-- **Nothing listed means the same items**, in both directions. -/
theorem change_empty_iff {α : Type} [DecidableEq α] (old new : List α) :
    (change old new).added = [] ∧ (change old new).removed = [] ↔ ∀ x, x ∈ old ↔ x ∈ new := by
  simp only [List.eq_nil_iff_forall_not_mem, mem_change_added, mem_change_removed, not_and,
    Decidable.not_not]
  exact ⟨fun h x => ⟨h.2 x, h.1 x⟩, fun h => ⟨fun x => (h x).2, fun x => (h x).1⟩⟩

/-- Old and new value, if they differ. -/
def differing {α : Type} [DecidableEq α] (old new : α) : Option (α × α) :=
  if old = new then none else some (old, new)

theorem differing_none_iff {α : Type} [DecidableEq α] (old new : α) :
    differing old new = none ↔ old = new := by
  unfold differing
  split <;> simp [*]

/-! ### Dependencies, transitively (`Flowtract.Reach`) -/

/-- Whether something unchanged may be affected by a change below it. -/
inductive Impact where
  /-- The same roots and, transitively, the same dependencies in both sets. -/
  | unaffected
  /-- Something it depends on, directly or transitively, differs. A statement about
  dependencies, not about meaning. -/
  | possiblyAffected
  /-- Dependency information is not available for one of the sets: **not** shown as
  unchanged. -/
  | unconfirmed
  deriving DecidableEq, Repr

def impact (limit : Nat) (po pn : Project) (ro rn : List Digest) : Impact :=
  match reach po.deps limit ro [], reach pn.deps limit rn [] with
  | some x, some y => if ro = rn ∧ x = y then .unaffected else .possiblyAffected
  | _, _ => .unconfirmed

/-- **"Unaffected" means the same dependencies, transitively**: one dependency graph
below the roots that is the graph of both sets. -/
theorem unaffected_same_dependencies (limit : Nat) (po pn : Project) (ro rn : List Digest)
    (h : impact limit po pn ro rn = .unaffected) :
    ro = rn ∧ ∃ r, Covers po.deps ro r ∧ Covers pn.deps ro r := by
  unfold impact at h
  cases ho : reach po.deps limit ro [] with
  | none => simp [ho] at h
  | some x =>
    cases hn : reach pn.deps limit rn [] with
    | none => simp [ho, hn] at h
    | some y =>
      simp only [ho, hn] at h
      by_cases hc : ro = rn ∧ x = y
      · obtain ⟨rfl, rfl⟩ := hc
        exact ⟨rfl, x, reach_covers _ _ _ _ ho, reach_covers _ _ _ _ hn⟩
      · simp [hc] at h

/-- **Missing dependency information is never "unchanged"**: if the dependencies below
the roots cannot be determined in one of the sets, the impact is unconfirmed. -/
theorem impact_unconfirmed (limit : Nat) (po pn : Project) (ro rn : List Digest)
    (h : reach po.deps limit ro [] = none ∨ reach pn.deps limit rn [] = none) :
    impact limit po pn ro rn = .unconfirmed := by
  unfold impact
  rcases h with h | h
  · simp [h]
  · cases reach po.deps limit ro [] <;> simp [h]

/-- The Lean texts a proposition rests on: its statement and its stated assumptions. -/
def roots (s : SpecIdentity) (e : PropSpec) : List Digest :=
  e.statement :: (s.statedFor e).map (·.2)

def propImpact (limit : Nat) (po : Project) (a : Artifact) (pn : Project) (b : Artifact)
    (e : PropSpec) : Impact :=
  if a.spec.statedFor e = b.spec.statedFor e then
    impact limit po pn (roots a.spec e) (roots b.spec e)
  else .possiblyAffected

/-! ### One final table -/

structure TargetDiff where
  target : String
  added : List PropSpec
  changed : List PropSpec
  removed : List PropSpec
  assumptions : Change (String × Digest)
  /-- Positive and negative examples. -/
  examples : Change Example
  mode : Option (Mode × Mode)
  preservationStatement : Option (Option Digest × Option Digest)
  observationScope : Option (Option Digest × Option Digest)
  /-- Unchanged propositions below which something differs. -/
  affected : List PropSpec
  /-- Unchanged propositions whose dependencies cannot be compared. -/
  unconfirmed : List PropSpec
  deriving DecidableEq, Repr

def targetDiff (limit : Nat) (po : Project) (a : Artifact) (pn : Project) (b : Artifact) :
    TargetDiff :=
  { target := b.spec.target
    added := Repository.added a.spec.propositions b.spec.propositions
    changed := Repository.changed a.spec.propositions b.spec.propositions
    removed := Repository.removed a.spec.propositions b.spec.propositions
    assumptions := change a.spec.allAssumptions b.spec.allAssumptions
    examples := change a.examples b.examples
    mode := differing a.spec.mode b.spec.mode
    preservationStatement := differing a.spec.preservationStatement b.spec.preservationStatement
    observationScope := differing a.spec.observationScope b.spec.observationScope
    affected := b.spec.propositions.filter fun e =>
      a.spec.propositions.contains e && propImpact limit po a pn b e == .possiblyAffected
    unconfirmed := b.spec.propositions.filter fun e =>
      a.spec.propositions.contains e && propImpact limit po a pn b e == .unconfirmed }

/-- **どの一覧にも挙がらない命題は、変わっておらず、同じものに依っている**: 両方の
集合にあり、文も、明示された前提も、推移的な依存も同じである。 -/
theorem unlisted_unaffected (limit : Nat) (po : Project) (a : Artifact) (pn : Project)
    (b : Artifact) (e : PropSpec) (he : e ∈ b.spec.propositions)
    (hadd : e ∉ (targetDiff limit po a pn b).added)
    (hch : e ∉ (targetDiff limit po a pn b).changed)
    (haff : e ∉ (targetDiff limit po a pn b).affected)
    (hun : e ∉ (targetDiff limit po a pn b).unconfirmed) :
    e ∈ a.spec.propositions ∧ a.spec.statedFor e = b.spec.statedFor e ∧
    ∃ r, Covers po.deps (roots a.spec e) r ∧ Covers pn.deps (roots a.spec e) r := by
  have hold : e ∈ a.spec.propositions := by
    rcases Repository.new_classified a.spec.propositions b.spec.propositions e he with h | h | h
    · exact h
    · exact absurd h hadd
    · exact absurd h hch
  simp only [targetDiff, List.mem_filter, he, true_and, Bool.and_eq_true, List.contains_iff_mem,
    hold, beq_iff_eq] at haff hun
  have hi : propImpact limit po a pn b e = .unaffected := by
    cases h : propImpact limit po a pn b e
    · rfl
    · exact absurd h haff
    · exact absurd h hun
  unfold propImpact at hi
  by_cases hs : a.spec.statedFor e = b.spec.statedFor e
  · simp only [hs, ite_true] at hi
    exact ⟨hold, hs, (unaffected_same_dependencies _ _ _ _ _ hi).2⟩
  · simp [hs] at hi

/-- 消えた要件は、すべて一覧に挙がる。黙って落とされるものは無い。 -/
theorem removed_listed (limit : Nat) (po : Project) (a : Artifact) (pn : Project)
    (b : Artifact) (e : PropSpec) (he : e ∈ a.spec.propositions) :
    (∃ n ∈ b.spec.propositions, n.key = e.key) ∨ e ∈ (targetDiff limit po a pn b).removed :=
  Repository.old_classified _ _ e he

/-! ### The two sets -/

structure Diff where
  /-- Final tables that have requirements only in the new set. -/
  targetsAdded : List String
  /-- Final tables that have requirements only in the old set. -/
  targetsRemoved : List String
  /-- Final tables with more than one requirement artifact in one of the sets: **not
  compared**, because which artifact to compare is not determined. -/
  ambiguousTargets : List String
  targets : List TargetDiff
  /-- Requirements that are not about a final table. A changed one is in both lists. -/
  general : Change GeneralItem
  /-- Unchanged general requirements below which something differs. -/
  generalAffected : List GeneralItem
  /-- Unchanged general requirements whose dependencies cannot be compared. -/
  generalUnconfirmed : List GeneralItem
  /-- Goals of the outline. A changed one is in both lists. -/
  goals : Change Purpose := ⟨[], []⟩
  /-- Described verification targets. A changed one is in both lists. -/
  targetInfos : Change TargetInfo := ⟨[], []⟩
  deriving DecidableEq, Repr

def generalImpact (limit : Nat) (old new : Project) (g : GeneralItem) : Impact :=
  impact limit old new g.statements g.statements

/-- **Comparison of two given sets of requirement artifacts.** -/
def diff (limit : Nat) (old new : Project) : Diff :=
  { targetsAdded :=
      (new.artifacts.filter fun b => (artifactsOf old b.spec.target).isEmpty).map (·.spec.target)
    targetsRemoved :=
      (old.artifacts.filter fun a => (artifactsOf new a.spec.target).isEmpty).map (·.spec.target)
    ambiguousTargets := duplicateTargets old ++ duplicateTargets new
    targets := new.artifacts.filterMap fun b =>
      match uniqueArtifact old b.spec.target, uniqueArtifact new b.spec.target with
      | some a, some b' => some (targetDiff limit old a new b')
      | _, _ => none
    general := change old.general new.general
    generalAffected := new.general.filter fun g =>
      old.general.contains g && generalImpact limit old new g == .possiblyAffected
    generalUnconfirmed := new.general.filter fun g =>
      old.general.contains g && generalImpact limit old new g == .unconfirmed
    goals := change old.goals new.goals
    targetInfos := change old.targets new.targets }

/-! ### What changed of a listed requirement

A requirement of the new set and one of the old set with the same `key` are one
requirement that changed, **if each set has exactly one with that key**; otherwise they
stay listed as added and removed, and nothing is paired by taking the first match. What
differs is named by kind, so that a change of wording is told from a change of the
statements. A change of the statements is a change of what is written; whether the
meaning changed is not decided here. -/

inductive ItemChange where
  | title
  | category
  /-- Purpose or subject. -/
  | texts
  | attributes
  /-- Remarks: scope, what is not guaranteed, trust boundaries, ... -/
  | notes
  /-- Titles and explanations of the guarantees. -/
  | guarantees
  /-- Which statements it has, by content identity — one was added, removed or changed —
  or which statement states which guarantee. -/
  | statements
  deriving DecidableEq, Repr

def itemChanges (o n : GeneralItem) : List ItemChange :=
  (if o.title = n.title then [] else [.title]) ++
  (if o.category = n.category then [] else [.category]) ++
  (if o.purpose = n.purpose ∧ o.subject = n.subject then [] else [.texts]) ++
  (if o.attributes = n.attributes then [] else [.attributes]) ++
  (if o.notes = n.notes then [] else [.notes]) ++
  (if o.parts.map (fun p => (p.title, p.about)) = n.parts.map (fun p => (p.title, p.about))
    then [] else [.guarantees]) ++
  (if o.statements = n.statements ∧ o.parts.map (·.statements) = n.parts.map (·.statements)
    then [] else [.statements])

theorem parts_eq : ∀ (a b : List Part),
    a.map (fun p => (p.title, p.about)) = b.map (fun p => (p.title, p.about)) →
    a.map (·.statements) = b.map (·.statements) → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, h' => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h h'
    have := parts_eq a b h.2 h'.2
    cases x; cases y
    simp_all

/-- **Nothing named means nothing differs**: two requirements with the same key and no
kind of change are the same. -/
theorem itemChanges_nil (o n : GeneralItem) (hk : o.key = n.key) (h : itemChanges o n = []) :
    o = n := by
  simp only [itemChanges, List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false,
    Decidable.not_not] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have hp := parts_eq _ _ h6 h7.2
  simp only [GeneralItem.key, Prod.mk.injEq] at hk
  cases o; cases n
  simp_all

structure ItemDelta where
  added : List GeneralItem
  removed : List GeneralItem
  /-- Old, new, and what differs. -/
  changed : List (GeneralItem × GeneralItem × List ItemChange)
  deriving DecidableEq, Repr

/-- The requirement of the other list with the same key, if both lists have exactly one. -/
def counterpart (own other : List GeneralItem) (g : GeneralItem) : Option GeneralItem :=
  match other.filter (·.key == g.key), own.filter (·.key == g.key) with
  | [x], [_] => some x
  | _, _ => none

def itemDelta (c : Change GeneralItem) : ItemDelta :=
  { added := c.added.filter fun n => (counterpart c.added c.removed n).isNone
    removed := c.removed.filter fun o => (counterpart c.removed c.added o).isNone
    changed := c.added.filterMap fun n =>
      (counterpart c.added c.removed n).map fun o => (o, n, itemChanges o n) }

/-- **Every listed requirement of the comparison stays listed**: as added, or as the new
side of a changed one — and a changed one is paired with a requirement of the old set
that has the same key. -/
theorem itemDelta_covers (c : Change GeneralItem) (n : GeneralItem) (hn : n ∈ c.added) :
    n ∈ (itemDelta c).added ∨
    ∃ o ∈ c.removed, o.key = n.key ∧ (o, n, itemChanges o n) ∈ (itemDelta c).changed := by
  cases h : counterpart c.added c.removed n with
  | none => exact Or.inl (List.mem_filter.2 ⟨hn, by simp [h]⟩)
  | some o =>
    refine Or.inr ⟨o, ?_, ?_, List.mem_filterMap.2 ⟨n, hn, by simp [h]⟩⟩
    all_goals
      unfold counterpart at h
      split at h
      · rename_i x _ hx _
        cases h
        have : o ∈ c.removed.filter (·.key == n.key) := by rw [hx]; simp
        simp only [List.mem_filter, beq_iff_eq] at this
        first | exact this.1 | exact this.2
      · cases h

/-- **新しい集合の最終テーブルは、すべて扱われる**: 新規である、古い集合のただ 1 つの
成果物と比較される、曖昧なものとして一覧に挙がる、のいずれかである。位置や先頭一致で
対応づけることはない。 -/
theorem diff_covers_new (limit : Nat) (old new : Project) (b : Artifact)
    (hb : b ∈ new.artifacts) :
    b.spec.target ∈ (diff limit old new).targetsAdded ∨
    b.spec.target ∈ (diff limit old new).ambiguousTargets ∨
    ∃ a, uniqueArtifact old b.spec.target = some a ∧
      targetDiff limit old a new b ∈ (diff limit old new).targets := by
  have hbn : b ∈ artifactsOf new b.spec.target := by simp [artifactsOf, hb]
  cases ho : artifactsOf old b.spec.target with
  | nil =>
    refine Or.inl ?_
    simp only [diff, List.mem_map, List.mem_filter]
    exact ⟨b, ⟨hb, by simp [ho]⟩, rfl⟩
  | cons a rest =>
    have hao : a ∈ artifactsOf old b.spec.target := by simp [ho]
    simp only [artifactsOf, List.mem_filter, beq_iff_eq] at hao
    cases rest with
    | cons a' rest' =>
      refine Or.inr (Or.inl ?_)
      simp only [diff, duplicateTargets, List.mem_append, List.mem_filter, List.mem_map,
        decide_eq_true_eq]
      exact Or.inl ⟨⟨a, hao.1, hao.2⟩, by simp [ho]⟩
    | nil =>
      cases hn : artifactsOf new b.spec.target with
      | nil => rw [hn] at hbn; cases hbn
      | cons b' rest =>
        cases rest with
        | cons b'' rest' =>
          refine Or.inr (Or.inl ?_)
          simp only [diff, duplicateTargets, List.mem_append, List.mem_filter, List.mem_map,
            decide_eq_true_eq]
          exact Or.inr ⟨⟨b, hb, rfl⟩, by simp [hn]⟩
        | nil =>
          have hbb : b' = b := by
            rw [hn] at hbn
            exact (List.mem_singleton.1 hbn).symm
          subst hbb
          refine Or.inr (Or.inr ⟨a, by simp [uniqueArtifact, ho], ?_⟩)
          simp only [diff, List.mem_filterMap]
          exact ⟨b', hb, by simp [uniqueArtifact, ho, hn]⟩

/-- 古い集合にあって、新しい集合では要件が無くなった最終テーブルは、すべて一覧に挙がる。 -/
theorem diff_covers_removed (limit : Nat) (old new : Project) (a : Artifact)
    (ha : a ∈ old.artifacts) (h : artifactsOf new a.spec.target = []) :
    a.spec.target ∈ (diff limit old new).targetsRemoved := by
  simp only [diff, List.mem_map, List.mem_filter]
  exact ⟨a, ⟨ha, by simp [h]⟩, rfl⟩

/-- **General requirements are compared too**: one that is in neither list of the change
nor affected nor unconfirmed is in both sets, word for word, with — transitively — the
same dependencies of its statements. -/
theorem general_unlisted_unaffected (limit : Nat) (old new : Project) (g : GeneralItem)
    (hg : g ∈ new.general) (hadd : g ∉ (diff limit old new).general.added)
    (haff : g ∉ (diff limit old new).generalAffected)
    (hun : g ∉ (diff limit old new).generalUnconfirmed) :
    g ∈ old.general ∧ ∃ r, Covers old.deps g.statements r ∧ Covers new.deps g.statements r := by
  have hold : g ∈ old.general := by
    simp only [diff, mem_change_added, hg, true_and, Decidable.not_not] at hadd
    exact hadd
  simp only [diff, List.mem_filter, hg, true_and, Bool.and_eq_true, List.contains_iff_mem,
    hold, beq_iff_eq] at haff hun
  have hi : generalImpact limit old new g = .unaffected := by
    cases h : generalImpact limit old new g
    · rfl
    · exact absurd h haff
    · exact absurd h hun
  exact ⟨hold, (unaffected_same_dependencies _ _ _ _ _ hi).2⟩

/-! ## The catalog -/

structure Catalog where
  pages : List Page
  general : List GeneralPage
  /-- Final tables with more than one requirement artifact: shown as a warning. -/
  duplicateTargets : List String
  /-- The comparison — only if a second set of requirement artifacts was named. -/
  diff : Option Diff
  deriving DecidableEq, Repr

/-- **The requirement catalog of a project.** `reports`: the stored verification reports
that were given, possibly none. `impl`: the identity of the present implementation of a
final table, if the catalog is generated for one. `baseline`: a second set of
requirement artifacts to compare with, if one was named. `limit`: the bound of the
dependency traversal of the comparison. -/
def catalog (limit : Nat) (p : Project) (reports : List Report)
    (impl : String → Option ImplIdentity) (baseline : Option Project) : Catalog :=
  { pages := p.artifacts.map (page limit p reports impl)
    general := p.general.map fun g => ⟨g, g.statements.map (statementView limit p)⟩
    duplicateTargets := duplicateTargets p
    diff := baseline.map fun old => diff limit old p }

/-- **The catalog needs no proof and no implementation**: what it shows of the
requirements depends neither on verification reports nor on an implementation, and
without reports every result is "not performed". -/
theorem catalog_without_results (limit : Nat) (p : Project) (reports : List Report)
    (impl : String → Option ImplIdentity) (baseline : Option Project) :
    (catalog limit p reports impl baseline).pages.map (fun x => (x.group, x.view, x.statements)) =
      (catalog limit p [] (fun _ => none) baseline).pages.map
        (fun x => (x.group, x.view, x.statements)) ∧
    ∀ x ∈ (catalog limit p [] impl baseline).pages, x.results = [] := by
  refine ⟨by simp [catalog, page, Function.comp_def], ?_⟩
  simp only [catalog, List.mem_map]
  rintro x ⟨a, _, rfl⟩
  rfl

/-- **Without a second set there is no comparison**; with one, it is the comparison of
exactly the two sets given. -/
theorem catalog_without_baseline (limit : Nat) (p : Project) (reports : List Report)
    (impl : String → Option ImplIdentity) (old : Project) :
    (catalog limit p reports impl none).diff = none ∧
    (catalog limit p reports impl (some old)).diff = some (diff limit old p) ∧
    (catalog limit p reports impl (some old)).pages = (catalog limit p reports impl none).pages :=
  ⟨rfl, rfl, rfl⟩

/-- **Every requirement artifact has its page, and the page identifies it**: it carries
the artifact in full, so no two artifacts share a page — also when two artifacts name
the same final table. -/
theorem page_of_artifact (limit : Nat) (p : Project) (reports : List Report)
    (impl : String → Option ImplIdentity) (baseline : Option Project) (a : Artifact)
    (ha : a ∈ p.artifacts) :
    ∃ x ∈ (catalog limit p reports impl baseline).pages,
      x.view.spec = a.spec ∧ x.view.examples = a.examples ∧ x.group = a.group ∧
      x.results = resultsOf a (impl a.spec.target) reports := by
  simp only [catalog, List.mem_map]
  exact ⟨_, ⟨a, ha, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- Every Lean text of an artifact is on its page. -/
theorem statement_on_page (limit : Nat) (p : Project) (reports : List Report)
    (impl : String → Option ImplIdentity) (a : Artifact) (d : Digest)
    (hd : d ∈ statementDigests a) :
    statementView limit p d ∈ (page limit p reports impl a).statements := by
  simp only [page, List.mem_map]
  exact ⟨d, hd, rfl⟩

/-! ### Lists over the whole project -/

/-- All requirements: final table, feature, and the proposition as shown. -/
def Catalog.propositions (c : Catalog) : List (String × String × PropView) :=
  c.pages.flatMap fun x => x.view.propositions.map fun v => (x.view.spec.target, x.group, v)

def Catalog.assumptions (c : Catalog) : List (String × (String × Digest)) :=
  c.pages.flatMap fun x => x.view.assumptions.map fun v => (x.view.spec.target, v)

/-- Definitions, each with the final table whose requirement depends on it, directly or
transitively — as far as the dependencies can be determined. -/
def Catalog.definitions (c : Catalog) : List (Digest × String) :=
  c.pages.flatMap fun x => x.statements.flatMap fun s =>
    ((s.closure.getD []).flatMap (·.2)).map fun d => (d, x.view.spec.target)

/-- Which statement depends on which entry. -/
def Catalog.dependencies (c : Catalog) : List (String × Digest × Digest) :=
  c.pages.flatMap fun x => x.statements.flatMap fun s =>
    (s.dependencies.getD []).map fun d => (x.view.spec.target, s.digest, d)

/-- Postconditions without a covering success obligation. -/
def Catalog.notGuaranteed (c : Catalog) : List (String × NotGuaranteed) :=
  c.pages.flatMap fun x => x.view.notGuaranteed.map fun n => (x.view.spec.target, n)

/-- Proof status of every proposition: what each report concludes, with the relation of
the report; empty: not performed. -/
def Catalog.proofStatus (c : Catalog) :
    List (String × (String × ObligationKind) × List (Relation × Conclusion)) :=
  c.pages.flatMap fun x => x.view.propositions.map fun v =>
    (x.view.spec.target, v.key, conclusions x.results v.key)

/-- Data checks of every stated assumption, each with snapshot, execution context and
the relation of its report; empty: not performed. -/
def Catalog.checkStatus (c : Catalog) : List (String × (String × Digest) × List ShownCheck) :=
  c.pages.flatMap fun x => x.view.assumptions.map fun v =>
    (x.view.spec.target, v, checks x.results v)

/-- **The lists are complete**: every proposition, every stated assumption and every
missing success guarantee of every artifact of the project is in them. -/
theorem lists_complete (limit : Nat) (p : Project) (reports : List Report)
    (impl : String → Option ImplIdentity) (baseline : Option Project) (a : Artifact)
    (ha : a ∈ p.artifacts) :
    (∀ e ∈ a.spec.propositions,
      (a.spec.target, a.group, propView a.spec a.examples e) ∈
        (catalog limit p reports impl baseline).propositions) ∧
    (∀ x ∈ a.spec.allAssumptions,
      (a.spec.target, x) ∈ (catalog limit p reports impl baseline).assumptions) ∧
    (∀ n ∈ Review.notGuaranteed a.spec,
      (a.spec.target, n) ∈ (catalog limit p reports impl baseline).notGuaranteed) := by
  refine ⟨fun e he => ?_, fun x hx => ?_, fun n hn => ?_⟩
  · simp only [Catalog.propositions, catalog, List.mem_flatMap, List.mem_map]
    exact ⟨_, ⟨a, ha, rfl⟩, _, List.mem_map.2 ⟨e, he, rfl⟩, rfl⟩
  · simp only [Catalog.assumptions, catalog, List.mem_flatMap, List.mem_map]
    exact ⟨_, ⟨a, ha, rfl⟩, x, hx, rfl⟩
  · simp only [Catalog.notGuaranteed, catalog, List.mem_flatMap, List.mem_map]
    exact ⟨_, ⟨a, ha, rfl⟩, n, hn, rfl⟩

/-- **A definition is listed whenever a statement of the project depends on it**, at any
depth, provided the dependencies of that statement can be determined; if they cannot,
the statement is shown with `closure = none`. -/
theorem definition_listed (limit : Nat) (p : Project) (reports : List Report)
    (impl : String → Option ImplIdentity) (baseline : Option Project) (a : Artifact)
    (ha : a ∈ p.artifacts) (d : Digest) (hd : d ∈ statementDigests a)
    (r : List (Digest × List Digest)) (hr : reach p.deps limit [d] [] = some r)
    (e : Digest × List Digest) (he : e ∈ r) (y : Digest) (hy : y ∈ e.2) :
    (y, a.spec.target) ∈ (catalog limit p reports impl baseline).definitions := by
  simp only [Catalog.definitions, catalog, List.mem_flatMap, List.mem_map]
  refine ⟨_, ⟨a, ha, rfl⟩, statementView limit p d, List.mem_map.2 ⟨d, hd, rfl⟩, y, ?_, rfl⟩
  exact ⟨e, by simpa [statementView, hr] using he, hy⟩

end Flowtract.Catalog
