import Flowtract.Report

/-!
# Flowtract.Catalog — the requirement catalog (the viewer)
(REQ-03, REQ-31, REQ-43, REQ-44)

Usability for people is the job of the viewer. The viewer is a **catalog of all
requirements of a project**, generated as self-contained HTML by the command line
(`Cli.Operation.docs`), comparable to the documentation site of a data build tool: it
needs no server, no AI, no proof and no network, and it is a function of the files it is
given (`catalog`).

It shows formal specifications **mechanically**. It does not translate statements into
natural language, does not explain them and does not judge them; whether a statement
says what the source text means is judged by the people who read the catalog. It has no
approve button and keeps no review state.

## What it is made from

* the **requirement artifacts** of the project (`Artifact`): per final table the
  specification and its formalization record, with the feature they belong to;
* the **Lean library** of the project (`Project.library`, `Project.deps`): for a content
  digest the Lean text as written, its elaborated term, and its dependencies;
* optionally, stored **verification reports** (`Report`) — without them every result is
  shown as "not performed" (`ResultView.notPerformed`), never as passed or failed;
* optionally, a second set of requirement artifacts to compare with (`diff`).

## The mechanical structure of a statement

`ofTm` reads the logical structure off an elaborated term (`Tm`): universal and
existential quantification, implication, conjunction, disjunction, negation,
equivalence, equality and inequality, order relations, conditional expressions,
function application, bound variables with their types, and references to definitions.
Whatever it does not recognize stays in the tree as it is (`Node.app`, `Node.verbatim`):

* **Nothing is hidden and nothing is simplified**: the term is recovered from the
  structure (`toTm_ofTm`), so two different statements never have the same structure
  (`ofTm_injective`).
* `telescope` gives the leading quantified variables with their types, the premises and
  the conclusion; the statement is recovered from them (`close_telescope`).
* Every definition the term refers to is listed (`mem_references`), linked to its entry
  if the library has one and shown as unresolved otherwise.
* If the library has no entry for a statement, its text and structure are shown as
  unavailable; they are not guessed (`statementView_unavailable`).

The structure is what the term **is**, not what it means for the business: that is
written in the source text, shown next to it.

## Comparison of two requirement sets

Flowtract keeps no history. `diff old new` compares two sets of requirement artifacts
that the user names — where the older one comes from (a Git checkout, a copy) is not
Flowtract's concern, and without a second set the catalog shows the current one only
(`catalog_without_baseline`). Per final table it lists added, changed and removed
requirements, changed assumptions, changed definitions, and the **possibly affected**
requirements: unchanged entries whose stated assumptions or whose dependencies changed.
A requirement that is in no list has the same statement, the same stated assumptions and
the same dependencies in both sets (`unlisted_same_basis`).

"Possibly affected" is a statement about dependencies. It is **not** a claim that the
meaning changed, and an unchanged basis is not a proof about an implementation. Proving
that an implementation preserves existing requirements is the job of delta and
equivalence verification (`Flowtract.Gate`, `Flowtract.Inheritance`), with its own
baseline identification and evidence binding; the comparison here feeds a page, not a
gate.
-/

namespace Flowtract.Catalog

open Flowtract Flowtract.Authoring Flowtract.Review

/-! ## Terms and their structure -/

/-- An elaborated Lean term, as far as the catalog reads it. The extractor produces it
from the checked term; what it does not model is kept as text (`other`). -/
inductive Tm where
  | var (name : String)
  /-- A reference to a definition, theorem, type or constructor. -/
  | const (name : String)
  | lit (text : String)
  | sort (text : String)
  | app (f a : Tm)
  | lam (x : String) (ty body : Tm)
  /-- Dependent product; in a proposition: "for all `x : ty`". -/
  | all (x : String) (ty body : Tm)
  /-- Implication between propositions. -/
  | imp (a b : Tm)
  /-- Function type. -/
  | fn (a b : Tm)
  /-- A construct the catalog does not model, as text. -/
  | other (text : String)
  deriving DecidableEq, Repr

inductive RelOp where
  | lt | le | gt | ge
  deriving DecidableEq, Repr

def RelOp.const : RelOp → String
  | .lt => "LT.lt"
  | .le => "LE.le"
  | .gt => "GT.gt"
  | .ge => "GE.ge"

/-- The logical structure of a term. -/
inductive Node where
  | var (name : String)
  | ref (name : String)
  | lit (text : String)
  | sort (text : String)
  | app (f a : Node)
  | lam (x : String) (ty body : Node)
  | all (x : String) (ty body : Node)
  | imp (a b : Node)
  | fn (a b : Node)
  | ex (x : String) (ty body : Node)
  | and (a b : Node)
  | or (a b : Node)
  | not (a : Node)
  | iff (a b : Node)
  | eq (ty a b : Node)
  | ne (ty a b : Node)
  /-- Order relation, with the type and the order instance it is taken in. -/
  | rel (op : RelOp) (ty inst a b : Node)
  /-- Conditional expression: result type, condition, its decision procedure, and the two
  branches. -/
  | ite (ty c inst t e : Node)
  | verbatim (text : String)
  deriving DecidableEq, Repr

/-- The term a structure stands for. -/
def Node.toTm : Node → Tm
  | .var n => .var n
  | .ref n => .const n
  | .lit t => .lit t
  | .sort t => .sort t
  | .app f a => .app f.toTm a.toTm
  | .lam x ty b => .lam x ty.toTm b.toTm
  | .all x ty b => .all x ty.toTm b.toTm
  | .imp a b => .imp a.toTm b.toTm
  | .fn a b => .fn a.toTm b.toTm
  | .ex x ty b => .app (.app (.const "Exists") ty.toTm) (.lam x ty.toTm b.toTm)
  | .and a b => .app (.app (.const "And") a.toTm) b.toTm
  | .or a b => .app (.app (.const "Or") a.toTm) b.toTm
  | .not a => .app (.const "Not") a.toTm
  | .iff a b => .app (.app (.const "Iff") a.toTm) b.toTm
  | .eq ty a b => .app (.app (.app (.const "Eq") ty.toTm) a.toTm) b.toTm
  | .ne ty a b => .app (.app (.app (.const "Ne") ty.toTm) a.toTm) b.toTm
  | .rel op ty i a b =>
    .app (.app (.app (.app (.const op.const) ty.toTm) i.toTm) a.toTm) b.toTm
  | .ite ty c i t e =>
    .app (.app (.app (.app (.app (.const "ite") ty.toTm) c.toTm) i.toTm) t.toTm) e.toTm
  | .verbatim t => .other t

/-- The structure of an application whose parts are already structured: a fully applied
logical constant becomes its own node, everything else stays an application. -/
def mkApp : Node → Node → Node
  | .ref "Not", a => .not a
  | .app (.ref "And") a, b => .and a b
  | .app (.ref "Or") a, b => .or a b
  | .app (.ref "Iff") a, b => .iff a b
  | .app (.ref "Exists") ty, .lam x ty' b =>
    if ty = ty' then .ex x ty b else .app (.app (.ref "Exists") ty) (.lam x ty' b)
  | .app (.app (.ref "Eq") ty) a, b => .eq ty a b
  | .app (.app (.ref "Ne") ty) a, b => .ne ty a b
  | .app (.app (.app (.ref "LT.lt") ty) i) a, b => .rel .lt ty i a b
  | .app (.app (.app (.ref "LE.le") ty) i) a, b => .rel .le ty i a b
  | .app (.app (.app (.ref "GT.gt") ty) i) a, b => .rel .gt ty i a b
  | .app (.app (.app (.ref "GE.ge") ty) i) a, b => .rel .ge ty i a b
  | .app (.app (.app (.app (.ref "ite") ty) c) i) t, e => .ite ty c i t e
  | f, a => .app f a

theorem toTm_mkApp (f a : Node) : (mkApp f a).toTm = .app f.toTm a.toTm := by
  unfold mkApp
  split <;> (try split) <;> simp_all [Node.toTm, RelOp.const]

/-- **The logical structure of a term.** -/
def ofTm : Tm → Node
  | .var n => .var n
  | .const n => .ref n
  | .lit t => .lit t
  | .sort t => .sort t
  | .app f a => mkApp (ofTm f) (ofTm a)
  | .lam x ty b => .lam x (ofTm ty) (ofTm b)
  | .all x ty b => .all x (ofTm ty) (ofTm b)
  | .imp a b => .imp (ofTm a) (ofTm b)
  | .fn a b => .fn (ofTm a) (ofTm b)
  | .other t => .verbatim t

/-- **The structure loses nothing**: the term is recovered from it. -/
theorem toTm_ofTm (t : Tm) : (ofTm t).toTm = t := by
  induction t <;> simp [ofTm, Node.toTm, toTm_mkApp, *]

/-- Different statements are never shown with the same structure. -/
theorem ofTm_injective {t u : Tm} (h : ofTm t = ofTm u) : t = u := by
  rw [← toTm_ofTm t, ← toTm_ofTm u, h]

/-! ### Quantified variables, premises, conclusion -/

inductive Binder where
  /-- A universally quantified variable with its type. -/
  | var (x : String) (ty : Node)
  /-- A premise. -/
  | hyp (a : Node)
  deriving DecidableEq, Repr

/-- The leading quantified variables and premises of a statement, in order, and what
remains: the conclusion. -/
def telescope : Node → List Binder × Node
  | .all x ty b => (.var x ty :: (telescope b).1, (telescope b).2)
  | .imp a b => (.hyp a :: (telescope b).1, (telescope b).2)
  | n => ([], n)

def close (bs : List Binder) (n : Node) : Node :=
  bs.foldr (fun b acc => match b with
    | .var x ty => .all x ty acc
    | .hyp a => .imp a acc) n

/-- Variables, premises and conclusion together are the statement. -/
theorem close_telescope (n : Node) : close (telescope n).1 (telescope n).2 = n := by
  induction n <;> simp_all [telescope, close]

/-- The names a term refers to. -/
def Tm.refs : Tm → List String
  | .const n => [n]
  | .app f a => f.refs ++ a.refs
  | .lam _ ty b => ty.refs ++ b.refs
  | .all _ ty b => ty.refs ++ b.refs
  | .imp a b => a.refs ++ b.refs
  | .fn a b => a.refs ++ b.refs
  | .var _ | .lit _ | .sort _ | .other _ => []

/-! ## What the catalog is made from -/

/-- An entry of the Lean library of the project. -/
structure Entry where
  name : String
  /-- The Lean text as written: the original that is authoritative. -/
  source : String
  /-- Its elaborated term. -/
  term : Tm
  deriving DecidableEq, Repr

/-- The requirement artifact of one final table. -/
structure Artifact where
  spec : SpecIdentity
  record : Formalization
  /-- The feature or subject area it belongs to. -/
  group : String
  deriving DecidableEq, Repr

/-- A requirement that is not about a final table of a pipeline — for example a
requirement on Flowtract itself, established by theorems of its own specification. -/
structure GeneralItem where
  id : String
  group : String
  /-- The requirement text. -/
  text : String
  /-- The statements that formalize it. -/
  statements : List Digest
  deriving DecidableEq, Repr

structure Project where
  artifacts : List Artifact
  general : List GeneralItem
  /-- The library entry with a given content digest. -/
  library : Digest → Option Entry
  /-- The content digests an entry depends on. -/
  deps : Digest → Option (List Digest)

/-! ## A statement, as shown -/

/-- A reference in a statement: the name, and the library entry it leads to among the
dependencies of the statement — `none`: shown as unresolved. -/
structure RefView where
  name : String
  definition : Option Digest
  deriving DecidableEq, Repr

def resolve (p : Project) (d : Digest) (name : String) : Option Digest :=
  ((p.deps d).getD []).find? fun x => (p.library x).any (·.name == name)

structure StatementView where
  digest : Digest
  /-- The Lean text as written; `none`: not available. -/
  source : Option String
  /-- Its logical structure; `none`: not available. -/
  logic : Option Node
  references : List RefView
  /-- Its dependencies; `none`: not available. -/
  dependencies : Option (List Digest)
  deriving DecidableEq, Repr

def statementView (p : Project) (d : Digest) : StatementView :=
  { digest := d
    source := (p.library d).map (·.source)
    logic := (p.library d).map fun e => ofTm e.term
    references :=
      ((p.library d).map fun e => e.term.refs.map fun n => ⟨n, resolve p d n⟩).getD []
    dependencies := p.deps d }

/-- **A statement is shown as it is**: its text is the library text, and its structure
stands for exactly its term. -/
theorem statementView_faithful (p : Project) (d : Digest) (e : Entry) (h : p.library d = some e) :
    (statementView p d).source = some e.source ∧
    ∃ n, (statementView p d).logic = some n ∧ n.toTm = e.term := by
  simp [statementView, h, toTm_ofTm]

/-- **Nothing is guessed**: without a library entry, text and structure are shown as not
available. -/
theorem statementView_unavailable (p : Project) (d : Digest) (h : p.library d = none) :
    (statementView p d).source = none ∧ (statementView p d).logic = none ∧
    (statementView p d).references = [] := by
  simp [statementView, h]

/-- **Every reference is listed**, resolved or not. -/
theorem mem_references (p : Project) (d : Digest) (e : Entry) (h : p.library d = some e)
    (n : String) (hn : n ∈ e.term.refs) :
    ∃ r ∈ (statementView p d).references, r.name = n := by
  simp only [statementView, h, Option.map_some, Option.getD_some, List.mem_map]
  exact ⟨_, ⟨n, hn, rfl⟩, rfl⟩

/-- A resolved reference leads to a dependency of the statement that has that name. -/
theorem resolve_sound (p : Project) (d : Digest) (n : String) (x : Digest)
    (h : resolve p d n = some x) :
    (∃ ds, p.deps d = some ds ∧ x ∈ ds) ∧ ∃ e, p.library x = some e ∧ e.name = n := by
  unfold resolve at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  constructor
  · cases hd : p.deps d with
    | none => simp [hd] at hm
    | some ds => exact ⟨ds, rfl, by simpa [hd] using hm⟩
  · cases hl : p.library x with
    | none => simp [hl] at hp
    | some e => exact ⟨e, rfl, by simpa [hl] using hp⟩

/-! ## Results, if there are any -/

/-- The verification result shown for a requirement artifact. -/
inductive ResultView where
  /-- No stored report: verification is shown as not performed. -/
  | notPerformed
  /-- The stored report is about another requirement revision: shown as such, not as the
  result of this artifact. -/
  | otherRevision (r : Report)
  | current (r : Report)
  deriving DecidableEq, Repr

def resultView (a : Artifact) : Option Report → ResultView
  | none => .notPerformed
  | some r =>
    if r.target = a.spec.target ∧ r.reqRevision = a.spec.reqRevision then .current r
    else .otherRevision r

/-- What is concluded about a proposition; `none`: not performed. -/
def ResultView.conclusion (v : ResultView) (key : String × ObligationKind) :
    Option Conclusion :=
  match v with
  | .current r => (r.obligations.find? fun o => o.key == key).map (·.conclusion)
  | _ => none

/-- What a data check found about an assumption; `none`: not performed. -/
def ResultView.check (v : ResultView) (a : String × Digest) : Option CheckStatus :=
  match v with
  | .current r => (r.assumptions.find? fun x => x.assumption == a).map (·.status)
  | _ => none

/-- **A result is shown only if it is about this artifact**: its target and its
requirement revision. -/
theorem current_identified (a : Artifact) (o : Option Report) (r : Report)
    (h : resultView a o = .current r) :
    o = some r ∧ r.target = a.spec.target ∧ r.reqRevision = a.spec.reqRevision := by
  cases o with
  | none => simp [resultView] at h
  | some r' =>
    simp only [resultView] at h
    split at h
    · rename_i hc
      cases h
      exact ⟨rfl, hc⟩
    · cases h

/-- Without a current report nothing is shown as proved or confirmed. -/
theorem no_result_without_report (a : Artifact) (o : Option Report)
    (h : ∀ r, resultView a o ≠ .current r) (key : String × ObligationKind)
    (x : String × Digest) :
    (resultView a o).conclusion key = none ∧ (resultView a o).check x = none := by
  cases hv : resultView a o with
  | current r => exact absurd hv (h r)
  | notPerformed => exact ⟨rfl, rfl⟩
  | otherRevision r => exact ⟨rfl, rfl⟩

/-! ## Pages -/

/-- The digests of every Lean text a requirement artifact shows: statements,
assumptions, preservation statement and observation scope, and the definitions of the
record. -/
def statementDigests (a : Artifact) : List Digest :=
  a.spec.propositions.map (·.statement) ++ a.spec.allAssumptions.map (·.2) ++
    a.spec.preservationStatement.toList ++ a.spec.observationScope.toList ++
    a.record.definitions

/-- The page of one requirement artifact. -/
structure Page where
  group : String
  /-- The artifact in full — which also identifies what is under review — and what
  follows from it: source text and clauses, propositions with kind of guarantee,
  assumptions, sources, examples, exclusions with reasons, questions, and what is not
  guaranteed (`Review.Canonical`). -/
  view : Canonical
  statements : List StatementView
  result : ResultView
  deriving DecidableEq, Repr

def page (p : Project) (results : String → Option Report) (a : Artifact) : Page :=
  { group := a.group
    view := canonicalOf a.spec a.record
    statements := (statementDigests a).map (statementView p)
    result := resultView a (results a.spec.target) }

structure GeneralPage where
  item : GeneralItem
  statements : List StatementView
  deriving DecidableEq, Repr

/-! ## Comparison of two requirement sets -/

/-- What a requirement rests on, as far as it can be read off the artifacts: its
statement and its stated assumptions, each with its dependencies. -/
def basis (p : Project) (s : SpecIdentity) (e : PropSpec) :
    List (String × Digest × Option (List Digest)) :=
  (("", e.statement) :: s.statedFor e).map fun x => (x.1, x.2, p.deps x.2)

structure TargetDiff where
  target : String
  added : List PropSpec
  changed : List PropSpec
  removed : List PropSpec
  assumptionsAdded : AssumptionSet
  assumptionsRemoved : AssumptionSet
  /-- Definitions of the record that are new or have a new content. -/
  definitionsAdded : List Digest
  /-- Definitions of the record that are gone or had another content. -/
  definitionsRemoved : List Digest
  /-- Unchanged entries whose basis is not the same: possibly affected. This is a
  statement about dependencies, not about meaning. -/
  affected : List PropSpec
  deriving DecidableEq, Repr

def targetDiff (po : Project) (a : Artifact) (pn : Project) (b : Artifact) : TargetDiff :=
  { target := b.spec.target
    added := Repository.added a.spec.propositions b.spec.propositions
    changed := Repository.changed a.spec.propositions b.spec.propositions
    removed := Repository.removed a.spec.propositions b.spec.propositions
    assumptionsAdded := b.spec.allAssumptions.filter fun x => !a.spec.allAssumptions.contains x
    assumptionsRemoved := a.spec.allAssumptions.filter fun x => !b.spec.allAssumptions.contains x
    definitionsAdded := b.record.definitions.filter fun d => !a.record.definitions.contains d
    definitionsRemoved := a.record.definitions.filter fun d => !b.record.definitions.contains d
    affected := b.spec.propositions.filter fun e =>
      a.spec.propositions.contains e && decide (basis po a.spec e ≠ basis pn b.spec e) }

structure Diff where
  /-- Final tables that have requirements only in the new set. -/
  targetsAdded : List String
  /-- Final tables that have requirements only in the old set. -/
  targetsRemoved : List String
  targets : List TargetDiff
  deriving DecidableEq, Repr

def findTarget (p : Project) (t : String) : Option Artifact :=
  p.artifacts.find? fun a => a.spec.target == t

/-- **Comparison of two given sets of requirement artifacts.** -/
def diff (old new : Project) : Diff :=
  { targetsAdded :=
      (new.artifacts.filter fun b => (findTarget old b.spec.target).isNone).map (·.spec.target)
    targetsRemoved :=
      (old.artifacts.filter fun a => (findTarget new a.spec.target).isNone).map (·.spec.target)
    targets := new.artifacts.filterMap fun b =>
      (findTarget old b.spec.target).map fun a => targetDiff old a new b }

/-- **A requirement that is in no list rests on the same basis in both sets**: the same
statement, the same stated assumptions, and the same dependencies of each. -/
theorem unlisted_same_basis (po : Project) (a : Artifact) (pn : Project) (b : Artifact)
    (e : PropSpec) (he : e ∈ b.spec.propositions)
    (hadd : e ∉ (targetDiff po a pn b).added) (hch : e ∉ (targetDiff po a pn b).changed)
    (haff : e ∉ (targetDiff po a pn b).affected) :
    e ∈ a.spec.propositions ∧ basis po a.spec e = basis pn b.spec e := by
  have hold : e ∈ a.spec.propositions := by
    rcases Repository.new_classified a.spec.propositions b.spec.propositions e he with h | h | h
    · exact h
    · exact absurd h hadd
    · exact absurd h hch
  refine ⟨hold, ?_⟩
  simp only [targetDiff, List.mem_filter, he, true_and, Bool.and_eq_true, List.contains_iff_mem,
    hold, decide_eq_true_eq, ne_eq, Decidable.not_not] at haff
  exact haff

/-- Every requirement that disappeared is listed: nothing is dropped silently. -/
theorem removed_listed (po : Project) (a : Artifact) (pn : Project) (b : Artifact)
    (e : PropSpec) (he : e ∈ a.spec.propositions) :
    (∃ n ∈ b.spec.propositions, n.key = e.key) ∨ e ∈ (targetDiff po a pn b).removed :=
  Repository.old_classified _ _ e he

/-- Every final table of the new set is accounted for: new, or compared. -/
theorem diff_covers_new (old new : Project) (b : Artifact) (hb : b ∈ new.artifacts) :
    b.spec.target ∈ (diff old new).targetsAdded ∨
    ∃ a, findTarget old b.spec.target = some a ∧ targetDiff old a new b ∈ (diff old new).targets := by
  cases h : findTarget old b.spec.target with
  | none =>
    refine Or.inl ?_
    simp only [diff, List.mem_map, List.mem_filter]
    exact ⟨b, ⟨hb, by simp [h]⟩, rfl⟩
  | some a =>
    refine Or.inr ⟨a, rfl, ?_⟩
    simp only [diff, List.mem_filterMap]
    exact ⟨b, hb, by simp [h]⟩

/-- Every final table of the old set that has no requirements any more is listed. -/
theorem diff_covers_removed (old new : Project) (a : Artifact) (ha : a ∈ old.artifacts)
    (h : findTarget new a.spec.target = none) : a.spec.target ∈ (diff old new).targetsRemoved := by
  simp only [diff, List.mem_map, List.mem_filter]
  exact ⟨a, ⟨ha, by simp [h]⟩, rfl⟩

/-! ## The catalog -/

structure Catalog where
  pages : List Page
  general : List GeneralPage
  /-- The comparison — only if a second set of requirement artifacts was named. -/
  diff : Option Diff
  deriving DecidableEq, Repr

/-- **The requirement catalog of a project.** -/
def catalog (p : Project) (results : String → Option Report) (baseline : Option Project) :
    Catalog :=
  { pages := p.artifacts.map (page p results)
    general := p.general.map fun g => ⟨g, g.statements.map (statementView p)⟩
    diff := baseline.map fun old => diff old p }

/-- **The catalog needs no proof**: what it shows of the requirements does not depend on
verification results, and without reports every result is "not performed". -/
theorem catalog_without_results (p : Project) (results : String → Option Report)
    (baseline : Option Project) :
    (catalog p results baseline).pages.map (fun x => (x.group, x.view, x.statements)) =
      (catalog p (fun _ => none) baseline).pages.map (fun x => (x.group, x.view, x.statements)) ∧
    ∀ x ∈ (catalog p (fun _ => none) baseline).pages, x.result = .notPerformed := by
  refine ⟨by simp [catalog, page, Function.comp_def], ?_⟩
  simp only [catalog, List.mem_map]
  rintro x ⟨a, _, rfl⟩
  rfl

/-- **Without a second set there is no comparison**; with one, it is the comparison of
exactly the two sets given. -/
theorem catalog_without_baseline (p : Project) (results : String → Option Report)
    (old : Project) :
    (catalog p results none).diff = none ∧
    (catalog p results (some old)).diff = some (diff old p) ∧
    (catalog p results (some old)).pages = (catalog p results none).pages :=
  ⟨rfl, rfl, rfl⟩

/-- **Every requirement artifact has its page, and the page identifies it**: it carries
the artifact in full, so no two artifacts share a page. -/
theorem page_of_artifact (p : Project) (results : String → Option Report)
    (baseline : Option Project) (a : Artifact) (ha : a ∈ p.artifacts) :
    ∃ x ∈ (catalog p results baseline).pages,
      x.view.spec = a.spec ∧ x.view.record = a.record ∧ x.group = a.group := by
  simp only [catalog, List.mem_map]
  exact ⟨_, ⟨a, ha, rfl⟩, rfl, rfl, rfl⟩

/-- Every Lean text of an artifact is on its page. -/
theorem statement_on_page (p : Project) (results : String → Option Report) (a : Artifact)
    (d : Digest) (hd : d ∈ statementDigests a) :
    statementView p d ∈ (page p results a).statements := by
  simp only [page, List.mem_map]
  exact ⟨d, hd, rfl⟩

/-! ### Lists over the whole project -/

/-- All requirements: final table, feature, and the proposition as shown. -/
def Catalog.propositions (c : Catalog) : List (String × String × PropView) :=
  c.pages.flatMap fun x => x.view.propositions.map fun v => (x.view.spec.target, x.group, v)

def Catalog.assumptions (c : Catalog) : List (String × AssumptionView) :=
  c.pages.flatMap fun x => x.view.assumptions.map fun v => (x.view.spec.target, v)

/-- Definitions, each with the final tables whose requirement shows it. -/
def Catalog.definitions (c : Catalog) : List (Digest × String) :=
  c.pages.flatMap fun x => x.view.record.definitions.map fun d => (d, x.view.spec.target)

/-- Which statement depends on which entry. -/
def Catalog.dependencies (c : Catalog) : List (String × Digest × Digest) :=
  c.pages.flatMap fun x => x.statements.flatMap fun s =>
    (s.dependencies.getD []).map fun d => (x.view.spec.target, s.digest, d)

/-- Questions that are not decided. -/
def Catalog.openQuestions (c : Catalog) : List (String × Question) :=
  c.pages.flatMap fun x =>
    (x.view.record.questions.filter fun q => !q.status.closed).map fun q =>
      (x.view.spec.target, q)

/-- Excluded clauses with their reasons, and postconditions without a covering success
obligation. -/
def Catalog.notGuaranteed (c : Catalog) : List (String × NotGuaranteed) :=
  c.pages.flatMap fun x => x.view.notGuaranteed.map fun n => (x.view.spec.target, n)

/-- Proof status of every proposition; `none`: not performed. -/
def Catalog.proofStatus (c : Catalog) : List (String × (String × ObligationKind) × Option Conclusion) :=
  c.pages.flatMap fun x => x.view.propositions.map fun v =>
    (x.view.spec.target, v.key, x.result.conclusion v.key)

/-- **The lists are complete**: every proposition, every stated assumption, every
undecided question and every exclusion of every artifact of the project is in them. -/
theorem lists_complete (p : Project) (results : String → Option Report)
    (baseline : Option Project) (a : Artifact) (ha : a ∈ p.artifacts) :
    (∀ e ∈ a.spec.propositions,
      (a.spec.target, a.group, propView a.spec a.record e) ∈
        (catalog p results baseline).propositions) ∧
    (∀ x ∈ a.spec.allAssumptions,
      ∃ v, (a.spec.target, v) ∈ (catalog p results baseline).assumptions ∧ v.assumption = x) ∧
    (∀ q ∈ a.record.questions, q.status.closed = false →
      (a.spec.target, q) ∈ (catalog p results baseline).openQuestions) ∧
    (∀ n ∈ Review.notGuaranteed a.spec a.record,
      (a.spec.target, n) ∈ (catalog p results baseline).notGuaranteed) := by
  refine ⟨fun e he => ?_, fun x hx => ?_, fun q hq ho => ?_, fun n hn => ?_⟩
  · simp only [Catalog.propositions, catalog, List.mem_flatMap, List.mem_map]
    exact ⟨_, ⟨a, ha, rfl⟩, _, List.mem_map.2 ⟨e, he, rfl⟩, rfl⟩
  · refine ⟨⟨x, sourcesOf a.record (.assumption x)⟩, ?_, rfl⟩
    simp only [Catalog.assumptions, catalog, List.mem_flatMap, List.mem_map]
    exact ⟨_, ⟨a, ha, rfl⟩, _, List.mem_map.2 ⟨x, hx, rfl⟩, rfl⟩
  · simp only [Catalog.openQuestions, catalog, List.mem_flatMap, List.mem_map, List.mem_filter]
    exact ⟨_, ⟨a, ha, rfl⟩, q, ⟨hq, by simp [ho]⟩, rfl⟩
  · simp only [Catalog.notGuaranteed, catalog, List.mem_flatMap, List.mem_map]
    exact ⟨_, ⟨a, ha, rfl⟩, n, hn, rfl⟩

end Flowtract.Catalog
