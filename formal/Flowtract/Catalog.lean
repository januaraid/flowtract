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
(`catalog_without_baseline`). Compared are, per final table (`TargetDiff`):

* the propositions: added, changed, removed;
* the stated assumptions, the definitions, the mode, the preservation statement and the
  observation scope;
* the formalization record: the natural-language source text, its clauses, the links
  between clauses and propositions or assumptions, the exclusions with their reasons,
  the questions with their state, the positive and negative examples
  (`record_unlisted_same`);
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
  /-- Empty: verification not performed. -/
  results : List ShownResult
  deriving DecidableEq, Repr

def page (p : Project) (reports : List Report) (impl : String → Option ImplIdentity)
    (a : Artifact) : Page :=
  { group := a.group
    view := canonicalOf a.spec a.record
    statements := (statementDigests a).map (statementView p)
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

/-! ### Dependencies, transitively -/

/-- Everything reachable from `work` along the dependencies, each entry with its
dependencies. `none`: the dependencies of something reachable are **not available**, or
the bound was reached (which also covers cyclic input). -/
def reach (deps : Digest → Option (List Digest)) :
    Nat → List Digest → List (Digest × List Digest) → Option (List (Digest × List Digest))
  | _, [], acc => some acc
  | 0, _ :: _, _ => none
  | n + 1, d :: rest, acc =>
    if acc.any (fun x => decide (x.1 = d)) then reach deps n rest acc
    else
      match deps d with
      | none => none
      | some ds => reach deps n (ds ++ rest) (acc ++ [(d, ds)])

theorem reach_spec (deps : Digest → Option (List Digest)) :
    ∀ (n : Nat) (work : List Digest) (acc r : List (Digest × List Digest)),
      reach deps n work acc = some r →
      (∀ x ∈ acc, x ∈ r) ∧ (∀ w ∈ work, ∃ z ∈ r, z.1 = w) ∧
      ((∀ x ∈ acc, deps x.1 = some x.2) → ∀ x ∈ r, deps x.1 = some x.2) ∧
      ((∀ x ∈ acc, ∀ y ∈ x.2, y ∈ work ∨ ∃ z ∈ acc, z.1 = y) →
        ∀ x ∈ r, ∀ y ∈ x.2, ∃ z ∈ r, z.1 = y) := by
  intro n
  induction n with
  | zero =>
    intro work acc r h
    cases work with
    | nil =>
      simp only [reach, Option.some.injEq] at h
      subst h
      exact ⟨fun _ hx => hx, by simp, fun h => h, fun h x hx y hy => by simpa using h x hx y hy⟩
    | cons d rest => simp [reach] at h
  | succ n ih =>
    intro work acc r h
    cases work with
    | nil =>
      simp only [reach, Option.some.injEq] at h
      subst h
      exact ⟨fun _ hx => hx, by simp, fun h => h, fun h x hx y hy => by simpa using h x hx y hy⟩
    | cons d rest =>
      simp only [reach] at h
      by_cases hv : acc.any (fun x => decide (x.1 = d)) = true
      · simp only [hv, ite_true] at h
        obtain ⟨hA, hB, hC, hD⟩ := ih rest acc r h
        obtain ⟨v, hvm, hvd⟩ : ∃ v ∈ acc, v.1 = d := by simpa using hv
        refine ⟨hA, fun w hw => ?_, hC, fun hcl => hD fun x hx y hy => ?_⟩
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact ⟨v, hA v hvm, hvd⟩
          · exact hB w hw
        · rcases hcl x hx y hy with hw | hz
          · rcases List.mem_cons.1 hw with rfl | hw
            · exact Or.inr ⟨v, hvm, hvd⟩
            · exact Or.inl hw
          · exact Or.inr hz
      · simp only [hv, Bool.false_eq_true, ite_false] at h
        cases hd : deps d with
        | none => simp [hd] at h
        | some ds =>
          simp only [hd] at h
          obtain ⟨hA, hB, hC, hD⟩ := ih (ds ++ rest) (acc ++ [(d, ds)]) r h
          refine ⟨fun x hx => hA x (List.mem_append_left _ hx), fun w hw => ?_,
            fun hs => hC fun x hx => ?_, fun hcl => hD fun x hx y hy => ?_⟩
          · rcases List.mem_cons.1 hw with rfl | hw
            · exact ⟨(w, ds), hA _ (by simp), rfl⟩
            · exact hB w (List.mem_append_right _ hw)
          · rcases List.mem_append.1 hx with hx | hx
            · exact hs x hx
            · simp only [List.mem_singleton] at hx
              subst hx
              exact hd
          · rcases List.mem_append.1 hx with hx | hx
            · rcases hcl x hx y hy with hw | ⟨z, hz, hzy⟩
              · rcases List.mem_cons.1 hw with rfl | hw
                · exact Or.inr ⟨(y, ds), by simp, rfl⟩
                · exact Or.inl (List.mem_append_right _ hw)
              · exact Or.inr ⟨z, List.mem_append_left _ hz, hzy⟩
            · simp only [List.mem_singleton] at hx
              subst hx
              exact Or.inl (List.mem_append_left _ hy)

/-- What `reach` gives is the dependency graph below the roots: it contains the roots,
every entry carries its dependencies, and it is closed under dependencies. -/
structure Covers (deps : Digest → Option (List Digest)) (roots : List Digest)
    (r : List (Digest × List Digest)) : Prop where
  roots : ∀ w ∈ roots, ∃ z ∈ r, z.1 = w
  edges : ∀ x ∈ r, deps x.1 = some x.2
  closed : ∀ x ∈ r, ∀ y ∈ x.2, ∃ z ∈ r, z.1 = y

theorem reach_covers (deps : Digest → Option (List Digest)) (n : Nat) (roots : List Digest)
    (r : List (Digest × List Digest)) (h : reach deps n roots [] = some r) :
    Covers deps roots r := by
  obtain ⟨_, hB, hC, hD⟩ := reach_spec deps n roots [] r h
  exact ⟨hB, hC (by simp), hD (by simp)⟩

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
  /-- Definitions of the record. -/
  definitions : Change Digest
  /-- The natural-language source text, old and new, if it differs. -/
  source : Option (String × String)
  clauses : Change Clause
  /-- Which clause is formalized by which proposition or assumption. -/
  links : Change Link
  /-- Exclusions with their reasons: a changed reason is a removed and an added one. -/
  exclusions : Change Exclusion
  /-- Questions with their state: a decided question is a removed and an added one. -/
  questions : Change Question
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
    definitions := change a.record.definitions b.record.definitions
    source := differing a.record.source b.record.source
    clauses := change a.record.clauses b.record.clauses
    links := change a.record.links b.record.links
    exclusions := change a.record.exclusions b.record.exclusions
    questions := change a.record.questions b.record.questions
    examples := change a.record.examples b.record.examples
    mode := differing a.spec.mode b.spec.mode
    preservationStatement := differing a.spec.preservationStatement b.spec.preservationStatement
    observationScope := differing a.spec.observationScope b.spec.observationScope
    affected := b.spec.propositions.filter fun e =>
      a.spec.propositions.contains e && propImpact limit po a pn b e == .possiblyAffected
    unconfirmed := b.spec.propositions.filter fun e =>
      a.spec.propositions.contains e && propImpact limit po a pn b e == .unconfirmed }

/-- **A proposition that is in no list is unchanged and rests on the same things**: it
is in both sets with the same statement, the same stated assumptions and — transitively
— the same dependencies. -/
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

/-- Every requirement that disappeared is listed: nothing is dropped silently. -/
theorem removed_listed (limit : Nat) (po : Project) (a : Artifact) (pn : Project)
    (b : Artifact) (e : PropSpec) (he : e ∈ a.spec.propositions) :
    (∃ n ∈ b.spec.propositions, n.key = e.key) ∨ e ∈ (targetDiff limit po a pn b).removed :=
  Repository.old_classified _ _ e he

/-- **The record is compared in full**: with nothing listed for the record, the two
records have the same source text and the same clauses, links, exclusions, questions,
examples and definitions. -/
theorem record_unlisted_same (limit : Nat) (po : Project) (a : Artifact) (pn : Project)
    (b : Artifact) (hs : (targetDiff limit po a pn b).source = none)
    (h1 : (targetDiff limit po a pn b).clauses = ⟨[], []⟩)
    (h2 : (targetDiff limit po a pn b).links = ⟨[], []⟩)
    (h3 : (targetDiff limit po a pn b).exclusions = ⟨[], []⟩)
    (h4 : (targetDiff limit po a pn b).questions = ⟨[], []⟩)
    (h5 : (targetDiff limit po a pn b).examples = ⟨[], []⟩)
    (h6 : (targetDiff limit po a pn b).definitions = ⟨[], []⟩) :
    a.record.source = b.record.source ∧
    (∀ x, x ∈ a.record.clauses ↔ x ∈ b.record.clauses) ∧
    (∀ x, x ∈ a.record.links ↔ x ∈ b.record.links) ∧
    (∀ x, x ∈ a.record.exclusions ↔ x ∈ b.record.exclusions) ∧
    (∀ x, x ∈ a.record.questions ↔ x ∈ b.record.questions) ∧
    (∀ x, x ∈ a.record.examples ↔ x ∈ b.record.examples) ∧
    (∀ x, x ∈ a.record.definitions ↔ x ∈ b.record.definitions) := by
  have key : ∀ {α : Type} [DecidableEq α] (old new : List α),
      change old new = ⟨[], []⟩ → ∀ x, x ∈ old ↔ x ∈ new := by
    intro α _ old new h
    exact (change_empty_iff old new).1 ⟨congrArg Change.added h, congrArg Change.removed h⟩
  exact ⟨(differing_none_iff _ _).1 hs, key _ _ h1, key _ _ h2, key _ _ h3, key _ _ h4,
    key _ _ h5, key _ _ h6⟩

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
      old.general.contains g && generalImpact limit old new g == .unconfirmed }

/-- **Every final table of the new set is accounted for**: new, compared with the one
artifact of the old set, or listed as ambiguous. Nothing is paired by position or by
taking the first match. -/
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

/-- Every final table of the old set that has no requirements any more is listed. -/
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
  { pages := p.artifacts.map (page p reports impl)
    general := p.general.map fun g => ⟨g, g.statements.map (statementView p)⟩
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
      x.view.spec = a.spec ∧ x.view.record = a.record ∧ x.group = a.group ∧
      x.results = resultsOf a (impl a.spec.target) reports := by
  simp only [catalog, List.mem_map]
  exact ⟨_, ⟨a, ha, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- Every Lean text of an artifact is on its page. -/
theorem statement_on_page (p : Project) (reports : List Report)
    (impl : String → Option ImplIdentity) (a : Artifact) (d : Digest)
    (hd : d ∈ statementDigests a) :
    statementView p d ∈ (page p reports impl a).statements := by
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

/-- Questions that are not decided: a warning. -/
def Catalog.openQuestions (c : Catalog) : List (String × Question) :=
  c.pages.flatMap fun x =>
    (Authoring.openQuestions x.view.record).map fun q => (x.view.spec.target, q)

/-- Excluded clauses with their reasons, and postconditions without a covering success
obligation. -/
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
    (x.view.spec.target, v.assumption, checks x.results v.assumption)

/-- **The lists are complete**: every proposition, every stated assumption, every
undecided question and every exclusion of every artifact of the project is in them. -/
theorem lists_complete (limit : Nat) (p : Project) (reports : List Report)
    (impl : String → Option ImplIdentity) (baseline : Option Project) (a : Artifact)
    (ha : a ∈ p.artifacts) :
    (∀ e ∈ a.spec.propositions,
      (a.spec.target, a.group, propView a.spec a.record e) ∈
        (catalog limit p reports impl baseline).propositions) ∧
    (∀ x ∈ a.spec.allAssumptions,
      ∃ v, (a.spec.target, v) ∈ (catalog limit p reports impl baseline).assumptions ∧
        v.assumption = x) ∧
    (∀ q ∈ a.record.questions, q.status.closed = false →
      (a.spec.target, q) ∈ (catalog limit p reports impl baseline).openQuestions) ∧
    (∀ n ∈ Review.notGuaranteed a.spec a.record,
      (a.spec.target, n) ∈ (catalog limit p reports impl baseline).notGuaranteed) := by
  refine ⟨fun e he => ?_, fun x hx => ?_, fun q hq ho => ?_, fun n hn => ?_⟩
  · simp only [Catalog.propositions, catalog, List.mem_flatMap, List.mem_map]
    exact ⟨_, ⟨a, ha, rfl⟩, _, List.mem_map.2 ⟨e, he, rfl⟩, rfl⟩
  · refine ⟨⟨x, sourcesOf a.record (.assumption x)⟩, ?_, rfl⟩
    simp only [Catalog.assumptions, catalog, List.mem_flatMap, List.mem_map]
    exact ⟨_, ⟨a, ha, rfl⟩, _, List.mem_map.2 ⟨x, hx, rfl⟩, rfl⟩
  · simp only [Catalog.openQuestions, catalog, List.mem_flatMap, List.mem_map]
    exact ⟨_, ⟨a, ha, rfl⟩, q, (Authoring.mem_openQuestions _ q).2 ⟨hq, ho⟩, rfl⟩
  · simp only [Catalog.notGuaranteed, catalog, List.mem_flatMap, List.mem_map]
    exact ⟨_, ⟨a, ha, rfl⟩, n, hn, rfl⟩

end Flowtract.Catalog
