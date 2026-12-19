import Flowtract.Report
import Flowtract.RequirementDiff
import Flowtract.Reach
import Flowtract.Term
import Flowtract.Describe

/-!
# Flowtract.Catalog — the requirement catalog (the viewer)

Usability for people is the job of the viewer. The viewer is a **catalog of all
requirements of a project**, generated as self-contained HTML by the command line
(`Cli.Operation.docs`), comparable to the documentation site of a data build tool: it
needs no server, no AI, no proof and no network, and it is a function of the files it is
given (`catalog`).

**The Lean specification is the only source of truth of a requirement.** The catalog
shows it **mechanically**: the Lean text as written, its logical structure, the
documentation comments if there are any, assumptions and conclusion, the kind of
guarantee, the definitions it refers to with their dependencies followed to the end,
proof results if they are given, and the difference to another set of requirements. It does not translate statements into natural language,
does not explain them and does not judge them, and it requires no natural-language text
for a requirement. Reading the catalog is how people find a requirement that is missing
or a proposition that does not say what was intended — and then correct the Lean source.
It has no approve button and keeps no review state.

## What it is made from

* the **requirement artifacts** of the project (`Artifact`): per final table the
  specification, with the feature it belongs to;
* the **Lean library** of the project (`Project.library`, `Project.deps`): for a content
  digest the Lean text as written, its documentation comment if it has one, its
  elaborated term, and its dependencies;
* optionally, given **verification reports** (`Report`) — without them every result is
  shown as "not provided", never as passed or failed;
* optionally, the **identity of the present implementation** of a final table — the
  catalog is generated without one just as well;
* optionally, a second set of requirement artifacts to compare with (`diff`).

## Results are shown with what they are about

Every given report about a final table is shown, none is picked (`report_shown`), and
each with its `Relation`: about this specification text and this implementation
(`current`), about another implementation, about this specification text while no
implementation was named (so the correspondence cannot be confirmed), or about another
specification text. A result is shown as current only if final table, digest of the
specification and implementation identity all agree (`current_identified`); without a
named implementation nothing is (`no_current_without_implementation`). The relation is a
statement about the report as a whole, decided by the identities it records. What a
report says about one proposition is joined to a proposition of the catalog only if the
row has the proposition's key **and** the identity of its statement (`conclusions`), and
it never appears under another relation than that of its report
(`conclusion_from_report`); a row about a different statement under the same key is not
shown as a result of the proposition.

A row is read together with the conditions of its report: the result "proved" of a row
says that the checkers accepted a proof of the generated goal, while the report as a
whole may still not be established (for instance because the evidence does not belong to
the run). The catalog does not recompute a report; a given report is untrusted input, and
that it was produced by Flowtract from the present inputs is not checked here.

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
* the stated assumptions and the definitions (`change_empty_iff`);
* the conditions stated in words without a formal proposition: added, removed
  (`unformalized_change_listed`);
* the unchanged propositions below which something differs — **transitively**: `reach`
  follows the dependencies of the statement and of its stated assumptions to the end
  (`unlisted_unaffected`, `Covers`);

and the requirements that are not about a final table (`Diff.general`,
`general_unlisted_unaffected`). Of a listed requirement that changed, the conditions
that were added, removed or changed are named one by one, with or without a formal
proposition, matched by their title only (`conditionDelta`, `conditionDelta_covers`,
`conditionDelta_sound`).

Three rules keep the comparison from saying more than it knows:

* **Unavailable is not unchanged.** If the dependencies of something reachable are not
  available in one of the sets, the proposition is listed as `unconfirmed`, not as
  unaffected (`impact_unconfirmed`).
* **Nothing is paired by taking the first match.** A final table with more than one
  requirement artifact in a set is listed as ambiguous and not compared
  (`diff_covers_new`, `uniqueArtifact_sound`); a name in a statement that several
  dependencies carry is shown with all of them (`resolve_sound`).
* **"Possibly affected" is a statement about dependencies.** It is not a claim that the
  meaning changed, and "unaffected" is not a proof that it did not.
-/

namespace Flowtract.Catalog

open Flowtract Flowtract.Review Flowtract.Reach

/-! ## What the catalog is made from -/

/-- What kind of declaration an entry is.

意味: Lean ライブラリの項目（宣言）の種類。定理、定義、帰納型、構造体、構成子、公理などのどれであるかを表す。

例: 証明つきの命題なら `thm`、関数や述語の定義なら `defn`。 -/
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

/-- An entry of the Lean library of the project: one declaration.

意味: プロジェクトの Lean ライブラリに書かれた宣言 1 件。名前、種類、書かれたままの原文、説明コメント、型、本体などを持ち、カタログが要件の文や定義を表示するときの元になる。

例: 定理 `sales_total_nonneg`（種類は定理、原文と説明コメントつき）の 1 件。 -/
structure Entry where
  /-- 意味: 宣言の名前。

  例: `Sales.totalAmount`。 -/
  name : String
  /-- 意味: 宣言の種類（定理、定義、帰納型など）。 -/
  kind : DeclKind
  /-- The Lean text as written: the original that is authoritative. `none`: not
  available.

  意味: 書かれたままの Lean の原文。これが正本である。入手できないときは「無し」。 -/
  source : Option String
  /-- Its documentation comment, if the author wrote one.

  意味: 作成者が書いた説明コメント。書かれていなければ「無し」。 -/
  doc : Option String
  /-- Its elaborated type: the statement of a theorem, the signature of a definition.

  意味: 宣言の型。定理ならその文（主張の内容）、定義ならその引数と結果の形。 -/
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
a theorem.

意味: その項目が何を意味するかを表す式。本体があれば本体（定義の中身）、無ければ型（定理の文）。

例: 定義 `totalAmount` なら計算式の本体、定理なら主張している文。 -/
def Entry.term (e : Entry) : Tm := e.value.getD e.type

/-- Every name the entry refers to: in its type, in its body, and its members.

意味: その項目が参照する名前のすべて。型に現れる名前、本体に現れる名前、所属する構成要素（帰納型の構成子）の名前を合わせたもの。

例: 文の中で `totalAmount` と `Order` を使う定理なら、その 2 つの名前を含む一覧。 -/
def Entry.refs (e : Entry) : List String :=
  e.type.refs ++ ((e.value.map Tm.refs).getD [] ++ e.members)

/-- The requirement artifact of one final table.

意味: 1 つの最終テーブルについての要件成果物。要件の仕様と、属する機能・領域の名前をまとめたもの。

例: 最終テーブル `sales_daily` の要件一式（命題 3 件、区分「売上」）。 -/
structure Artifact where
  /-- 意味: 要件の仕様そのもの。対象の最終テーブル、仕様の本文の識別子、命題、明示された前提を識別する情報。 -/
  spec : SpecIdentity
  /-- The feature or subject area it belongs to.

  意味: この要件が属する機能・業務領域の名前。

  例: 「売上」。 -/
  group : String
  deriving DecidableEq, Repr

/-- A formal proposition of a condition as a requirement system of a verification declares
it: identifier, kind (`post`, `success`), the names of its statement and of the assumptions
stated for it alone. The identifier is the one a verification report uses.

意味: 検証の要件体系が宣言した形式命題 1 つ。識別子、種類、文の定数の名前、その命題だけに置く前提の名前。

例: 識別子 `R-01.positive`、種類 `post`、文 `Shop.amountsPositive`、前提なし。 -/
structure PropositionInfo where
  id : String
  kind : String
  statement : String
  assumptions : List String := []
  deriving DecidableEq, Repr

/-- One guarantee of a requirement, as its author divided it: a title, an explanation
(both written by the author, shown as they are) and the statements that state this
guarantee directly. -/
structure Part where
  title : String
  about : String
  statements : List Digest
  /-- The structured description of the condition (`Flowtract.Describe`); empty: none is written.

  意味: 条件の、役割ごとに分けた説明。空なら書かれていない。 -/
  description : Describe.Description := []
  /-- Its formal propositions as the requirement system of a verification declares them
  (`Flowtract.Spec`); empty: the source of the catalog has no such identifiers. -/
  propositions : List PropositionInfo := []
  deriving DecidableEq, Repr

/-- A requirement as an index of the project lists it, with the statements that state
it. It may be filed under a verification target (`target`: a final table or view of a
pipeline) or under none — for example a requirement on Flowtract itself, established by
theorems of its own specification.

What identifies it for display is `key`: index, verification target and identifier. The
same identifier under two verification targets names two requirements. This is a filing
for reading; what a proof is about is identified by the specification identity
(`SpecIdentity`) of the requirement artifact, not by this.

意味: プロジェクトの索引に載っている要件 1 件と、その要件を述べる文の一覧。検証対象（最終テーブルやビュー）の下に整理されることも、どの検証対象にも属さないこともある。

例: 識別子 `REQ-12`、題名「売上合計は負にならない」、検証対象 `sales_daily`、文 2 件の要件。 -/
structure GeneralItem where
  id : String
  /-- A short title, written in the Lean source next to the identifier. -/
  title : String
  group : String
  /-- Attributes given with it (for example its status), shown as they are. -/
  attributes : List (String × String)
  /-- All its statements: those that state it directly (`parts`) and the others.

  意味: この要件に付けられた文すべての内容識別子。要件を直接述べる文も、それを支える文も含む。 -/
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
  /-- The structured description of the requirement (empty: none is written).

  意味: 要件の、役割ごとに分けた説明。空なら書かれていない。 -/
  description : Describe.Description := []
  deriving DecidableEq, Repr

/-- The attribute of a requirement that Flowtract itself adds to every requirement system (the
common requirement of normal execution), not written by the author.

意味: 作成者が書いたのではなく、Flowtract がどの要件体系にも加える要件（正常実行）に付く属性。 -/
def addedByFlowtract : String × String := ("addedBy", "Flowtract")

/-- 意味: Flowtract が加えた要件か。 -/
def GeneralItem.common (g : GeneralItem) : Bool := g.attributes.contains addedByFlowtract

/-- What identifies a listed requirement for display: index, verification target,
identifier. -/
def GeneralItem.key (g : GeneralItem) : String × String × String := (g.group, g.target, g.id)

/-- The statements that state the requirement directly.

意味: 要件を直接述べる文の一覧。作成者が要件の各「満たすべき条件」に割り当てた文を集めたもの。

例: `REQ-12` の条件「合計は負にならない」に割り当てられた定理 1 件。 -/
def GeneralItem.direct (g : GeneralItem) : List Digest := g.parts.flatMap (·.statements)

/-- The statements given with the requirement that no guarantee names: supporting and
related ones.

意味: 要件に付けられた文のうち、どの条件にも割り当てられていないもの。要件を支える補助的な文・関連する文である。

例: `REQ-12` に付いた 3 件の文のうち、条件に割り当てられていない補題 2 件。 -/
def GeneralItem.supporting (g : GeneralItem) : List Digest :=
  g.statements.filter fun d => !g.direct.contains d

/-- 題名: 要件に付いたどの文も、条件を直接述べる文と、それを支える文のどちらかに入る

**Every statement of a requirement is shown in exactly one place**: with the
guarantee it states, or among the supporting ones.

変数:
* `g` — 索引に載っている要件。例: `REQ-12`「売上合計は負にならない」
* `d` — その要件に付けられた文の内容識別子。例: 定理 `sales_total_nonneg` の内容識別子 -/
theorem GeneralItem.direct_or_supporting (g : GeneralItem) (d : Digest)
    (h : d ∈ g.statements) : d ∈ g.direct ∨ d ∈ g.supporting := by
  by_cases hd : d ∈ g.direct
  · exact Or.inl hd
  · exact Or.inr (List.mem_filter.2 ⟨h, by simpa using hd⟩)

/-- 題名: 要件を支える文として挙がる文は、条件を直接述べる文ではない

A supporting statement is never one that states the requirement directly.

変数:
* `g` — 索引に載っている要件。例: `REQ-12`「売上合計は負にならない」
* `d` — その要件を支える文として挙がっている文の内容識別子。例: 補題 `sum_nonneg_of_all_nonneg` の内容識別子 -/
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
  /-- 意味: 検証対象の、役割ごとに分けた説明（任意）。 -/
  description : Describe.OverviewText := {}
  deriving DecidableEq, Repr

/-- A reference to a listed requirement: by verification target and identifier. -/
structure ItemRef where
  target : String := ""
  id : String
  deriving DecidableEq, Repr

def ItemRef.names (r : ItemRef) (g : GeneralItem) : Bool :=
  !g.common && g.target == r.target && g.id == r.id

/-- 題名: 目的のツリーのどの参照も、Flowtract が加えた要件を指すことは無い

**No reference of a purpose, goal or means leads to a requirement that Flowtract added.** The
common requirement of normal execution is no part of the outline of the author; a goal that names
it is reported (`OutlineProblem.missingRequirement`).

**目的・目標・手段のどの参照も、Flowtract が加えた要件（正常実行）を指さない。** 作成者の目的のツリーには
入らず、名前を挙げた目標は、要件が見つからないという問題として報告される。

変数:
* `r` — 目標が挙げた要件の参照
* `g` — Flowtract が加えた要件 -/
theorem ItemRef.names_common (r : ItemRef) (g : GeneralItem) (h : g.common = true) :
    r.names g = false := by
  simp [ItemRef.names, h]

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
  /-- 意味: 目的・目標・手段の、役割ごとに分けた説明（任意）。 -/
  description : Describe.OutlineText := {}
  deriving DecidableEq, Repr

/-- 意味: カタログの元になるプロジェクト 1 つ分の情報。最終テーブルごとの要件成果物、索引に載った要件、Lean ライブラリ（内容識別子から宣言を引く表）、依存関係、検証対象の説明、目的の構成をまとめたもの。

例: 売上パイプラインのプロジェクト（要件成果物 2 件、索引の要件 5 件）。 -/
structure Project where
  /-- 意味: プロジェクトの要件成果物の一覧。最終テーブルごとに 1 件が普通だが、同じテーブルに複数あることもあり得る。 -/
  artifacts : List Artifact
  general : List GeneralItem
  /-- The library entry with a given content digest.

  意味: 内容識別子から Lean ライブラリの項目を引く表。項目が無い（入手できない）ときは「無し」を返す。 -/
  library : Digest → Option Entry
  /-- The content digests an entry depends on.

  意味: 内容識別子から、その項目が直接依存する項目の内容識別子の一覧を引く表。依存の情報が入手できないときは「無し」を返す（「依存なし」とは区別する）。 -/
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

Found mechanically and reported. They never invalidate a proof: no verification looks at
them. -/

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

/-- 題名: 目的の構成に問題が報告されなければ、要件と目標の識別は一意で、どの目標も根に届き、参照はただ一つの要件と既知の検証対象を指す

**An outline without reported problems is well formed**: listed requirements and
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

/-- Listed requirements of the author that no goal refers to. (A requirement that Flowtract added
belongs to no goal and is not missing from one.) -/
def unlinked (p : Project) : List GeneralItem :=
  p.general.filter fun g => !g.common && (goalsOf p.goals g).isEmpty

/-- Goals without a requirement and without a goal below them. -/
def bareGoals (p : Project) : List Purpose :=
  p.goals.filter fun g => g.requirements.isEmpty && !p.goals.any (·.parent == g.id)

/-! ## A statement, as shown -/

/-- Where a name in a statement leads, among the dependencies of the statement. -/
inductive Resolution where
  /-- No dependency has this name: shown as unresolved. -/
  | unresolved
  /-- Exactly one dependency has this name.

  意味: その名前を持つ依存先がちょうど 1 つに決まった場合。`definition` はその定義の内容識別子。 -/
  | resolved (definition : Digest)
  /-- Several different dependencies have this name: all are shown, none is chosen. -/
  | ambiguous (candidates : List Digest)
  deriving DecidableEq, Repr

/-- 意味: 文の中に現れる名前 1 つと、その名前がどの定義に行き着くか（解決の結果）の組。カタログで参照先へのリンクを表示するために使う。

例: 名前 `totalAmount` と「ただ 1 つの定義に解決された」という結果の組。 -/
structure RefView where
  /-- 意味: 文の中に現れる、参照している名前。

  例: `totalAmount`。 -/
  name : String
  target : Resolution
  deriving DecidableEq, Repr

/-- 意味: 内容識別子 `d` の文の依存先の中から、名前 `name` を持つ項目を探した結果。1 つも無ければ未解決、ただ 1 つなら解決、異なるものが複数あれば曖昧（すべての候補を示す）とする。先頭の一致を選ぶことはしない。

例: 名前 `totalAmount` を持つ依存先が 1 つだけなら「解決」、同名の別の定義が 2 つあれば「曖昧」。 -/
def resolve (p : Project) (d : Digest) (name : String) : Resolution :=
  match ((p.deps d).getD []).filter fun x => (p.library x).any (·.name == name) with
  | [] => .unresolved
  | x :: rest => if rest.all (fun y => decide (y = x)) then .resolved x else .ambiguous (x :: rest)

/-- 意味: Lean の文 1 件を、カタログに表示する姿にしたもの。原文、説明コメント、種類、論理構造、省略なしの完全形、参照している名前、依存関係を持つ。入手できない情報は「無し」のままにする。

例: 定理 `sales_total_nonneg` の原文、「すべての日について合計は 0 以上」という構造、参照先の一覧。 -/
structure StatementView where
  digest : Digest
  /-- The Lean text as written; `none`: not available.

  意味: 書かれたままの Lean の原文。入手できないときは「無し」。 -/
  source : Option String
  /-- Its documentation comment; `none`: not available, or not written.

  意味: 作成者が書いた説明コメント。入手できない、または書かれていないときは「無し」。 -/
  doc : Option String
  /-- 意味: 宣言の種類（定理、定義など）。ライブラリに項目が無いときは「無し」。 -/
  kind : Option DeclKind
  /-- The logical structure of its term (`Entry.term`); `none`: not available.

  意味: 文の意味を表す式（定義なら本体、定理なら文）の論理構造。入手できないときは「無し」。 -/
  logic : Option Node
  /-- The logical structure of its type; `none`: not available.

  意味: 文の型の論理構造。入手できないときは「無し」。 -/
  signature : Option Node
  /-- The complete form of its term: not folded, not abbreviated.

  意味: 文の意味を表す式の完全形。折りたたみも省略もしていない語の並びで、ここから元の式が一意に決まる。 -/
  complete : Option (List Tok)
  attributes : List (String × String)
  /-- 意味: 文が参照している名前の一覧。それぞれに、どの定義に行き着くか（解決・未解決・曖昧）が付く。 -/
  references : List RefView
  /-- Its direct dependencies; `none`: not available. -/
  dependencies : Option (List Digest)
  /-- Everything below it, each entry with its direct dependencies; `none`: cannot be
  determined (`Reach.reach`) — shown as such, not as "no dependencies". -/
  closure : Option (List (Digest × List Digest))
  deriving DecidableEq, Repr

/-- 意味: 内容識別子 `d` の Lean の文について、カタログに表示する姿を作る。ライブラリに項目があれば、その原文、説明コメント、種類、論理構造、完全形、参照を示し、項目が無ければ「入手不可」として推測しない。依存関係は、決定できた範囲で添える。

例: 定理 `sales_total_nonneg` の内容識別子から、その原文・構造・参照先の一覧を持つ表示を作る。 -/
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

/-- 題名: ライブラリに項目がある文は、原文・説明コメント・種類がそのまま示され、表示する構造は元の式と型をちょうど表す

**A statement is shown as it is**: its text is the library text, its documentation
comment is the one written (or none), and its structure stands for exactly its term.

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `p` — カタログの対象のプロジェクト。例: 売上パイプラインの要件一式と Lean ライブラリ
* `d` — 表示する文の内容識別子。例: 定理 `sales_total_nonneg` の内容識別子
* `e` — ライブラリがその内容識別子に対して持つ項目。例: 定理 `sales_total_nonneg` の原文・コメント・文
* `n` — 表示される、文の意味を表す式の論理構造。例: 「すべての日について、合計は 0 以上」という構造
* `n#2` — 表示される、文の型の論理構造。例: 定理の文の構造 -/
theorem statementView_faithful (limit : Nat) (p : Project) (d : Digest) (e : Entry)
    (h : p.library d = some e) :
    (statementView limit p d).source = e.source ∧ (statementView limit p d).doc = e.doc ∧
    (statementView limit p d).kind = some e.kind ∧
    (∃ n, (statementView limit p d).logic = some n ∧ n.toTm = e.term) ∧
    ∃ n, (statementView limit p d).signature = some n ∧ n.toTm = e.type := by
  simp [statementView, h, toTm_ofTm]

/-- 題名: ライブラリに項目がある 2 つの文は、完全形の表示が同じなら、同じ項である

**The complete form shown determines the term**: two statements that both have an entry
in the library and are shown with the same complete form have the same term. -/
theorem statementView_complete (limit : Nat) (p : Project) (d d' : Digest) (e e' : Entry)
    (h : p.library d = some e) (h' : p.library d' = some e')
    (hc : (statementView limit p d).complete = (statementView limit p d').complete) :
    e.term = e'.term := by
  simp only [statementView, h, h', Option.map_some, Option.some.injEq] at hc
  exact Tm.tokens_injective hc

/-- 題名: ライブラリに項目が無い文は、原文・説明コメント・構造・完全形を入手不可と示し、参照を一件も挙げない

**Nothing is guessed**: without a library entry, text and structure are shown as not
available.

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `p` — カタログの対象のプロジェクト。例: 売上パイプラインの要件一式と Lean ライブラリ
* `d` — ライブラリに項目が無い文の内容識別子。例: 取り込まれていない外部の定理の内容識別子 -/
theorem statementView_unavailable (limit : Nat) (p : Project) (d : Digest)
    (h : p.library d = none) :
    (statementView limit p d).source = none ∧ (statementView limit p d).doc = none ∧
    (statementView limit p d).logic = none ∧ (statementView limit p d).signature = none ∧
    (statementView limit p d).complete = none ∧
    (statementView limit p d).references = [] := by
  simp [statementView, h]

/-- 題名: 文が参照するどの名前も、解決できたかどうかにかかわらず参照の一覧に載る

**Every reference is listed**, resolved or not.

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `p` — カタログの対象のプロジェクト。例: 売上パイプラインの要件一式と Lean ライブラリ
* `d` — 表示する文の内容識別子。例: 定理 `sales_total_nonneg` の内容識別子
* `e` — ライブラリがその内容識別子に対して持つ項目。例: 定理 `sales_total_nonneg`
* `n` — その項目が参照している名前。例: `totalAmount`
* `r` — 表示される参照のうち、その名前のもの。例: 名前 `totalAmount` と解決の結果の組 -/
theorem mem_references (limit : Nat) (p : Project) (d : Digest) (e : Entry)
    (h : p.library d = some e) (n : String) (hn : n ∈ e.refs) :
    ∃ r ∈ (statementView limit p d).references, r.name = n := by
  simp only [statementView, h, Option.map_some, Option.getD_some, List.mem_map]
  exact ⟨_, ⟨n, hn, rfl⟩, rfl⟩

/-- 題名: 名前の参照が解決されたとき、行き先はその参照を含む文の直接の依存先でその名前を持ち、同じ名前の依存先はほかに無い

**A reference is resolved only if it is unambiguous**: it leads to a dependency of
the statement that has that name, and every dependency with that name is that one.

変数:
* `p` — カタログの対象のプロジェクト。例: 売上パイプラインの要件一式と Lean ライブラリ
* `d` — 参照元の文の内容識別子。例: 定理 `sales_total_nonneg` の内容識別子
* `n` — 文の中に現れる名前。例: `totalAmount`
* `x` — その名前の解決先とされた定義の内容識別子。例: 定義 `totalAmount` の内容識別子
* `ds` — 参照元の文が直接依存する項目の内容識別子の一覧。例: `totalAmount` と `Order` の内容識別子
* `e` — 解決先の内容識別子に対するライブラリの項目。例: 定義 `totalAmount`
* `y` — 参照元の文の依存先のうち、同じ名前を持つ任意のもの。例: `totalAmount` という名前の依存先
* `e#2` — その依存先に対するライブラリの項目。例: 定義 `totalAmount` -/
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

/-- What a given verification report has to do with a requirement artifact of the catalog
and with the implementation the catalog was generated for. -/
inductive Relation where
  /-- The report is about this specification text and this implementation.

  意味: レポートが、カタログのこの仕様の本文と、指定されたこの実装についてのものである場合。「現在の結果」として表示してよいのはこの場合だけである。 -/
  | current
  /-- About this specification text, but another implementation. -/
  | otherImplementation
  /-- About this specification text; the catalog was generated without naming an
  implementation, so whether the report is about the present one cannot be confirmed. -/
  | implementationUnconfirmed
  /-- About another text of the specification. -/
  | otherRequirement
  deriving DecidableEq, Repr

def relation (a : Artifact) (impl : Option ImplIdentity) (r : Report) : Relation :=
  if r.specDigest = a.spec.specDigest then
    match impl with
    | none => .implementationUnconfirmed
    | some i => if r.impl = i then .current else .otherImplementation
  else .otherRequirement

/-- A given report as shown on a page: always together with its relation.

意味: ページに表示される、与えられた検証レポート 1 件。必ず、そのレポートがこの要件・この実装とどういう関係にあるかと一緒に示す。

例: `sales_daily` についてのレポートに「別の実装についての結果」という関係を付けたもの。 -/
structure ShownResult where
  /-- 意味: レポートがこの要件・この実装とどういう関係にあるか（現在のもの、別の実装、実装未確認、別の本文の仕様）。 -/
  relation : Relation
  /-- 意味: 表示される検証レポートそのもの。 -/
  report : Report
  deriving DecidableEq, Repr

/-- The results of a requirement artifact: **every** given report about its final table,
each with its relation. The empty list is shown as "verification result not provided". No
report is picked and none is dropped.

意味: 要件成果物 `a` について表示する結果の一覧。与えられた検証レポートのうち、同じ最終テーブルについてのものすべてに、それぞれの関係を付けたもの。選びも捨てもしない。空なら「検証結果は提供されていない」と表示される。

例: `sales_daily` についてのレポートが 2 件与えられれば、2 件とも関係つきで並ぶ。 -/
def resultsOf (a : Artifact) (impl : Option ImplIdentity) (reports : List Report) :
    List ShownResult :=
  (reports.filter fun r => r.target == a.spec.target).map fun r => ⟨relation a impl r, r⟩

/-- What the reports say about a proposition — the result and, when it is not proved,
the reasons — each with the relation of its report; empty: not provided. A row of a
report is a statement about the proposition only if it has the proposition's key and the
identity of its statement: a row with the same key about another statement (a report made
for a specification in which that requirement read differently) is not joined to it.

意味: 命題（識別 `key`、文の識別子 `statement`）について、表示する検証レポートそれぞれが述べている
結果（証明済み、未証明、反例あり）と、未証明のときの理由。レポートの行のうち、命題の識別が同じで、
かつ文の識別子も同じものだけを、この命題についての結果として取り出す。識別が同じでも文が違う行は、
別の文についての結果なので、取り出さない。どれにも、そのレポートの関係を付ける。空なら「検証結果は
提供されていない」と表示される。行の結果は、そのレポートの条件の成否とあわせて読むものである:
行が「証明済み」でも、レポート全体としては検証が成立していないことがある。

例: 現在の実装についてのレポートが「未証明、理由は証拠なし」と述べていれば、
（現在の結果、未証明、［証拠なし］）。 -/
def conclusions (rs : List ShownResult) (key : String × ObligationKind) (statement : Digest) :
    List (Relation × Result × List NotProvedReason) :=
  rs.flatMap fun s =>
    (s.report.obligations.filter fun o => o.key == key && o.statement == statement).map fun o =>
      (s.relation, o.result, o.reasons)

/-- 題名: 現在の結果と表示されるレポートは、与えられたもので、最終テーブル・仕様の識別・実装の識別がこの要件とこの実装のものと一致する

**A report is shown as current only if the identities it records are those of this
requirement and this implementation**: the report is one of those given, its final table
and the digest of its specification are those of the artifact, and its implementation
identity is the one the catalog was generated for. This is about the report as a whole
and about what it records; it does not say that the verification of the report is
established, nor that each of its rows is about a proposition of the artifact (rows are
joined by key and statement identity, `conclusion_from_report`).

変数:
* `a` — カタログに載る要件成果物。例: `sales_daily` の現在の要件
* `impl` — カタログの対象として指定された実装の識別情報（指定が無ければ「無し」）。例: 実装の版 v12
* `reports` — 与えられた検証レポートの一覧。例: `sales_daily` についてのレポート 2 件
* `s` — その成果物のページに表示される結果（レポートと関係の組）。例: 「現在の結果」と表示されたレポート -/
theorem current_identified (a : Artifact) (impl : Option ImplIdentity) (reports : List Report)
    (s : ShownResult) (hs : s ∈ resultsOf a impl reports) (hc : s.relation = .current) :
    s.report ∈ reports ∧ s.report.target = a.spec.target ∧
    s.report.specDigest = a.spec.specDigest ∧ impl = some s.report.impl := by
  simp only [resultsOf, List.mem_map, List.mem_filter, beq_iff_eq] at hs
  obtain ⟨r, ⟨hr, ht⟩, rfl⟩ := hs
  simp only [relation] at hc
  refine ⟨hr, ht, ?_⟩
  by_cases hq : r.specDigest = a.spec.specDigest
  · refine ⟨hq, ?_⟩
    cases impl with
    | none => simp [hq] at hc
    | some i =>
      by_cases hi : r.impl = i
      · rw [hi]
      · simp [hq, hi] at hc
  · simp [hq] at hc

/-- 題名: 実装を指定せずに作ったページでは、どのレポートも現在の結果と表示されない

**Without a named implementation nothing is shown as current.**

変数:
* `a` — カタログに載る要件成果物。例: `sales_daily` の現在の要件
* `reports` — 与えられた検証レポートの一覧。例: `sales_daily` についてのレポート 2 件
* `s` — 実装を指定せずに作ったページに表示される結果。例: 「実装との対応は未確認」と表示されたレポート -/
theorem no_current_without_implementation (a : Artifact) (reports : List Report)
    (s : ShownResult) (hs : s ∈ resultsOf a none reports) : s.relation ≠ .current := by
  intro hc
  have := (current_identified a none reports s hs hc).2.2.2
  cases this

/-- 題名: 最終テーブルが要件成果物と同じ与えられたレポートは、検証の成否によらず関係を付けてすべて表示される

**Every given report whose recorded final table is that of the artifact is shown**,
whatever its relation and whether or not its verification is established. -/
theorem report_shown (a : Artifact) (impl : Option ImplIdentity) (reports : List Report)
    (r : Report) (hr : r ∈ reports) (ht : r.target = a.spec.target) :
    ⟨relation a impl r, r⟩ ∈ resultsOf a impl reports := by
  simp only [resultsOf, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨r, ⟨hr, ht⟩, rfl⟩

/-- 題名: 命題の結果として示すものは、表示されるレポートの中の同じ識別・同じ文の行から、そのレポートの関係を付けて取ったものである

**A conclusion is a row about this very statement, and carries the relation of its
report**: what is shown as a result of a proposition is the result and the reasons of a
row of a shown report whose key and whose statement identity are those of the
proposition, under the relation of that report. What a report about another
implementation or another specification text says is never shown under another relation,
and a row about another statement is never shown as a result of the proposition.

変数:
* `rs` — ページに表示される結果（レポートと関係の組）の一覧。例: `sales_daily` についてのレポート 2 件
* `key` — 命題の識別（要件 ID と保証の種類の組）。例: 要件 REQ-SALES-01 の事後条件
* `statement` — その命題の文の識別子。例: 「売上金額は負にならない」の文のダイジェスト
* `x` — その命題について表示される結果の一つ（関係、結果、理由の組）。例: （現在の結果、証明済み、理由なし）
* `s` — その結果の出どころである、表示されるレポート。例: 現在の実装についてのレポート
* `o` — そのレポートの中の、この命題の行。例: 要件 REQ-SALES-01 の事後条件の行 -/
theorem conclusion_from_report (rs : List ShownResult) (key : String × ObligationKind)
    (statement : Digest) (x : Relation × Result × List NotProvedReason)
    (hx : x ∈ conclusions rs key statement) :
    ∃ s ∈ rs, x.1 = s.relation ∧ ∃ o ∈ s.report.obligations, o.key = key ∧
      o.statement = statement ∧ x.2 = (o.result, o.reasons) := by
  simp only [conclusions, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq] at hx
  obtain ⟨s, hs, o, ⟨ho, hk, hst⟩, rfl⟩ := hx
  exact ⟨s, hs, rfl, o, ho, hk, hst, rfl⟩

/-! ## Pages -/

/-- The digests of every Lean text a requirement artifact consists of: statements and
assumptions. What they refer to is shown with each of them (`StatementView.closure`).

意味: 要件成果物を構成する Lean の文すべての内容識別子。命題の文と、明示された前提を合わせたもの。

例: 命題 3 件と前提 1 件を持つ成果物なら、4 件の内容識別子。 -/
def statementDigests (a : Artifact) : List Digest :=
  a.spec.propositions.map (·.statement) ++ a.spec.allAssumptions.map (·.2)

/-- The page of one requirement artifact.

意味: 要件成果物 1 件のカタログページ。属する機能・領域、成果物から機械的に導かれた表示内容、Lean の文の表示、検証結果を持つ。

例: `sales_daily` の要件ページ（命題 3 件、前提 1 件、結果なし）。 -/
structure Page where
  /-- 意味: この要件が属する機能・業務領域の名前。 -/
  group : String
  /-- The artifact in full — which also identifies what is under review — and what
  follows from it: propositions with kind of guarantee, assumptions, and what is not
  guaranteed as far as the specification shows it (`Review.Canonical`).

  意味: 成果物の全体と、そこから機械的に導かれる表示内容（命題と保証の種類、前提、保証されないこと）。 -/
  view : Canonical
  /-- 意味: 成果物を構成する Lean の文それぞれの表示（原文、構造、参照、依存）。 -/
  statements : List StatementView
  /-- Empty: no verification result was provided.

  意味: この成果物について表示する検証レポートの一覧。それぞれ関係つき。空は検証結果が無いことを表す。 -/
  results : List ShownResult
  deriving DecidableEq, Repr

/-- 意味: 要件成果物 `a` のページを作る。表示内容は成果物から、文の表示はライブラリから、結果は与えられたレポートと指定された実装から決まる。

例: `sales_daily` の成果物、レポート 0 件、実装の指定なしから作ったページ（結果は空）。 -/
def page (limit : Nat) (p : Project) (reports : List Report)
    (impl : String → Option ImplIdentity) (a : Artifact) : Page :=
  { group := a.group
    view := canonicalOf a.spec
    statements := (statementDigests a).map (statementView limit p)
    results := resultsOf a (impl a.spec.target) reports }

structure GeneralPage where
  item : GeneralItem
  statements : List StatementView
  deriving DecidableEq, Repr

/-! ## Final tables named more than once -/

/-- 意味: プロジェクトの中で、最終テーブル `t` を対象とする要件成果物のすべて。

例: `sales_daily` を対象とする成果物が 1 件ならその 1 件、無ければ空。 -/
def artifactsOf (p : Project) (t : String) : List Artifact :=
  p.artifacts.filter fun a => a.spec.target == t

/-- The requirement artifact of a final table, if the set has exactly one.

意味: 最終テーブル `t` の要件成果物。プロジェクトにちょうど 1 件あるときだけそれを返し、0 件または複数件のときは「無し」とする。

例: `sales_daily` の成果物が 2 件ある集合では「無し」。 -/
def uniqueArtifact (p : Project) (t : String) : Option Artifact :=
  match artifactsOf p t with
  | [a] => some a
  | _ => none

/-- Final tables that have more than one requirement artifact in the set. They are
shown as such; no artifact is taken to be "the" one. -/
def duplicateTargets (p : Project) : List String :=
  (p.artifacts.map (·.spec.target)).filter fun t => decide (1 < (artifactsOf p t).length)
/-- 題名: 最終テーブルの名前に対応づけられた要件成果物は、プロジェクトにある、その名前のただ 1 つの成果物である -/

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

/-- 題名: 追加も削除も挙がらないのは、2 つの一覧が同じ要素を持つとき、かつそのときに限る

**Nothing listed means the same items**, in both directions. -/
theorem change_empty_iff {α : Type} [DecidableEq α] (old new : List α) :
    (change old new).added = [] ∧ (change old new).removed = [] ↔ ∀ x, x ∈ old ↔ x ∈ new := by
  simp only [List.eq_nil_iff_forall_not_mem, mem_change_added, mem_change_removed, not_and,
    Decidable.not_not]
  exact ⟨fun h x => ⟨h.2 x, h.1 x⟩, fun h => ⟨fun x => (h x).2, fun x => (h x).1⟩⟩

/-- If a property picks out exactly one item on each side and the two differ, each is the
only item with that property among what was removed and among what was added.

意味: ある性質 `f` を持つ項目が、古い一覧でも新しい一覧でもちょうど 1 件で、その 2 件が違うなら、
「古い方にだけあるもの」の中でその性質を持つのは古い方の 1 件だけ、「新しい方にだけあるもの」の
中でその性質を持つのは新しい方の 1 件だけである。 -/
theorem change_filter_single {α : Type} [DecidableEq α] (f : α → Bool) (old new : List α)
    (q p : α) (ho : old.filter f = [q]) (hn : new.filter f = [p]) (hne : q ≠ p) :
    (change old new).removed.filter f = [q] ∧ (change old new).added.filter f = [p] := by
  have hq : q ∈ old.filter f := by rw [ho]; simp
  have hp : p ∈ new.filter f := by rw [hn]; simp
  have hqn : q ∉ new := fun h => hne (by
    have : q ∈ new.filter f := List.mem_filter.2 ⟨h, (List.mem_filter.1 hq).2⟩
    rw [hn] at this; exact List.mem_singleton.1 this)
  have hpo : p ∉ old := fun h => hne (by
    have : p ∈ old.filter f := List.mem_filter.2 ⟨h, (List.mem_filter.1 hp).2⟩
    rw [ho] at this; exact (List.mem_singleton.1 this).symm)
  constructor
  · have : (change old new).removed.filter f = (old.filter f).filter fun x => !new.contains x := by
      simp [change, List.filter_filter, Bool.and_comm]
    rw [this, ho]; simp [hqn]
  · have : (change old new).added.filter f = (new.filter f).filter fun x => !old.contains x := by
      simp [change, List.filter_filter, Bool.and_comm]
    rw [this, hn]; simp [hpo]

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

/-- 題名: 影響が「無し」とされるのは、起点が同じで、両方の集合で推移的な依存が同じときである

**"Unaffected" means the same dependencies, transitively**: one dependency graph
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

/-- 題名: どちらかの集合で依存をたどりきれなければ、影響は「未確認」である

**Missing dependency information is never "unchanged"**: if the dependencies below
the roots cannot be determined in one of the sets, the impact is unconfirmed. -/
theorem impact_unconfirmed (limit : Nat) (po pn : Project) (ro rn : List Digest)
    (h : reach po.deps limit ro [] = none ∨ reach pn.deps limit rn [] = none) :
    impact limit po pn ro rn = .unconfirmed := by
  unfold impact
  rcases h with h | h
  · simp [h]
  · cases reach po.deps limit ro [] <;> simp [h]

/-- The Lean texts a proposition rests on: its statement and its stated assumptions.

意味: 命題が拠って立つ Lean の文の内容識別子。命題の文そのものと、その命題に対して明示された前提。影響の有無を調べるときの出発点になる。

例: 命題「合計は負にならない」の文と、前提「注文 ID は一意」の 2 件。 -/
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
  /-- 意味: 新しい集合にあり、古い集合には同じ識別子の命題が無いもの（追加された命題）。 -/
  added : List PropSpec
  /-- 意味: 新しい集合の命題のうち、古い集合に同じ識別子の命題はあるが内容が違うもの（変更された命題）。 -/
  changed : List PropSpec
  /-- 意味: 古い集合にあり、新しい集合には同じ識別子の命題が無いもの（削除された命題）。 -/
  removed : List PropSpec
  assumptions : Change (String × Digest)
  /-- Conditions stated in words without a formal proposition that were added or removed.

  意味: 形式命題の無い条件（言葉で書かれた条件）のうち、新しい集合で増えたものと、古い集合から消えたもの。形式命題の無い条件の追加や削除も、要件の違いとして見える。 -/
  unformalized : Change String
  /-- Unchanged propositions below which something differs.

  意味: 命題そのものは変わっていないが、依存をたどった先のどこかに違いがあるもの（影響を受ける可能性がある命題）。意味が変わったという主張ではない。 -/
  affected : List PropSpec
  /-- Unchanged propositions whose dependencies cannot be compared.

  意味: 命題そのものは変わっていないが、依存の情報が入手できず比較できないもの（影響が未確認の命題）。「変更なし」とは表示しない。 -/
  unconfirmed : List PropSpec
  deriving DecidableEq, Repr

/-- 意味: 同じ最終テーブルについて、古い集合の成果物 `a` と新しい集合の成果物 `b` を比べた結果を作る。命題の追加・変更・削除、前提の違い、形式命題の無い条件の追加・削除、影響を受ける可能性がある命題、影響が未確認の命題を求める。

例: `sales_daily` の旧い要件と新しい要件を比べ、「命題 1 件が変更、1 件が影響の可能性あり」という結果。 -/
def targetDiff (limit : Nat) (po : Project) (a : Artifact) (pn : Project) (b : Artifact) :
    TargetDiff :=
  { target := b.spec.target
    added := RequirementDiff.added a.spec.propositions b.spec.propositions
    changed := RequirementDiff.changed a.spec.propositions b.spec.propositions
    removed := RequirementDiff.removed a.spec.propositions b.spec.propositions
    assumptions := change a.spec.allAssumptions b.spec.allAssumptions
    unformalized := change a.spec.unformalized b.spec.unformalized
    affected := b.spec.propositions.filter fun e =>
      a.spec.propositions.contains e && propImpact limit po a pn b e == .possiblyAffected
    unconfirmed := b.spec.propositions.filter fun e =>
      a.spec.propositions.contains e && propImpact limit po a pn b e == .unconfirmed }

/-- 題名: 最終テーブルごとの違いのどの一覧にも挙がらない命題は、古い方にもあり、明示された前提も、推移的な依存も同じである

**どの一覧にも挙がらない命題は、変わっておらず、同じものに依っている**: 両方の
集合にあり、文も、明示された前提も、推移的な依存も同じである。

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `po` — 古い方の要件集合のプロジェクト。例: 以前の時点の要件一式
* `a` — 古い方の要件成果物。例: `sales_daily` の以前の要件
* `pn` — 新しい方の要件集合のプロジェクト。例: 現在の要件一式
* `b` — 新しい方の要件成果物。例: `sales_daily` の現在の要件
* `e` — 新しい方の命題で、追加・変更・影響の可能性・未確認のどの一覧にも挙がっていないもの。例: 命題「合計は負にならない」
* `r` — その命題の文と前提から下の依存関係の全体（両方の集合に共通するもの）。例: 文、前提、定義 `totalAmount` とそれぞれの依存先の一覧 -/
theorem unlisted_unaffected (limit : Nat) (po : Project) (a : Artifact) (pn : Project)
    (b : Artifact) (e : PropSpec) (he : e ∈ b.spec.propositions)
    (hadd : e ∉ (targetDiff limit po a pn b).added)
    (hch : e ∉ (targetDiff limit po a pn b).changed)
    (haff : e ∉ (targetDiff limit po a pn b).affected)
    (hun : e ∉ (targetDiff limit po a pn b).unconfirmed) :
    e ∈ a.spec.propositions ∧ a.spec.statedFor e = b.spec.statedFor e ∧
    ∃ r, Covers po.deps (roots a.spec e) r ∧ Covers pn.deps (roots a.spec e) r := by
  have hold : e ∈ a.spec.propositions := by
    rcases RequirementDiff.new_classified a.spec.propositions b.spec.propositions e he with h | h | h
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

/-- 題名: 形式命題の無い条件は、新しい方にだけあるものがちょうど「追加」に、古い方にだけあるものがちょうど「削除」に挙がる

**形式命題の無い条件の追加と削除は、テーブルごとの違いに挙がる。** 新しい集合にだけある
条件は「追加」に、古い集合にだけある条件は「削除」に、ちょうどそれだけが挙がる。

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `po` — 古い方の要件集合のプロジェクト。例: 以前の時点の要件一式
* `a` — 古い方の要件成果物。例: `sales_daily` の以前の要件
* `pn` — 新しい方の要件集合のプロジェクト。例: 現在の要件一式
* `b` — 新しい方の要件成果物。例: `sales_daily` の現在の要件
* `x` — 形式命題の無い条件の名前。例: 条件「返品は売上から除く」 -/
theorem unformalized_change_listed (limit : Nat) (po : Project) (a : Artifact) (pn : Project)
    (b : Artifact) (x : String) :
    (x ∈ (targetDiff limit po a pn b).unformalized.added ↔
      x ∈ b.spec.unformalized ∧ x ∉ a.spec.unformalized) ∧
    (x ∈ (targetDiff limit po a pn b).unformalized.removed ↔
      x ∈ a.spec.unformalized ∧ x ∉ b.spec.unformalized) :=
  ⟨mem_change_added _ _ x, mem_change_removed _ _ x⟩

/-- 題名: 古い要件成果物の命題は、同じキーの命題が新しい成果物に残っているか、最終テーブルごとの違いの「削除」に挙がる

消えた要件は、すべて一覧に挙がる。黙って落とされるものは無い。

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `po` — 古い方の要件集合のプロジェクト。例: 以前の時点の要件一式
* `a` — 古い方の要件成果物。例: `sales_daily` の以前の要件
* `pn` — 新しい方の要件集合のプロジェクト。例: 現在の要件一式
* `b` — 新しい方の要件成果物。例: `sales_daily` の現在の要件
* `e` — 古い方にある命題。例: 命題「返品は合計から除く」
* `n` — 新しい方にある、同じ識別子の命題。例: 書き直された命題「返品は合計から除く」 -/
theorem removed_listed (limit : Nat) (po : Project) (a : Artifact) (pn : Project)
    (b : Artifact) (e : PropSpec) (he : e ∈ a.spec.propositions) :
    (∃ n ∈ b.spec.propositions, n.key = e.key) ∨ e ∈ (targetDiff limit po a pn b).removed :=
  RequirementDiff.old_classified _ _ e he

/-! ### The two sets -/

/-- 意味: 与えられた 2 つの要件集合（古い方と新しい方）の比較結果の全体。最終テーブルの追加・削除、比較できなかった最終テーブル、テーブルごとの違い、最終テーブルに属さない要件の違いなどを持つ。書かれているものの比較であり、意味が変わったかどうかは判定しない。

例: 「`returns_daily` が追加、`sales_daily` は命題 1 件が変更」という比較結果。 -/
structure Diff where
  /-- Final tables that have requirements only in the new set.

  意味: 新しい集合にだけ要件がある最終テーブルの名前。 -/
  targetsAdded : List String
  /-- Final tables that have requirements only in the old set.

  意味: 古い集合にだけ要件がある最終テーブルの名前。 -/
  targetsRemoved : List String
  /-- Final tables with more than one requirement artifact in one of the sets: **not
  compared**, because which artifact to compare is not determined.

  意味: どちらかの集合に要件成果物が複数ある最終テーブルの名前。どれと比べるかが決まらないので比較しない。 -/
  ambiguousTargets : List String
  /-- 意味: 両方の集合にちょうど 1 件ずつ成果物がある最終テーブルごとの比較結果。 -/
  targets : List TargetDiff
  /-- Requirements that are not about a final table. A changed one is in both lists. -/
  general : Change GeneralItem
  /-- Unchanged general requirements below which something differs. -/
  generalAffected : List GeneralItem
  /-- Unchanged general requirements whose dependencies cannot be compared. -/
  generalUnconfirmed : List GeneralItem
  /-- Described verification targets. A changed one is in both lists. -/
  targetInfos : Change TargetInfo := ⟨[], []⟩
  deriving DecidableEq, Repr

def generalImpact (limit : Nat) (old new : Project) (g : GeneralItem) : Impact :=
  impact limit old new g.statements g.statements

/-- **Comparison of two given sets of requirement artifacts.**

意味: 与えられた 2 つの要件集合 `old`（古い方）と `new`（新しい方）を比べる。最終テーブルの追加・削除、成果物が複数あって比較できないテーブル、テーブルごとの違い、最終テーブルに属さない要件や目的の違いを求める。

例: 基準として渡された以前の要件一式と、現在の要件一式の比較。 -/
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
  /-- What it is for, in the author's words. -/
  | purpose
  /-- What it is about, in the author's words. -/
  | subject
  | attributes
  /-- Remarks: scope, what is not guaranteed, trust boundaries, ... -/
  | notes
  /-- Titles and explanations of the guarantees. -/
  | guarantees
  /-- Which statements it has, by content identity — one was added, removed or changed —
  or which statement states which guarantee. -/
  | statements
  /-- The structured description of the requirement. -/
  | description
  deriving DecidableEq, Repr

def itemChanges (o n : GeneralItem) : List ItemChange :=
  (if o.title = n.title then [] else [.title]) ++
  (if o.category = n.category then [] else [.category]) ++
  (if o.purpose = n.purpose then [] else [.purpose]) ++
  (if o.subject = n.subject then [] else [.subject]) ++
  (if o.attributes = n.attributes then [] else [.attributes]) ++
  (if o.notes = n.notes then [] else [.notes]) ++
  (if o.parts.map (fun p => (p.title, p.about, p.description)) =
      n.parts.map (fun p => (p.title, p.about, p.description))
    then [] else [.guarantees]) ++
  (if o.statements = n.statements ∧
      o.parts.map (fun p => (p.statements, p.propositions)) =
        n.parts.map (fun p => (p.statements, p.propositions))
    then [] else [.statements]) ++
  (if o.description = n.description then [] else [.description])

theorem parts_eq : ∀ (a b : List Part),
    a.map (fun p => (p.title, p.about, p.description)) =
      b.map (fun p => (p.title, p.about, p.description)) →
    a.map (fun p => (p.statements, p.propositions)) =
      b.map (fun p => (p.statements, p.propositions)) → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, h' => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h h'
    have := parts_eq a b h.2 h'.2
    cases x; cases y
    simp_all

/-- 題名: 同じキーの 2 つの要件で、違いの種類が 1 つも挙がらなければ、2 つは同じである

**Nothing named means nothing differs**: two requirements with the same key and no
kind of change are the same. -/
theorem itemChanges_nil (o n : GeneralItem) (hk : o.key = n.key) (h : itemChanges o n = []) :
    o = n := by
  simp only [itemChanges, List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false,
    Decidable.not_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h3'⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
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

/-- 題名: 変更の一覧で追加とされた要件は、比較でも、追加として挙がるか、同じキーの古い要件と組になって変更として挙がる

**Every listed requirement of the comparison stays listed**: as added, or as the new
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

/-! ### What changed of the conditions of a listed requirement

The conditions of a changed requirement are compared one by one, also those without a
formal proposition. **The rule of matching is the title, word for word, and nothing
else**: a condition of the old requirement and one of the new requirement are one
condition that changed if they differ, have the same title, and each side has exactly
one differing condition with that title. A condition whose title was rewritten is
therefore listed as removed and added — it is not guessed which new condition continues
which old one — and so are conditions that share a title. A condition that is the same
on both sides, title, explanation and statements, is not listed; the order of the
conditions and the number of conditions with the same content are not compared here
(`conditionsRearranged` says when nothing but these differs). -/

/-- What differs between two conditions with the same title.

意味: 題名が同じ 2 つの条件（古い方と新しい方）の間で、何が違うかの種類。 -/
inductive PartChange where
  /-- The explanation: the free text or the structured description.

  意味: 条件の説明（説明文、または役割ごとに分けた説明）が違う。 -/
  | about
  /-- They name other formal propositions (by content identity), or declare them with
  other identifiers, kinds or assumptions.

  意味: 挙げている形式命題が違う（内容の識別子で比べる）。または、その識別子・種類・前提の宣言が違う。 -/
  | statements
  /-- The old one has no formal proposition, the new one has.

  意味: 古い方には形式命題が無く、新しい方にはある。 -/
  | formalized
  /-- The old one has formal propositions, the new one has none.

  意味: 古い方には形式命題があり、新しい方には無い。 -/
  | unformalized
  deriving DecidableEq, Repr

/-- 意味: 題名が同じ 2 つの条件 `o`（古い方）と `n`（新しい方）について、違いの種類を挙げる。説明文の違いと、形式命題の違い（有るものが無くなった、無かったものが付いた、挙げている命題が違う、のどれか 1 つ）。

例: 説明文が書き直され、形式命題が無くなった条件なら「説明文」と「形式命題が無くなった」の 2 つ。 -/
def partChanges (o n : Part) : List PartChange :=
  (if o.about = n.about ∧ o.description = n.description then [] else [.about]) ++
  (if o.statements = n.statements then
    (if o.propositions = n.propositions then [] else [.statements])
   else if o.statements = [] then [.formalized]
   else if n.statements = [] then [.unformalized]
   else [.statements])

/-- 題名: 同じ題名の 2 つの条件で、違いの種類が 1 つも挙がらなければ、2 つは同じである

**違いの種類が 1 つも挙がらなければ、2 つの条件は同じである。**

変数:
* `o` — 古い方の条件。例: 条件「返品は売上から除く」（形式命題なし）
* `n` — 新しい方の、同じ題名の条件。例: 条件「返品は売上から除く」（形式命題 1 件） -/
theorem partChanges_nil (o n : Part) (ht : o.title = n.title) (h : partChanges o n = []) :
    o = n := by
  have ha : o.about = n.about ∧ o.description = n.description := by
    by_cases ha : o.about = n.about ∧ o.description = n.description
    · exact ha
    · simp [partChanges, ha] at h
  have hs : o.statements = n.statements ∧ o.propositions = n.propositions := by
    by_cases hs : o.statements = n.statements
    · by_cases hp : o.propositions = n.propositions
      · exact ⟨hs, hp⟩
      · simp [partChanges, hs, hp] at h
    · by_cases h1 : o.statements = [] <;> by_cases h2 : n.statements = [] <;>
        first | exact absurd (h1.trans h2.symm) hs | simp [partChanges, hs, h1, h2] at h
  cases o; cases n
  simp_all

/-- 意味: 1 つの要件の条件の違い。追加された条件、削除された条件、変更された条件（古い方、新しい方、違いの種類）。どの条件も、形式命題の有無にかかわらず、書かれたまま（題名、説明文、挙げている形式命題）で持つ。

例: 「条件 1 件が追加（形式命題なし）、1 件は説明文が変更」という結果。 -/
structure PartDelta where
  /-- 意味: 新しい方にだけある条件。 -/
  added : List Part
  /-- 意味: 古い方にだけある条件。 -/
  removed : List Part
  /-- Old, new, and what differs.

  意味: 題名で対応づけられた、違いのある条件の組。古い方、新しい方、違いの種類。 -/
  changed : List (Part × Part × List PartChange)
  deriving DecidableEq, Repr

/-- The condition of the other list with the same title, if both lists have exactly one. -/
def partCounterpart (own other : List Part) (p : Part) : Option Part :=
  match other.filter (·.title == p.title), own.filter (·.title == p.title) with
  | [x], [_] => some x
  | _, _ => none

def partDelta (c : Change Part) : PartDelta :=
  { added := c.added.filter fun n => (partCounterpart c.added c.removed n).isNone
    removed := c.removed.filter fun o => (partCounterpart c.removed c.added o).isNone
    changed := c.added.filterMap fun n =>
      (partCounterpart c.added c.removed n).map fun o => (o, n, partChanges o n) }

/-- 意味: 同じ要件の古い方 `o` と新しい方 `n` について、条件の違いを求める。両方に同じ内容である条件は除き、残りを題名で対応づける。題名が同じで違いのある条件がそれぞれちょうど 1 件ずつなら「変更」、そうでなければ「追加」「削除」として挙げる。題名が書き換えられた条件は、削除と追加として挙がる。

例: `REQ-12` の以前の版と現在の版を比べ、「条件『返品は売上から除く』が追加（形式命題なし）」という結果。 -/
def conditionDelta (o n : GeneralItem) : PartDelta := partDelta (change o.parts n.parts)

theorem partCounterpart_some (own other : List Part) (p x : Part) (hp : p ∈ own)
    (h : partCounterpart own other p = some x) :
    x ∈ other ∧ x.title = p.title ∧ partCounterpart other own x = some p := by
  unfold partCounterpart at h
  split at h
  · rename_i x' y hx hy
    cases h
    have hx' : x ∈ other.filter (·.title == p.title) := by rw [hx]; simp
    have hp' : p ∈ own.filter (·.title == p.title) := by simp [hp]
    rw [hy] at hp'
    have hpy : y = p := (List.mem_singleton.1 hp').symm
    subst hpy
    simp only [List.mem_filter, beq_iff_eq] at hx'
    refine ⟨hx'.1, hx'.2, ?_⟩
    simp only [partCounterpart, hx'.2, hx, hy]
  · cases h

/-- 題名: 条件の違いに挙がるのは実際に違う条件だけで、変更として挙がる組は同じ題名で、違いの種類が 1 つ以上ある

**条件の違いに挙がるのは、実際に違う条件だけである。** 「追加」は新しい方にだけある条件、
「削除」は古い方にだけある条件である。「変更」は、古い方にだけある条件と新しい方にだけある
条件の、題名が同じ組であり、その違いの種類が必ず 1 つ以上挙がる。形式命題の有無は問わない。

変数:
* `o` — 古い方の要件。例: `REQ-12` の以前の版
* `n` — 新しい方の要件。例: `REQ-12` の現在の版
* `p` — 条件。例: 条件「返品は売上から除く」（形式命題なし）
* `a` — 変更として挙がった組の、古い方の条件。例: 説明文が書き直される前の条件
* `b` — 変更として挙がった組の、新しい方の条件。例: 説明文が書き直された後の条件
* `ks` — その組について挙がった違いの種類。例: 「説明文」 -/
theorem conditionDelta_sound (o n : GeneralItem) :
    (∀ p ∈ (conditionDelta o n).added, p ∈ n.parts ∧ p ∉ o.parts) ∧
    (∀ p ∈ (conditionDelta o n).removed, p ∈ o.parts ∧ p ∉ n.parts) ∧
    (∀ a b ks, (a, b, ks) ∈ (conditionDelta o n).changed →
      (a ∈ o.parts ∧ a ∉ n.parts) ∧ (b ∈ n.parts ∧ b ∉ o.parts) ∧ a.title = b.title ∧
      ks = partChanges a b ∧ ks ≠ []) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun a b ks h => ?_⟩
  · exact (mem_change_added _ _ p).1 (List.mem_filter.1 hp).1
  · exact (mem_change_removed _ _ p).1 (List.mem_filter.1 hp).1
  · simp only [conditionDelta, partDelta, List.mem_filterMap, Option.map_eq_some_iff,
      Prod.mk.injEq] at h
    obtain ⟨b', hb', a', hc, rfl, rfl, rfl⟩ := h
    obtain ⟨ha, ht, _⟩ := partCounterpart_some _ _ _ _ hb' hc
    have ha' := (mem_change_removed _ _ _).1 ha
    have hb := (mem_change_added _ _ _).1 hb'
    refine ⟨ha', hb, ht, rfl, fun hnil => ?_⟩
    have := partChanges_nil _ _ ht hnil
    subst this
    exact ha'.2 hb.1

/-- 題名: 条件の追加・削除・変更は、形式命題の有無にかかわらず、どの条件も、同じ内容で両方にあるか、いずれかに挙がる

**条件の追加・削除・変更は、漏れなく挙がる。** 新しい方の条件は、古い方に同じ内容で
あるか、「追加」に挙がるか、古い方の同じ題名の条件と組になって「変更」に挙がる。古い方の
条件は、新しい方に同じ内容であるか、「削除」に挙がるか、新しい方の同じ題名の条件と組に
なって「変更」に挙がる。形式命題の無い条件も同じである。

変数:
* `o` — 古い方の要件。例: `REQ-12` の以前の版
* `n` — 新しい方の要件。例: `REQ-12` の現在の版
* `p` — 新しい方の条件。例: 条件「返品は売上から除く」（形式命題なし）
* `q` — 古い方の条件。例: 条件「合計は負にならない」（形式命題 1 件） -/
theorem conditionDelta_covers (o n : GeneralItem) :
    (∀ p ∈ n.parts, p ∈ o.parts ∨ p ∈ (conditionDelta o n).added ∨
      ∃ q ∈ o.parts, q.title = p.title ∧
        (q, p, partChanges q p) ∈ (conditionDelta o n).changed) ∧
    (∀ q ∈ o.parts, q ∈ n.parts ∨ q ∈ (conditionDelta o n).removed ∨
      ∃ p ∈ n.parts, q.title = p.title ∧
        (q, p, partChanges q p) ∈ (conditionDelta o n).changed) := by
  refine ⟨fun p hp => ?_, fun q hq => ?_⟩
  · by_cases ho : p ∈ o.parts
    · exact Or.inl ho
    · have hadd : p ∈ (change o.parts n.parts).added := (mem_change_added _ _ p).2 ⟨hp, ho⟩
      cases h : partCounterpart (change o.parts n.parts).added (change o.parts n.parts).removed p with
      | none => exact Or.inr (Or.inl (List.mem_filter.2 ⟨hadd, by simp [h]⟩))
      | some q =>
        obtain ⟨hq, ht, _⟩ := partCounterpart_some _ _ _ _ hadd h
        exact Or.inr (Or.inr ⟨q, ((mem_change_removed _ _ q).1 hq).1, ht,
          List.mem_filterMap.2 ⟨p, hadd, by simp [h]⟩⟩)
  · by_cases hn : q ∈ n.parts
    · exact Or.inl hn
    · have hrem : q ∈ (change o.parts n.parts).removed := (mem_change_removed _ _ q).2 ⟨hq, hn⟩
      cases h : partCounterpart (change o.parts n.parts).removed (change o.parts n.parts).added q with
      | none => exact Or.inr (Or.inl (List.mem_filter.2 ⟨hrem, by simp [h]⟩))
      | some p =>
        obtain ⟨hp, ht, hback⟩ := partCounterpart_some _ _ _ _ hrem h
        exact Or.inr (Or.inr ⟨p, ((mem_change_added _ _ p).1 hp).1, ht.symm,
          List.mem_filterMap.2 ⟨p, hp, by simp [hback]⟩⟩)

/-- 題名: 題名がどちらの要件でもただ 1 件の条件は、内容が違えば「変更」として組で挙がる

**題名がどちらの要件でもただ 1 件の条件は、内容が違えば、削除と追加ではなく「変更」として挙がる。**
古い方でも新しい方でも、その題名を持つ条件が 1 件だけで、2 つの内容が違うなら、その 2 つは
組になって「変更」に挙がる。形式命題の有無は問わない。

変数:
* `o` — 古い方の要件。例: `REQ-12` の以前の版
* `n` — 新しい方の要件。例: `REQ-12` の現在の版
* `q` — 古い方の、その題名を持つただ 1 件の条件。例: 説明文が書き直される前の条件
* `p` — 新しい方の、同じ題名を持つただ 1 件の条件。例: 説明文が書き直された後の条件 -/
theorem conditionDelta_paired (o n : GeneralItem) (q p : Part)
    (ho : o.parts.filter (·.title == p.title) = [q])
    (hn : n.parts.filter (·.title == p.title) = [p]) (hne : q ≠ p) :
    (q, p, partChanges q p) ∈ (conditionDelta o n).changed := by
  obtain ⟨hr, ha⟩ := change_filter_single (·.title == p.title) o.parts n.parts q p ho hn hne
  have hp : p ∈ (change o.parts n.parts).added := by
    have : p ∈ (change o.parts n.parts).added.filter (·.title == p.title) := by rw [ha]; simp
    exact (List.mem_filter.1 this).1
  simp only [conditionDelta, partDelta, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  exact ⟨p, hp, q, by simp [partCounterpart, hr, ha], rfl, rfl, rfl⟩

/-- 意味: 同じ要件の古い方 `o` と新しい方 `n` で、条件の一覧は違うのに、追加・削除・変更として挙がる条件が 1 つも無いかどうか。これが成り立つのは、両方が同じ条件を持ち、違うのが条件の並び順か、同じ内容の条件の数だけのときである（`conditionsRearranged_iff`）。

例: 2 つの条件の順序だけを入れ替えた要件では成り立つ。条件を 1 件追加した要件では成り立たない。 -/
def conditionsRearranged (o n : GeneralItem) : Bool :=
  decide (o.parts ≠ n.parts) && decide (conditionDelta o n = ⟨[], [], []⟩)

/-- 題名: 条件の並びが「並び替えだけ」とされるのは、並びは違うが、両方が同じ条件を持つとき、かつそのときに限る

**条件の一覧が違うのに条件の違いが 1 つも挙がらないのは、両方が同じ条件を持つときに限る。**
つまり、古い方の条件はすべて同じ内容で新しい方にあり、新しい方の条件はすべて同じ内容で
古い方にあって、違うのは並び順か、同じ内容の条件の数だけである。逆も成り立つ。

変数:
* `o` — 古い方の要件。例: `REQ-12` の以前の版
* `n` — 新しい方の要件。例: `REQ-12` の現在の版（条件の順序だけを入れ替えたもの）
* `p` — 条件。例: 条件「合計は負にならない」（形式命題 1 件） -/
theorem conditionsRearranged_iff (o n : GeneralItem) :
    conditionsRearranged o n = true ↔ o.parts ≠ n.parts ∧ ∀ p, p ∈ o.parts ↔ p ∈ n.parts := by
  simp only [conditionsRearranged, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨fun h p => ?_, fun h => ?_⟩
  · have hc := conditionDelta_covers o n
    have ha : (conditionDelta o n).added = [] := by rw [h]
    have hr : (conditionDelta o n).removed = [] := by rw [h]
    have hch : (conditionDelta o n).changed = [] := by rw [h]
    constructor
    · intro hp
      rcases hc.2 p hp with h1 | h1 | ⟨_, _, _, h1⟩
      · exact h1
      · simp [hr] at h1
      · simp [hch] at h1
    · intro hp
      rcases hc.1 p hp with h1 | h1 | ⟨_, _, _, h1⟩
      · exact h1
      · simp [ha] at h1
      · simp [hch] at h1
  · have := (change_empty_iff o.parts n.parts).2 h
    simp [conditionDelta, partDelta, this.1, this.2]

/-! ### What changed of the outline of purposes

The entries of the outline (purposes, goals, means) are compared like the conditions of a
requirement. **The rule of matching is the identifier and nothing else**: an entry of the
old outline and one of the new outline are one entry that changed if they differ, have the
same identifier, and each side has exactly one differing entry with that identifier;
otherwise they are listed as removed and added. What differs is named by kind. This
compares what the author wrote; it decides nothing about whether a purpose is achieved or
whether the requirements below it are the right ones. -/

/-- What differs between two entries of the outline with the same identifier.

意味: 識別子が同じ 2 つの項目（目的・目標・手段。古い方と新しい方）の間で、何が違うかの種類。 -/
inductive PurposeChange where
  /-- What the author says it is (purpose, goal, means).

  意味: 作成者が書いた種別（目的・目標・手段）が違う。 -/
  | kind
  /-- 意味: 題名が違う。 -/
  | title
  /-- 意味: 説明（説明文、または役割ごとに分けた説明）が違う。 -/
  | about
  /-- 意味: 親の項目が違う。 -/
  | parent
  /-- The requirements it refers to, as a list.

  意味: 挙げている要件の一覧が違う（要件とのつながりの変更）。 -/
  | requirements
  /-- 意味: 関わる検証対象の一覧が違う。 -/
  | targets
  deriving DecidableEq, Repr

/-- 意味: 識別子が同じ 2 つの項目 `o`（古い方）と `n`（新しい方）について、違いの種類を挙げる。

例: 説明文が書き直され、挙げている要件が 1 件減った手段なら「説明文」と「挙げている要件」の 2 つ。 -/
def purposeChanges (o n : Purpose) : List PurposeChange :=
  (if o.kind = n.kind then [] else [.kind]) ++
  (if o.title = n.title then [] else [.title]) ++
  (if o.about = n.about ∧ o.description = n.description then [] else [.about]) ++
  (if o.parent = n.parent then [] else [.parent]) ++
  (if o.requirements = n.requirements then [] else [.requirements]) ++
  (if o.targets = n.targets then [] else [.targets])

/-- 題名: 同じ識別子の 2 つの項目で、違いの種類が 1 つも挙がらなければ、2 つは同じである

**違いの種類が 1 つも挙がらなければ、2 つの項目は同じである。**

変数:
* `o` — 古い方の項目。例: 手段 `G3-3`（要件 3 件を挙げる）
* `n` — 新しい方の、同じ識別子の項目。例: 手段 `G3-3`（要件 2 件を挙げる） -/
theorem purposeChanges_nil (o n : Purpose) (hi : o.id = n.id) (h : purposeChanges o n = []) :
    o = n := by
  simp only [purposeChanges, List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false,
    Decidable.not_not] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  cases o; cases n
  simp_all

/-- 意味: 目的の構成（目的・目標・手段）の違い。追加された項目、削除された項目、変更された項目（古い方、新しい方、違いの種類）。

例: 「手段 1 件が削除、目標 1 件は説明文が変更」という結果。 -/
structure PurposeDelta where
  /-- 意味: 新しい方にだけある項目。 -/
  added : List Purpose
  /-- 意味: 古い方にだけある項目。 -/
  removed : List Purpose
  /-- Old, new, and what differs.

  意味: 識別子で対応づけられた、違いのある項目の組。古い方、新しい方、違いの種類。 -/
  changed : List (Purpose × Purpose × List PurposeChange)
  deriving DecidableEq, Repr

/-- The entry of the other list with the same identifier, if both lists have exactly one. -/
def purposeCounterpart (own other : List Purpose) (g : Purpose) : Option Purpose :=
  match other.filter (·.id == g.id), own.filter (·.id == g.id) with
  | [x], [_] => some x
  | _, _ => none

def purposeDelta (c : Change Purpose) : PurposeDelta :=
  { added := c.added.filter fun n => (purposeCounterpart c.added c.removed n).isNone
    removed := c.removed.filter fun o => (purposeCounterpart c.removed c.added o).isNone
    changed := c.added.filterMap fun n =>
      (purposeCounterpart c.added c.removed n).map fun o => (o, n, purposeChanges o n) }

/-- 意味: 目的の構成の古い方 `old` と新しい方 `new` について、項目の違いを求める。両方に同じ内容である項目は除き、残りを識別子で対応づける。識別子が同じで違いのある項目がそれぞれちょうど 1 件ずつなら「変更」、そうでなければ「追加」「削除」として挙げる。

例: 以前の構成と現在の構成を比べ、「手段 `G4-2` が削除、目標 `G4` は説明文が変更」という結果。 -/
def goalDelta (old new : List Purpose) : PurposeDelta := purposeDelta (change old new)

theorem purposeCounterpart_some (own other : List Purpose) (p x : Purpose) (hp : p ∈ own)
    (h : purposeCounterpart own other p = some x) :
    x ∈ other ∧ x.id = p.id ∧ purposeCounterpart other own x = some p := by
  unfold purposeCounterpart at h
  split at h
  · rename_i x' y hx hy
    cases h
    have hx' : x ∈ other.filter (·.id == p.id) := by rw [hx]; simp
    have hp' : p ∈ own.filter (·.id == p.id) := by simp [hp]
    rw [hy] at hp'
    have hpy : y = p := (List.mem_singleton.1 hp').symm
    subst hpy
    simp only [List.mem_filter, beq_iff_eq] at hx'
    refine ⟨hx'.1, hx'.2, ?_⟩
    simp only [purposeCounterpart, hx'.2, hx, hy]
  · cases h

/-- 題名: 目的・目標・手段の違いに挙がるのは実際に違う項目だけで、変更として挙がる組は同じ識別子で、違いの種類が 1 つ以上ある

**目的の構成の違いに挙がるのは、実際に違う項目だけである。** 「追加」は新しい方にだけある
項目、「削除」は古い方にだけある項目である。「変更」は、古い方にだけある項目と新しい方に
だけある項目の、識別子が同じ組であり、その違いの種類が必ず 1 つ以上挙がる。

変数:
* `old` — 古い方の目的の構成。例: 以前の時点の目的・目標・手段の一覧
* `new` — 新しい方の目的の構成。例: 現在の目的・目標・手段の一覧
* `p` — 項目。例: 手段 `G4-2`
* `a` — 変更として挙がった組の、古い方の項目。例: 説明文が書き直される前の目標 `G4`
* `b` — 変更として挙がった組の、新しい方の項目。例: 説明文が書き直された後の目標 `G4`
* `ks` — その組について挙がった違いの種類。例: 「説明文」 -/
theorem goalDelta_sound (old new : List Purpose) :
    (∀ p ∈ (goalDelta old new).added, p ∈ new ∧ p ∉ old) ∧
    (∀ p ∈ (goalDelta old new).removed, p ∈ old ∧ p ∉ new) ∧
    (∀ a b ks, (a, b, ks) ∈ (goalDelta old new).changed →
      (a ∈ old ∧ a ∉ new) ∧ (b ∈ new ∧ b ∉ old) ∧ a.id = b.id ∧
      ks = purposeChanges a b ∧ ks ≠ []) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun a b ks h => ?_⟩
  · exact (mem_change_added _ _ p).1 (List.mem_filter.1 hp).1
  · exact (mem_change_removed _ _ p).1 (List.mem_filter.1 hp).1
  · simp only [goalDelta, purposeDelta, List.mem_filterMap, Option.map_eq_some_iff,
      Prod.mk.injEq] at h
    obtain ⟨b', hb', a', hc, rfl, rfl, rfl⟩ := h
    obtain ⟨ha, ht, _⟩ := purposeCounterpart_some _ _ _ _ hb' hc
    have ha' := (mem_change_removed _ _ _).1 ha
    have hb := (mem_change_added _ _ _).1 hb'
    refine ⟨ha', hb, ht, rfl, fun hnil => ?_⟩
    have := purposeChanges_nil _ _ ht hnil
    subst this
    exact ha'.2 hb.1

/-- 題名: 目的・目標・手段の項目の追加・削除・変更は、どの項目も、同じ内容で両方にあるか、いずれかに挙がる

**目的の構成の項目の追加・削除・変更は、漏れなく挙がる。** 新しい方の項目は、古い方に
同じ内容であるか、「追加」に挙がるか、古い方の同じ識別子の項目と組になって「変更」に挙がる。
古い方の項目は、新しい方に同じ内容であるか、「削除」に挙がるか、新しい方の同じ識別子の
項目と組になって「変更」に挙がる。項目が挙げている要件の一覧は項目の内容の一部なので、
要件とのつながりの変更も、こうして挙がる。

変数:
* `old` — 古い方の目的の構成。例: 以前の時点の目的・目標・手段の一覧
* `new` — 新しい方の目的の構成。例: 現在の目的・目標・手段の一覧
* `p` — 新しい方の項目。例: 手段 `G3-3`（要件 2 件を挙げる）
* `q` — 古い方の項目。例: 手段 `G4-2` -/
theorem goalDelta_covers (old new : List Purpose) :
    (∀ p ∈ new, p ∈ old ∨ p ∈ (goalDelta old new).added ∨
      ∃ q ∈ old, q.id = p.id ∧ (q, p, purposeChanges q p) ∈ (goalDelta old new).changed) ∧
    (∀ q ∈ old, q ∈ new ∨ q ∈ (goalDelta old new).removed ∨
      ∃ p ∈ new, q.id = p.id ∧ (q, p, purposeChanges q p) ∈ (goalDelta old new).changed) := by
  refine ⟨fun p hp => ?_, fun q hq => ?_⟩
  · by_cases ho : p ∈ old
    · exact Or.inl ho
    · have hadd : p ∈ (change old new).added := (mem_change_added _ _ p).2 ⟨hp, ho⟩
      cases h : purposeCounterpart (change old new).added (change old new).removed p with
      | none => exact Or.inr (Or.inl (List.mem_filter.2 ⟨hadd, by simp [h]⟩))
      | some q =>
        obtain ⟨hq, ht, _⟩ := purposeCounterpart_some _ _ _ _ hadd h
        exact Or.inr (Or.inr ⟨q, ((mem_change_removed _ _ q).1 hq).1, ht,
          List.mem_filterMap.2 ⟨p, hadd, by simp [h]⟩⟩)
  · by_cases hn : q ∈ new
    · exact Or.inl hn
    · have hrem : q ∈ (change old new).removed := (mem_change_removed _ _ q).2 ⟨hq, hn⟩
      cases h : purposeCounterpart (change old new).removed (change old new).added q with
      | none => exact Or.inr (Or.inl (List.mem_filter.2 ⟨hrem, by simp [h]⟩))
      | some p =>
        obtain ⟨hp, ht, hback⟩ := purposeCounterpart_some _ _ _ _ hrem h
        exact Or.inr (Or.inr ⟨p, ((mem_change_added _ _ p).1 hp).1, ht.symm,
          List.mem_filterMap.2 ⟨p, hp, by simp [hback]⟩⟩)

/-- 題名: 識別子がどちらの構成でもただ 1 件の項目は、内容が違えば「変更」として組で挙がる

**識別子がどちらの構成でもただ 1 件の項目は、内容が違えば、削除と追加ではなく「変更」として挙がる。**
古い方でも新しい方でも、その識別子を持つ項目が 1 件だけで、2 つの内容が違うなら、その 2 つは
組になって「変更」に挙がる。

変数:
* `old` — 古い方の目的の構成。例: 以前の時点の目的・目標・手段の一覧
* `new` — 新しい方の目的の構成。例: 現在の目的・目標・手段の一覧
* `q` — 古い方の、その識別子を持つただ 1 件の項目。例: 説明文が書き直される前の目標 `G4`
* `p` — 新しい方の、同じ識別子を持つただ 1 件の項目。例: 説明文が書き直された後の目標 `G4` -/
theorem goalDelta_paired (old new : List Purpose) (q p : Purpose)
    (ho : old.filter (·.id == p.id) = [q]) (hn : new.filter (·.id == p.id) = [p]) (hne : q ≠ p) :
    (q, p, purposeChanges q p) ∈ (goalDelta old new).changed := by
  obtain ⟨hr, ha⟩ := change_filter_single (·.id == p.id) old new q p ho hn hne
  have hp : p ∈ (change old new).added := by
    have : p ∈ (change old new).added.filter (·.id == p.id) := by rw [ha]; simp
    exact (List.mem_filter.1 this).1
  simp only [goalDelta, purposeDelta, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  exact ⟨p, hp, q, by simp [purposeCounterpart, hr, ha], rfl, rfl, rfl⟩

/-- 意味: 新しい方の要件のうち、古い方に同じキー（索引・検証対象・識別子）の要件がちょうど 1 件あるものについて、その要件を挙げている項目（目的・目標・手段）の識別子の一覧が違うものを、新しい方の要件、古い方の一覧、新しい方の一覧の組で挙げる。古い方に同じキーの要件が 1 件でないときは、対応づけない。確かめるのは古い方の件数だけである: 新しい方に同じキーの要件が複数あれば、そのそれぞれが、古い方の 1 件と対応づけられる（同じキーの要件が複数あることは、構造上の問題として別に報告される）。

例: `REQ-16` を挙げる項目が「`G4-2`、`G5-1`」から「`G4-3`、`G5-1`」に変わった、という結果。 -/
def linkChanges (old new : Project) : List (GeneralItem × List String × List String) :=
  new.general.filterMap fun g =>
    match old.general.filter (·.key == g.key) with
    | [o] =>
      let a := goalsOf old.goals o
      let b := goalsOf new.goals g
      if a = b then none else some (g, a, b)
    | _ => none

/-- 題名: 新しい集合の最終テーブルは、どれも、新規として挙がるか、曖昧として挙がるか、古い集合のただ 1 つの成果物と比べられる

**新しい集合の最終テーブルは、すべて扱われる**: 新規である、古い集合のただ 1 つの
成果物と比較される、曖昧なものとして一覧に挙がる、のいずれかである。位置や先頭一致で
対応づけることはない。

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `old` — 古い方の要件集合のプロジェクト。例: 以前の時点の要件一式
* `new` — 新しい方の要件集合のプロジェクト。例: 現在の要件一式
* `b` — 新しい方の要件成果物。例: `sales_daily` の現在の要件
* `a` — 古い方で同じ最終テーブルを対象とする、ただ 1 件の要件成果物。例: `sales_daily` の以前の要件 -/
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

/-- 題名: 古い集合にあって新しい集合で要件が無くなった最終テーブルは、すべて削除として挙がる

古い集合にあって、新しい集合では要件が無くなった最終テーブルは、すべて一覧に挙がる。

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `old` — 古い方の要件集合のプロジェクト。例: 以前の時点の要件一式
* `new` — 新しい方の要件集合のプロジェクト。例: 現在の要件一式
* `a` — 古い方の要件成果物で、新しい方に同じ最終テーブルの成果物が無いもの。例: 廃止された `legacy_sales` の要件 -/
theorem diff_covers_removed (limit : Nat) (old new : Project) (a : Artifact)
    (ha : a ∈ old.artifacts) (h : artifactsOf new a.spec.target = []) :
    a.spec.target ∈ (diff limit old new).targetsRemoved := by
  simp only [diff, List.mem_map, List.mem_filter]
  exact ⟨a, ⟨ha, by simp [h]⟩, rfl⟩

/-- 題名: 最終テーブルに属さない要件で、追加にも影響ありにも未確認にも挙がらないものは、古い方にもあり、命題の推移的な依存も同じである

**General requirements are compared too**: one that is in neither list of the change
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
  /-- 意味: 要件成果物ごとのページの一覧。成果物 1 件につき 1 ページ。 -/
  pages : List Page
  general : List GeneralPage
  /-- Final tables with more than one requirement artifact: shown as a warning. -/
  duplicateTargets : List String
  /-- The comparison — only if a second set of requirement artifacts was named.

  意味: 比較の結果。比較の相手となる 2 つ目の要件集合が指定されたときだけあり、指定が無ければ「無し」。 -/
  diff : Option Diff
  deriving DecidableEq, Repr

/-- **The requirement catalog of a project.** `reports`: the verification reports that
were given, possibly none. `impl`: the identity of the present implementation of a
final table, if the catalog is generated for one. `baseline`: a second set of
requirement artifacts to compare with, if one was named. `limit`: the bound of the
dependency traversal of the comparison.

意味: プロジェクトの要件カタログを作る。要件成果物ごとのページ、最終テーブルに属さない要件のページ、成果物が複数ある最終テーブルの警告、基準が指定されたときの比較結果からなる。検証レポートも実装の指定も基準も、無くても作れる。

例: レポートなし・実装の指定なし・基準なしで作った、要件だけを示すカタログ。 -/
def catalog (limit : Nat) (p : Project) (reports : List Report)
    (impl : String → Option ImplIdentity) (baseline : Option Project) : Catalog :=
  { pages := p.artifacts.map (page limit p reports impl)
    general := p.general.map fun g => ⟨g, g.statements.map (statementView limit p)⟩
    duplicateTargets := duplicateTargets p
    diff := baseline.map fun old => diff limit old p }

/-- 題名: ページの分類・要件の表示・Lean の文は検証レポートにも実装の指定にもよらず、レポートが無ければどのページの結果も空

**The catalog needs no proof and no implementation**: what it shows of the
requirements depends neither on verification reports nor on an implementation, and
without reports every result is "not provided".

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `p` — カタログの対象のプロジェクト。例: 売上パイプラインの要件一式と Lean ライブラリ
* `reports` — 与えられた検証レポートの一覧（無くてもよい）。例: `sales_daily` についてのレポート 2 件
* `impl` — 最終テーブル名から、カタログの対象とする実装の識別情報を引く表（指定が無いテーブルは「無し」）。例: `sales_daily` には実装の版 v12、他は指定なし
* `baseline` — 比較の相手として指定された 2 つ目の要件集合（指定が無ければ「無し」）。例: 以前の時点の要件一式
* `x` — レポートを与えずに作ったカタログのページ。例: `sales_daily` の要件ページ -/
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

/-- 題名: 比較の相手が無ければ比較は無く、あれば与えられた二つの集合の比較であり、どちらでもページは同じ

**Without a second set there is no comparison**; with one, it is the comparison of
exactly the two sets given.

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `p` — カタログの対象のプロジェクト。例: 売上パイプラインの要件一式と Lean ライブラリ
* `reports` — 与えられた検証レポートの一覧（無くてもよい）。例: `sales_daily` についてのレポート 2 件
* `impl` — 最終テーブル名から、カタログの対象とする実装の識別情報を引く表（指定が無いテーブルは「無し」）。例: `sales_daily` には実装の版 v12、他は指定なし
* `old` — 比較の相手として指定される 2 つ目の要件集合。例: 以前の時点の要件一式 -/
theorem catalog_without_baseline (limit : Nat) (p : Project) (reports : List Report)
    (impl : String → Option ImplIdentity) (old : Project) :
    (catalog limit p reports impl none).diff = none ∧
    (catalog limit p reports impl (some old)).diff = some (diff limit old p) ∧
    (catalog limit p reports impl (some old)).pages = (catalog limit p reports impl none).pages :=
  ⟨rfl, rfl, rfl⟩

/-- 題名: どの要件成果物にも、その仕様・分類・結果の一覧をそのまま持つページがカタログにある

**Every requirement artifact has its page, and the page identifies it**: it carries
the artifact in full, so no two artifacts share a page — also when two artifacts name
the same final table.

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `p` — カタログの対象のプロジェクト。例: 売上パイプラインの要件一式と Lean ライブラリ
* `reports` — 与えられた検証レポートの一覧（無くてもよい）。例: `sales_daily` についてのレポート 2 件
* `impl` — 最終テーブル名から、カタログの対象とする実装の識別情報を引く表（指定が無いテーブルは「無し」）。例: `sales_daily` には実装の版 v12、他は指定なし
* `baseline` — 比較の相手として指定された 2 つ目の要件集合（指定が無ければ「無し」）。例: 以前の時点の要件一式
* `a` — プロジェクトの要件成果物。例: `sales_daily` の要件一式
* `x` — カタログの中の、その成果物のページ。例: `sales_daily` の要件ページ -/
theorem page_of_artifact (limit : Nat) (p : Project) (reports : List Report)
    (impl : String → Option ImplIdentity) (baseline : Option Project) (a : Artifact)
    (ha : a ∈ p.artifacts) :
    ∃ x ∈ (catalog limit p reports impl baseline).pages,
      x.view.spec = a.spec ∧ x.group = a.group ∧
      x.results = resultsOf a (impl a.spec.target) reports := by
  simp only [catalog, List.mem_map]
  exact ⟨_, ⟨a, ha, rfl⟩, rfl, rfl, rfl⟩

/-- 題名: 要件成果物を構成するどの Lean の文も、その成果物のページに表示される

Every Lean text of an artifact is on its page.

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `p` — カタログの対象のプロジェクト。例: 売上パイプラインの要件一式と Lean ライブラリ
* `reports` — 与えられた検証レポートの一覧（無くてもよい）。例: `sales_daily` についてのレポート 2 件
* `impl` — 最終テーブル名から、カタログの対象とする実装の識別情報を引く表（指定が無いテーブルは「無し」）。例: `sales_daily` には実装の版 v12、他は指定なし
* `a` — プロジェクトの要件成果物。例: `sales_daily` の要件一式
* `d` — その成果物を構成する Lean の文の内容識別子。例: 命題「合計は負にならない」の文の内容識別子 -/
theorem statement_on_page (limit : Nat) (p : Project) (reports : List Report)
    (impl : String → Option ImplIdentity) (a : Artifact) (d : Digest)
    (hd : d ∈ statementDigests a) :
    statementView limit p d ∈ (page limit p reports impl a).statements := by
  simp only [page, List.mem_map]
  exact ⟨d, hd, rfl⟩

/-! ### Lists over the whole project -/

/-- All requirements: final table, feature, and the proposition as shown.

意味: カタログ全体の要件の命題の一覧。各命題に、最終テーブル名と機能・領域の名前を添える。

例: （`sales_daily`、「売上」、命題「合計は負にならない」の表示）。 -/
def Catalog.propositions (c : Catalog) : List (String × String × PropView) :=
  c.pages.flatMap fun x => x.view.propositions.map fun v => (x.view.spec.target, x.group, v)

/-- 意味: カタログ全体の、明示された前提の一覧。各前提に、その前提を置く要件の最終テーブル名を添える。

例: （`sales_daily`、前提「注文 ID は一意」）。 -/
def Catalog.assumptions (c : Catalog) : List (String × (String × Digest)) :=
  c.pages.flatMap fun x => x.view.assumptions.map fun v => (x.view.spec.target, v)

/-- Definitions, each with the final table whose requirement depends on it, directly or
transitively — as far as the dependencies can be determined.

意味: カタログ全体の定義の一覧。各定義に、それに直接または間接に依存する要件の最終テーブル名を添える。依存が決定できた範囲に限る。

例: （定義 `totalAmount` の内容識別子、`sales_daily`）。 -/
def Catalog.definitions (c : Catalog) : List (Digest × String) :=
  c.pages.flatMap fun x => x.statements.flatMap fun s =>
    ((s.closure.getD []).flatMap (·.2)).map fun d => (d, x.view.spec.target)

/-- Which statement depends on which entry. -/
def Catalog.dependencies (c : Catalog) : List (String × Digest × Digest) :=
  c.pages.flatMap fun x => x.statements.flatMap fun s =>
    (s.dependencies.getD []).map fun d => (x.view.spec.target, s.digest, d)

/-- Postconditions without a covering success obligation.

意味: カタログ全体の「保証されないこと」の一覧。成功の義務に覆われていない事後条件を、最終テーブル名を添えて並べる。

例: （`sales_daily`、「この条件の前提の下で、実行が成功することは示されていない」）。 -/
def Catalog.notGuaranteed (c : Catalog) : List (String × NotGuaranteed) :=
  c.pages.flatMap fun x => x.view.notGuaranteed.map fun n => (x.view.spec.target, n)

/-- Proof status of every proposition: the result and the reasons each report gives for
this key and this statement, with the relation of the report; empty: not provided. -/
def Catalog.proofStatus (c : Catalog) :
    List (String × (String × ObligationKind) ×
      List (Relation × Result × List NotProvedReason)) :=
  c.pages.flatMap fun x => x.view.propositions.map fun v =>
    (x.view.spec.target, v.key, conclusions x.results v.key v.statement)

/-- 題名: どの要件成果物の命題・明示された前提・保証されないことも、カタログ全体の一覧に載る

**The lists are complete**: every proposition, every stated assumption and every
missing success guarantee of every artifact of the project is in them.

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `p` — カタログの対象のプロジェクト。例: 売上パイプラインの要件一式と Lean ライブラリ
* `reports` — 与えられた検証レポートの一覧（無くてもよい）。例: `sales_daily` についてのレポート 2 件
* `impl` — 最終テーブル名から、カタログの対象とする実装の識別情報を引く表（指定が無いテーブルは「無し」）。例: `sales_daily` には実装の版 v12、他は指定なし
* `baseline` — 比較の相手として指定された 2 つ目の要件集合（指定が無ければ「無し」）。例: 以前の時点の要件一式
* `a` — プロジェクトの要件成果物。例: `sales_daily` の要件一式
* `e` — その成果物の命題。例: 命題「合計は負にならない」
* `x` — その成果物に明示された前提（名前と内容識別子の組）。例: 前提「注文 ID は一意」
* `n` — その成果物について、仕様から分かる「保証されないこと」。例: 事後条件「合計は負にならない」に対して成功の保証が無いこと -/
theorem lists_complete (limit : Nat) (p : Project) (reports : List Report)
    (impl : String → Option ImplIdentity) (baseline : Option Project) (a : Artifact)
    (ha : a ∈ p.artifacts) :
    (∀ e ∈ a.spec.propositions,
      (a.spec.target, a.group, propView a.spec e) ∈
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

/-- 題名: 依存をたどり切れた文が直接または間接に依存する定義は、最終テーブルとともにカタログの定義一覧に載る

**A definition is listed whenever a statement of the project depends on it**, at any
depth, provided the dependencies of that statement can be determined; if they cannot,
the statement is shown with `closure = none`.

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `p` — カタログの対象のプロジェクト。例: 売上パイプラインの要件一式と Lean ライブラリ
* `reports` — 与えられた検証レポートの一覧（無くてもよい）。例: `sales_daily` についてのレポート 2 件
* `impl` — 最終テーブル名から、カタログの対象とする実装の識別情報を引く表（指定が無いテーブルは「無し」）。例: `sales_daily` には実装の版 v12、他は指定なし
* `baseline` — 比較の相手として指定された 2 つ目の要件集合（指定が無ければ「無し」）。例: 以前の時点の要件一式
* `a` — プロジェクトの要件成果物。例: `sales_daily` の要件一式
* `d` — その成果物を構成する Lean の文の内容識別子。例: 命題「合計は負にならない」の文の内容識別子
* `r` — その文から下の依存関係をたどり切った結果（項目と、その直接の依存先の一覧）。例: 文、定義 `totalAmount`、型 `Order` とそれぞれの依存先
* `e` — その結果の中の 1 件（項目と、その直接の依存先）。例: 文と、その依存先 `totalAmount`
* `y` — その項目が直接依存する定義の内容識別子。例: 定義 `totalAmount` の内容識別子 -/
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
