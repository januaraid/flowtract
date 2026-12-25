import Flowtract.Identity
import Flowtract.Columns
import Flowtract.Reach
import Flowtract.Term
import Flowtract.Describe
import Flowtract.Schema.Compare
import Flowtract.Schema.Contracts

/-!
# Flowtract.Catalog — the requirement catalog (the viewer)

Usability for people is the job of the viewer. The viewer is a **catalog of all
requirements of a project**, generated as self-contained HTML by the command line
(`Cli.Operation.docs`), comparable to the documentation site of a data build tool: it
needs no server, no AI, no proof and no network, and it is a function of the files it is
given.

**The Lean specification is the only source of truth of a requirement.** The catalog
shows it **mechanically**: the Lean text as written, its logical structure, the
documentation comments if there are any, assumptions and conclusion, the kind of
guarantee, the definitions it refers to with their dependencies followed to the end, and the
difference to another set of requirements. It does not explain statements and does not judge
them, and it requires no natural-language text for a requirement. Reading the catalog is how
people find a requirement that is missing or a proposition that does not say what was
intended — and then correct the Lean source. It has no approve button and keeps no review
state.

## What it is made from

* the **listed requirements** of the project (`Project.general`): those of an index of the
  project, or those of its requirement systems (`Flowtract.Describe.Check.systemItems`), each
  filed under its final table, or under none;
* the **Lean library** of the project (`Project.library`, `Project.deps`): for a content
  digest the Lean text as written, its documentation comment if it has one, its
  elaborated term, and its dependencies;
* optionally, a second set of requirements to compare with.

Verification results are not an input: saved results are compared with the present object and
aggregated by `Flowtract.Verify.Saved` and `Flowtract.Verify.Status` and change no page.

## The mechanical structure of a statement

`ofTm` (`Flowtract.Term`) reads the logical structure off an elaborated term (`Tm`):
universal and existential quantification, implication, conjunction, disjunction,
negation, equivalence, equality and inequality, order relations, conditional
expressions, function application, bound variables with their types, and references to
definitions. Whatever it does not recognize stays in the tree as it is: the term is
recovered from the structure (`toTm_ofTm`), so two different statements never have the same
structure (`ofTm_injective`). `telescope` gives the leading quantified variables with their
types, the premises and the conclusion; the statement is recovered from them
(`close_telescope`). What is shown of a declaration, its complete form included, is
`Flowtract.Catalog.DeclView` (`Flowtract.Extract`).

The structure is what the term **is**, not what it means for the business.

## Comparison of two requirement sets

Flowtract keeps no history. Two sets of requirements that the user names are compared —
where the older one comes from (a Git checkout, a copy) is not Flowtract's concern:

* the requirements: added, removed, changed (`requirementDelta`). Two requirements are one
  that changed if index, final table and identifier agree and each side has exactly one
  differing requirement with them; a removed one stays listed (`requirementDelta_covers`),
  also when all requirements of a final table are gone (`requirementDelta_target`);
* of a changed requirement, the kinds of change (`itemChanges`) and the conditions that were
  added, removed or changed, with or without a formal proposition, matched by their title
  only (`conditionDelta`);
* the purposes, goals and means (`goalDelta`);
* the unchanged requirements below which something differs — **transitively**: `reach`
  follows the dependencies of the statements and of the assumptions (`GeneralItem.roots`) to
  the end (`common_compared`).

Three rules keep the comparison from saying more than it knows:

* **Unavailable is not unchanged.** If the dependencies of something reachable are not
  available in one of the sets, the requirement is listed as `unconfirmed`, not as
  unaffected (`impact_unconfirmed`).
* **Nothing is paired by taking the first match** (`requirementDelta_sound`).
* **"Possibly affected" is a statement about dependencies.** It is not a claim that the
  meaning changed, and "unaffected" is not a proof that it did not.

A removed requirement is **shown**, not forbidden: whether a requirement may be dropped is
decided by the people who review the change.
-/

namespace Flowtract.Catalog

open Flowtract Flowtract.Reach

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

/-- What a declaration made by a fixed rule of Lean says of the definition it is made from. The rule is the same for
every definition, so whoever reads the definition and knows the form knows what the declaration says.

意味: Lean が決まった規則で作る宣言の形。元の定義を読めば、その宣言が何を述べるかが分かるもの。

例: 構造体 `Order` のフィールド `amount` の取り出し。 -/
inductive Form where
  | constructor | projection | cases | index | distinct | injective | size | branches | recursion | equation
  deriving DecidableEq, Repr

def Form.all : List Form :=
  [.constructor, .projection, .cases, .index, .distinct, .injective, .size, .branches, .recursion, .equation]

/-- 意味: 出力の中での、形の名前。 -/
def Form.key : Form → String
  | .constructor => "constructor" | .projection => "projection" | .cases => "cases" | .index => "index"
  | .distinct => "distinct" | .injective => "injective" | .size => "size" | .branches => "branches"
  | .recursion => "recursion" | .equation => "equation"

/-- What the form says, in words for the reader; the definition is named beside it. -/
def Form.says : Form → String
  | .constructor => "元の定義に書かれたとおりの中身から、その型の値を作るもの。"
  | .projection => "元の定義に書かれた、その名前のフィールドの値を取り出すもの。"
  | .cases => "元の定義の型の値を、作り方（構成子）ごとに分けて扱うための、Lean の決まった規則。"
  | .index => "元の定義の型の値が、書かれた順で何番目の作り方（構成子）によるかを表す番号（先頭が 0）。"
  | .distinct => "元の定義の型について、作り方（構成子）の違う値は等しくないこと、作り方の同じ値が等しければ中身も等しいことを述べる、Lean の決まった規則。"
  | .injective => "元の定義の型について、同じ作り方（構成子）による 2 つの値が等しければ、中身も等しいことを述べる定理。"
  | .size => "元の定義の型の値の大きさを数えるもの。再帰が止まることを示すために使う。"
  | .branches => "元の宣言の中に書かれた場合分けを、Lean が取り出したもの。どの場合があるかは、元の宣言の原文に書かれている。"
  | .recursion => "元の定義に書かれた再帰を、必ず止まることが分かる形へ Lean が書き直したもの。何を求めるかは、元の定義の原文に書かれている。"
  | .equation => "元の定義が定める値を、等式として述べる定理。"

theorem Form.key_injective : ∀ a b : Form, a.key = b.key → a = b := by intro a b; cases a <;> cases b <;> simp [Form.key]

theorem Form.mem_all (f : Form) : f ∈ Form.all := by cases f <;> decide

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
(`SpecIdentity`), not by this.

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
  /-- The assumptions it is stated under, by content identity: the common ones of its
  requirement system and those of its own propositions.

  意味: この要件の命題が置く前提の内容識別子。要件体系の共通の前提と、命題だけに置く前提を合わせたもの。 -/
  premises : List Digest := []
  /-- The names of the common assumptions of its requirement system: they hold for each of its
  propositions.

  意味: 要件体系の共通の前提の名前。この要件のどの命題も、これらの前提のもとで述べられている。 -/
  commonPremises : List String := []
  /-- The names of its statements and assumptions that could not be read.

  意味: この要件が挙げる文と前提のうち、読み取れなかったものの名前。 -/
  missing : List String := []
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
  /-- 意味: 仕様が述べる、最終テーブルの出力の列（名前と型、順序どおり）。検証の結果が無くても示せる。要件の文から読み取れ
  なければ「なし」。 -/
  columns : Option (List OutputColumn) := none
  /-- 意味: 仕様が述べる出力の列の問題（`Spec.System.columnProblems`）を、画面に示す文にしたもの。 -/
  columnProblems : List String := []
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

/-- 意味: カタログの元になるプロジェクト 1 つ分の情報。索引に載った要件、Lean ライブラリ（内容識別子から宣言を引く表）、依存関係、検証対象の説明、目的の構成をまとめたもの。

例: 売上パイプラインのプロジェクト（索引の要件 5 件）。 -/
structure Project where
  general : List GeneralItem
  /-- The library entry with a given content digest.

  意味: 内容識別子から Lean ライブラリの項目を引く表。項目が無い（入手できない）ときは「無し」を返す。 -/
  library : Digest → Option Entry
  /-- The content digests an entry depends on.

  意味: 内容識別子から、その項目が直接依存する項目の内容識別子の一覧を引く表。依存の情報が入手できないときは「無し」を返す（「依存なし」とは区別する）。 -/
  deps : Digest → Option (List Digest)
  /-- The declarations of the Lean distribution, which are identified by the version of Lean.

  意味: 内容識別子の項目が、Lean の配布物にある宣言か。 -/
  distributed : Digest → Bool := fun _ => false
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

/-- What the page of a requirement holds for one of its statements. The statement itself —
text, documentation comment, title, structure, references — is shown as the declaration with
this content identity (`Flowtract.Catalog.DeclView`), which is written once, in its module.

意味: 要件の文 1 つについて、要件のページが持つもの。内容識別子と、宣言が手に入るかどうか。
原文・説明コメント・構造・参照は、同じ内容識別子を持つ宣言の表示が示す。 -/
structure StatementView where
  digest : Digest
  /-- The library has an entry for it. -/
  available : Bool
  deriving DecidableEq, Repr

/-- 意味: 内容識別子 `d` の文について、要件のページが持つものを作る。 -/
def statementView (p : Project) (d : Digest) : StatementView :=
  { digest := d, available := (p.library d).isSome }

structure GeneralPage where
  item : GeneralItem
  statements : List StatementView
  deriving DecidableEq, Repr

/-! ## Comparison of two requirement sets

The comparison is of two sets of requirements that are **given**; Flowtract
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

/-! ### The two sets -/

/-- What a requirement rests on: its statements and its assumptions.

意味: 要件が拠って立つ宣言。比較で、影響を調べるときの起点になる。文と前提。 -/
def GeneralItem.roots (g : GeneralItem) : List Digest := g.statements ++ g.premises

/-- A requirement that is in both sets, with what was found of its statements, its assumptions and
everything below them. Whatever else differs of the requirement plays no part.

意味: 両方の集合にある要件 1 つについて、文と前提とそれらの依存を比べた結果。古い方と新しい方の要件と、影響の判定。要件の題名や説明が同時に変わっていても、判定は変わらない。 -/
structure ItemImpact where
  old : GeneralItem
  new : GeneralItem
  impact : Impact
  deriving DecidableEq, Repr

/-- If one of the two names something that could not be read, the impact is unconfirmed.

意味: 同じ要件の古い方 `o` と新しい方 `n` の、影響の判定。どちらかの文か前提に、読み取れなかったものがあれば「影響未確認」である。 -/
def itemImpact (limit : Nat) (old new : Project) (o n : GeneralItem) : Impact :=
  if o.missing = [] ∧ n.missing = [] then impact limit old new o.roots n.roots else .unconfirmed

/-- `r`: what is below `roots` in `own`. Nothing in it is new or changed against `other`, the roots
themselves and the Lean distribution left out.

意味: 依存の全体 `r`（起点 `roots`、集合 `own`）のうち、起点自身と Lean の配布物の宣言を除くすべてが、もう一方の集合 `other` にも同じ内容であるか。 -/
def sameBelow (own other : Project) (roots : List Digest) (r : List (Digest × List Digest)) : Bool :=
  r.all fun e => roots.contains e.1 || own.distributed e.1 || (other.deps e.1).isSome

/-- Only the statements and assumptions themselves differ, which the change of the requirement names
(`itemChanges`): nothing more is to be said of what is below them.

意味: 同じ要件の古い方 `o` と新しい方 `n` で、違うのが要件自身の文か前提だけで、その下の定義に違いが無いか。読み取れなかったものがあるとき、依存をたどりきれないときは、偽である。 -/
def onlyOwn (limit : Nat) (old new : Project) (o n : GeneralItem) : Bool :=
  o.missing == [] && n.missing == [] && o.roots != n.roots &&
    match reach old.deps limit o.roots [], reach new.deps limit n.roots [] with
    | some x, some y => sameBelow old new o.roots x && sameBelow new old n.roots y
    | _, _ => false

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
  /-- The assumptions: one was added, removed or changed in content, or a proposition is stated
  under others than before, also when the requirement had them already for another proposition
  (`premisesDiffer`). The range of inputs the requirement is guaranteed for may have changed.

  意味: 前提が違う（加わった、外れた、内容が変わった、ほかの命題へ移った・広がった）。保証される入力の範囲が変わった可能性がある。 -/
  | premises
  /-- Only the order in which assumptions are written, or whether they are written as common or
  for each proposition.

  意味: 前提の書き方だけが違う（並び順、共通の前提として書くか命題ごとに書くか）。どの命題が置く前提も同じである。 -/
  | premisePlacement
  /-- Which of its declarations could not be read. -/
  | unread
  /-- The structured description of the requirement. -/
  | description
  deriving DecidableEq, Repr

/-! #### Assumptions, proposition by proposition -/

/-- 意味: 要件の形式命題のすべて。 -/
def GeneralItem.propositions (g : GeneralItem) : List PropositionInfo :=
  g.parts.flatMap (·.propositions)

/-- 意味: 要件 `g` の命題 `p` が置く前提の名前。要件体系の共通の前提と、その命題だけに置く前提。 -/
def GeneralItem.premisesOf (g : GeneralItem) (p : PropositionInfo) : List String :=
  g.commonPremises ++ p.assumptions

/-- A proposition that is stated under other assumptions than before.

意味: 置く前提が変わった命題 1 つ。識別子、種類、加わった前提と外れた前提の名前。 -/
structure PremiseMove where
  proposition : String
  kind : String
  added : List String
  removed : List String
  deriving DecidableEq, Repr

/-- 意味: 識別子と種類が同じ命題ごとに、置く前提を、古い方 `o` と新しい方 `n` で比べる。違いのある命題だけを挙げる。 -/
def premiseMoves (o n : GeneralItem) : List PremiseMove :=
  n.propositions.flatMap fun p =>
    (o.propositions.filter fun q => q.id == p.id && q.kind == p.kind).filterMap fun q =>
      let c := change (o.premisesOf q) (n.premisesOf p)
      if c.added = [] ∧ c.removed = [] then none
      else some ⟨p.id, p.kind, c.added.eraseDups, c.removed.eraseDups⟩

/-- 意味: 要件 `own` の命題のうち、識別子と種類が同じ命題が要件 `other` に無いもの。 -/
def unpairedPropositions (own other : GeneralItem) : List PropositionInfo :=
  own.propositions.filter fun p => !other.propositions.any fun q => q.id == p.id && q.kind == p.kind

/-- 意味: 対応する命題の無い新しい命題が置く前提のうち、対応する命題の無い古い命題のどれも置いていなかったもの。識別子を変えた命題に加わった前提は、ここに入る。対応する命題の無い古い命題が無ければ（命題が増えただけなら）、空である。 -/
def replacedPremises (o n : GeneralItem) : List String :=
  if unpairedPropositions o n = [] then []
  else ((unpairedPropositions n o).flatMap n.premisesOf).filter fun a =>
    !((unpairedPropositions o n).flatMap o.premisesOf).contains a

/-- 意味: 2 つの要件の前提が違うか。前提の内容が違うか、同じ命題の置く前提が違うか、識別子の変わった命題に、前の命題に無かった前提があるとき。並び順の違いは数えない。 -/
def premisesDiffer (o n : GeneralItem) : Bool :=
  decide (¬ ((change o.premises n.premises).added = [] ∧
    (change o.premises n.premises).removed = [] ∧ premiseMoves o n = [] ∧ replacedPremises o n = []))

/-- What a proposition is, apart from its assumptions. -/
def PropositionInfo.core (p : PropositionInfo) : String × String × String :=
  (p.id, p.kind, p.statement)

/-- 意味: 2 つの要件が挙げている文と命題（前提を除く）が、条件ごとに同じか。 -/
def sameStatements (o n : GeneralItem) : Prop :=
  o.statements = n.statements ∧
    o.parts.map (fun p => (p.statements, p.propositions.map (·.core))) =
      n.parts.map (fun p => (p.statements, p.propositions.map (·.core)))

instance (o n : GeneralItem) : Decidable (sameStatements o n) :=
  inferInstanceAs (Decidable (_ ∧ _))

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
  (if sameStatements o n then [] else [.statements]) ++
  (if o.description = n.description then [] else [.description]) ++
  (if premisesDiffer o n then [.premises]
    else if sameStatements o n ∧ ¬ (o.premises = n.premises ∧
        o.commonPremises = n.commonPremises ∧ o.parts.map (fun p => (p.statements, p.propositions)) =
          n.parts.map (fun p => (p.statements, p.propositions))) then [.premisePlacement]
    else []) ++
  (if o.missing = n.missing then [] else [.unread])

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
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h3'⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  have h9' : o.premises = n.premises ∧ o.commonPremises = n.commonPremises ∧
      o.parts.map (fun p => (p.statements, p.propositions)) =
        n.parts.map (fun p => (p.statements, p.propositions)) := by
    by_cases hd : premisesDiffer o n = true
    · simp [hd] at h9
    · simp only [hd, Bool.false_eq_true, ite_false, ite_eq_right_iff, reduceCtorEq,
        imp_false] at h9
      exact Decidable.byContradiction fun hc => h9 ⟨h7, hc⟩
  have hp := parts_eq _ _ h6 h9'.2.2
  have hs := h7.1
  have hp1 := h9'.1
  have hp2 := h9'.2.1
  simp only [GeneralItem.key, Prod.mk.injEq] at hk
  cases o; cases n
  simp_all

/-- 題名: 前提の違いは、内容の違いも、ほかの命題へ移ったり広がったりした違いも、必ず「前提」の変更として名指され、同じ識別子の命題については、何が加わり何が外れたかも挙がる

**同じ命題が前と違う前提のもとで述べられていれば、必ず前提の変更として名指す。** その要件が、別の命題の
ためにその前提を前から置いていた場合も、共通の前提と命題だけの前提のあいだで置き場所が変わって、別の命題の
前提が変わった場合も同じである。命題は、識別子と種類で対応づける。対応する命題の無くなった命題と、
新しい命題があるとき、新しい命題に、無くなったどの命題にも無かった前提があれば、それも前提の変更と
して名指す。

変数:
* `o` — 古い方の要件。例: `R-01` の以前の版
* `n` — 新しい方の要件。例: `R-01` の現在の版
* `d` — 前提の内容識別子。例: `Shop.ordersLarge` の内容識別子
* `q` — 古い方の命題。例: 以前の `R-01.positive`
* `p` — 新しい方の、同じ識別子と種類の命題。例: 現在の `R-01.positive`
* `a` — 前提の名前。例: `Shop.ordersLarge`
* `m` — 置く前提が変わった命題として挙がったもの。例: `R-01.positive` に `Shop.ordersLarge` が加わったこと -/
theorem premise_change_named (o n : GeneralItem) :
    (∀ d, (d ∈ n.premises ∧ d ∉ o.premises ∨ d ∈ o.premises ∧ d ∉ n.premises) →
      .premises ∈ itemChanges o n) ∧
    (∀ q ∈ o.propositions, ∀ p ∈ n.propositions, q.id = p.id → q.kind = p.kind → ∀ a,
      (a ∈ n.premisesOf p → a ∉ o.premisesOf q → .premises ∈ itemChanges o n ∧
        ∃ m ∈ premiseMoves o n, m.proposition = p.id ∧ m.kind = p.kind ∧ a ∈ m.added) ∧
      (a ∈ o.premisesOf q → a ∉ n.premisesOf p → .premises ∈ itemChanges o n ∧
        ∃ m ∈ premiseMoves o n, m.proposition = p.id ∧ m.kind = p.kind ∧ a ∈ m.removed)) ∧
    ∀ p ∈ unpairedPropositions n o, unpairedPropositions o n ≠ [] → ∀ a ∈ n.premisesOf p,
      (∀ q ∈ unpairedPropositions o n, a ∉ o.premisesOf q) → .premises ∈ itemChanges o n := by
  have named : premisesDiffer o n = true → ItemChange.premises ∈ itemChanges o n := by
    intro h; simp [itemChanges, h]
  have move : ∀ q ∈ o.propositions, ∀ p ∈ n.propositions, q.id = p.id → q.kind = p.kind →
      ¬ ((change (o.premisesOf q) (n.premisesOf p)).added = [] ∧
        (change (o.premisesOf q) (n.premisesOf p)).removed = []) →
      (⟨p.id, p.kind, (change (o.premisesOf q) (n.premisesOf p)).added.eraseDups,
        (change (o.premisesOf q) (n.premisesOf p)).removed.eraseDups⟩ : PremiseMove) ∈
          premiseMoves o n := by
    intro q hq p hp hi hk hne
    refine List.mem_flatMap.2 ⟨p, hp, List.mem_filterMap.2 ⟨q, ?_, by simp only [hne, ite_false]⟩⟩
    exact List.mem_filter.2 ⟨hq, by simp [hi, hk]⟩
  have moved : ∀ m, m ∈ premiseMoves o n → premisesDiffer o n = true := by
    intro m hm
    simp only [premisesDiffer, decide_eq_true_eq]
    rintro ⟨_, _, h, _⟩
    rw [h] at hm; cases hm
  refine ⟨fun d hd => named ?_, fun q hq p hp hi hk a => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩,
    fun p hp hne a ha hno => named ?_⟩
  · simp only [premisesDiffer, decide_eq_true_eq]
    rintro ⟨ha, hr, _⟩
    rcases hd with hd | hd
    · have := (mem_change_added o.premises n.premises d).2 hd
      rw [ha] at this; cases this
    · have := (mem_change_removed o.premises n.premises d).2 hd
      rw [hr] at this; cases this
  · have hm := (mem_change_added (o.premisesOf q) (n.premisesOf p) a).2 ⟨h1, h2⟩
    have hin := move q hq p hp hi hk (by rintro ⟨h, _⟩; rw [h] at hm; cases hm)
    exact ⟨named (moved _ hin), _, hin, rfl, rfl, List.mem_eraseDups.2 hm⟩
  · have hm := (mem_change_removed (o.premisesOf q) (n.premisesOf p) a).2 ⟨h1, h2⟩
    have hin := move q hq p hp hi hk (by rintro ⟨_, h⟩; rw [h] at hm; cases hm)
    exact ⟨named (moved _ hin), _, hin, rfl, rfl, List.mem_eraseDups.2 hm⟩
  · have hin : a ∈ replacedPremises o n := by
      simp only [replacedPremises, hne, ite_false]
      refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨p, hp, ha⟩, ?_⟩
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      rintro h
      obtain ⟨q, hq, hqa⟩ := List.mem_flatMap.1 h
      exact hno q hq hqa
    simp only [premisesDiffer, decide_eq_true_eq]
    rintro ⟨_, _, _, h⟩
    rw [h] at hin; cases hin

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

/-- 意味: 要件の古い方の一覧 `old` と新しい方の一覧 `new` の違い。両方に同じ内容である要件は除き、残りをキー（索引・最終テーブル・識別子）で対応づける。キーが同じで違いのある要件がそれぞれちょうど 1 件ずつなら「変更」、そうでなければ「追加」「削除」として挙げる。最終テーブルはキーの一部なので、別の最終テーブルの要件とは組にならない。

例: 以前の要件一式と現在の要件一式を比べ、「`REQ-04` が削除、`REQ-12` は条件の文が変更」という結果。 -/
def requirementDelta (old new : List GeneralItem) : ItemDelta := itemDelta (change old new)

theorem counterpart_some (own other : List GeneralItem) (g x : GeneralItem) (hg : g ∈ own)
    (h : counterpart own other g = some x) :
    x ∈ other ∧ x.key = g.key ∧ counterpart other own x = some g ∧
      other.filter (·.key == g.key) = [x] ∧ own.filter (·.key == g.key) = [g] := by
  unfold counterpart at h
  split at h
  · rename_i x' y hx hy
    cases h
    have hx' : x ∈ other.filter (·.key == g.key) := by rw [hx]; simp
    have hg' : g ∈ own.filter (·.key == g.key) := by simp [hg]
    rw [hy] at hg'
    have hgy : y = g := (List.mem_singleton.1 hg').symm
    subst hgy
    simp only [List.mem_filter, beq_iff_eq] at hx'
    exact ⟨hx'.1, hx'.2, by simp only [counterpart, hx'.2, hx, hy], hx, hy⟩
  · cases h

/-- 題名: 比較したどちらの集合のどの要件も、両方に同じ内容であるか、追加・削除・変更のいずれかに挙がる

**要件の追加・削除・変更は、漏れなく挙がる。** 古い方の要件は、新しい方に同じ内容であるか、
「削除」に挙がるか、新しい方の同じキーの要件と組になって「変更」に挙がる。無くなった要件が、比較から
消えることは無い。新しい方の要件も、「追加」と「変更」について同じである。

変数:
* `old` — 古い方の要件の一覧。例: 以前の時点の要件一式
* `new` — 新しい方の要件の一覧。例: 現在の要件一式
* `n` — 新しい方の要件。例: `REQ-12` の現在の版
* `o` — 古い方の要件。例: 現在は無い `REQ-04` -/
theorem requirementDelta_covers (old new : List GeneralItem) :
    (∀ n ∈ new, n ∈ old ∨ n ∈ (requirementDelta old new).added ∨
      ∃ o ∈ old, o.key = n.key ∧ (o, n, itemChanges o n) ∈ (requirementDelta old new).changed) ∧
    (∀ o ∈ old, o ∈ new ∨ o ∈ (requirementDelta old new).removed ∨
      ∃ n ∈ new, o.key = n.key ∧ (o, n, itemChanges o n) ∈ (requirementDelta old new).changed) := by
  refine ⟨fun n hn => ?_, fun o ho => ?_⟩
  · by_cases hold : n ∈ old
    · exact Or.inl hold
    · have hadd : n ∈ (change old new).added := (mem_change_added _ _ n).2 ⟨hn, hold⟩
      cases h : counterpart (change old new).added (change old new).removed n with
      | none => exact Or.inr (Or.inl (List.mem_filter.2 ⟨hadd, by simp [h]⟩))
      | some o =>
        obtain ⟨ho, hk, _⟩ := counterpart_some _ _ _ _ hadd h
        exact Or.inr (Or.inr ⟨o, ((mem_change_removed _ _ o).1 ho).1, hk,
          List.mem_filterMap.2 ⟨n, hadd, by simp [h]⟩⟩)
  · by_cases hnew : o ∈ new
    · exact Or.inl hnew
    · have hrem : o ∈ (change old new).removed := (mem_change_removed _ _ o).2 ⟨ho, hnew⟩
      cases h : counterpart (change old new).removed (change old new).added o with
      | none => exact Or.inr (Or.inl (List.mem_filter.2 ⟨hrem, by simp [h]⟩))
      | some n =>
        obtain ⟨hn, hk, hback, _⟩ := counterpart_some _ _ _ _ hrem h
        exact Or.inr (Or.inr ⟨n, ((mem_change_added _ _ n).1 hn).1, hk.symm,
          List.mem_filterMap.2 ⟨n, hn, by simp [hback]⟩⟩)

/-- 題名: 要件の違いに挙がるのは実際に違う要件だけで、変更として挙がる組は同じキーを持ち、同じキーで違いのある要件はほかに無い

**要件の違いに挙がるのは、実際に違う要件だけである。** 「追加」は新しい方にだけある要件、「削除」は
古い方にだけある要件である。「変更」は、古い方にだけある要件と新しい方にだけある要件の、キーが同じ組で、
違いの種類が 1 つ以上挙がる。そのキーを持つ要件がほかにあれば、それは両方に同じ内容であるものだけで
ある。つまり、対応の候補が 2 件以上あるときに、先に現れたものと組にすることは無い。

変数:
* `old` — 古い方の要件の一覧。例: 以前の時点の要件一式
* `new` — 新しい方の要件の一覧。例: 現在の要件一式
* `n` — 追加として挙がった要件。例: `REQ-13`
* `o` — 削除として挙がった要件。例: `REQ-04`
* `a` — 変更として挙がった組の、古い方の要件。例: `REQ-12` の以前の版
* `b` — 変更として挙がった組の、新しい方の要件。例: `REQ-12` の現在の版
* `ks` — その組について挙がった違いの種類。例: 「条件の文」
* `g` — 組と同じキーを持つ要件。例: 重複して書かれた、もう 1 つの `REQ-12` -/
theorem requirementDelta_sound (old new : List GeneralItem) :
    (∀ n ∈ (requirementDelta old new).added, n ∈ new ∧ n ∉ old) ∧
    (∀ o ∈ (requirementDelta old new).removed, o ∈ old ∧ o ∉ new) ∧
    (∀ a b ks, (a, b, ks) ∈ (requirementDelta old new).changed →
      (a ∈ old ∧ a ∉ new) ∧ (b ∈ new ∧ b ∉ old) ∧ a.key = b.key ∧
      ks = itemChanges a b ∧ ks ≠ [] ∧
      (∀ g ∈ old, g.key = a.key → g = a ∨ g ∈ new) ∧
      (∀ g ∈ new, g.key = b.key → g = b ∨ g ∈ old)) := by
  refine ⟨fun n hn => ?_, fun o ho => ?_, fun a b ks h => ?_⟩
  · exact (mem_change_added _ _ n).1 (List.mem_filter.1 hn).1
  · exact (mem_change_removed _ _ o).1 (List.mem_filter.1 ho).1
  · simp only [requirementDelta, itemDelta, List.mem_filterMap, Option.map_eq_some_iff,
      Prod.mk.injEq] at h
    obtain ⟨b', hb', a', hc, rfl, rfl, rfl⟩ := h
    obtain ⟨ha, hk, _, hfo, hfn⟩ := counterpart_some _ _ _ _ hb' hc
    have ha' := (mem_change_removed _ _ _).1 ha
    have hb := (mem_change_added _ _ _).1 hb'
    refine ⟨ha', hb, hk, rfl, fun hnil => ?_, fun g hg hgk => ?_, fun g hg hgk => ?_⟩
    · have := itemChanges_nil _ _ hk hnil
      subst this
      exact ha'.2 hb.1
    · by_cases hgn : g ∈ new
      · exact Or.inr hgn
      · have : g ∈ (change old new).removed.filter (·.key == b'.key) :=
          List.mem_filter.2 ⟨(mem_change_removed _ _ g).2 ⟨hg, hgn⟩, by simp [hgk, hk]⟩
        rw [hfo] at this
        exact Or.inl (List.mem_singleton.1 this)
    · by_cases hgo : g ∈ old
      · exact Or.inr hgo
      · have : g ∈ (change old new).added.filter (·.key == b'.key) :=
          List.mem_filter.2 ⟨(mem_change_added _ _ g).2 ⟨hg, hgo⟩, by simp [hgk]⟩
        rw [hfn] at this
        exact Or.inl (List.mem_singleton.1 this)

/-- 題名: キーがどちらの集合でもただ 1 件の要件は、内容が違えば「変更」として組で挙がる

**キーがどちらの集合でもただ 1 件の要件は、内容が違えば、削除と追加ではなく「変更」として挙がる。**

変数:
* `old` — 古い方の要件の一覧。例: 以前の時点の要件一式
* `new` — 新しい方の要件の一覧。例: 現在の要件一式
* `o` — 古い方の、そのキーを持つただ 1 件の要件。例: `REQ-12` の以前の版
* `n` — 新しい方の、同じキーを持つただ 1 件の要件。例: `REQ-12` の現在の版 -/
theorem requirementDelta_paired (old new : List GeneralItem) (o n : GeneralItem)
    (ho : old.filter (·.key == n.key) = [o]) (hn : new.filter (·.key == n.key) = [n])
    (hne : o ≠ n) : (o, n, itemChanges o n) ∈ (requirementDelta old new).changed := by
  obtain ⟨hr, ha⟩ := change_filter_single (·.key == n.key) old new o n ho hn hne
  have hp : n ∈ (change old new).added := by
    have : n ∈ (change old new).added.filter (·.key == n.key) := by rw [ha]; simp
    exact (List.mem_filter.1 this).1
  simp only [requirementDelta, itemDelta, List.mem_filterMap, Option.map_eq_some_iff,
    Prod.mk.injEq]
  exact ⟨n, hp, o, by simp [counterpart, hr, ha], rfl, rfl, rfl⟩

/-- 題名: 一方の集合にだけ要件がある最終テーブルの要件は、すべて追加または削除として挙がる

**最終テーブルの要件がまるごと無くなっても、その要件はすべて「削除」に挙がる。** 新しい方に要件が
1 つも無い最終テーブルの、古い方の要件はすべて「削除」に、古い方に要件が 1 つも無い最終テーブルの、
新しい方の要件はすべて「追加」に挙がる。別の最終テーブルの同じ識別子の要件と組にすることは無い。

変数:
* `old` — 古い方の要件の一覧。例: 以前の時点の要件一式
* `new` — 新しい方の要件の一覧。例: 現在の要件一式
* `t` — 最終テーブルの名前。例: 廃止された `legacy_sales`
* `g` — 要件。例: `legacy_sales` の `REQ-01` -/
theorem requirementDelta_target (old new : List GeneralItem) (t : String) :
    ((∀ g ∈ new, g.target ≠ t) →
      ∀ g ∈ old, g.target = t → g ∈ (requirementDelta old new).removed) ∧
    ((∀ g ∈ old, g.target ≠ t) →
      ∀ g ∈ new, g.target = t → g ∈ (requirementDelta old new).added) := by
  have hkey : ∀ a b : GeneralItem, a.key = b.key → a.target = b.target := fun a b h =>
    congrArg (fun k => k.2.1) h
  refine ⟨fun h g hg ht => ?_, fun h g hg ht => ?_⟩
  · rcases (requirementDelta_covers old new).2 g hg with h1 | h1 | ⟨n, hn, hk, _⟩
    · exact absurd ht (h g h1)
    · exact h1
    · exact absurd ((hkey _ _ hk).symm.trans ht) (h n hn)
  · rcases (requirementDelta_covers old new).1 g hg with h1 | h1 | ⟨o, ho, hk, _⟩
    · exact absurd ht (h g h1)
    · exact h1
    · exact absurd ((hkey _ _ hk).trans ht) (h o ho)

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
  other identifiers or kinds.

  意味: 挙げている形式命題が違う（内容の識別子で比べる）。または、その識別子・種類が違う。 -/
  | statements
  /-- A proposition has other assumptions of its own.

  意味: 命題だけに置く前提が違う。 -/
  | premises
  /-- The old one has no formal proposition, the new one has.

  意味: 古い方には形式命題が無く、新しい方にはある。 -/
  | formalized
  /-- The old one has formal propositions, the new one has none.

  意味: 古い方には形式命題があり、新しい方には無い。 -/
  | unformalized
  deriving DecidableEq, Repr

/-- 意味: 題名が同じ 2 つの条件 `o`（古い方）と `n`（新しい方）について、違いの種類を挙げる。説明文の違いと、形式命題の違い（有るものが無くなった、無かったものが付いた、挙げている命題が違う、のどれか 1 つ）。命題は同じで、命題だけに置く前提が違えば、前提の違いとして挙げる。

例: 説明文が書き直され、形式命題が無くなった条件なら「説明文」と「形式命題が無くなった」の 2 つ。 -/
def partChanges (o n : Part) : List PartChange :=
  (if o.about = n.about ∧ o.description = n.description then [] else [.about]) ++
  (if o.propositions.map (fun p => (p.core, p.assumptions)) =
      n.propositions.map (fun p => (p.core, p.assumptions)) ∨
      o.propositions.map (·.core) ≠ n.propositions.map (·.core) then [] else [.premises]) ++
  (if o.statements = n.statements then
    (if o.propositions.map (·.core) = n.propositions.map (·.core) then [] else [.statements])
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
  have hinj : ∀ a b : List PropositionInfo,
      a.map (fun p => (p.core, p.assumptions)) = b.map (fun p => (p.core, p.assumptions)) → a = b :=
    fun a b hab => List.map_inj_right (f := fun p : PropositionInfo => (p.core, p.assumptions))
      (fun x y hxy => by cases x; cases y; simp_all [PropositionInfo.core]) |>.1 hab
  have hs : o.statements = n.statements ∧ o.propositions = n.propositions := by
    by_cases hs : o.statements = n.statements
    · by_cases hc : o.propositions.map (·.core) = n.propositions.map (·.core)
      · by_cases hp : o.propositions.map (fun p => (p.core, p.assumptions)) =
            n.propositions.map (fun p => (p.core, p.assumptions))
        · exact ⟨hs, hinj _ _ hp⟩
        · simp [partChanges, hs, hc, hp] at h
      · simp [partChanges, hs, hc] at h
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

/-! ### What of a change matters for the guarantee

A review asks first what a change does to the guarantee. Two things are told apart: what is written
for people (titles, purposes, explanations, scenes of use, remarks, the order), and what the
requirement says formally (its conditions, whether they have a formal proposition, the propositions,
their assumptions). A condition that was added or removed counts as the second also without a formal
proposition: what is required is another. Whether a meaning changed is not decided. -/

/-- 意味: 要件の変更のうち、保証に関わるものの種類。題名・目的・説明・利用シーン・注記の書き換えや、並び順の違いは、ここに入らない。 -/
inductive Substance where
  /-- 意味: 条件が無くなった。 -/
  | conditionRemoved
  /-- 意味: 形式命題のあった条件が、形式命題を持たなくなった。 -/
  | unformalized
  /-- 意味: 条件の挙げている形式命題が変わった。 -/
  | propositions
  /-- 意味: 命題の置く前提が変わった（`premisesDiffer`）。 -/
  | premises
  /-- 意味: 読み取れない文か前提が変わった。 -/
  | unread
  /-- 意味: 条件が加わった。 -/
  | conditionAdded
  /-- 意味: 形式命題の無かった条件に、形式命題が付いた。 -/
  | formalized
  /-- 意味: どの条件にも割り当てられていない、要件を支える文が変わった。 -/
  | supporting
  /-- 意味: 検証対象の出力の列が違う。 -/
  | outputColumns
  /-- 意味: 検証対象の出力の列に問題があり、比べられない。 -/
  | outputColumnsUnread
  /-- 意味: 宣言した入力テーブルのスキーマの、前からあった宣言が変わった。 -/
  | inputSchemas
  /-- 意味: 宣言した入力テーブルのスキーマを読み取れず、比べられない。 -/
  | inputSchemasUnread
  /-- 意味: 宣言した外部の処理の契約が、加わったか、無くなったか、変わった。 -/
  | externalContracts
  /-- 意味: 宣言した外部の処理の契約を読み取れず、比べられない。 -/
  | externalContractsUnread
  deriving DecidableEq, Repr

/-- 意味: 同じ要件の古い方 `o` と新しい方 `n` の違いのうち、保証に関わるものの種類の一覧。空なら、違いは人向けの文か並び順だけである（`substance_nil`）。失われたものから先に並ぶ。

例: 条件の形式命題が無くなり、ほかの条件に利用シーンが付いた要件なら「形式命題が無くなった」だけ。 -/
def substance (o n : GeneralItem) : List Substance :=
  let d := conditionDelta o n
  let ks := d.changed.flatMap (·.2.2)
  (if d.removed = [] then [] else [.conditionRemoved]) ++
  (if .unformalized ∈ ks then [.unformalized] else []) ++
  (if .statements ∈ ks then [.propositions] else []) ++
  (if premisesDiffer o n then [.premises] else []) ++
  (if o.missing = n.missing then [] else [.unread]) ++
  (if d.added = [] then [] else [.conditionAdded]) ++
  (if .formalized ∈ ks then [.formalized] else []) ++
  (if (change o.supporting n.supporting).added = [] ∧
      (change o.supporting n.supporting).removed = [] then [] else [.supporting])

/-- A kind of change of a condition that concerns only what is written for people.

意味: 条件の違いの種類のうち、人向けの文だけに関わるもの（説明文の違い）か。 -/
def PartChange.ofText : PartChange → Bool
  | .about => true
  | _ => false

/-- A kind of change of a requirement that concerns only what is written for people. A difference of
the guarantees is told condition by condition.

意味: 要件の違いの種類のうち、人向けの文か書き方だけに関わるものか。 -/
def ItemChange.ofText : ItemChange → Bool
  | .statements | .premises | .unread => false
  | _ => true

theorem partChanges_same (o n : Part) (h1 : PartChange.unformalized ∉ partChanges o n)
    (h2 : PartChange.statements ∉ partChanges o n) (h3 : PartChange.formalized ∉ partChanges o n) :
    o.statements = n.statements ∧ o.propositions.map (·.core) = n.propositions.map (·.core) := by
  by_cases hs : o.statements = n.statements
  · by_cases hc : o.propositions.map (·.core) = n.propositions.map (·.core)
    · exact ⟨hs, hc⟩
    · simp [partChanges, hs, hc] at h2
  · by_cases h4 : o.statements = []
    · have h5 : n.statements ≠ [] := fun h5 => hs (h4.trans h5.symm)
      have h6 : [] ≠ n.statements := fun h => h5 h.symm
      simp [partChanges, h4, h6] at h3
    · by_cases h5 : n.statements = []
      · simp [partChanges, h4, h5] at h1
      · simp [partChanges, hs, h4, h5] at h2

/-- 題名: 保証に関わる変更が 1 つも挙がらなければ、条件とその形式命題、前提、支える文、読み取れなかったものは、両方で同じである

**違いが人向けの文か並び順だけだとするのは、次のときに限る。** 古い方のどの条件にも、新しい方に同じ題名の
条件があって、同じ形式命題を持つ。その逆も成り立つ。要件を支える文は同じで、前提の変更は挙がらず、
読み取れなかったものも同じである。

変数:
* `o` — 古い方の要件。例: `REQ-12` の以前の版
* `n` — 新しい方の要件。例: 利用シーンだけを書き足した `REQ-12`
* `q` — 古い方の条件。例: 条件「合計は負にならない」（形式命題 1 件）
* `p` — 新しい方の条件。例: 条件「合計は負にならない」（形式命題 1 件、利用シーンあり）
* `d` — 要件を支える文の内容識別子。例: 補題 `sum_nonneg` の内容識別子 -/
theorem substance_nil (o n : GeneralItem) (h : substance o n = []) :
    (∀ q ∈ o.parts, ∃ p ∈ n.parts, p.title = q.title ∧ p.statements = q.statements ∧
      p.propositions.map (·.core) = q.propositions.map (·.core)) ∧
    (∀ p ∈ n.parts, ∃ q ∈ o.parts, q.title = p.title ∧ q.statements = p.statements ∧
      q.propositions.map (·.core) = p.propositions.map (·.core)) ∧
    (∀ d, d ∈ o.supporting ↔ d ∈ n.supporting) ∧
    ItemChange.premises ∉ itemChanges o n ∧ o.missing = n.missing := by
  simp only [substance, List.append_eq_nil_iff, ite_eq_left_iff, ite_eq_right_iff, reduceCtorEq,
    imp_false, Decidable.not_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hr, hu⟩, hs⟩, hp⟩, hm⟩, ha⟩, hf⟩, ht⟩ := h
  have same : ∀ q p, (q, p, partChanges q p) ∈ (conditionDelta o n).changed →
      q.statements = p.statements ∧ q.propositions.map (·.core) = p.propositions.map (·.core) :=
    fun q p hc =>
      have no : ∀ k, k ∉ (conditionDelta o n).changed.flatMap (·.2.2) → k ∉ partChanges q p :=
        fun k hk hm => hk (List.mem_flatMap.2 ⟨_, hc, hm⟩)
      partChanges_same q p (no _ hu) (no _ hs) (no _ hf)
  refine ⟨fun q hq => ?_, fun p hp' => ?_, fun d => ?_, ?_, hm⟩
  · rcases (conditionDelta_covers o n).2 q hq with h | h | ⟨p, hpn, htl, hc⟩
    · exact ⟨q, h, rfl, rfl, rfl⟩
    · rw [hr] at h; cases h
    · exact ⟨p, hpn, htl.symm, (same q p hc).1.symm, (same q p hc).2.symm⟩
  · rcases (conditionDelta_covers o n).1 p hp' with h | h | ⟨q, hqo, htl, hc⟩
    · exact ⟨p, h, rfl, rfl, rfl⟩
    · rw [ha] at h; cases h
    · exact ⟨q, hqo, htl, (same q p hc).1, (same q p hc).2⟩
  · constructor
    · intro hd
      exact Decidable.byContradiction fun hn => by
        have := (mem_change_removed _ _ d).2 ⟨hd, hn⟩
        rw [ht.2] at this; cases this
    · intro hd
      exact Decidable.byContradiction fun hn => by
        have := (mem_change_added _ _ d).2 ⟨hd, hn⟩
        rw [ht.1] at this; cases this
  · intro hin
    simp only [itemChanges, hp] at hin
    simp at hin

/-- 題名: 形式命題のあった条件が、条件ごと、または形式命題だけ無くなれば、そのことが保証に関わる変更として名指される

**形式化されていた条件は、黙って失われない。** 古い方で形式命題を持っていた条件は、新しい方に同じ題名で
形式命題を持つ条件があるか、「形式命題が無くなった」または「条件が無くなった」が挙がるかのいずれかである。

変数:
* `o` — 古い方の要件。例: `REQ-12` の以前の版
* `n` — 新しい方の要件。例: `REQ-12` の現在の版
* `q` — 古い方の、形式命題を持つ条件。例: 条件「合計は負にならない」（形式命題 1 件）
* `p` — 新しい方の、同じ題名の条件。例: 条件「合計は負にならない」（別の形式命題 1 件） -/
theorem formalization_loss_named (o n : GeneralItem) (q : Part) (hq : q ∈ o.parts)
    (hs : q.statements ≠ []) :
    (∃ p ∈ n.parts, p.title = q.title ∧ p.statements ≠ []) ∨
      Substance.unformalized ∈ substance o n ∨ Substance.conditionRemoved ∈ substance o n := by
  rcases (conditionDelta_covers o n).2 q hq with h | h | ⟨p, hpn, ht, hc⟩
  · exact Or.inl ⟨q, h, rfl, hs⟩
  · refine Or.inr (Or.inr ?_)
    have : (conditionDelta o n).removed ≠ [] := fun he => by rw [he] at h; cases h
    simp [substance, this]
  · by_cases hp : p.statements = []
    · refine Or.inr (Or.inl ?_)
      have hk : PartChange.unformalized ∈ partChanges q p := by
        simp [partChanges, hs, hp]
      have : PartChange.unformalized ∈ (conditionDelta o n).changed.flatMap (·.2.2) :=
        List.mem_flatMap.2 ⟨_, hc, hk⟩
      simp only [substance, this, ite_true, List.mem_append, List.mem_singleton, true_or, or_true]
    · exact Or.inl ⟨p, hpn, ht.symm, hp⟩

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

/-- 意味: 目的・目標・手段の違いの種類のうち、人向けの文（題名、説明）だけに関わるものか。 -/
def PurposeChange.ofText : PurposeChange → Bool
  | .title | .about => true
  | _ => false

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

/-- The requirements that are in both sets: the ones with the same content, and the pairs listed as
changed.

意味: 両方の集合にある要件の、古い方と新しい方の組の一覧。内容が同じ要件と、変更として組になった要件。 -/
def commonItems (old new : List GeneralItem) : List (GeneralItem × GeneralItem) :=
  (new.filter old.contains).map (fun g => (g, g)) ++
    (requirementDelta old new).changed.map fun c => (c.1, c.2.1)

/-- What the comparison finds besides the added, removed and changed requirements
(`requirementDelta`): what was found below every requirement that is in both sets, and the
described verification targets.

意味: 与えられた 2 つの要件の集合（古い方と新しい方）の比較のうち、文と前提の下に違いがあるか確かめられない要件と、検証対象の説明の増減。書かれているものの比較であり、意味が変わったかどうかは判定しない。 -/
structure Diff where
  /-- The requirements in both sets with a difference below their statements and assumptions, or
  where that could not be compared. One of which only these themselves differ is not repeated here:
  it is among the changed ones (`onlyOwn`). -/
  impacts : List ItemImpact
  /-- Described verification targets. A changed one is in both lists. -/
  targetInfos : Change TargetInfo := ⟨[], []⟩
  deriving DecidableEq, Repr

/-- **How the output columns that the specification states differ between two sets of
requirements**, per verification target that both describe: by position, names exactly.

意味: 両方の集合にある検証対象ごとの、仕様が述べる出力の列の違い（位置ごと。`stated` が古い方、`actual` が新しい方）。
違いの無い対象は挙げない。片方の列を読み取れていなければ、その側には列が無いものとして挙げる。 -/
def columnChanges (old new : List TargetInfo) : List (String × List ColumnDifference) :=
  new.filterMap fun t =>
    match old.find? (·.name == t.name) with
    | none => none
    | some o =>
      match columnDifferences (o.columns.getD []) (t.columns.getD []) with
      | [] => none
      | ds => some (t.name, ds)

/-- 題名: 検証対象の出力の列が 2 つの版で違えば、名前だけの違いでも、比較はその対象を列の違いとともに挙げる

変数:
* `old`、`new` — 古い版と新しい版の検証対象の一覧
* `o`、`t` — 同じ対象の、古い版と新しい版の説明。例: 列 `amount` を `amount_cents` に改めた `mart.valid_orders` -/
theorem columnChanges_listed (old new : List TargetInfo) (o t : TargetInfo) (ht : t ∈ new)
    (ho : old.find? (·.name == t.name) = some o)
    (h : o.columns.getD [] ≠ t.columns.getD []) :
    ∃ ds, ds ≠ [] ∧ (t.name, ds) ∈ columnChanges old new := by
  refine ⟨columnDifferences (o.columns.getD []) (t.columns.getD []),
    fun he => h ((columnDifferences_nil_iff _ _).1 he), ?_⟩
  refine List.mem_filterMap.2 ⟨t, ht, ?_⟩
  rw [ho]
  simp only
  split
  · rename_i he; exact absurd ((columnDifferences_nil_iff _ _).1 he) h
  · rfl

/-- **Comparison of two given sets of requirements.**

意味: 与えられた 2 つの要件の集合 `old`（古い方）と `new`（新しい方）を比べる。両方にあるすべての要件について、文と前提の下に違いがあるか、確かめられないものと、検証対象の説明の増減を求める。違うのが要件自身の文か前提だけなら、要件の変更として挙がるので、ここには挙げない。

例: 基準として渡された以前の要件一式と、現在の要件一式の比較。 -/
def diff (limit : Nat) (old new : Project) : Diff :=
  { impacts := ((commonItems old.general new.general).map fun p =>
      ⟨p.1, p.2, itemImpact limit old new p.1 p.2⟩).filter fun i =>
        i.impact != .unaffected && !onlyOwn limit old new i.old i.new
    targetInfos := change old.targets new.targets }

/-- 題名: 両方の集合にある要件は、ほかに何が変わっていても、文も前提もそれらの推移的な依存も同じであるか、影響があるもの・確かめられないものとして挙がるか、違うのが要件自身の文か前提だけで、その下に違いが無いかのいずれかである

**両方にある要件のすべてについて述べる。** 題名や説明だけが同時に変わった要件も含む。新しい方の要件は、
「追加」に挙がらなければ、古い方のどの要件と比べたかが決まる。比べた 2 つのどちらかに、読み取れなかった
文か前提があれば、必ず「影響未確認」として挙がる。何も挙がらないのは、次の 2 つの場合に限る。文と前提も、
それらが直接または間接に依存するものも、両方の集合で同じである場合と、文か前提そのものは違うが（要件の
変更として挙がる）、その下にあるものは、Lean の配布物の宣言を除いて、すべてもう一方の集合にも同じ内容で
ある場合である。

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `old` — 古い方の要件の集合のプロジェクト。例: 以前の時点の要件一式
* `new` — 新しい方の要件の集合のプロジェクト。例: 現在の要件一式
* `g` — 新しい方の要件。例: 題名を書き換えた `REQ-12`
* `o` — 比べた、古い方の要件。例: `REQ-12` の以前の版
* `ks` — 変更の組の違いの種類。例: 「題名」
* `i` — その要件について挙がった影響の判定。例: 「影響の可能性」
* `r` — 文と前提から下の依存の全体（両方の集合に共通するもの）。例: 文、前提、定義 `totalAmount` と、それぞれの依存先
* `x` — 古い方の文と前提から下の依存の全体。例: 以前の前提と、それが使う定義 `lower`
* `y` — 新しい方の文と前提から下の依存の全体。例: 現在の前提と、それが使う定義 `lower`
* `e` — その中の宣言 1 つと、その依存先。例: 定義 `lower` -/
theorem common_compared (limit : Nat) (old new : Project) (g : GeneralItem)
    (hg : g ∈ new.general) (hadd : g ∉ (requirementDelta old.general new.general).added) :
    ∃ o ∈ old.general, o.key = g.key ∧
      (o = g ∨ ∃ ks, (o, g, ks) ∈ (requirementDelta old.general new.general).changed) ∧
      ((o.missing ≠ [] ∨ g.missing ≠ []) → ⟨o, g, .unconfirmed⟩ ∈ (diff limit old new).impacts) ∧
      ((∃ i, ⟨o, g, i⟩ ∈ (diff limit old new).impacts) ∨
        (o.roots = g.roots ∧ ∃ r, Covers old.deps o.roots r ∧ Covers new.deps g.roots r) ∨
        (o.roots ≠ g.roots ∧ ∃ x y, Covers old.deps o.roots x ∧ Covers new.deps g.roots y ∧
          (∀ e ∈ x, e.1 ∈ o.roots ∨ old.distributed e.1 = true ∨ (new.deps e.1).isSome = true) ∧
          ∀ e ∈ y, e.1 ∈ g.roots ∨ new.distributed e.1 = true ∨ (old.deps e.1).isSome = true)) := by
  have pair : ∃ o ∈ old.general, o.key = g.key ∧
      (o = g ∨ ∃ ks, (o, g, ks) ∈ (requirementDelta old.general new.general).changed) ∧
      (o, g) ∈ commonItems old.general new.general := by
    rcases (requirementDelta_covers old.general new.general).1 g hg with h | h | ⟨o, ho, hk, h⟩
    · exact ⟨g, h, rfl, Or.inl rfl, List.mem_append_left _
        (List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, by simpa using h⟩, rfl⟩)⟩
    · exact absurd h hadd
    · exact ⟨o, ho, hk, Or.inr ⟨_, h⟩, List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩)⟩
  obtain ⟨o, ho, hk, hc, hp⟩ := pair
  have listed : itemImpact limit old new o g ≠ .unaffected → onlyOwn limit old new o g = false →
      ⟨o, g, itemImpact limit old new o g⟩ ∈ (diff limit old new).impacts := fun h h' =>
    List.mem_filter.2 ⟨List.mem_map.2 ⟨_, hp, rfl⟩, by simp [h, h']⟩
  refine ⟨o, ho, hk, hc, fun hm => ?_, ?_⟩
  · have hi : itemImpact limit old new o g = .unconfirmed := by
      unfold itemImpact
      split
      · rename_i h
        exact absurd h fun h => hm.elim (· h.1) (· h.2)
      · rfl
    have := listed (by rw [hi]; decide) (by
      rcases hm with h | h <;> simp [onlyOwn, h])
    rwa [hi] at this
  · by_cases hi : itemImpact limit old new o g = .unaffected
    · refine Or.inr (Or.inl ?_)
      unfold itemImpact at hi
      split at hi
      · obtain ⟨hr, r, h1, h2⟩ := unaffected_same_dependencies _ _ _ _ _ hi
        exact ⟨hr, r, h1, hr ▸ h2⟩
      · cases hi
    · cases hw : onlyOwn limit old new o g with
      | false => exact Or.inl ⟨_, listed hi hw⟩
      | true =>
        refine Or.inr (Or.inr ?_)
        simp only [onlyOwn, Bool.and_eq_true, bne_iff_ne] at hw
        obtain ⟨⟨_, hne⟩, hw⟩ := hw
        refine ⟨hne, ?_⟩
        split at hw
        · rename_i x y hx hy
          simp only [Bool.and_eq_true, sameBelow, List.all_eq_true, Bool.or_eq_true,
            List.contains_eq_mem, decide_eq_true_eq, or_assoc] at hw
          exact ⟨x, y, reach_covers _ _ _ _ hx, reach_covers _ _ _ _ hy, hw.1, hw.2⟩
        · cases hw

/-! ### One list of what to review

Every requirement of both sets with a difference stands in one list, once, with the one group a
reader looks at it for: first what matters for the guarantee, then what may be affected from below,
last what only concerns the text. The added and the removed requirements are told before it
(`requirementDelta`). -/

/-- 意味: 仕様が検証対象 `t` の出力の列について述べていること。その名前の対象ごとに、読み取れた列（読み取れなければ「なし」）と、その問題。 -/
def Project.statedColumns (p : Project) (t : String) : List (Option (List OutputColumn) × List String) :=
  (p.targets.filter (·.name == t)).map fun i => (i.columns, i.columnProblems)

/-- **What bears on the guarantee of a requirement besides its own text**: the output columns its target
is stated to have, the declared input schemas and the declared contracts of external processing, which are premises of
the goals. Which input table a target reads and which processing it calls is not known without the SQL, so a changed declaration is told to every requirement that
has a target. What could not be compared is told as that, never as the same.

意味: 要件 `g` の検証対象について、要件の文のほかに変わったもの。出力の列と、宣言した入力テーブルのスキーマ（`so` が古い方、
`sn` が新しい方）、宣言した外部の処理の契約（`co` が古い方、`cn` が新しい方）の、前提としての変更。比べられなかったときは、その
ことを挙げる。どの対象がどのテーブルを読み、どの処理を呼ぶかは SQL が無ければ分からないので、宣言の変更は、検証対象を持つ
どの要件にも挙げる。

例: 列 `amount_cents` の宣言が REQUIRED になったら、`mart.valid_orders` のどの要件にも「入力テーブルの宣言」が挙がる。 -/
def targetChanges (old new : Project) (so sn : Schema.Declared) (co cn : DeclaredContracts.Declared) (g : GeneralItem) : List Substance :=
  let cs := old.statedColumns g.target ++ new.statedColumns g.target
  (if cs.any (!·.2.isEmpty) then [.outputColumnsUnread]
    else if old.statedColumns g.target = new.statedColumns g.target then [] else [.outputColumns]) ++
  (if g.target = "" then [] else if so.why.isSome ∨ sn.why.isSome then [.inputSchemasUnread]
    else if (Schema.compare so sn).premiseChanged then [.inputSchemas] else []) ++
  (if g.target = "" then [] else if co.why.isSome ∨ cn.why.isSome then [.externalContractsUnread]
    else if (DeclaredContracts.compare co cn).premiseChanged then [.externalContracts] else [])

/-- 題名: 検証対象について変わったものが 1 つも挙がらないのは、出力の列と、入力テーブルの宣言と、外部の処理の契約が、比べられて同じときに限る

**比べられなかったものを、同じとは言わない。**

変数:
* `old` — 古い方のプロジェクト。例: 以前の時点の要件一式
* `new` — 新しい方のプロジェクト。例: 現在の要件一式
* `so` — 古い方の入力テーブルの宣言。例: `raw.orders` の宣言
* `sn` — 新しい方の入力テーブルの宣言。例: 列 `amount_cents` を REQUIRED に変えた宣言
* `co` — 古い方の契約の宣言。例: `Contracts.churnPrediction` を挙げた一覧
* `cn` — 新しい方の契約の宣言。例: スコアが NULL でないことを、その契約に加えた一覧
* `g` — 要件。例: `mart.valid_orders` の `R-01`
* `c` — 仕様が述べる出力の列と、その問題。例: 列 3 つ、問題なし
* `t` — 以前に宣言していたテーブル。例: `raw.orders`
* `n` — 契約の定数の名前。例: `Contracts.churnPrediction` -/
theorem targetChanges_nil (old new : Project) (so sn : Schema.Declared) (co cn : DeclaredContracts.Declared) (g : GeneralItem) :
    targetChanges old new so sn co cn g = [] ↔
      ((∀ c ∈ old.statedColumns g.target ++ new.statedColumns g.target, c.2 = []) ∧
        old.statedColumns g.target = new.statedColumns g.target) ∧
      (g.target = "" ∨ (so.why = none ∧ sn.why = none ∧
        ∀ t ∈ so.list, so.list.filter (·.table == t.table) = sn.list.filter (·.table == t.table))) ∧
      (g.target = "" ∨ (co.why = none ∧ cn.why = none ∧
        ∀ n, co.list.filter (·.name == n) = cn.list.filter (·.name == n))) := by
  have hp := Schema.premiseChanged_iff so sn
  have hc := DeclaredContracts.premiseChanged_iff co cn
  unfold targetChanges
  simp only [List.append_eq_nil_iff]
  rw [and_assoc]
  refine and_congr ?_ (and_congr ?_ ?_)
  · split
    · rename_i h
      simp only [List.any_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
      obtain ⟨c, hc, hn⟩ := h
      exact iff_of_false (by simp) fun h => hn (h.1 c hc)
    · rename_i h
      have h' : ∀ c ∈ old.statedColumns g.target ++ new.statedColumns g.target, c.2 = [] := by
        simpa only [List.any_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, not_exists, not_and,
          Decidable.not_not] using h
      split
      · rename_i he; exact iff_of_true rfl ⟨h', he⟩
      · rename_i he; exact iff_of_false (by simp) fun h => he h.2
  · by_cases ht : g.target = ""
    · simp [ht]
    · simp only [ht, ite_false, false_or, ← hp]
      split
      · rename_i h
        refine iff_of_false (by simp) fun hf => ?_
        have := hp.1 hf
        simp [this.1, this.2.1] at h
      · split
        · rename_i h; simp [h]
        · rename_i h; simpa using h
  · by_cases ht : g.target = ""
    · simp [ht]
    · simp only [ht, ite_false, false_or, ← hc]
      split
      · rename_i h
        refine iff_of_false (by simp) fun hf => ?_
        have := hc.1 hf
        simp [this.1, this.2.1] at h
      · split
        · rename_i h; simp [h]
        · rename_i h; simpa using h

/-- 意味: 両方の集合にある要件の違いを、何のために見るかで分けたまとまり。 -/
inductive ReviewGroup where
  /-- 意味: 要件自身に、保証に関わる変更がある（`substance`）。 -/
  | guarantee
  /-- 意味: 要件自身には無いが、検証対象の出力の列か、宣言した入力テーブルか、宣言した外部の処理の契約が変わった（`targetChanges`）。 -/
  | target
  /-- 意味: 影響を確認できない。 -/
  | unconfirmed
  /-- 意味: 要件の書かれ方は保証に関わる所では同じだが、参照する宣言に違いがある。 -/
  | affected
  /-- 意味: 違うのは、人向けの文か並び順だけである。 -/
  | text
  deriving DecidableEq, Repr

/-- 意味: 同じ要件の古い方 `o` と新しい方 `n` を入れるまとまり。`ts` は検証対象について変わったもの、`i` は参照する宣言についての判定で、何も挙がっていなければ「なし」。違いが無ければ、どのまとまりにも入れない。 -/
def reviewGroup (o n : GeneralItem) (ts : List Substance) (i : Option Impact) : Option ReviewGroup :=
  if substance o n ≠ [] then some .guarantee
  else if ts ≠ [] then some .target
  else if i = some .unconfirmed then some .unconfirmed
  else if i.isSome then some .affected
  else if o = n then none else some .text

/-- 意味: 比較の一覧の 1 行。要件の古い方と新しい方、入れるまとまり、保証に関わる変更の種類（要件自身のものに続けて、検証対象のもの）。 -/
structure ReviewEntry where
  old : GeneralItem
  new : GeneralItem
  group : ReviewGroup
  changes : List Substance
  deriving DecidableEq, Repr

/-- 意味: 比較 `d` で、要件の古い方 `o` と新しい方 `n` の組について挙がった、参照する宣言についての判定。挙がっていなければ「なし」。 -/
def Diff.impactOf (d : Diff) (o n : GeneralItem) : Option Impact :=
  (d.impacts.find? fun i => i.old == o && i.new == n).map (·.impact)

/-- 意味: 両方の集合にある要件のうち、違いのあるものの一覧。入力テーブルの宣言（`so` が古い方、`sn` が新しい方）、外部の処理の契約の宣言（`co` が古い方、`cn` が新しい方）と、比較 `d` の、参照する宣言についての判定を合わせて、要件ごとにまとまりを 1 つ決める。 -/
def reviewList (old new : Project) (so sn : Schema.Declared) (co cn : DeclaredContracts.Declared) (d : Diff) : List ReviewEntry :=
  (commonItems old.general new.general).filterMap fun p =>
    let ts := targetChanges old new so sn co cn p.2
    (reviewGroup p.1 p.2 ts (d.impactOf p.1 p.2)).map fun g => ⟨p.1, p.2, g, substance p.1 p.2 ++ ts⟩

theorem Diff.impactOf_none (d : Diff) (o n : GeneralItem) (h : d.impactOf o n = none) (i : Impact) :
    ⟨o, n, i⟩ ∉ d.impacts := by
  intro hm
  simp only [Diff.impactOf, Option.map_eq_none_iff, List.find?_eq_none] at h
  simpa using h _ hm

/-- 題名: 両方にある要件の違いは、比較の一覧に漏れなく挙がり、同じ組が 2 つのまとまりに入ることは無い

**一覧に挙がらない要件は、書かれた内容も、出力の列と、入力テーブルと外部の処理の契約の宣言も同じで、参照する宣言についても何も挙がっていない。**
新しい方の要件は、「追加」に挙がらなければ、古い方のどの要件と比べたかが決まり、その組が一覧に挙がるか、違いが何も無いかの
いずれかである。一覧の中で、同じ組に 2 つのまとまりが付くことは無い。

変数:
* `old` — 古い方のプロジェクト。例: 以前の時点の要件一式
* `new` — 新しい方のプロジェクト。例: 現在の要件一式
* `so` — 古い方の入力テーブルの宣言。例: `raw.orders` の宣言
* `sn` — 新しい方の入力テーブルの宣言。例: 列 `amount_cents` を REQUIRED に変えた宣言
* `co` — 古い方の契約の宣言。例: `Contracts.churnPrediction` を挙げた一覧
* `cn` — 新しい方の契約の宣言。例: スコアが NULL でないことを、その契約に加えた一覧
* `d` — 参照する宣言についての判定を持つ比較の結果。例: 同じ 2 つの集合の比較
* `g` — 新しい方の要件。例: 利用シーンを書き足した `REQ-12`
* `o` — 比べた、古い方の要件。例: `REQ-12` の以前の版
* `e` — 一覧の 1 行。例: `REQ-12` の行（保証に関わる変更）
* `i` — 参照する宣言についての判定。例: 「影響の可能性」
* `x` — 一覧の 1 行。例: `REQ-12` の行
* `y` — 一覧の 1 行。例: `REQ-13` の行 -/
theorem reviewList_covers (old new : Project) (so sn : Schema.Declared) (co cn : DeclaredContracts.Declared) (d : Diff) :
    (∀ g ∈ new.general, g ∉ (requirementDelta old.general new.general).added →
      ∃ o ∈ old.general, o.key = g.key ∧
        ((∃ e ∈ reviewList old new so sn co cn d, e.old = o ∧ e.new = g) ∨
          (o = g ∧ targetChanges old new so sn co cn g = [] ∧ ∀ i, ⟨o, g, i⟩ ∉ d.impacts))) ∧
    ∀ x ∈ reviewList old new so sn co cn d, ∀ y ∈ reviewList old new so sn co cn d,
      x.old = y.old → x.new = y.new → x.group = y.group := by
  refine ⟨fun g hg hadd => ?_, fun x hx y hy ho hn => ?_⟩
  · have pair : ∃ o ∈ old.general, o.key = g.key ∧ (o, g) ∈ commonItems old.general new.general := by
      rcases (requirementDelta_covers old.general new.general).1 g hg with h | h | ⟨o, ho, hk, h⟩
      · exact ⟨g, h, rfl, List.mem_append_left _
          (List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, by simpa using h⟩, rfl⟩)⟩
      · exact absurd h hadd
      · exact ⟨o, ho, hk, List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩)⟩
    obtain ⟨o, ho, hk, hp⟩ := pair
    refine ⟨o, ho, hk, ?_⟩
    cases hr : reviewGroup o g (targetChanges old new so sn co cn g) (d.impactOf o g) with
    | some r =>
      exact Or.inl ⟨⟨o, g, r, substance o g ++ targetChanges old new so sn co cn g⟩,
        List.mem_filterMap.2 ⟨_, hp, by simp [hr]⟩, rfl, rfl⟩
    | none =>
      refine Or.inr ?_
      unfold reviewGroup at hr
      split at hr
      · cases hr
      · split at hr
        · cases hr
        · rename_i ht
          split at hr
          · cases hr
          · split at hr
            · cases hr
            · rename_i hi
              split at hr
              · rename_i he
                exact ⟨he, Decidable.not_not.1 ht, d.impactOf_none o g (by simpa using hi)⟩
              · cases hr
  · simp only [reviewList, List.mem_filterMap, Option.map_eq_some_iff] at hx hy
    obtain ⟨p, _, r, hr, rfl⟩ := hx
    obtain ⟨q, _, t, ht, rfl⟩ := hy
    simp only at ho hn
    rw [ho, hn] at hr
    exact Option.some.inj (hr.symm.trans ht)

/-- 題名: 「表示の文だけの変更」に入る要件には、要件自身の保証に関わる変更も、出力の列、入力テーブルの宣言、外部の処理の契約の変更（比べられない場合を含む）も、参照する宣言について挙がったものも無い。保証に関わる変更は、種類がすべて一覧の行に付く

変数:
* `old` — 古い方のプロジェクト。例: 以前の時点の要件一式
* `new` — 新しい方のプロジェクト。例: 現在の要件一式
* `so` — 古い方の入力テーブルの宣言。例: `raw.orders` の宣言
* `sn` — 新しい方の入力テーブルの宣言。例: 列 `amount_cents` を REQUIRED に変えた宣言
* `co` — 古い方の契約の宣言。例: `Contracts.churnPrediction` を挙げた一覧
* `cn` — 新しい方の契約の宣言。例: スコアが NULL でないことを、その契約に加えた一覧
* `d` — 参照する宣言についての判定を持つ比較の結果。例: 同じ 2 つの集合の比較
* `e` — 一覧の 1 行。例: 利用シーンだけを書き足した `REQ-12` の行
* `i` — 参照する宣言についての判定。例: 「影響の可能性」 -/
theorem reviewList_groups (old new : Project) (so sn : Schema.Declared) (co cn : DeclaredContracts.Declared) (d : Diff) (e : ReviewEntry)
    (h : e ∈ reviewList old new so sn co cn d) :
    (e.group = .text → substance e.old e.new = [] ∧ targetChanges old new so sn co cn e.new = [] ∧
      (∀ i, ⟨e.old, e.new, i⟩ ∉ d.impacts) ∧ e.old ≠ e.new) ∧
    (e.group = .guarantee ↔ substance e.old e.new ≠ []) ∧
    (e.group = .target ↔ substance e.old e.new = [] ∧ targetChanges old new so sn co cn e.new ≠ []) ∧
    e.changes = substance e.old e.new ++ targetChanges old new so sn co cn e.new := by
  simp only [reviewList, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨p, _, r, hr, rfl⟩ := h
  simp only
  unfold reviewGroup at hr
  split at hr
  · rename_i hs
    cases hr
    exact ⟨fun h => (by cases h), by simpa using hs, by simp [hs], trivial⟩
  · rename_i hs
    have hs' : substance p.1 p.2 = [] := Decidable.not_not.1 hs
    split at hr
    · rename_i ht
      cases hr
      exact ⟨fun h => (by cases h), by simp [hs'], by simpa [hs'] using ht, trivial⟩
    · rename_i ht
      have ht' : targetChanges old new so sn co cn p.2 = [] := Decidable.not_not.1 ht
      split at hr
      · cases hr; exact ⟨fun h => (by cases h), by simp [hs'], by simp [ht'], trivial⟩
      · split at hr
        · cases hr; exact ⟨fun h => (by cases h), by simp [hs'], by simp [ht'], trivial⟩
        · rename_i hi
          split at hr
          · cases hr
          · rename_i hne
            cases hr
            exact ⟨fun _ => ⟨hs', ht', d.impactOf_none _ _ (by simpa using hi), hne⟩, by simp [hs'],
              by simp [ht'], trivial⟩

/-! ## The catalog -/

structure Catalog where
  /-- 意味: 索引の要件のページの一覧。要件 1 件につき 1 ページ。 -/
  general : List GeneralPage
  /-- The comparison — only if a second set of requirements was named.

  意味: 比較の結果。比較の相手となる 2 つ目の要件の集合が指定されたときだけあり、指定が無ければ「無し」。 -/
  diff : Option Diff
  deriving DecidableEq, Repr

/-- **The requirement catalog of a project.** `baseline`: a second set of requirements to
compare with, if one was named. `limit`: the bound of the dependency traversal. It has no
input for a verification result or for an implementation: what is saved of a verification is
written beside it (`Flowtract.Verify.Status`) and changes no page.

意味: プロジェクトの要件カタログを作る。索引の要件のページと、基準が指定されたときの比較結果からなる。検証結果も実装も入力に無い。

例: 基準なしで作った、要件だけを示すカタログ。 -/
def catalog (limit : Nat) (p : Project) (baseline : Option Project) : Catalog :=
  { general := p.general.map fun g => ⟨g, g.statements.map (statementView p)⟩
    diff := baseline.map fun old => diff limit old p }

end Flowtract.Catalog
