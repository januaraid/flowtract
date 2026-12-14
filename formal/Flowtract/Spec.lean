import Flowtract.Obligation

/-!
# Flowtract.Spec — how a project declares a requirement system and its evidence

The requirements of a final table are written in Lean, in the user's project. This file
defines the **form** in which a project declares them, so that the product can read them
from the compiled project as literals (plain constructors, texts, names and lists; no
code of the project is evaluated):

* a requirement statement is a constant of type `Flowtract.ReqDef`, an assumption is a
  constant of type `Flowtract.AssumptionDef` (both in `Flowtract.Obligation`);
* a **requirement system** (`System`) of one final table names them: requirements with
  an identifier, conditions written in words, and for every condition zero or more
  propositions (`Proposition`: kind, the name of the statement constant, the names of the
  assumption constants stated for it). A condition without a proposition is **not
  formalized**; it is carried and reported, and nothing is claimed for it;
* **evidence** (`Evidence`) names, per proposition, the theorem that proves the generated
  goal, the assumptions that theorem uses, and the theorem that shows that the stated
  assumptions can hold together.

Titles and purposes are optional texts of the author; nothing requires them and no check
depends on them.

What is computed here, as pure functions of what was read:

* `System.identity` — the identification of the requirement system in the form the
  verification uses (`SpecIdentity`): one `PropSpec` per proposition, the common
  assumptions, the conditions that are not formalized. The content identities of the named
  constants are given (`ConstInfo`); a name without one gets the empty identity, which is
  no definition (`Flowtract.Verify`: the library has no entry for it, so the request is
  unusable input, never a success).
* `System.problems`, `evidenceProblems` — the structural problems the concrete form adds
  to those of the abstract draft check (`Flowtract.Assist.draftProblems`): an identifier
  that is empty or used twice, a named constant that does not exist or is not of the
  expected type, evidence for a proposition the system does not have. A system without any
  proposition has none of these problems unless an identifier is wrong: a draft may be
  written condition by condition.

Reading the constants from the compiled environment is the program's
(`Flowtract.TrustBoundary`); this file starts from what was read.
-/

namespace Flowtract.Spec

/-- One formal proposition of a condition.

意味: 条件 1 つに付ける形式命題 1 つ。識別子、種類（事後条件か成功の保証か）、要件の文の定数
（`Flowtract.ReqDef` 型）の名前、この命題のために明示する前提の定数（`Flowtract.AssumptionDef` 型）の
名前からなる。識別子と種類の組は、要件体系の中で一意でなければならない。

例: 識別子 `R-01.positive`、種類は事後条件、文 `Shop.amountsPositive`、前提なし。 -/
structure Proposition where
  id : String
  kind : ObligationKind := .post
  statement : Lean.Name
  assumptions : List Lean.Name := []
  deriving DecidableEq, Repr

/-- One condition of a requirement: what concretely must hold, in words, and the formal
propositions that state it. No proposition: the condition is not formalized.

意味: 要件の条件 1 つ。言葉で書いた「具体的に何が成り立たなければならないか」と、それを述べる
形式命題の並び。命題が 1 つも無い条件は「形式化されていない条件」であり、報告に残る。

例: 文「出力される注文の金額はすべて正である」と、命題 `R-01.positive`。 -/
structure Condition where
  text : String
  propositions : List Proposition := []
  deriving DecidableEq, Repr

/-- One requirement of the system. `title` and `purpose` are optional texts.

意味: 要件 1 つ。識別子、条件の並び、任意の表題と目的の文。表題と目的は書かなくてよく、どの検査にも
使われない。

例: 識別子 `R-01`、表題「出力される注文の金額は正である」、条件 1 つ。 -/
structure Requirement where
  id : String
  title : String := ""
  purpose : String := ""
  conditions : List Condition := []
  deriving DecidableEq, Repr

/-- The requirement system of one final table.

意味: 最終テーブル 1 つの要件体系。対象のテーブルの名前（SQL が参照するとおりの完全な名前）、
要件の並び、すべての命題に共通の前提の定数の名前、任意の表題と目的の文。

例: 対象 `flowtract-fixture.mart.valid_orders`、要件 `R-01`〜`R-03`、共通の前提なし。 -/
structure System where
  target : String
  title : String := ""
  purpose : String := ""
  requirements : List Requirement := []
  commonAssumptions : List Lean.Name := []
  deriving DecidableEq, Repr

/-- One item of evidence: the theorems the author offers for one proposition.

意味: 証拠 1 件。命題 1 つ（識別子と種類）について、生成された証明目標を証明する定理の名前
（`proof`）、その定理が使う前提の定数の名前（`used`。目標の仮定に並ぶ前提）、その命題に明示された
前提が同時に成り立ちうることを示す定理の名前（`witness`）、`used` の前提について同じことを示す定理の
名前（`usedWitness`。任意）。定理の文（型）が今回の証明目標であるかどうかは、検証のたびに Lean の
カーネルで確かめる。ここに書くのは名前だけである。

例: 命題 `R-01.positive`、証明 `Shop.Proofs.amountsPositive`、使う前提なし、
充足可能性の定理 `Shop.Proofs.sat`。 -/
structure Evidence where
  proposition : String
  kind : ObligationKind := .post
  proof : Lean.Name
  used : List Lean.Name := []
  witness : Lean.Name
  usedWitness : Option Lean.Name := none
  deriving DecidableEq, Repr

/-! ## What the system contains -/

/-- 意味: 要件体系のすべての命題。要件の順、条件の順、命題の順。 -/
def System.propositions (s : System) : List Proposition :=
  s.requirements.flatMap fun r => r.conditions.flatMap (·.propositions)

/-- The label of the `i`-th condition (from 0) of a requirement: its identifier, `#` and
the position counted from 1.

意味: 要件の中の条件を指す名前。要件の識別子、`#`、1 から数えた位置。

例: 要件 `R-02` の 2 つ目の条件は `R-02#2`。 -/
def conditionLabel (requirement : String) (i : Nat) : String :=
  requirement ++ "#" ++ toString (i + 1)

/-- 意味: 要件の条件のうち、形式命題が 1 つも無いものの名前（`conditionLabel`）。 -/
def Requirement.unformalized (r : Requirement) : List String :=
  r.conditions.zipIdx.filterMap fun (c, i) =>
    if c.propositions.isEmpty then some (conditionLabel r.id i) else none

/-- 意味: 要件体系の、形式化されていない条件の名前の一覧。 -/
def System.unformalized (s : System) : List String :=
  s.requirements.flatMap Requirement.unformalized

/-- 意味: 要件体系が名前で挙げている要件の文の定数。命題の順。 -/
def System.statements (s : System) : List Lean.Name := s.propositions.map (·.statement)

/-- 意味: 要件体系が名前で挙げている前提の定数。共通の前提、続いて命題ごとの前提。 -/
def System.assumptions (s : System) : List Lean.Name :=
  s.commonAssumptions ++ s.propositions.flatMap (·.assumptions)

/-! ## The named constants, as the program read them -/

/-- What a named constant is, as far as the verification computes on it. The propositional
content (`ReqDef.post`, `AssumptionDef.pred`) is not data and is not here.

意味: 名前で挙げられた定数が何であるか。要件の文（対象のテーブルと列の型）、前提（内容を読む
テーブルと、存在しないと述べるテーブル）、そのどちらでもないもの、のいずれか。命題としての中身
（条件そのもの）はデータではないので、ここには無い。

例: `Shop.amountsPositive` は、対象 `flowtract-fixture.mart.valid_orders`、列（INT64、INT64、INT64）の
要件の文。 -/
inductive ConstShape where
  | statement (target : String) (columns : Sql.Schema)
  | assumption (tables : List String) (absent : List String)
  /-- A constant of another type (a theorem, a definition of another type). -/
  | other
  deriving DecidableEq, Repr

/-- A constant of the project that a system or the evidence names: its name, its content
identity (the digest of the closure of its declaration,
`Flowtract.SemanticsDigest.closureDigest`) and what it is.

意味: 要件体系や証拠が名前で挙げた、プロジェクトの定数 1 つ。名前、内容の識別値（その宣言と、
そこから参照をたどって届く宣言の全体のダイジェスト）、何であるか。環境に無い名前には、この項目が
無い。 -/
structure ConstInfo where
  name : Lean.Name
  digest : Digest
  shape : ConstShape
  deriving DecidableEq, Repr

/-- 意味: 名前から、読み取った定数の項目を引く。無ければ「なし」。 -/
def lookup (consts : List ConstInfo) (n : Lean.Name) : Option ConstInfo :=
  consts.find? (·.name == n)

/-- The reference to a named constant in the identification: the name as text and the
content identity. A name that was not found gets the empty identity; no definition has it.

意味: 名前で挙げた定数を、識別の中で指す組（名前の文字列と、内容の識別値）。見つからなかった名前の
識別値は空の文字列で、その識別値を持つ定義は無い。

例: （`Shop.ordersUnique`、`sha256:5c…`）。 -/
def refOf (consts : List ConstInfo) (n : Lean.Name) : String × Digest :=
  (n.toString, ((lookup consts n).map (·.digest)).getD "")

/-- **The identification of a requirement system**, in the form the verification uses.
`premises` are assumptions that the run itself states for every proposition (the declared
schemas of the external input tables, `Flowtract.Verify.schemaRef`); they come first
among the common assumptions.

意味: 要件体系の識別を、検証が使う形（`SpecIdentity`）にしたもの。命題 1 つにつき 1 項目（識別子、
種類、文の識別値、その命題の前提）、共通の前提（実行が全命題に置く前提 `premises` ― 外部入力
テーブルのスキーマの宣言 ― を先頭に、続いて要件体系の共通の前提）、形式化されていない条件の名前。

例: 命題 3 つ、スキーマの前提 1 つ、形式化されていない条件 1 つの要件体系。 -/
def System.identity (consts : List ConstInfo) (specDigest : Digest) (premises : AssumptionSet)
    (s : System) : SpecIdentity :=
  { target := s.target
    specDigest := specDigest
    propositions := s.propositions.map fun p =>
      ⟨p.id, p.kind, (refOf consts p.statement).2, p.assumptions.map (refOf consts)⟩
    commonAssumptions := premises ++ s.commonAssumptions.map (refOf consts)
    unformalized := s.unformalized }

/-- **Every proposition of the system is in the identification, with its identifier and
kind, in order; and a condition is listed as not formalized exactly when it has no
proposition.** Nothing is left out when the system is turned into the form the
verification decides on.

**要件体系の命題は、識別子と種類をそのままに、順序どおりすべて識別に入る。形式化されていない条件の
一覧は、命題の無い条件の一覧である。** 検証が判定する形に直すときに、命題が抜けることは無い。

変数:
* `consts` — 読み取った定数の一覧。例: `Shop.amountsPositive` の項目
* `specDigest` — 要件体系の識別値。例: `sha256:7a…`
* `premises` — 実行が置く前提。例: `raw.orders` のスキーマの前提
* `s` — 要件体系。例: `mart.valid_orders` の要件体系 -/
theorem System.identity_keys (consts : List ConstInfo) (specDigest : Digest)
    (premises : AssumptionSet) (s : System) :
    (s.identity consts specDigest premises).propositions.map PropSpec.key =
        s.propositions.map (fun p => (p.id, p.kind)) ∧
      (s.identity consts specDigest premises).unformalized = s.unformalized := by
  simp [System.identity, PropSpec.key, List.map_map, Function.comp_def]

/-! ## Structural problems of the concrete form -/

/-- 意味: 要件体系や証拠の書き方の、構造上の問題。識別子が空、要件の識別子の重複、命題の識別子と
種類の組の重複、名前で挙げた定数が環境に無い、要件の文として挙げた定数が `ReqDef` 型でない、前提と
して挙げた定数が `AssumptionDef` 型でない、証拠が指す命題が要件体系に無い、証拠が挙げた定理が環境に
無い、のいずれか。

例: `Shop.amountPositive`（綴りの誤り）を文に挙げた命題は「定数が無い」。 -/
inductive Problem where
  | emptyId (within : String)
  | duplicateRequirement (id : String)
  | duplicateProposition (id : String) (kind : ObligationKind)
  | unknownConstant (name : Lean.Name)
  | notStatement (name : Lean.Name)
  | notAssumption (name : Lean.Name)
  | noSuchProposition (id : String) (kind : ObligationKind)
  deriving DecidableEq, Repr

/-- The values that occur more than once in a list, each once.

意味: 並びの中で 2 回以上現れる値を、1 回ずつ挙げたもの。 -/
def duplicates {α : Type} [DecidableEq α] (xs : List α) : List α :=
  (xs.filter fun x => decide (1 < xs.count x)).eraseDups

/-- 意味: 要件の文として挙げた名前の問題。環境に無い、または `ReqDef` 型でない。 -/
def statementProblem (consts : List ConstInfo) (n : Lean.Name) : Option Problem :=
  match lookup consts n with
  | none => some (.unknownConstant n)
  | some c =>
    match c.shape with
    | .statement _ _ => none
    | _ => some (.notStatement n)

/-- 意味: 前提として挙げた名前の問題。環境に無い、または `AssumptionDef` 型でない。 -/
def assumptionProblem (consts : List ConstInfo) (n : Lean.Name) : Option Problem :=
  match lookup consts n with
  | none => some (.unknownConstant n)
  | some c =>
    match c.shape with
    | .assumption _ _ => none
    | _ => some (.notAssumption n)

/-- **The structural problems of a requirement system**, beyond those of the abstract
draft check. A system without any proposition and without assumptions has none unless an
identifier is empty or repeated.

意味: 要件体系の、構造上の問題の一覧（抽象的な下書きの検査 `Assist.draftProblems` が調べるもの以外）。
対象や識別子が空、要件の識別子の重複、命題の識別子と種類の組の重複、名前で挙げた定数の問題。命題が
1 つも無い下書きは、識別子に問題が無ければ、問題なしである。

例: 要件 `R-01` が 2 つあれば「要件の識別子の重複」。 -/
def System.problems (consts : List ConstInfo) (s : System) : List Problem :=
  (if s.target = "" then [.emptyId "target"] else []) ++
  (if s.requirements.any (·.id == "") then [.emptyId "requirement"] else []) ++
  (if s.propositions.any (·.id == "") then [.emptyId "proposition"] else []) ++
  (duplicates (s.requirements.map (·.id))).map .duplicateRequirement ++
  (duplicates (s.propositions.map fun p => (p.id, p.kind))).map (fun k => .duplicateProposition k.1 k.2) ++
  s.statements.eraseDups.filterMap (statementProblem consts) ++
  s.assumptions.eraseDups.filterMap (assumptionProblem consts)

/-- 意味: 証拠の一覧の、構造上の問題。指している命題が要件体系に無い、使う前提として挙げた名前が
環境に無いか前提でない。挙げた定理が環境にあるか、その文が証明目標かは、ここでは調べない（検証の
事実の表 `Flowtract.Verify.Facts` が運ぶ）。

例: 要件体系に無い命題 `R-09.x` の証拠は「命題が無い」。 -/
def evidenceProblems (consts : List ConstInfo) (s : System) (es : List Evidence) : List Problem :=
  (es.filter fun e => !s.propositions.any fun p => p.id == e.proposition && p.kind == e.kind).map
      (fun e => .noSuchProposition e.proposition e.kind) ++
    (es.flatMap (·.used)).eraseDups.filterMap (assumptionProblem consts)

/-- 意味: 構造上の問題を、1 行の文にしたもの。 -/
def Problem.describe : Problem → String
  | .emptyId w => "an empty identifier or name (" ++ w ++ ")"
  | .duplicateRequirement id => "the requirement identifier " ++ id ++ " is used more than once"
  | .duplicateProposition id k =>
    "the proposition " ++ id ++ " (" ++ (match k with | .post => "post" | .success => "success") ++
      ") is declared more than once"
  | .unknownConstant n => "the constant " ++ n.toString ++ " is not in the compiled project"
  | .notStatement n => "the constant " ++ n.toString ++ " is named as a statement and is not of type Flowtract.ReqDef (or its target and columns are not literals)"
  | .notAssumption n => "the constant " ++ n.toString ++ " is named as an assumption and is not of type Flowtract.AssumptionDef (or its declared tables are not literals)"
  | .noSuchProposition id k =>
    "evidence names the proposition " ++ id ++ " (" ++ (match k with | .post => "post" | .success => "success") ++
      "), which the requirement system does not have"

end Flowtract.Spec
