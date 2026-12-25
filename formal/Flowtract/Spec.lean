import Flowtract.Obligation
import Flowtract.Columns
import Flowtract.Words.Goals
import Flowtract.Describe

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

Titles, purposes, the words of conditions and the descriptions are optional texts of the
author for people (display data); nothing requires them, the verifier does not certify them,
and no check and no verdict depends on them (`System.withoutDisplay`).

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

任意で、役割ごとに分けた説明（利用シーン、対象外、外部で確認することなど。`Flowtract.Describe`）を
書ける。条件の文と説明は表示用の情報で、検証の成否に関わらない（`System.withoutDisplay_identity` と
`Flowtract.Verify.outcome_display_irrelevant`）。

例: 文「出力される注文の金額はすべて正である」と、命題 `R-01.positive`。 -/
structure Condition where
  text : String
  propositions : List Proposition := []
  /-- 意味: 条件の説明（任意）。 -/
  description : Describe.ConditionText := {}
  deriving DecidableEq, Repr

/-- One requirement of the system. `title` and `purpose` are optional texts.

意味: 要件 1 つ。識別子、条件の並び、任意の表題と目的の文。表題と目的は表示用の情報で、書かなくて
よく、どの検査にも使われず、検証器は証明書で確かめない（`System.withoutDisplay`）。

例: 識別子 `R-01`、表題「出力される注文の金額は正である」、条件 1 つ。 -/
structure Requirement where
  id : String
  title : String := ""
  purpose : String := ""
  conditions : List Condition := []
  /-- 意味: 要件の説明（任意）。 -/
  description : Describe.RequirementText := {}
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
  /-- 意味: 要件体系の説明（任意）。 -/
  description : Describe.OverviewText := {}
  deriving DecidableEq, Repr

/-- One item of evidence: the theorems the author offers for one proposition.

意味: 証拠 1 件。命題 1 つ（識別子と種類）について、生成された証明目標を証明する定理の名前
（`proof`）、その定理が使う前提の定数の名前（`used`。目標の仮定に並ぶ前提）、その命題に明示された
前提が同時に成り立ちうることを示す定理の名前（`witness`）、`used` の前提について同じことを示す定理の
名前（`usedWitness`。任意）。定理の文（型）が今回の証明目標であるかどうかは、検証のたびに Lean の
カーネルで確かめる。ここに書くのは名前だけである。

反例の証拠は、`counterexample` に反例のデータの定数（`Flowtract.Verify.Counterexample` 型）の名前を
書き、`proof` に、そのデータが今回の実行のモデルでの反例であることの定理（`Flowtract.Verify.postRefutes`
または `Flowtract.Verify.runRefutes` を述べる定理）の名前を書く。このとき `used`・`witness`・`usedWitness`
は読まれない（反例は、その命題に明示された前提のすべてを満たす入力でなければならない）。

`target` は、証拠がどの対象の要件体系についてのものか（任意）。1 つの一覧に、対象の違う証拠を並べるときに書く。正常実行の命題はどの
要件体系にもあるので、その証拠では、書かなければ区別できない（`Flowtract.Verify.evidenceFor`）。

例: 命題 `R-01.positive`、証明 `Shop.Proofs.amountsPositive`、使う前提なし、
充足可能性の定理 `Shop.Proofs.sat`。 -/
structure Evidence where
  proposition : String
  kind : ObligationKind := .post
  proof : Lean.Name
  used : List Lean.Name := []
  witness : Lean.Name := .anonymous
  usedWitness : Option Lean.Name := none
  counterexample : Option Lean.Name := none
  target : Option String := none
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

/-! ## Normal execution: the common requirement, which Flowtract adds

To every requirement system Flowtract adds one requirement of its own, the **common
requirement** of normal execution (`System.commonRequirement`): a requirement with an
identifier, one condition and one proposition, like a requirement of the author. The author
does not write it, cannot remove it and cannot use its identifier. It is no part of what the
author declared (`System.requirements`) and belongs to no purpose of the author; the display
files it with the other requirements and marks it as added by Flowtract
(`Flowtract.Describe.Check`).

It never makes a verification established by itself: in a system without a proposition of the
author there is nothing to verify (`System.verifiedRequirements`, `allPropositions_nil`,
`Flowtract.Verify.no_proposition_not_established`). -/

/-- **The identifier of normal execution**: of the common requirement and of its one
proposition. It is reserved: a requirement system must not use it for a requirement or a
proposition of its own (`Problem.reservedRequirement`, `Problem.reservedProposition`).

意味: 正常実行の識別子。Flowtract がどの要件体系にも加える共通の要件と、その 1 つの命題が使う。作成者は、
自分の要件にも命題にも、この識別子を使えない。

例: `flowtract:normal-execution`。 -/
def normalExecutionId : String := "flowtract:normal-execution"

/-- The assumptions of the propositions that are not among the common ones, each once, in
the order of their first occurrence.

意味: 命題ごとの前提のうち、共通の前提に無いものを、最初に現れた順に 1 回ずつ並べたもの。正常実行の
命題の、命題ごとの前提になる。

例: 命題 `R-01` の前提が `a`、`R-02` の前提が `a`、`b`、共通の前提が `b` なら、`a` だけ。 -/
def System.runAssumptions (s : System) : List Lean.Name :=
  (s.propositions.flatMap (·.assumptions)).eraseDups.filter fun a => !s.commonAssumptions.contains a

/-- **The proposition of normal execution of a requirement system**, which Flowtract adds
and the author cannot remove: under all the assumptions the system states — the common
ones, then those of all propositions, each once —, every run of the model succeeds
(`Flowtract.Verify.runGoal`). It is a success proposition. A success goal does not read
its statement (`Flowtract.Verify.successGoal_iff_runGoal`); the statement named here is
the one of the first proposition of the system, so that the proposition has a target and
columns like every other. A system without any proposition has none: there is nothing to
verify.

意味: 要件体系の「正常実行」の命題。Flowtract が自分で加え、作成者は外せない。要件体系が明示した
前提のすべて（共通の前提、続いて、すべての命題の前提を重複なく）のもとで、モデルのどの実行も成功する
こと（`Flowtract.Verify.runGoal`）を述べる。種類は成功の保証である。成功の保証の目標は要件の文の
条件を読まないので、文には、要件体系の最初の命題の文を挙げておく（ほかの命題と同じく、対象と列を
持つようにするため）。命題が 1 つも無い要件体系には、この命題も無い（検証するものが無い）。

例: 命題 3 つ、前提なしの要件体系なら、識別子 `flowtract:normal-execution`、成功の保証、前提なし。 -/
def System.runProposition (s : System) : Option Proposition :=
  s.propositions.head?.map fun p =>
    { id := normalExecutionId, kind := .success, statement := p.statement,
      assumptions := s.runAssumptions }

/-- 意味: 正常実行の命題の証明目標の定義の名前。正常実行の命題は、作成者の要件の文を読まず、この定義が
述べることを述べる。表示では、この定義を命題の内容として示す。 -/
def normalExecutionGoal : Lean.Name := `Flowtract.Verify.runGoal

/-- The proposition of the common requirement, for every requirement system. Where the author
wrote a proposition it is the one that is verified (`runProposition_eq`); where the author wrote
none, nothing is verified and it names no statement.

意味: 共通の要件の命題。作成者の命題が 1 つでもあれば、検証される正常実行の命題（`System.runProposition`）
そのものである。1 つも無ければ、検証するものが無く、文の名前は空である。 -/
def System.normalExecution (s : System) : Proposition :=
  { id := normalExecutionId, kind := .success
    statement := (s.propositions.head?.map (·.statement)).getD .anonymous
    assumptions := s.runAssumptions }

/-- 意味: 共通の要件の題名（表示用の文）。 -/
def commonRequirementTitle : String :=
  "明示された前提を満たすすべての入力について、形式モデル上でパイプラインが正常に実行される"

/-- 意味: 共通の要件の条件の文（表示用の文）。 -/
def commonConditionText : String :=
  "宣言されたスキーマと、この要件体系が明示したすべての前提を満たす入力なら、形式モデル上の実行は必ず成功する。実行時エラーで終わることも、結果が得られないことも無い。"

/-- **The common requirement**: normal execution, which Flowtract adds to every requirement
system. One condition with one proposition (`System.normalExecution`). Its title, the words of its
condition and its description are display data like those of any requirement.

意味: Flowtract がどの要件体系にも加える共通の要件。条件 1 つと、正常実行の命題 1 つを持つ。形式モデルの
実行についての要件であり、権限、割り当て、資源の上限、基盤やフレームワークの障害は述べない。

例: 識別子 `flowtract:normal-execution`、条件 `flowtract:normal-execution#1`。 -/
def System.commonRequirement (s : System) : Requirement :=
  { id := normalExecutionId
    title := commonRequirementTitle
    conditions := [{ text := commonConditionText, propositions := [s.normalExecution]
                     description := { scene := some {
                       who := "最終テーブルを使う業務の担当者"
                       situation := "注文や売上の入力に、ふだんと違う値が含まれる日がある"
                       wants := "そのような日も、計算のエラーで更新が止まらず、最終テーブルが作られる" } } }]
    description := { outOfScope :=
      "形式モデルに無い失敗（権限の不足、割り当てや資源の上限、基盤・フレームワーク・ジョブの障害）は、この要件の対象ではない。" } }

/-- 意味: 要件体系の要件のすべて。作成者の要件に、共通の要件を続けたもの。要件一覧と要件詳細は、これを示す。 -/
def System.allRequirements (s : System) : List Requirement := s.requirements ++ [s.commonRequirement]

/-- **The requirements a verification is about**: the requirements of the author, and the common
requirement if the author wrote at least one proposition. Without one there is nothing to verify,
and the common requirement alone is never verified.

意味: 検証の対象になる要件。作成者の要件と、作成者の命題が 1 つでもあれば共通の要件。作成者の命題が
1 つも無ければ検証するものが無く、共通の要件だけを検証することは無い。 -/
def System.verifiedRequirements (s : System) : List Requirement :=
  if s.propositions.isEmpty then s.requirements else s.allRequirements

/-- 意味: 検証の対象になる命題のすべて。要件体系の命題に、正常実行の命題（あれば）を続けたもの。 -/
def System.allPropositions (s : System) : List Proposition :=
  s.propositions ++ s.runProposition.toList

/-- 題名: 作成者の命題が一つも無い要件体系には、検証の対象になる命題が一つも無い（正常実行の命題も加わらない）

**A system without a proposition of its own has no proposition to verify.**

**作成者の命題が 1 つも無い要件体系には、検証の対象になる命題が 1 つも無い。** 正常実行の命題だけが
検証されて「成立」になることは無い。

変数:
* `s` — 要件体系。例: 条件を言葉で書いただけの要件体系 -/
theorem System.allPropositions_nil (s : System) (h : s.propositions = []) :
    s.allPropositions = [] := by
  simp [System.allPropositions, System.runProposition, h]

/-- **Every proposition of the author is among the propositions to verify, and so is the
proposition of normal execution whenever the author wrote at least one proposition.**

**作成者の命題は、どれも検証の対象になる命題に入る。作成者の命題が 1 つでもあれば、正常実行の命題も
入る。**

変数:
* `s` — 要件体系。例: `mart.valid_orders` の要件体系
* `p` — 作成者の命題。例: `R-01.positive` -/
theorem System.mem_allPropositions (s : System) :
    (∀ p ∈ s.propositions, p ∈ s.allPropositions) ∧
      (s.propositions ≠ [] → ∃ p ∈ s.allPropositions, p.id = normalExecutionId ∧
        p.kind = .success ∧ p.assumptions = s.runAssumptions) := by
  refine ⟨fun p hp => List.mem_append_left _ hp, fun hne => ?_⟩
  cases hps : s.propositions with
  | nil => exact absurd hps hne
  | cons q qs =>
    exact ⟨_, List.mem_append_right _ (by simp [System.runProposition, hps]; rfl), rfl, rfl, rfl⟩

/-- The proposition of normal execution that is verified is the one of the common requirement. -/
theorem System.runProposition_eq (s : System) (h : s.propositions ≠ []) :
    s.runProposition = some s.normalExecution := by
  cases hps : s.propositions with
  | nil => exact absurd hps h
  | cons p ps => simp [System.runProposition, System.normalExecution, hps]

/-- 題名: どの要件体系の要件にも、Flowtract が加える正常実行の要件があり、その命題は要件体系の前提すべてのもとで述べる成功の保証である

**The common requirement is among the requirements of every requirement system**, whatever the
author wrote: it has the reserved identifier and one condition, whose one proposition is the
success proposition of normal execution under the assumptions of the system.

**どの要件体系の要件にも、共通の要件が入る。** 作成者が何を書いたかによらない。識別子は予約された
もので、条件は 1 つ、その命題は正常実行の成功の保証 1 つで、前提は共通の前提と `runAssumptions` である。

変数:
* `s` — 要件体系。例: `mart.valid_orders` の要件体系 -/
theorem System.commonRequirement_added (s : System) :
    s.commonRequirement ∈ s.allRequirements ∧ s.commonRequirement.id = normalExecutionId ∧
      s.commonRequirement.conditions.map (·.propositions) = [[s.normalExecution]] ∧
      s.normalExecution.id = normalExecutionId ∧ s.normalExecution.kind = .success ∧
      s.normalExecution.assumptions = s.runAssumptions :=
  ⟨List.mem_append_right _ (List.mem_singleton.2 rfl), rfl, rfl, rfl, rfl, rfl⟩

/-- 題名: 検証の対象になる命題は、検証の対象になる要件（作成者の要件と正常実行の要件）の条件の命題と、順序まで同じである

**What is verified is exactly what the requirements a verification is about state**: the
propositions to verify are those of the conditions of `verifiedRequirements`, in order. So every
proposition that is verified, the one of normal execution included, belongs to a condition of a
requirement that is shown.

**検証の対象になる命題は、検証の対象になる要件の条件の命題を順に並べたものである。** 正常実行の命題も、
要件（共通の要件）の条件に属する。

変数:
* `s` — 要件体系。例: `mart.valid_orders` の要件体系 -/
theorem System.allPropositions_requirements (s : System) :
    s.allPropositions =
      s.verifiedRequirements.flatMap fun r => r.conditions.flatMap (·.propositions) := by
  unfold System.verifiedRequirements
  cases hps : s.propositions with
  | nil =>
    rw [System.allPropositions_nil s hps]
    simpa [System.propositions] using hps.symm
  | cons p ps =>
    have hne : s.propositions ≠ [] := by simp [hps]
    simp only [System.allPropositions, System.runProposition_eq s hne, List.isEmpty_cons,
      Bool.false_eq_true, ite_false, System.allRequirements, List.flatMap_append]
    simp [System.propositions, System.commonRequirement]

/-- 題名: ある前提が正常実行の命題の前提（共通の前提と命題ごとの前提）にあるのは、要件体系が挙げた前提にあるとき、かつそのときに限る

**The assumptions stated for the proposition of normal execution are exactly the
assumptions the system names.**

**正常実行の命題に明示された前提（共通の前提と、その命題の前提）は、要件体系が名前で挙げた前提の全体と
同じである。**

変数:
* `s` — 要件体系。例: `mart.valid_orders` の要件体系
* `a` — 前提の定数の名前。例: `Shop.ordersUnique` -/
theorem System.mem_runAssumptions (s : System) (a : Lean.Name) :
    a ∈ s.commonAssumptions ++ s.runAssumptions ↔ a ∈ s.assumptions := by
  simp only [System.runAssumptions, System.assumptions, List.mem_append, List.mem_filter,
    List.mem_eraseDups, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  by_cases h : a ∈ s.commonAssumptions <;> simp [h]

/-! ## The named constants, as the program read them -/

/-- What a named constant is, as far as the verification computes on it. The propositional
content (`ReqDef.post`, `AssumptionDef.pred`) is not data and is not here.

意味: 名前で挙げられた定数が何であるか。要件の文（対象のテーブルと、列の名前と型）、前提（内容を読む
テーブル）、そのどちらでもないもの、のいずれか。命題としての中身
（条件そのもの）はデータではないので、ここには無い。

例: `Shop.amountsPositive` は、対象 `flowtract-fixture.mart.valid_orders`、列 `order_id`、`customer_id`、`amount_cents`（どれも
INT64）の要件の文。 -/
inductive ConstShape where
  | statement (target : String) (columns : List OutputColumn)
  | assumption (tables : List String)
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
  /-- 意味: 要件の文か前提の条件が、実行の時点（`RunMoment`）を名指しするか。定義に書かれているかどうかだけを見る。条件の成否が実際に時点によるかは
  判断しない。報告が、時点を名指しする前提をそうと示すために使う。

  例: 「どの注文の日時も、実行の時点より後ではない」なら真。 -/
  moment : Bool := false
  /-- The table names under which the condition of a statement looks up the database, where the definitions say them.

  意味: 要件の文の条件が、テーブルの内容を引くために使う名前。定義をたどって文字列として読めたもの。

  例: `db "p.raw.orders"` と書いた条件なら、`p.raw.orders`。 -/
  tables : List String := []
  /-- 意味: 条件が内容を引く名前のうちに、定義から文字列として読めなかったものがあるか。 -/
  tablesOpen : Bool := false
  /-- The statements of the run whose moments the condition of a statement or an assumption names (`RunMoment.nowOf`, `RunMoment.todayOf`).

  意味: 要件の文か前提の条件が時点を名指しする、実行の文の名前。最終テーブルを作る文の時点（`RunMoment.now`）は、含まない。定義をたどって文字列として読めたもの。

  例: `RunMoment.nowOf "p.mart.staged"` と書いた条件なら、`p.mart.staged`。 -/
  moments : List String := []
  /-- 意味: 時点を名指しする文の名前のうちに、定義から文字列として読めなかったものがあるか。 -/
  momentsOpen : Bool := false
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

意味: 要件体系の識別を、検証が使う形（`SpecIdentity`）にしたもの。検証の対象になる命題（作成者の
命題と、Flowtract が加える正常実行の命題。`System.allPropositions`）1 つにつき 1 項目（識別子、
種類、文の識別値、その命題の前提）、共通の前提（実行が全命題に置く前提 `premises` ― 外部入力
テーブルのスキーマの宣言 ― を先頭に、続いて要件体系の共通の前提）、形式化されていない条件の名前。

例: 命題 3 つ、スキーマの前提 1 つ、形式化されていない条件 1 つの要件体系。 -/
def System.identity (consts : List ConstInfo) (specDigest : Digest) (premises : AssumptionSet)
    (s : System) : SpecIdentity :=
  { target := s.target
    specDigest := specDigest
    propositions := s.allPropositions.map fun p =>
      ⟨p.id, p.kind, (refOf consts p.statement).2, p.assumptions.map (refOf consts)⟩
    commonAssumptions := premises ++ s.commonAssumptions.map (refOf consts)
    unformalized := s.unformalized }

/-- 題名: 検証が判定する仕様は、要件体系の命題を識別子と種類のまま順序どおりすべて持ち、正常実行の命題がそれに続き、形式化されていない条件の一覧は要件体系のものと同じである

**Every proposition of the system is in the identification, with its identifier and
kind, in order, followed by the proposition of normal execution (if the system has a
proposition at all); and a condition is listed as not formalized exactly when it has no
proposition.** Nothing is left out when the system is turned into the form the
verification decides on.

**要件体系の命題は、識別子と種類をそのままに、順序どおりすべて識別に入り、（命題が 1 つでもあれば）
正常実行の命題がそれに続く。形式化されていない条件の一覧は、命題の無い条件の一覧である。** 検証が
判定する形に直すときに、命題が抜けることは無い。

変数:
* `consts` — 読み取った定数の一覧。例: `Shop.amountsPositive` の項目
* `specDigest` — 要件体系の識別値。例: `sha256:7a…`
* `premises` — 実行が置く前提。例: `raw.orders` のスキーマの前提
* `s` — 要件体系。例: `mart.valid_orders` の要件体系 -/
theorem System.identity_keys (consts : List ConstInfo) (specDigest : Digest)
    (premises : AssumptionSet) (s : System) :
    (s.identity consts specDigest premises).propositions.map PropSpec.key =
        s.propositions.map (fun p => (p.id, p.kind)) ++
          s.runProposition.toList.map (fun p => (p.id, p.kind)) ∧
      (s.identity consts specDigest premises).unformalized = s.unformalized := by
  simp [System.identity, System.allPropositions, PropSpec.key, List.map_map, Function.comp_def]

/-! ## Display data decide nothing

The texts for people — the title and the purpose of a system and of a requirement, the words of
a condition, and the descriptions (`Flowtract.Describe`) — are **display data**: the viewer
shows them, the verification does not use them. The verifier does not certify them
(`Flowtract.Spec.systemTree_eq_iff`: the certified tree determines a system up to its
display data), and nothing it decides depends on them
(`Flowtract.Verify.outcome_display_irrelevant`), so whether an author writes them as literals,
shares them in a constant or computes them changes no verdict and no exit code. What the
verification uses — the target, the identifiers of requirements and propositions, the kinds,
the statements, the assumptions, which conditions have propositions — stays. -/

/-- The text the verifier puts in place of a text for people that is not written as a text
literal. The verifier evaluates no code of the project, so it does not compute such a text; it
shows this instead, in its report and its work package. The catalog shows such a text as not
written and reports it as a description problem.

意味: 文字列リテラルで書かれていない、人向けの文（題名、目的、条件の文）の代わりに、検証器が報告と
作業パッケージに書く文。検証器はプロジェクトのコードを評価しないので、計算された文を求めない。 -/
def notReadText : String := "(not a text literal: not read by the verifier, which evaluates no code of the project)"

/-- 意味: 表示用の情報（条件の文と説明）を取り除いた条件。命題は元のまま。 -/
def Condition.withoutDisplay (c : Condition) : Condition := { c with text := "", description := {} }

/-- 意味: 表示用の情報（題名、目的、説明、条件の文と説明）をすべて取り除いた要件。識別子と、条件ごとの
命題の並びは元のまま。 -/
def Requirement.withoutDisplay (r : Requirement) : Requirement :=
  { r with title := "", purpose := "", description := {},
           conditions := r.conditions.map Condition.withoutDisplay }

/-- 意味: 表示用の情報（題名、目的、説明、要件と条件の表示用の情報）をすべて取り除いた要件体系。
対象、要件の識別子、条件の並びと命題、共通の前提は元のまま。

例: 題名を共有の定数で書いた要件体系からは、その題名だけが無くなる。 -/
def System.withoutDisplay (s : System) : System :=
  { s with title := "", purpose := "", description := {},
           requirements := s.requirements.map Requirement.withoutDisplay }

theorem System.withoutDisplay_propositions (s : System) :
    s.withoutDisplay.propositions = s.propositions := by
  simp [System.propositions, System.withoutDisplay, Requirement.withoutDisplay,
    Condition.withoutDisplay, List.flatMap_map]

/-- 題名: 表示用の情報だけが違う要件体系では、Flowtract が加える正常実行の要件も同じである -/
theorem System.withoutDisplay_commonRequirement (s : System) :
    s.withoutDisplay.commonRequirement = s.commonRequirement := by
  have hc : s.withoutDisplay.commonAssumptions = s.commonAssumptions := rfl
  simp only [System.commonRequirement, System.normalExecution, System.runAssumptions,
    s.withoutDisplay_propositions, hc]

theorem System.withoutDisplay_unformalized (s : System) :
    s.withoutDisplay.unformalized = s.unformalized := by
  have h : ∀ r : Requirement, r.withoutDisplay.unformalized = r.unformalized := by
    intro r
    simp [Requirement.unformalized, Requirement.withoutDisplay, Condition.withoutDisplay,
      List.zipIdx_map, List.filterMap_map, Function.comp_def] <;> rfl
  simp only [System.unformalized, System.withoutDisplay, List.flatMap_map, h]

/-- **Display data change nothing of what is verified**: the identification of the system
that a verification decides on — propositions with their statements and assumptions, common
assumptions, conditions without a proposition — is the same with and without the titles,
purposes, words of conditions and descriptions, for the same content identity of the system.
(That content identity, `specDigest`, covers every text of the system: it says which text was
read.)

**題名、目的、条件の文、説明を書いても消しても、検証が判定する要件体系の識別（命題とその文と前提、
共通の前提、形式化されていない条件）は変わらない。** ただし、要件体系の内容の識別値 `specDigest` は
これらの文も含むので、書き換えると別の値になる。

変数:
* `consts` — 読み取った定数の一覧。例: `Shop.amountsPositive` の項目
* `specDigest` — 要件体系の識別値。例: `sha256:7a…`
* `premises` — 実行が置く前提。例: `raw.orders` のスキーマの前提
* `s` — 要件体系。例: 条件に利用シーンを書いた要件体系 -/
theorem System.withoutDisplay_identity (consts : List ConstInfo) (specDigest : Digest)
    (premises : AssumptionSet) (s : System) :
    s.withoutDisplay.identity consts specDigest premises =
      s.identity consts specDigest premises := by
  have hp := s.withoutDisplay_propositions
  have hu := s.withoutDisplay_unformalized
  simp only [System.identity, System.allPropositions, System.runProposition, System.runAssumptions,
    hp, hu]
  rfl

/-! ## What is left without the conditions that are not formalized -/

/-- **The formalized part of a requirement system**: every condition without a proposition is left
out, and with them every requirement of which nothing is left. A requirement that uses the
identifier reserved for normal execution stays in any case, because a verification refuses it.

意味: 要件体系から、命題の無い条件を除いたもの。条件が 1 つも残らない要件も除く。ただし、正常実行のために
予約された識別子を使っている要件は、検証が断るので、残す。

例: 要件 `R-01` の条件 3 つのうち 1 つに命題が無ければ、`R-01` の条件は 2 つになる。 -/
def System.formalized (s : System) : System :=
  { s with requirements :=
      (s.requirements.map fun r =>
        { r with conditions := r.conditions.filter fun c => !c.propositions.isEmpty }).filter fun r =>
          !r.conditions.isEmpty || r.id == normalExecutionId }

private theorem flatMap_formalized (cs : List Condition) :
    (cs.filter fun c => !c.propositions.isEmpty).flatMap (·.propositions) =
      cs.flatMap (·.propositions) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases h : c.propositions with
    | nil => simp [h, ih]
    | cons p ps => simp [h, ih]

theorem System.formalized_propositions (s : System) :
    s.formalized.propositions = s.propositions := by
  simp only [System.propositions, System.formalized]
  induction s.requirements with
  | nil => rfl
  | cons r rs ih =>
    have hr := flatMap_formalized r.conditions
    simp only [List.map_cons, List.filter_cons, List.flatMap_cons]
    split
    · simp only [List.flatMap_cons, ih, hr]
    · rename_i h
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false',
        List.isEmpty_iff] at h
      rw [ih, ← hr, h.1]; rfl

theorem System.formalized_reserved (s : System) :
    s.formalized.requirements.any (·.id == normalExecutionId) =
      s.requirements.any (·.id == normalExecutionId) := by
  simp only [System.formalized]
  induction s.requirements with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.filter_cons, List.any_cons]
    split
    · simp only [List.any_cons, ih]
    · rename_i h
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
      rw [ih, h.2, Bool.false_or]

theorem System.formalized_unformalized (s : System) : s.formalized.unformalized = [] := by
  simp only [System.unformalized, System.formalized, Requirement.unformalized,
    List.flatMap_eq_nil_iff, List.mem_filter, List.mem_map]
  rintro _ ⟨⟨r, _, rfl⟩, _⟩
  rw [List.filterMap_eq_nil_iff]
  intro c hc
  have hm := (List.mem_filter.1 (List.fst_mem_of_mem_zipIdx hc)).2
  simp_all

theorem System.formalized_withoutDisplay (s : System) :
    s.formalized.withoutDisplay = s.withoutDisplay.formalized := by
  simp only [System.formalized, System.withoutDisplay, System.mk.injEq, true_and, and_true]
  induction s.requirements with
  | nil => rfl
  | cons r rs ih =>
    have hc : ((r.conditions.filter fun c => !c.propositions.isEmpty).map Condition.withoutDisplay) =
        (r.conditions.map Condition.withoutDisplay).filter fun c => !c.propositions.isEmpty := by
      simp [List.filter_map, Function.comp_def, Condition.withoutDisplay]
    have he : ((r.conditions.map Condition.withoutDisplay).filter fun c =>
        !c.propositions.isEmpty).isEmpty =
          (r.conditions.filter fun c => !c.propositions.isEmpty).isEmpty := by
      rw [← hc, List.isEmpty_map]
    simp only [List.map_cons, List.filter_cons, Requirement.withoutDisplay, he]
    split
    · simp only [List.map_cons, ih, Requirement.withoutDisplay, hc]
    · exact ih

/-! ## Structural problems of the concrete form -/

/-- 意味: 要件体系や証拠の書き方の、構造上の問題。識別子が空、要件の識別子の重複、命題の識別子と
種類の組の重複、名前で挙げた定数が環境に無い、要件の文として挙げた定数が `ReqDef` 型でない、前提と
して挙げた定数が `AssumptionDef` 型でない、証拠が指す命題が要件体系に無い、証拠が挙げた定理が環境に
無い、作成者の要件か命題が正常実行のための識別子（`normalExecutionId`）を使っている、のいずれか。

例: `Shop.amountPositive`（綴りの誤り）を文に挙げた命題は「定数が無い」。 -/
inductive Problem where
  | emptyId (within : String)
  | duplicateRequirement (id : String)
  | duplicateProposition (id : String) (kind : ObligationKind)
  | unknownConstant (name : Lean.Name)
  | notStatement (name : Lean.Name)
  | notAssumption (name : Lean.Name)
  | noSuchProposition (id : String) (kind : ObligationKind)
  | reservedProposition
  | reservedRequirement
  | columns (statement : Lean.Name) (fault : ColumnFault)
  | otherColumns (statement : Lean.Name) (first : Lean.Name)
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
    | .assumption _ => none
    | _ => some (.notAssumption n)

/-- 意味: 要件の文として挙げた名前の定数が述べる、最終テーブルの出力の列（名前と型、順序どおり）。定数が環境に無いか、
要件の文でなければ「なし」。 -/
def statedColumns (consts : List ConstInfo) (n : Lean.Name) : Option (List OutputColumn) :=
  match lookup consts n with
  | none => none
  | some c =>
    match c.shape with
    | .statement _ cs => some cs
    | _ => none

/-- **The output columns a requirement system states for its final table**: those of its first
statement that can be read. Without a structural problem every statement of the system states the
same (`problems_nil_columns`).

意味: 要件体系が述べる、最終テーブルの出力の列（名前と型、順序どおり）。検証の結果が無くても、仕様だけから決まる。
読み取れる最初の要件の文から取る。構造上の問題が無ければ、どの文の述べる列も同じである。要件の文が 1 つも無い
下書きでは「なし」。

例: `Shop.validOrders` では `order_id` INT64、`amount_cents` INT64 など。 -/
def System.outputColumns (consts : List ConstInfo) (s : System) : Option (List OutputColumn) :=
  s.statements.findSome? (statedColumns consts)

/-- 意味: 要件の文が述べる出力の列の問題の一覧。文ごとに、一覧の欠陥（列が無い、名前が空、名前の重複）と、同じ
要件体系の最初の文と違う列を述べていること。 -/
def System.columnProblems (consts : List ConstInfo) (s : System) : List Problem :=
  s.statements.eraseDups.flatMap fun n =>
    match statedColumns consts n with
    | none => []
    | some cs => (columnFaults cs).map (.columns n) ++
        (if s.outputColumns consts = some cs then [] else
          [.otherColumns n ((s.statements.find? fun m => (statedColumns consts m).isSome).getD n)])

/-- 意味: 要件の文として挙げた定数の問題の全部。読み取れない定数（環境に無い、要件の文でない、対象や出力の列が値として
書かれていない）と、述べる出力の列の問題。 -/
def System.statementFaults (consts : List ConstInfo) (s : System) : List Problem :=
  s.statements.eraseDups.filterMap (statementProblem consts) ++ s.columnProblems consts

theorem System.columnProblems_statements (consts : List ConstInfo) {s t : System}
    (h : s.statements = t.statements) : s.columnProblems consts = t.columnProblems consts := by
  have ho : s.outputColumns consts = t.outputColumns consts := by
    simp only [System.outputColumns, h]
  unfold System.columnProblems
  rw [h, ho]

theorem System.statementFaults_statements (consts : List ConstInfo) {s t : System}
    (h : s.statements = t.statements) : s.statementFaults consts = t.statementFaults consts := by
  unfold System.statementFaults
  rw [h, System.columnProblems_statements consts h]

/-- **The structural problems of a requirement system**, beyond those of the abstract
draft check. A system without any proposition and without assumptions has none unless an
identifier is empty or repeated.

意味: 要件体系の、構造上の問題の一覧（抽象的な下書きの検査 `Assist.draftProblems` が調べるもの以外）。
対象や識別子が空、正常実行のための識別子の使用、要件の識別子の重複、命題の識別子と種類の組の
重複、名前で挙げた定数の問題、要件の文が述べる出力の列の問題。命題が
1 つも無い下書きは、識別子に問題が無ければ、問題なしである。

例: 要件 `R-01` が 2 つあれば「要件の識別子の重複」。 -/
def System.problems (consts : List ConstInfo) (s : System) : List Problem :=
  (if s.target = "" then [.emptyId "target"] else []) ++
  (if s.requirements.any (·.id == "") then [.emptyId "requirement"] else []) ++
  (if s.propositions.any (·.id == "") then [.emptyId "proposition"] else []) ++
  (if s.propositions.any (·.id == normalExecutionId) then [.reservedProposition] else []) ++
  (if s.requirements.any (·.id == normalExecutionId) then [.reservedRequirement] else []) ++
  (duplicates (s.requirements.map (·.id))).map .duplicateRequirement ++
  (duplicates (s.propositions.map fun p => (p.id, p.kind))).map (fun k => .duplicateProposition k.1 k.2) ++
  s.statements.eraseDups.filterMap (statementProblem consts) ++
  s.assumptions.eraseDups.filterMap (assumptionProblem consts) ++
  s.columnProblems consts

/-- 題名: 構造上の問題が無い要件体系では、どの要件の文も同じ出力の列を述べ、列は 1 つ以上あり、名前は空でなく重複しない

変数:
* `consts` — プロジェクトの定数の一覧。例: `Shop.amountPositive` とその型と内容
* `s` — 要件体系。例: `Shop.validOrders`
* `n` — 要件の文として挙げた定数の名前。例: `Shop.amountPositive`
* `cs` — その文が述べる出力の列。例: `order_id`、`amount_cents` の 2 列 -/
theorem problems_nil_columns (consts : List ConstInfo) (s : System) (h : s.problems consts = [])
    (n : Lean.Name) (hn : n ∈ s.statements) (cs : List OutputColumn)
    (hc : statedColumns consts n = some cs) :
    s.outputColumns consts = some cs ∧ cs ≠ [] ∧ (∀ c ∈ cs, c.name ≠ "") ∧
      (cs.map fun c => Schema.nameKey c.name).Nodup := by
  have h' : s.columnProblems consts = [] := (List.append_eq_nil_iff.1 h).2
  have hp := List.flatMap_eq_nil_iff.1 h' n (List.mem_eraseDups.2 hn)
  simp only [hc, List.append_eq_nil_iff, List.map_eq_nil_iff] at hp
  refine ⟨?_, columnFaults_nil cs hp.1⟩
  false_or_by_contra
  rename_i hne
  simp [hne] at hp

/-- 意味: 証拠の一覧の、構造上の問題。指している命題が、要件体系にも、正常実行の命題としても無い、使う前提として挙げた名前が
環境に無いか前提でない。挙げた定理が環境にあるか、その文が証明目標かは、ここでは調べない（検証の
事実の表 `Flowtract.Verify.Facts` が運ぶ）。

例: 要件体系に無い命題 `R-09.x` の証拠は「命題が無い」。 -/
def evidenceProblems (consts : List ConstInfo) (s : System) (es : List Evidence) : List Problem :=
  (es.filter fun e => !s.allPropositions.any fun p => p.id == e.proposition && p.kind == e.kind).map
      (fun e => .noSuchProposition e.proposition e.kind) ++
    (es.flatMap (·.used)).eraseDups.filterMap (assumptionProblem consts)

/-- 意味: 出力の列の書き方を述べる文。 -/
def howToStateColumns : String :=
  "What to do: write every output column of the final table with its name and type, in order, as a list: `columns := [⟨\"order_id\", .int64⟩, …]`. The list, a name or a type may be a constant with such a value; nothing is computed (no `++`, no `map`)"

/-- 意味: 構造上の問題を、1 行の文にしたもの。 -/
def Problem.describe : Problem → String
  | .emptyId w => "an empty identifier or name (" ++ w ++ ")"
  | .duplicateRequirement id => "the requirement identifier " ++ id ++ " is used more than once"
  | .duplicateProposition id k =>
    "the proposition " ++ id ++ " (" ++ (match k with | .post => "post" | .success => "success") ++
      ") is declared more than once"
  | .unknownConstant n => "the constant " ++ n.toString ++ " is not in the compiled project"
  | .notStatement n => "the constant " ++ n.toString ++ " is named as a statement and is not of type Flowtract.ReqDef, or its target or its output columns cannot be read, because they are computed. " ++ howToStateColumns
  | .notAssumption n => "the constant " ++ n.toString ++ " is named as an assumption, but it cannot be read as one. If it is a constant of type Flowtract.AssumptionDef, the reason is that it is not a structure with its tables written out. What to do: write `{ tables := [\"project.dataset.table\"], pred := fun db => … }` with the full table names as texts in this place (not a constant that holds a name or the list), or `Flowtract.Verify.stateSatisfies \"project.dataset.table\" <property>` for what a table that keeps its content holds before the run"
  | .noSuchProposition id k =>
    "evidence names the proposition " ++ id ++ " (" ++ (match k with | .post => "post" | .success => "success") ++
      "), which the requirement system does not have"
  | .reservedProposition =>
    "the proposition identifier " ++ normalExecutionId ++ " is reserved for the proposition of normal execution that Flowtract generates"
  | .reservedRequirement =>
    "the requirement identifier " ++ normalExecutionId ++ " is reserved for the requirement of normal execution that Flowtract adds to every requirement system"
  | .columns n .noColumns =>
    "the statement " ++ n.toString ++ " states no output column of the final table. " ++ howToStateColumns
  | .columns n (.emptyName k) =>
    "the statement " ++ n.toString ++ " states no name for column " ++ toString (k + 1) ++ " of the final table"
  | .columns n (.repeatedName c) =>
    "the statement " ++ n.toString ++ " states the column name " ++ c ++ " of the final table more than once (letter case does not tell column names apart in BigQuery)"
  | .otherColumns n m =>
    "the statement " ++ n.toString ++ " states other output columns of the final table than the statement " ++ m.toString ++ "; a final table has one list of columns: write it once as a constant and use it in every statement"

/-- 意味: 仕様が述べる出力の列の問題を、画面に示す日本語の文にしたもの。ほかの問題は `Problem.describe` のまま。 -/
def Problem.describeJa : Problem → String
  | .columns n .noColumns => "要件の文 " ++ n.toString ++ " が、最終テーブルの出力の列を 1 つも述べていません。"
  | .columns n (.emptyName k) =>
    "要件の文 " ++ n.toString ++ " の述べる出力の列のうち、" ++ toString (k + 1) ++ " 番目に名前がありません。"
  | .columns n (.repeatedName c) =>
    "要件の文 " ++ n.toString ++ " の述べる出力の列に、名前 " ++ c ++ " が 2 つ以上あります（大文字と小文字の違いは区別しません）。"
  | .otherColumns n m =>
    "要件の文 " ++ n.toString ++ " の述べる出力の列が、要件の文 " ++ m.toString ++ " の述べる列と違います。"
  | .notStatement n => "要件の文 " ++ n.toString ++
    " の述べる出力の列を読み取れません（計算で作られている、など）。名前と型を、`columns := [⟨\"order_id\", .int64⟩, …]` のように順に並べて書いてください。"
  | p => p.describe

end Flowtract.Spec
