import Flowtract.Verify.Certificate
import Flowtract.Sql.Run

/-!
# Flowtract.Verify.Counterexample — a counterexample as data and a Lean proposition

A proof establishes that a goal holds on every admissible input. A **counterexample**
establishes that it does not: one concrete admissible input and one run the formal model
permits on it, whose result violates the requirement statement, or which is not a
successful run at all. This file defines what a counterexample is and the proposition that
has to be proved about it. An author (a person or an external AI) writes the data and the
proof; the Lean kernel checks the proof; nobody but Flowtract writes the proposition.

* `Counterexample` — the data: for every declared external input table its rows in the
  value model, the outcome of the presented run (a successful run with the table of the
  target, or a failure), and an optional note of the author.
* `Counterexample.db` — the input database of the data.
* `Counterexample.Presents m as cx` — what Flowtract confirms about every candidate: the
  data name exactly the declared input tables, each once; the input conforms to the
  declared schemas and satisfies every listed assumption (`Admissible`); and the presented
  outcome is one the model of this run permits on that input, in some execution context
  (`modelSem`).
* `postRefutes m rd as cx` — a counterexample to a postcondition proposition: `Presents`,
  the presented outcome is a success with a table, and that table does not satisfy the
  statement.
* `runRefutes m as cx` — a counterexample to normal execution (and to every success
  proposition): `Presents`, and the presented outcome is not a success. A run-time error
  of the formal SQL semantics on an admissible input is one.

`postRefutes_not_goal`, `runRefutes_not_goal`, `runRefutes_not_success`: **a counterexample
refutes the goal** — with it, the goal of the proposition under the same assumptions is
false. Where the model permits several outcomes on an input, one permitted violating
outcome is enough: the goals speak of every permitted outcome. A goal and its refutation
cannot both be theorems; evidence in which the kernel accepted both is a contradiction of
the checkers, which the verification reports as a failure (`Flowtract.HasConflict`).

What a counterexample does **not** say: that BigQuery behaves like the formal model on
this input. The model may permit more outcomes than BigQuery produces (it assumes no
evaluation order and permits what the documents do not exclude), so a counterexample in
the model is not a confirmed reproduction on a real system; every report says so. An input
that does not satisfy the stated premises is no counterexample — `Presents` fails —, and
neither is a proof that could not be written.

`certPostRefutes`, `certRunRefutes` are the certified forms the verifier asks the kernel
about (like `certPost`): the refutation for every model whose tree is `T` and every data
whose tree is `C`. Both trees are written by the program as literals; by injectivity
(`Model.toTree_injective`, `Counterexample.toTree_injective`) the certified form for the
trees of a model and of data is the refutation for exactly that model and that data
(`certPostRefutes_iff`). So the data a report prints are the data of the theorem the
kernel accepted.

`Counterexample.runs` computes, for a closure of tables whose queries have no ORDER BY or
LIMIT, whether the presented outcome is the one `Flowtract.Sql.Query.output` computes;
`postRefutes_of_runs` and `runRefutes_of_runs` turn that computation (checked by the
kernel, `by decide`) into the refutation. They are a convenience for authors, not part of
what a refutation means.

The refutation propositions are roots of the semantics digest.
-/

namespace Flowtract.Verify

open Flowtract.Sql Flowtract.Pipeline

/-- **The data of a counterexample.**

意味: 反例のデータ。宣言された外部入力テーブルそれぞれの内容（値のモデルでの行。宣言された列のうち
値の意味論が扱える列を、宣言の順に並べたもの）、提示する実行の結果（対象のテーブルを返す成功、または
失敗）、作成者の任意の覚え書き。覚え書きは説明のための文で、Flowtract はその内容を確かめない。

例: `raw.orders` に行（`7`、`3`、`0`、FALSE）が 1 つ、結果は 1 行（`7`、`3`、`0`）のテーブルを返す成功、
覚え書き「金額が 0 の注文が出力される」。 -/
structure Counterexample where
  inputs : List (String × Table)
  outcome : Outcome Table
  note : String := ""
  deriving DecidableEq, Repr

/-- 意味: 反例のデータが表す入力のデータベース。名前で挙げたテーブルはその内容を持ち、挙げていない
名前のテーブルは存在しない。

例: `raw.orders` だけを挙げたデータなら、`raw.orders` はその行を持ち、ほかのテーブルは無い。 -/
def Counterexample.db (cx : Counterexample) : Database :=
  fun n => (cx.inputs.find? (·.1 == n)).map (·.2)

/-- **What is confirmed about every counterexample candidate**: the data name exactly the
declared external input tables, each once; that input is admissible (it conforms to the
declared schemas and satisfies every listed assumption); and the presented outcome is one
the model permits on it in some execution context.

意味: どの反例の候補についても確かめること。(1) データが挙げるテーブルは、宣言された外部入力テーブルの
どれかで、同じ名前を 2 回挙げていない。(2) その入力は、証明目標が対象にする入力である（宣言された
スキーマに合い、並べた前提をすべて満たす。`Admissible`）。(3) 提示した結果は、ある実行時の文脈で、
今回の実行のモデルがその入力に対して許す結果である（`modelSem`）。前提を満たさない入力は、これを
満たさない。

例: `raw.orders` に、4 つの値をその型で持つ行が 1 つあり、モデルがその行から提示のテーブルを作る。 -/
def Counterexample.Presents (m : Model) (as : List AssumptionDef) (cx : Counterexample) : Prop :=
  ((cx.inputs.map (·.1)).Nodup ∧ ∀ x ∈ cx.inputs, x.1 ∈ m.inputs.map (·.table)) ∧
    Admissible m as cx.db ∧ ∃ ctx : Ctx, modelSem ctx m cx.db cx.outcome

/-- **A counterexample to a postcondition proposition.** The candidate is confirmed
(`Presents`), the presented outcome is a successful run with a table `t`, and `t` does not
satisfy the statement.

意味: 事後条件の命題への反例。候補について確かめること（`Presents`）がすべて成り立ち、提示した結果が
テーブル `t` を返す成功で、`t` が要件の文の条件を満たさないこと。

例: 「金額はすべて正」に対して、金額が `0` の行を含む出力を返す、許された実行。 -/
def postRefutes (m : Model) (rd : ReqDef) (as : List AssumptionDef) (cx : Counterexample) : Prop :=
  cx.Presents m as ∧ ∃ t, cx.outcome = .success t ∧ ¬ rd.post cx.db t

/-- **A counterexample to normal execution** (and to a success proposition). The candidate
is confirmed (`Presents`), and the presented outcome is not a success: a failure — a
run-time error of the formal SQL semantics — or a run without a result.

意味: 正常実行（および成功の保証の命題）への反例。候補について確かめること（`Presents`）がすべて
成り立ち、提示した結果が成功でないこと（失敗 ― 形式意味論の実行時エラー ―、または結果の得られない
実行）。

例: 金額が 9223372036854775807 の注文に対して `金額 + 1` を計算する SQL の、桁あふれによる失敗。 -/
def runRefutes (m : Model) (as : List AssumptionDef) (cx : Counterexample) : Prop :=
  cx.Presents m as ∧ ∀ t, cx.outcome ≠ .success t

/-! ## A counterexample refutes the goal -/

/-- **A counterexample to a postcondition proposition refutes its goal.** If `postRefutes`
holds for some data, the postcondition goal of the same model, statement and assumptions
is false: an admissible input and a permitted successful run exist whose table does not
satisfy the statement.

**事後条件の命題への反例があれば、その命題の証明目標は成り立たない。** 同じモデル・同じ文・同じ前提に
ついて `postRefutes` が成り立つデータがあれば、事後条件の証明目標（`postGoal`）は偽である。モデルが
1 つの入力に複数の結果を許すときも、要件を満たさない許された結果が 1 つあれば足りる（証明目標は、
許されるどの結果についても述べるから）。

変数:
* `m` — 形式モデル。例: WHERE の条件を外した `mart.valid_orders` のモデル
* `rd` — 要件の文。例: 「金額はすべて正」
* `as` — 前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 金額が `0` の注文 1 件と、その注文を含む出力 -/
theorem postRefutes_not_goal {m : Model} {rd : ReqDef} {as : List AssumptionDef}
    {cx : Counterexample} (h : postRefutes m rd as cx) : ¬ postGoal m rd as := by
  obtain ⟨⟨-, hadm, ctx, hrun⟩, t, ht, hviol⟩ := h
  intro hg
  rw [ht] at hrun
  exact hviol (hg ctx cx.db t hadm hrun)

/-- **A counterexample to normal execution refutes the goal of normal execution.**

**正常実行への反例があれば、正常実行の証明目標は成り立たない。** 同じモデル・同じ前提について
`runRefutes` が成り立つデータがあれば、`runGoal` は偽である: 対象にする入力の 1 つで、モデルが成功で
ない結果を許している。

変数:
* `m` — 形式モデル。例: `金額 + 1` を出力する `mart.valid_orders` のモデル
* `as` — 前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 金額が 9223372036854775807 の注文 1 件と、失敗 -/
theorem runRefutes_not_goal {m : Model} {as : List AssumptionDef} {cx : Counterexample}
    (h : runRefutes m as cx) : ¬ runGoal m as := by
  obtain ⟨⟨-, hadm, ctx, hrun⟩, hne⟩ := h
  intro hg
  obtain ⟨t, ht⟩ := (hg ctx cx.db hadm).2 _ hrun
  exact hne t ht

/-- **A counterexample to normal execution refutes every success goal** of the same model
and assumptions, whatever the statement.

**正常実行への反例があれば、同じモデル・同じ前提の成功の保証の証明目標は、文が何であっても成り立た
ない。**

変数:
* `m`、`as`、`cx` — `runRefutes_not_goal` と同じ
* `rd` — 要件の文。例: 「金額はすべて正」 -/
theorem runRefutes_not_success {m : Model} {rd : ReqDef} {as : List AssumptionDef}
    {cx : Counterexample} (h : runRefutes m as cx) : ¬ successGoal m rd as :=
  fun hg => runRefutes_not_goal h ((successGoal_iff_runGoal m rd as).1 hg)

/-- **A counterexample under more assumptions is a counterexample under fewer.** An input
that satisfies all of `bs` satisfies the part `as` of them.

**多い前提のもとでの反例は、その一部の前提のもとでも反例である。**

変数:
* `m`、`rd`、`cx` — `postRefutes_not_goal` と同じ
* `as` — 前提の一部。例: 前提なし
* `bs` — それを含む前提の並び。例: 「金額は 0 以上」 -/
theorem postRefutes_mono {m : Model} {rd : ReqDef} {as bs : List AssumptionDef}
    (hsub : ∀ a ∈ as, a ∈ bs) {cx : Counterexample} (h : postRefutes m rd bs cx) :
    postRefutes m rd as cx :=
  ⟨⟨h.1.1, h.1.2.1.mono hsub, h.1.2.2⟩, h.2⟩

theorem runRefutes_mono {m : Model} {as bs : List AssumptionDef}
    (hsub : ∀ a ∈ as, a ∈ bs) {cx : Counterexample} (h : runRefutes m bs cx) :
    runRefutes m as cx :=
  ⟨⟨h.1.1, h.1.2.1.mono hsub, h.1.2.2⟩, h.2⟩

/-! ## The tree of the data -/

/-- 意味: 値の木。NULL は空の並び、NULL でない値はその木 1 つの並び。 -/
def valueTree (v : Value) : Tree := Tree.ofOption datumTree v

theorem valueTree_inj (a b : Value) : valueTree a = valueTree b ↔ a = b :=
  Tree.ofOption_inj datumTree_inj

/-- 意味: 行の木。値の木を順に並べたもの。 -/
def rowTree (r : Row) : Tree := Tree.ofList valueTree r

theorem rowTree_inj (a b : Row) : rowTree a = rowTree b ↔ a = b := Tree.ofList_inj valueTree_inj

/-- 意味: テーブルの内容の木。行の木を順に並べたもの。 -/
def rowsTree (t : Table) : Tree := Tree.ofList rowTree t

theorem rowsTree_inj (a b : Table) : rowsTree a = rowsTree b ↔ a = b := Tree.ofList_inj rowTree_inj

/-- 意味: 実行の結果の木。成功は `[0, テーブル]`、失敗は `[1]`、終わらない実行は `[2]`。 -/
def outcomeTree : Outcome Table → Tree
  | .success t => .node [.nat 0, rowsTree t]
  | .failure => .node [.nat 1]
  | .divergence => .node [.nat 2]

theorem outcomeTree_inj (a b : Outcome Table) : outcomeTree a = outcomeTree b ↔ a = b := by
  cases a <;> cases b <;> simp [outcomeTree, rowsTree_inj]

/-- 意味: 名前つきのテーブルの内容の木。名前と、内容。 -/
def namedRowsTree (x : String × Table) : Tree := .node [.str x.1, rowsTree x.2]

theorem namedRowsTree_inj (a b : String × Table) : namedRowsTree a = namedRowsTree b ↔ a = b := by
  cases a; cases b
  simp [namedRowsTree, rowsTree_inj]

/-- **The tree of the data of a counterexample**: every table name, every value of every
row, the outcome and the note, written with numbers, texts and lists.

意味: 反例のデータの木。テーブルの名前、すべての行のすべての値、結果、覚え書きを、数・文字列・並び
だけで書いたもの。検査のプログラムは、プロジェクトの定数から読み取ったデータの木をリテラルとして
書き、カーネルに、定数の木がそれと等しいことを確かめさせる。

例: `raw.orders` に 1 行、結果が 1 行の成功なら、`node [node [‹raw.orders の木›], node [nat 0, ‹出力›],
str ""]`。 -/
def Counterexample.toTree (cx : Counterexample) : Tree :=
  .node [Tree.ofList namedRowsTree cx.inputs, outcomeTree cx.outcome, .str cx.note]

/-- **The tree determines the data.**

**木が同じ 2 つの反例のデータは、同じデータである。** したがって、報告に書くデータ（プログラムが
読み取った値）は、カーネルが定理を受理したデータそのものである。

変数:
* `a` — 反例のデータ。例: プロジェクトの定数 `Shop.Counterexamples.zeroAmount` の値
* `b` — 木が同じ、もう 1 つのデータ。例: 検査のプログラムが読み取った値 -/
theorem Counterexample.toTree_injective {a b : Counterexample} (h : a.toTree = b.toTree) : a = b := by
  cases a; cases b
  simpa [Counterexample.toTree, Tree.ofList_inj namedRowsTree_inj, outcomeTree_inj] using h

/-! ## The certified refutations -/

/-- **The certified refutation of a postcondition proposition**: `postRefutes` for every
model whose tree is `T` and every data whose tree is `C`.

意味: 木で述べた、事後条件の命題への反例。木が `T` であるどのモデルと、木が `C` であるどのデータに
ついても、`postRefutes` が成り立つこと。木が同じモデルもデータも高々 1 つなので、モデル `m` とデータ
`cx` の木について述べれば、`postRefutes m rd as cx` そのものである（`certPostRefutes_iff`）。検査の
プログラムがカーネルに問うのは、この形の命題である。

例: `certPostRefutes ‹モデルの木› Shop.amountsPositive [] ‹データの木›`。 -/
def certPostRefutes (T : Tree) (rd : ReqDef) (as : List AssumptionDef) (C : Tree) : Prop :=
  ∀ m : Model, m.toTree = T → ∀ cx : Counterexample, cx.toTree = C → postRefutes m rd as cx

/-- 意味: 木で述べた、正常実行への反例。木が `T` であるどのモデルと、木が `C` であるどのデータに
ついても、`runRefutes` が成り立つこと。 -/
def certRunRefutes (T : Tree) (as : List AssumptionDef) (C : Tree) : Prop :=
  ∀ m : Model, m.toTree = T → ∀ cx : Counterexample, cx.toTree = C → runRefutes m as cx

/-- **A proof of the refutation for a model whose tree is `T` and data whose tree is `C` is
a proof of the certified refutation.** The verifier applies this theorem to the model term
it built (`M`), the tree literal of the model (`T`), the project's constant of the data
(`CX`), the tree literal of what it read from that constant (`C`), the theorem the kernel
accepted for `M.toTree = T`, a proof by computation of `CX.toTree = C`, and the theorem
the evidence names.

**木が `T` のモデルと木が `C` のデータについての反例の証明は、木で述べた反例の証明である。** 検査の
プログラムは、この定理を、組み立てたモデルの項 `M`、モデルの木のリテラル `T`、プロジェクトのデータの
定数 `CX`、その定数から読み取った値の木のリテラル `C`、カーネルが受理した `M.toTree = T` の定理、
`CX.toTree = C` の計算による証明、証拠が挙げた定理に適用した項を、カーネルに検査させる。

変数:
* `M` — 形式モデル。例: 検査のプログラムが項として組み立てたモデル
* `T` — その木。例: 今回の実行のモデルの木のリテラル
* `rd` — 要件の文。例: 「金額はすべて正」
* `as` — 前提の並び。例: 前提なし
* `CX` — 反例のデータ。例: プロジェクトの定数
* `C` — その木。例: 読み取った値の木のリテラル -/
theorem certPostRefutes_intro (M : Model) (T : Tree) (rd : ReqDef) (as : List AssumptionDef)
    (CX : Counterexample) (C : Tree) (h : M.toTree = T) (hc : CX.toTree = C)
    (hp : postRefutes M rd as CX) : certPostRefutes T rd as C := by
  intro m hm cx hcx
  rw [Model.toTree_injective (hm.trans h.symm), Counterexample.toTree_injective (hcx.trans hc.symm)]
  exact hp

theorem certRunRefutes_intro (M : Model) (T : Tree) (as : List AssumptionDef)
    (CX : Counterexample) (C : Tree) (h : M.toTree = T) (hc : CX.toTree = C)
    (hp : runRefutes M as CX) : certRunRefutes T as C := by
  intro m hm cx hcx
  rw [Model.toTree_injective (hm.trans h.symm), Counterexample.toTree_injective (hcx.trans hc.symm)]
  exact hp

/-- **The certified refutation for the trees of a model and of data is the refutation for
that model and that data.**

**モデルの木とデータの木で述べた反例は、そのモデルとそのデータについての反例と同じである。**

変数:
* `m` — 形式モデル。例: 今回の実行のモデル
* `rd` — 要件の文。例: 「金額はすべて正」
* `as` — 前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 検査のプログラムが読み取った値 -/
theorem certPostRefutes_iff (m : Model) (rd : ReqDef) (as : List AssumptionDef)
    (cx : Counterexample) : certPostRefutes m.toTree rd as cx.toTree ↔ postRefutes m rd as cx :=
  ⟨fun h => h m rfl cx rfl, certPostRefutes_intro m _ rd as cx _ rfl rfl⟩

theorem certRunRefutes_iff (m : Model) (as : List AssumptionDef) (cx : Counterexample) :
    certRunRefutes m.toTree as cx.toTree ↔ runRefutes m as cx :=
  ⟨fun h => h m rfl cx rfl, certRunRefutes_intro m _ as cx _ rfl rfl⟩

/-! ## Computing the presented run (a convenience for authors) -/

/-- The execution context in which `Counterexample.runs` computes. No function of the core
registry reads the context.

意味: `Counterexample.runs` が計算に使う実行時の文脈（時刻 0、タイムゾーン UTC、利用者なし、パラメータ
なし）。中核のレジストリの関数は、どれも文脈を読まない。 -/
def cxCtx : Ctx := ⟨0, "UTC", "", fun _ => none⟩

/-- 意味: 行が、スキーマの各列の位置に、その型の値を持つかの判定（`Row.HasSchema` を計算する形）。 -/
def rowHasSchemaB : Row → Schema → Bool
  | _, [] => true
  | [], _ :: _ => false
  | v :: r, t :: s => decide (Value.HasType v t) && rowHasSchemaB r s

theorem rowHasSchemaB_sound : ∀ {r : Row} {s : Schema}, rowHasSchemaB r s = true → Row.HasSchema r s
  | _, [], _ => fun i t h => by simp at h
  | [], _ :: _, h => by cases h
  | v :: r, t :: s, h => by
    simp only [rowHasSchemaB, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i t' hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨v, rfl, h.1⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hi ⊢
      exact rowHasSchemaB_sound h.2 j t' hi

/-- 意味: データの入力が、モデルの外部入力テーブルの宣言すべてに合っているかの判定（`inputsConform` を
計算する形）。宣言されたどのテーブルも在り、どの行も、値のモデルの列をその型の値で持つ。 -/
def Counterexample.conforms (m : Model) (cx : Counterexample) : Bool :=
  m.inputs.all fun t =>
    match cx.db t.table with
    | some rows => rows.all fun r => rowHasSchemaB r t.modelSchema
    | none => false

theorem Counterexample.conforms_sound {m : Model} {cx : Counterexample}
    (h : cx.conforms m = true) : inputsConform m cx.db := by
  refine (inputsConform_iff m _).2 fun t ht => ?_
  simp only [Counterexample.conforms, List.all_eq_true] at h
  have := h t ht
  cases hdb : cx.db t.table with
  | none => simp [hdb] at this
  | some rows =>
    simp only [hdb, List.all_eq_true] at this
    exact ⟨rows, rfl, fun r hr => rowHasSchemaB_sound (this r hr)⟩

/-- 意味: 閉包のノードがすべてテーブルなら、その定義の並び。論理ビューが 1 つでもあれば「なし」。 -/
def tablesOf : List (String × ClosureNode Query) → Option (List (String × NodeProgram Query))
  | [] => some []
  | (n, .table P) :: rest => (tablesOf rest).map ((n, P) :: ·)
  | (_, .view _) :: _ => none

theorem tablesOf_sound : ∀ {nodes : List (String × ClosureNode Query)}
    {ns : List (String × NodeProgram Query)}, tablesOf nodes = some ns → nodes = asTables ns
  | [], ns, h => by
    simp only [tablesOf, Option.some.injEq] at h
    subst h
    rfl
  | (n, .table P) :: rest, ns, h => by
    simp only [tablesOf, Option.map_eq_some_iff] at h
    obtain ⟨ns', hns', rfl⟩ := h
    rw [tablesOf_sound hns']
    rfl
  | (_, .view _) :: _, ns, h => by simp [tablesOf] at h

/-- **One run of a pipeline of tables, computed**: the nodes in order, each replaced by the
output `Flowtract.Sql.Query.output` computes for its query on the database of that moment;
a failure when a row of a node is computed to give an error. `none`: not computed here (an
incremental node, a query with ORDER BY or LIMIT, a source table that does not exist, an
expression for which no result is computed).

意味: テーブルだけのパイプラインの実行を 1 つ計算したもの。ノードを順に、そのクエリについて計算した
出力（`Query.output`）で置き換える。あるノードのある行がエラーになると計算されれば、失敗。「なし」は、
ここでは計算しないという意味である（増分更新のノード、ORDER BY や LIMIT のあるクエリ、参照元の
テーブルが無い、結果を計算しない式がある）。

例: ノードが `mart.valid_orders` 1 つで、`raw.orders` に 2 行あれば、条件に合う行を射影したテーブルを
`mart.valid_orders` に置いたデータベースを返す成功。 -/
def runPrograms (c : Ctx) : List (String × NodeProgram Query) → Database → Option (Outcome Database)
  | [], db => some (.success db)
  | (n, ⟨q, none⟩) :: rest, db =>
    if q.OrderFree then
      match db q.source with
      | none => none
      | some rows =>
        match q.output Registry.core c rows with
        | some t => runPrograms c rest (setTable db n t)
        | none => if q.failsOn Registry.core c rows then some .failure else none
    else none
  | (_, ⟨_, some _⟩) :: _, _ => none

theorem runPrograms_sound (c : Ctx) :
    ∀ (ns : List (String × NodeProgram Query)) (db : Database) (o : Outcome Database),
      runPrograms c ns db = some o → RunDag (nodeSem (srcSem (coreEnv c))) ns db o
  | [], db, o, h => by
    simp only [runPrograms, Option.some.injEq] at h
    subst h
    exact .nil db
  | (n, ⟨q, none⟩) :: rest, db, o, h => by
    simp only [runPrograms] at h
    by_cases hof : q.OrderFree
    · simp only [hof, ↓reduceIte] at h
      cases hdb : db q.source with
      | none => simp [hdb] at h
      | some rows =>
        simp only [hdb] at h
        cases hout : q.output Registry.core c rows with
        | some t =>
          simp only [hout] at h
          refine .step ?_ (runPrograms_sound c rest _ o h)
          show srcSem (coreEnv c) q db (.success t)
          exact srcSem_of_output (env := coreEnv c) core_consistent hof hdb hout
        | none =>
          simp only [hout] at h
          by_cases hf : q.failsOn Registry.core c rows = true
          · simp only [hf, ↓reduceIte, Option.some.injEq] at h
            subst h
            refine .fail ?_
            show srcSem (coreEnv c) q db .failure
            exact srcSem_of_failsOn (env := coreEnv c) core_consistent hof hdb hf
          · simp [hf] at h
    · simp [hof] at h
  | (n, ⟨q, some _⟩) :: rest, db, o, h => by simp [runPrograms] at h

/-- **One outcome of a model on an input, computed** (`runPrograms` for a closure of tables,
then the table of the target). `none`: not computed here.

意味: モデルの、ある入力に対する結果を 1 つ計算したもの（テーブルだけの閉包を `runPrograms` で実行し、
対象のテーブルを取り出す）。「なし」は、ここでは計算しないという意味である。 -/
def Model.run (c : Ctx) (m : Model) (db : Database) : Option (Outcome Table) :=
  (tablesOf m.nodes).bind fun ns => (runPrograms c ns db).map (output m.target)

/-- **The computed outcome of a model is an outcome the model permits.**

**モデルについて計算した結果は、そのモデルが許す結果である。**

変数:
* `c` — 実行時の文脈。例: `cxCtx`
* `m` — 形式モデル。例: ノードがテーブル `mart.valid_orders` 1 つのモデル
* `db` — 入力のデータベース。例: `raw.orders` に 2 行
* `o` — 計算した結果。例: 1 行のテーブルを返す成功 -/
theorem Model.run_sound {c : Ctx} {m : Model} {db : Database} {o : Outcome Table}
    (h : m.run c db = some o) : modelSem c m db o := by
  simp only [Model.run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨ns, hns, o', hrun, rfl⟩ := h
  rw [modelSem_asTables c m ns (tablesOf_sound hns)]
  exact ⟨o', runPrograms_sound c ns db o' hrun, rfl⟩

/-- **The mechanical part of a counterexample candidate, computed**: the data name exactly
the declared input tables, each once; the input conforms to the declared schemas; and the
presented outcome is the outcome `Model.run` computes. `true` implies the corresponding
parts of `Counterexample.Presents` (`Counterexample.runs_sound`); `false` says nothing (the
presented run may still be permitted: another order of the rows, a closure this function
does not compute).

意味: 反例の候補について、機械的に計算できる部分の判定。データが挙げるテーブルが、宣言された外部入力
テーブルのどれかで、重複が無い。入力が、宣言されたスキーマに合う。提示した結果が、`Model.run` の
計算した結果と同じである。真なら、`Counterexample.Presents` の対応する部分が成り立つ。偽は何も
意味しない（提示した実行は、それでも許されているかもしれない: 行の並び順が違う、この関数が計算しない
形の閉包である）。 -/
def Counterexample.runs (m : Model) (cx : Counterexample) : Bool :=
  decide (cx.inputs.map (·.1)).Nodup &&
    (cx.inputs.all fun x => (m.inputs.map (·.table)).contains x.1) &&
    cx.conforms m && decide (m.run cxCtx cx.db = some cx.outcome)

theorem Counterexample.runs_sound {m : Model} {cx : Counterexample} (h : cx.runs m = true) :
    cx.Presents m [] := by
  simp only [Counterexample.runs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨hnd, hin⟩, hconf⟩, hrun⟩ := h
  exact ⟨⟨hnd, fun x hx => hin x hx⟩, ⟨Counterexample.conforms_sound hconf, by simp⟩,
    cxCtx, Model.run_sound hrun⟩

/-- **The computed check from its four parts.** Each part can be given to the kernel by
itself (`by decide`), so that an author sees which part of a candidate does not hold: the
names, the declared tables, the schemas, or the computed run.

**計算による判定を、4 つの部分から組み立てる。** 部分ごとにカーネルに計算させられる（`by decide`）ので、
候補のどの部分が成り立たないのか ― テーブルの名前の重複、宣言されていないテーブル、スキーマへの適合、
評価器が計算した結果との一致 ― が、作成者に分かる。

変数:
* `m` — 形式モデル。例: 生成された `Shop.Goals.model`
* `cx` — 反例のデータ。例: 金額が `0` の注文 1 件と、その注文を含む出力
* `hnames` — データが同じテーブルを 2 回挙げていないこと
* `hdeclared` — データが挙げるテーブルが、どれも宣言された外部入力テーブルであること
* `hschema` — 入力が、宣言されたスキーマに合うこと（どの行も、値のモデルの列をその型の値で持つ）
* `hrun` — 提示した結果が、評価器 `Model.run` の計算した結果そのものであること（行の順序も） -/
theorem Counterexample.runs_of_parts {m : Model} {cx : Counterexample}
    (hnames : (cx.inputs.map (·.1)).Nodup)
    (hdeclared : (cx.inputs.all fun x => (m.inputs.map (·.table)).contains x.1) = true)
    (hschema : cx.conforms m = true)
    (hrun : m.run cxCtx cx.db = some cx.outcome) : cx.runs m = true := by
  simp only [Counterexample.runs, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hnames, hdeclared⟩, hschema⟩, hrun⟩

/-- **The content of a table the data name.** If the data do not name a table twice, the
input database of the data has, for every named table, exactly the rows written for it.
With this a statement that mentions an input table (`db "…" = some rows`) can be opened
for the data of a counterexample.

**データが挙げたテーブルの内容。** データが同じテーブルを 2 回挙げていなければ、データの入力のデータ
ベースは、挙げたどのテーブルについても、書かれた行をそのまま持つ。入力テーブルに言及する要件の文
（`db "…" = some rows`）を、反例のデータについて開くのに使う。

変数:
* `cx` — 反例のデータ。例: `raw.orders` に 1 行
* `hnd` — データが同じテーブルを 2 回挙げていないこと（`by decide`）
* `n` — テーブルの名前。例: `"my-project.raw.orders"`
* `t` — そのテーブルに書かれた行 -/
theorem Counterexample.db_eq_of_mem {cx : Counterexample} (hnd : (cx.inputs.map (·.1)).Nodup)
    {n : String} {t : Table} (h : (n, t) ∈ cx.inputs) : cx.db n = some t := by
  obtain ⟨inputs, o, note⟩ := cx
  simp only [Counterexample.db] at *
  induction inputs with
  | nil => cases h
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.1 h with rfl | h'
    · simp [List.find?]
    · have hb : (x.1 == n) = false := beq_eq_false_iff_ne.2 fun e => hnd.1 (n, t) h' e.symm
      simp only [List.find?_cons, hb]
      exact ih hnd.2 h'

/-- **The content of the only table of the data.**

**データが挙げるテーブルが 1 つだけなら、入力のデータベースは、その名前に、書かれた行を持つ。**

変数:
* `n` — テーブルの名前。例: `"my-project.raw.orders"`
* `t` — そのテーブルに書かれた行
* `o`、`note` — データの結果と覚え書き -/
theorem Counterexample.db_single (n : String) (t : Table) (o : Outcome Table) (note : String) :
    ({ inputs := [(n, t)], outcome := o, note := note } : Counterexample).db n = some t := by
  simp [Counterexample.db, List.find?]

/-- **From the computed check to a counterexample to a postcondition proposition.** If
`cx.runs m` is true (the kernel computes it: `by decide`), every listed assumption holds on
the input of the data, the presented outcome is a success with the table `t`, and `t` does
not satisfy the statement, then `cx` is a counterexample.

**計算による判定から、事後条件の命題への反例へ。** `cx.runs m` が真（カーネルが計算する。`by decide`）で、
並べた前提がどれもデータの入力で成り立ち、提示した結果がテーブル `t` を返す成功で、`t` が要件の文の
条件を満たさないなら、`cx` は反例である。

変数:
* `m` — 形式モデル。例: 生成された `Shop.Goals.model`
* `rd` — 要件の文。例: 「金額はすべて正」
* `as` — 命題に明示された前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 金額が `0` の注文 1 件と、その注文を含む出力
* `t` — 提示した出力のテーブル。例: 1 行 -/
theorem postRefutes_of_runs {m : Model} {rd : ReqDef} {as : List AssumptionDef}
    {cx : Counterexample} {t : Table} (h : cx.runs m = true) (has : ∀ a ∈ as, a.holds cx.db)
    (hout : cx.outcome = .success t) (hviol : ¬ rd.post cx.db t) : postRefutes m rd as cx :=
  have hp := Counterexample.runs_sound h
  ⟨⟨hp.1, ⟨hp.2.1.1, has⟩, hp.2.2⟩, t, hout, hviol⟩

/-- **From the computed check to a counterexample to normal execution.** If `cx.runs m` is
true, every listed assumption holds on the input of the data, and the presented outcome is
a failure, then `cx` is a counterexample to normal execution.

**計算による判定から、正常実行への反例へ。** `cx.runs m` が真で、並べた前提がどれもデータの入力で
成り立ち、提示した結果が失敗なら、`cx` は正常実行への反例である。

変数:
* `m` — 形式モデル。例: `金額 + 1` を出力するモデル
* `as` — 要件体系が明示した前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 金額が 9223372036854775807 の注文 1 件と、失敗 -/
theorem runRefutes_of_runs {m : Model} {as : List AssumptionDef} {cx : Counterexample}
    (h : cx.runs m = true) (has : ∀ a ∈ as, a.holds cx.db) (hout : cx.outcome = .failure) :
    runRefutes m as cx :=
  have hp := Counterexample.runs_sound h
  ⟨⟨hp.1, ⟨hp.2.1.1, has⟩, hp.2.2⟩, fun t ht => by rw [hout] at ht; cases ht⟩

/-- **A failure of the select list on a row of the source is a counterexample to normal
execution, whether or not the filter keeps the row.** For a model of one table node whose
query has no ORDER BY and no LIMIT: if the evaluator computes an error for an expression of
the select list on a row of the source table of the data, the failing run is permitted by
the model (`Query.RowErr`), and the data with the outcome `.failure` refute normal
execution. The evaluator of whole runs (`Model.run`) evaluates the filter first and computes
no failure when the filter drops the row; this lemma is the way to present such a run. A
counterexample of this kind, on a row the filter drops, most likely does not reproduce on
BigQuery.

**SELECT の式が、元のテーブルのある行で失敗するなら、WHERE がその行を残すかどうかに関わらず、正常実行への
反例である。** テーブルのノード 1 つからなり、ORDER BY と LIMIT の無いクエリのモデルについて述べる。実行の
全体の評価器（`Model.run`）は、条件を先に評価するので、条件が落とす行については失敗を計算しない。そのような
実行を反例として示すときに、この補題を使う。条件が落とす行の上のこの種の反例は、実際の BigQuery では
おそらく再現しない。

変数:
* `m` — 形式モデル。例: 生成された `Shop.Goals.model`
* `as` — 正常実行の命題の前提（明示された前提のすべて）。例: 無し
* `cx` — 反例のデータ（結果は `.failure`）。例: 金額が INT64 の最大値の注文 1 件
* `q` — モデルのただ 1 つのノードのクエリ。例: `SELECT x + 1 FROM t WHERE x < 100`
* `rows`、`r` — データが元のテーブルに置く行と、その 1 つ。例: `[[9223372036854775807]]` とその行
* `rs`、`e` — その行の上で SELECT の式を計算した結果と、その中のエラー。例: `[.error .overflow]` と桁あふれ -/
theorem runRefutes_of_select_error {m : Model} {as : List AssumptionDef} {cx : Counterexample}
    {q : Query} {rows : List Row} {r : Row} {rs : List Res} {e : SqlError}
    (hnames : (cx.inputs.map (·.1)).Nodup)
    (hdeclared : ∀ x ∈ cx.inputs, x.1 ∈ m.inputs.map (·.table))
    (hschema : cx.conforms m = true)
    (has : ∀ a ∈ as, a.holds cx.db)
    (hnodes : m.nodes = asTables [(m.target, ⟨q, none⟩)])
    (horder : q.OrderFree)
    (hrows : cx.db q.source = some rows) (hr : r ∈ rows)
    (hsel : Expr.runs (coreEnv cxCtx).reg (coreEnv cxCtx).ctx r q.select = some rs)
    (herr : .error e ∈ rs)
    (hout : cx.outcome = .failure) : runRefutes m as cx := by
  refine ⟨⟨⟨hnames, hdeclared⟩, ⟨Counterexample.conforms_sound hschema, has⟩, cxCtx, ?_⟩,
    fun t ht => by rw [hout] at ht; cases ht⟩
  rw [modelSem_asTables cxCtx m _ hnodes, hout]
  refine ⟨.failure, .fail ?_, rfl⟩
  show srcSem (coreEnv cxCtx) q cx.db .failure
  simp only [srcSem, horder, ↓reduceIte]
  exact Or.inr ⟨rfl, e, Or.inr ⟨rows, hrows, r, hr, Or.inr (Or.inr
    ⟨rs, Expr.runs_sound (env := coreEnv cxCtx) core_consistent (r := r) (es := q.select)
      (rs := rs) hsel, herr⟩)⟩⟩

/-! ## A limit of the model: a failure on a row the filter drops

`Flowtract.Sql.Query.RowErr` permits the failure of an expression of the select list on
every row of the source, also on a row the WHERE filter drops: the model assumes no order of
evaluation between the filter and the select list. So a WHERE guard does not discharge
normal execution for a select-list expression that can fail, and a failing run on such a
row is a counterexample to normal execution in the model, although the evaluator
(`Model.run`, which evaluates the filter first) computes a success. Such a counterexample
most likely does not reproduce on BigQuery. Whether the model should be narrower here is
not decided; the example records the behaviour. Ways out for an author: a stated assumption
on the input, or the `SAFE.` form of the function. -/

namespace Example

/-- 意味: 限界を示す例のクエリ。`SELECT x + 1 FROM t WHERE x < 100`（`x` は INT64 の列）。 -/
def guardedPlus : Query :=
  { source := "t"
    select := [.call ⟨"$add", false⟩ ⟨[.int64, .int64], .int64⟩ [.col 0, .lit .int64 (Value.int 1)]]
    filter := .call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [.col 0, .lit .int64 (Value.int 100)] }

/-- 意味: 例のモデル。外部入力テーブル `t`（INT64 の列 `x` が 1 つ）と、`guardedPlus` の結果で作る
テーブル `out`。 -/
def guardedModel : Model :=
  { target := "out"
    inputs := [{ table := "t", columns := [{ name := "x", type := .int64 }] }]
    nodes := [("out", Pipeline.ClosureNode.table <| Pipeline.NodeProgram.table guardedPlus)] }

/-- 意味: 例の入力。`t` に、`x` が INT64 の最大値である行が 1 つ。提示する結果は失敗。 -/
def largestX : Counterexample :=
  { inputs := [("t", [[Value.int 9223372036854775807]])]
    outcome := .failure }

/-- **The evaluator computes a success with no row**: the filter `x < 100` drops the row.

**評価器は、この入力について、行の無いテーブルを返す成功を計算する**（WHERE `x < 100` が、その行を
落とす）。 -/
theorem guarded_run : guardedModel.run cxCtx largestX.db = some (.success []) := by decide

/-- **The model permits a failure on the same input**: `x + 1` overflows on the row, and
`Query.RowErr` does not ask whether the filter keeps the row. So the data are a
counterexample to normal execution of the model, by a proof written by hand — the computed
check `Counterexample.runs` is false for them.

**モデルは、同じ入力について、失敗も許す。** その行で `x + 1` は桁あふれし、`Query.RowErr` は、WHERE が
その行を残すかどうかを問わない。したがって、このデータは、このモデルの正常実行への反例である（手で
書いた証明による。計算による判定 `Counterexample.runs` は、このデータについて偽である）。WHERE の条件は、
SELECT の式 `+` についての正常実行を、モデルの上では保証しない。 -/
theorem guarded_refutes : runRefutes guardedModel [] largestX :=
  runRefutes_of_select_error (q := guardedPlus) (r := [Value.int 9223372036854775807])
    (rs := [.error .overflow]) (by decide) (by decide) (by decide) (by simp) rfl ⟨rfl, rfl⟩
    (by decide) (List.mem_singleton.2 rfl) rfl (List.mem_singleton.2 rfl) rfl

theorem guarded_not_computed : largestX.runs guardedModel = false := by decide

end Example

end Flowtract.Verify
