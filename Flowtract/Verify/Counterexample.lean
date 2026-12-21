import Flowtract.Verify.Certificate
import Flowtract.GoogleSql.Run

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
  target, or a failure), an optional note of the author and, for a failing run, an
  optional stated cause (`Cause`: the node, the part of its query, the row, the kind of
  the error, optionally the function call with its argument values).
* `Counterexample.db` — the input database of the data.
* `Counterexample.Presents m as cx` — what Flowtract confirms about every candidate: the
  data name exactly the declared input tables, each once; the input is one the goals speak
  about (`Admissible`): it conforms to the declared schemas (every row has exactly the
  columns of the value model, values of their types, and no NULL in a column declared
  REQUIRED: `InputRow`) and satisfies every listed assumption; the presented outcome is one the model
  of this run permits on that input, in some execution context (`modelSem`); and a stated
  cause holds in the model (`CauseHolds`, `Caused`): the outcome is a failure, the node is
  a table node of a closure of tables, it reads the row, and the stated part of its query
  permits the stated error on that row. A stated cause is **one** cause: nothing says that
  no other row, part or node makes the run fail. Where the cause states a function call,
  a call of that function inside the expression of the part gives the error on the stated
  argument values, and that error is a permitted result of the whole expression
  (`Counterexample.caused_call`, by `Flowtract.GoogleSql.Registry.core_propagates`). The list `as` is the list the goal of
  the proposition is stated under — the common assumptions of the requirement system
  followed by the individual assumptions of the proposition, for normal execution all
  stated assumptions (`Flowtract.Verify.expected`).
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

`runRefutes_cause`: a refutation for data that state a cause proves that cause — so the
cause a report prints with a confirmed counterexample is part of what the kernel
confirmed. `postRefutes_no_cause`: data of a counterexample to a postcondition state none.

`Counterexample.runs` computes, for a closure of tables whose queries have no ORDER BY or
LIMIT, whether the presented outcome is the one `Flowtract.GoogleSql.Query.output` computes and
whether a stated cause holds; `postRefutes_of_runs` and `runRefutes_of_runs` turn that
computation (checked by the kernel, `by decide`) into the refutation.
`Counterexample.fails` computes whether the data are well formed and a stated cause holds,
without comparing with the evaluator; `runRefutes_of_cause` turns it into the refutation
of normal execution (a failure of the select list on a row the filter drops included).
They are a convenience for authors, not part of what a refutation means.

That the input of a confirmed candidate is the view of a complete input database of the
formal model is `Flowtract.Verify.counterexample_realizable` (Verify/EndToEnd.lean).

**The same inputs as the goals.** There is one definition of what a row of a declared input
table is (`Flowtract.Verify.InputRow`: exactly the columns of the value model, values of their
types, no NULL in a column declared REQUIRED). It is the schema premise of the proof goals,
and through `Admissible` it is what the input of a candidate has to satisfy. Conversely, the
content of the declared input tables of every admissible database can be written as the data
of a candidate (`admissible_data`). What the two still differ in: a goal also quantifies over
databases in which further tables exist (the state of a node's own table before the run, for
instance), while the data of a candidate name the declared input tables and nothing else. A
statement whose truth depends on the content of a table that is not a declared input can
therefore be unprovable without a counterexample that shows it.

The refutation propositions are roots of the semantics digest.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql Flowtract.Pipeline

/-- **One stated cause of a failing run**: the node whose query fails, the part of the query,
the row of the node's source table, the kind of the error and, optionally, the function call
inside that part with the argument values on which it gives the error.

意味: 失敗する実行の原因として述べる 1 つ。どのノードのクエリの（`node`）、どの箇所が（`part`: WHERE の
条件、または SELECT の式の並びの何番目か）、そのノードの参照元のテーブルのどの行で（`row`。値のモデルでの
行）、どの種類のエラーになるか（`error`）。任意で、その箇所の式の中のどの関数の呼び出しが、どの引数の値で
そのエラーになるか（`call`）。これは「原因の 1 つ」であり、ほかの行やほかの箇所が失敗しないことは述べない。

例: ノード `mart.valid_orders` の SELECT の 2 番目の式が、行（`7`、`3`、`9223372036854775807`、FALSE）で
「桁あふれ」。呼び出しは `$add` に（`9223372036854775807`、`1`）。 -/
structure Cause where
  node : String
  part : ErrorPart
  row : Row
  error : SqlError
  call : Option (FnRef × List Value) := none
  deriving DecidableEq, Repr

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
  /-- 意味: 失敗の原因として述べる 1 つ（任意）。書いた場合、その内容は反例の命題の一部になり、カーネルが
  確かめる（`Counterexample.Caused`）。書かなければ、原因については何も主張しない。 -/
  cause : Option Cause := none
  deriving DecidableEq, Repr

/-- 意味: 反例のデータが表す入力のデータベース。名前で挙げたテーブルはその内容を持ち、挙げていない
名前のテーブルは存在しない。

例: `raw.orders` だけを挙げたデータなら、`raw.orders` はその行を持ち、ほかのテーブルは無い。 -/
def Counterexample.db (cx : Counterexample) : Database :=
  fun n => (cx.inputs.find? (·.1 == n)).map (·.2)

/-- **The stated cause holds in the model.** The closure consists of tables; the nodes before
`c.node` can run successfully on the input of the data, in some execution context; in the
database they leave, the source table of the query of `c.node` (a query without ORDER BY and
LIMIT) has the row `c.row`; the part `c.part` of that query permits the error `c.error` on
that row (`Flowtract.GoogleSql.Query.PartErr`); and, if a call is stated, the expression of that
part contains a call of that function which gives that error on the stated argument values
(`Flowtract.GoogleSql.Expr.CallErr`), and every call of that expression has as many arguments as
its signature has parameters (`Flowtract.GoogleSql.Expr.arityOk`). With the latter the error of the
stated call is a permitted result of the whole expression of the part, handed on by every
call around it (`Counterexample.caused_call`).

意味: 述べた原因が、モデルの上で成り立つこと。閉包がテーブルだけからなり、ある実行時の文脈で、`c.node` より
前のノードがデータの入力の上で成功して実行でき、その後のデータベースで、`c.node` のクエリ（ORDER BY も
LIMIT も無い）の参照元のテーブルが行 `c.row` を持ち、そのクエリの箇所 `c.part` がその行でエラー `c.error` を
許すこと。呼び出しを述べた場合は、さらに、その箇所の式の中にその関数の呼び出しがあり、述べた引数の値で
そのエラーになり、その式の中のどの呼び出しも引数の数がシグネチャに合うこと。このとき、述べた呼び出しの
エラーは、外側のどの呼び出しでも結果として許され、その箇所の式全体に許される結果になる
（`Counterexample.caused_call`）。モデルが失敗を許す原因はほかにもありうる: これは、原因が 1 つ在ることを
述べる。

例: `mart.valid_orders` の `金額 + 1` が、`raw.orders` の、金額が 9223372036854775807 の行で桁あふれする。 -/
def Counterexample.Caused (m : Model) (cx : Counterexample) (c : Cause) : Prop :=
  ∃ ctx : Ctx, ∃ (pre post : List (String × NodeProgram Query)) (q : Query) (db : Database)
      (rows : Table),
    m.nodes = asTables (pre ++ (c.node, (⟨q, none⟩ : NodeProgram Query)) :: post) ∧ q.OrderFree ∧
    RunDag (nodeSem (srcSem (coreEnv ctx))) pre cx.db (.success db) ∧
    db q.source = some rows ∧ c.row ∈ rows ∧ q.PartErr (coreEnv ctx) c.row c.part c.error ∧
    ∀ f vs, c.call = some (f, vs) →
      ∃ x, q.partExpr c.part = some x ∧ x.arityOk = true ∧
        x.CallErr (coreEnv ctx) c.row f vs c.error

/-- 意味: データが原因を述べているなら、提示した結果が失敗で、その原因がモデルの上で成り立つこと。原因を
述べていないデータについては、何も求めない。 -/
def Counterexample.CauseHolds (m : Model) (cx : Counterexample) : Prop :=
  ∀ c, cx.cause = some c → cx.outcome = .failure ∧ cx.Caused m c

/-- **What is confirmed about every counterexample candidate**: the data name exactly the
declared external input tables, each once; that input is admissible (it conforms to the
declared schemas — every row has exactly the columns of the value model, values of their
types, and no NULL in a column declared REQUIRED — and satisfies every listed assumption),
which is exactly what the proof goals assume of an input; and the presented outcome is one
the model permits on it in some execution context; and a cause the data state holds in the
model (`Counterexample.CauseHolds`).

意味: どの反例の候補についても確かめること。(1) データが挙げるテーブルは、宣言された外部入力テーブルの
どれかで、同じ名前を 2 回挙げていない。(2) その入力は、証明目標が対象にする入力である（`Admissible`）:
宣言されたスキーマに合い（どの行も値のモデルの列をちょうど、その型の値で持ち、宣言のモードが REQUIRED の
列に NULL が無い。`InputRow`）、並べた前提をすべて満たす。(3) 提示した結果は、ある実行時の文脈で、
今回の実行のモデルがその入力に対して許す結果である（`modelSem`）。前提を満たさない入力は、これを
満たさない。(4) データが失敗の原因を述べているなら、提示した結果が失敗で、その原因がモデルの上で成り立つ
（`Counterexample.CauseHolds`）。

例: `raw.orders` に、4 つの値をその型で持つ行が 1 つあり、モデルがその行から提示のテーブルを作る。 -/
def Counterexample.Presents (m : Model) (as : List AssumptionDef) (cx : Counterexample) : Prop :=
  ((cx.inputs.map (·.1)).Nodup ∧ ∀ x ∈ cx.inputs, x.1 ∈ m.inputs.map (·.table)) ∧
    Admissible m as cx.db ∧ (∃ ctx : Ctx, modelSem ctx m cx.db cx.outcome) ∧ cx.CauseHolds m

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

/-! ## The same inputs as the goals -/

theorem exists_nodup_names : ∀ l : List String, ∃ names : List String,
    names.Nodup ∧ ∀ n, n ∈ names ↔ n ∈ l
  | [] => ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | a :: l => by
    obtain ⟨names, hnd, hm⟩ := exists_nodup_names l
    by_cases ha : a ∈ l
    · refine ⟨names, hnd, fun n => (hm n).trans ⟨List.mem_cons_of_mem _, fun h => ?_⟩⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact ha
      · exact h
    · exact ⟨a :: names, List.nodup_cons.2 ⟨fun h => ha ((hm a).1 h), hnd⟩, fun n => by
        simp [hm n]⟩

/-- 題名: 前提が宣言するテーブルがどれもモデルの入力なら、証明目標が対象にする入力の、宣言された入力テーブルの内容は、反例のデータとして書ける

**The content of the declared input tables of every admissible database can be written as
the data of a candidate.** Let `db` be an input a goal speaks about (`Admissible m as db`),
and let every listed assumption be about declared input tables only. Then there are data —
the declared input tables, each once, with their content in `db` — whose database is
admissible too and has the same content for every declared input table. Together with the
first part of `Counterexample.Presents` (a confirmed input is `Admissible`), proofs and
counterexamples speak about the same contents of the input tables.

**証明目標が対象にするどの入力も、宣言された入力テーブルの内容は、反例のデータとして書ける。** `db` が
証明目標の対象にする入力（`Admissible`）で、並べた前提がどれも、宣言された入力テーブルだけについての
ものであるとする。このとき、宣言された入力テーブルをちょうど 1 回ずつ挙げ、`db` での内容を持つデータの
並びがあって、それが表すデータベースも証明目標の対象にする入力であり、宣言されたどの入力テーブルの内容も
`db` と同じである。逆に、確認された反例の入力は証明目標の対象にする入力である（`Counterexample.Presents`）。
したがって、証明と反例は、入力テーブルの同じ内容について述べている。

述べていないこと: 宣言された入力でないテーブル（例: 実行前の、ノード自身のテーブル）の内容は、データには
書けない。証明目標は、そのようなテーブルが在る入力についても述べる。

変数:
* `m` — 形式モデル。例: 入力が `raw.orders` のモデル
* `as` — 前提の並び。例: 「`order_id` は重複しない」
* `db` — 証明目標が対象にする入力。例: `raw.orders` に 3 行あるデータベース
* `a`、`n` — 前提と、それが対象に宣言したテーブルの名前。例: `raw.orders`
* `inputs` — 反例のデータに書く、テーブルごとの内容。例: `raw.orders` とその 3 行
* `cx` — その内容を持つ、どの反例のデータでもよい（結果や覚え書きは問わない）
* `t` — 宣言された入力テーブル。例: `raw.orders` の宣言 -/
theorem admissible_data {m : Model} {as : List AssumptionDef} {db : Database}
    (hadm : Admissible m as db)
    (hdecl : ∀ a ∈ as, ∀ n ∈ a.declared, n ∈ m.inputs.map (·.table)) :
    ∃ inputs : List (String × Table),
      (inputs.map (·.1)).Nodup ∧ (∀ x ∈ inputs, x.1 ∈ m.inputs.map (·.table)) ∧
      ∀ cx : Counterexample, cx.inputs = inputs →
        Admissible m as cx.db ∧ ∀ t ∈ m.inputs, cx.db t.table = db t.table := by
  obtain ⟨names, hnd, hmem⟩ := exists_nodup_names (m.inputs.map (·.table))
  refine ⟨names.map fun n => (n, (db n).getD []), ?_, ?_, fun cx hcx => ?_⟩
  · simpa [Function.comp_def] using hnd
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    exact (hmem n).1 hn
  · have hsame : ∀ t ∈ m.inputs, cx.db t.table = db t.table := by
      intro t ht
      obtain ⟨rows, hdb, -⟩ := (inputsConform_iff m db).1 hadm.1 t ht
      have hn : t.table ∈ names := (hmem _).2 (List.mem_map_of_mem ht)
      simp only [Counterexample.db, hcx, List.find?_map, Option.map_map]
      have hf : names.find? ((fun x : String × Table => x.1 == t.table) ∘
          fun n => (n, (db n).getD [])) = some t.table := by
        cases hx : names.find? ((fun x : String × Table => x.1 == t.table) ∘
            fun n => (n, (db n).getD [])) with
        | none => simpa using List.find?_eq_none.1 hx t.table hn
        | some n => have := List.find?_some hx; simpa using this
      rw [hf]
      simp [hdb]
    refine ⟨⟨(inputsConform_iff m _).2 fun t ht => ?_, fun a ha => ?_⟩, hsame⟩
    · obtain ⟨rows, hdb, hrows⟩ := (inputsConform_iff m db).1 hadm.1 t ht
      exact ⟨rows, (hsame t ht).trans hdb, hrows⟩
    · refine (AssumptionDef.holds_congr a cx.db db fun n hn => ?_).2 (hadm.2 a ha)
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (hdecl a ha n hn)
      exact hsame t ht

/-! ## A counterexample refutes the goal -/

/-- 題名: 事後条件の命題への反例があれば、その命題の証明目標は成り立たない

**A counterexample to a postcondition proposition refutes its goal.** If `postRefutes`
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
  obtain ⟨⟨-, hadm, ⟨ctx, hrun⟩, -⟩, t, ht, hviol⟩ := h
  intro hg
  rw [ht] at hrun
  exact hviol (hg ctx cx.db t hadm hrun)

/-- 題名: 正常実行への反例があれば、正常実行の証明目標は成り立たない

**A counterexample to normal execution refutes the goal of normal execution.**

**正常実行への反例があれば、正常実行の証明目標は成り立たない。** 同じモデル・同じ前提について
`runRefutes` が成り立つデータがあれば、`runGoal` は偽である: 対象にする入力の 1 つで、モデルが成功で
ない結果を許している。

変数:
* `m` — 形式モデル。例: `金額 + 1` を出力する `mart.valid_orders` のモデル
* `as` — 前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 金額が 9223372036854775807 の注文 1 件と、失敗 -/
theorem runRefutes_not_goal {m : Model} {as : List AssumptionDef} {cx : Counterexample}
    (h : runRefutes m as cx) : ¬ runGoal m as := by
  obtain ⟨⟨-, hadm, ⟨ctx, hrun⟩, -⟩, hne⟩ := h
  intro hg
  obtain ⟨t, ht⟩ := (hg ctx cx.db hadm).2 _ hrun
  exact hne t ht

/-- 題名: 正常実行への反例があれば、同じモデル・同じ前提の成功の保証の証明目標は、文が何であっても成り立たない

**A counterexample to normal execution refutes every success goal** of the same model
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

/-- 意味: クエリの箇所の木。条件は `[0]`、条件の値が BOOL でないは `[1]`、SELECT の `i` 番目は `[2, i]`。 -/
def errorPartTree : ErrorPart → Tree
  | .filter => .node [.nat 0]
  | .filterNotBool => .node [.nat 1]
  | .select i => .node [.nat 2, .nat i]

theorem errorPartTree_inj (a b : ErrorPart) : errorPartTree a = errorPartTree b ↔ a = b := by
  cases a <;> cases b <;> simp [errorPartTree]

/-- 意味: エラーの種類の木（種類ごとの番号）。 -/
def sqlErrorTree : SqlError → Tree
  | .overflow => .nat 0
  | .unknownColumn => .nat 1
  | .unknownTable => .nat 2
  | .typeMismatch => .nat 3
  | .unformalized => .nat 4

theorem sqlErrorTree_inj (a b : SqlError) : sqlErrorTree a = sqlErrorTree b ↔ a = b := by
  cases a <;> cases b <;> simp [sqlErrorTree]

/-- 意味: 関数の呼び出しと引数の値の木。 -/
def callTree (x : FnRef × List Value) : Tree := .node [fnRefTree x.1, rowTree x.2]

theorem callTree_inj (a b : FnRef × List Value) : callTree a = callTree b ↔ a = b := by
  cases a; cases b
  simp [callTree, fnRefTree_inj, rowTree_inj]

/-- 意味: 述べた原因の木。ノードの名前、箇所、行、エラーの種類、（あれば）呼び出し。 -/
def causeTree (c : Cause) : Tree :=
  .node [.str c.node, errorPartTree c.part, rowTree c.row, sqlErrorTree c.error,
    Tree.ofOption callTree c.call]

theorem causeTree_inj (a b : Cause) : causeTree a = causeTree b ↔ a = b := by
  cases a; cases b
  simp [causeTree, errorPartTree_inj, rowTree_inj, sqlErrorTree_inj, Tree.ofOption_inj callTree_inj]

/-- **The tree of the data of a counterexample**: every table name, every value of every
row, the outcome, the note and the stated cause, written with numbers, texts and lists.

意味: 反例のデータの木。テーブルの名前、すべての行のすべての値、結果、覚え書きを、数・文字列・並び
だけで書いたもの。検査のプログラムは、プロジェクトの定数から読み取ったデータの木をリテラルとして
書き、カーネルに、定数の木がそれと等しいことを確かめさせる。

例: `raw.orders` に 1 行、結果が 1 行の成功なら、`node [node [‹raw.orders の木›], node [nat 0, ‹出力›],
str ""]`。 -/
def Counterexample.toTree (cx : Counterexample) : Tree :=
  .node [Tree.ofList namedRowsTree cx.inputs, outcomeTree cx.outcome, .str cx.note,
    Tree.ofOption causeTree cx.cause]

/-- 題名: 木が同じ 2 つの反例のデータは、同じデータである

**The tree determines the data.**

**木が同じ 2 つの反例のデータは、同じデータである。** したがって、報告に書くデータ（プログラムが
読み取った値）は、カーネルが定理を受理したデータそのものである。

変数:
* `a` — 反例のデータ。例: プロジェクトの定数 `Shop.Counterexamples.zeroAmount` の値
* `b` — 木が同じ、もう 1 つのデータ。例: 検査のプログラムが読み取った値 -/
theorem Counterexample.toTree_injective {a b : Counterexample} (h : a.toTree = b.toTree) : a = b := by
  cases a; cases b
  simpa [Counterexample.toTree, Tree.ofList_inj namedRowsTree_inj, outcomeTree_inj,
    Tree.ofOption_inj causeTree_inj] using h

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

/-- 題名: モデルの木とデータの木で述べた事後条件への反例は、そのモデルとそのデータについての反例と同じである

**The certified refutation for the trees of a model and of data is the refutation for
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

/-- 題名: モデルの木とデータの木で述べた正常実行への反例は、そのモデルとそのデータについての反例と同じである -/
theorem certRunRefutes_iff (m : Model) (as : List AssumptionDef) (cx : Counterexample) :
    certRunRefutes m.toTree as cx.toTree ↔ runRefutes m as cx :=
  ⟨fun h => h m rfl cx rfl, certRunRefutes_intro m _ as cx _ rfl rfl⟩

/-! ## Computing the presented run (a convenience for authors) -/

/-- The execution context in which `Counterexample.runs` computes. No function of the core
registry reads the context.

意味: `Counterexample.runs` が計算に使う実行時の文脈（時刻 0、タイムゾーン UTC、利用者なし、パラメータ
なし）。中核のレジストリの関数は、どれも文脈を読まない。 -/
def cxCtx : Ctx := ⟨0, "UTC", "", fun _ => none⟩

/-- 意味: 行が、スキーマの列をちょうど持ち、各列の位置にその型の値を持つかの判定（`Row.HasSchema` と、
列の数の一致を計算する形）。 -/
def rowHasSchemaB : Row → Schema → Bool
  | [], [] => true
  | _ :: _, [] => false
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

theorem rowHasSchemaB_length : ∀ {r : Row} {s : Schema}, rowHasSchemaB r s = true → r.length = s.length
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | v :: r, t :: s, h => by
    simp only [rowHasSchemaB, Bool.and_eq_true] at h
    simp [rowHasSchemaB_length h.2]

/-- 意味: 行が、宣言されたテーブルの行の見え方（`InputRow`）であるかの判定。値のモデルの列をちょうど、その
型の値で持ち、宣言のモードが REQUIRED の列の位置に NULL を持たないことを計算する。 -/
def inputRowB (t : Schema.Table) (r : Row) : Bool :=
  rowHasSchemaB r t.modelSchema && t.modelRequired.all fun p => decide (r[p]? ≠ some none)

theorem inputRowB_sound {t : Schema.Table} {r : Row} (h : inputRowB t r = true) : InputRow t r := by
  simp only [inputRowB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨rowHasSchemaB_sound h.1, rowHasSchemaB_length h.1, h.2⟩

/-- 意味: データの入力が、モデルの外部入力テーブルの宣言すべてに合っているかの判定（`inputsConform` を
計算する形）。宣言されたどのテーブルも在り、どの行も、値の
モデルの列をちょうど、その型の値で持ち、宣言のモードが REQUIRED の列の位置に NULL を持たない。 -/
def Counterexample.conforms (m : Model) (cx : Counterexample) : Bool :=
  m.inputs.all fun t =>
    match cx.db t.table with
    | some rows => rows.all (inputRowB t)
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
    exact ⟨rows, rfl, fun r hr => inputRowB_sound (this r hr)⟩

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
output `Flowtract.GoogleSql.Query.output` computes for its query on the database of that moment;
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

/-- 題名: モデルについて計算した結果は、そのモデルが許す結果である

**The computed outcome of a model is an outcome the model permits.**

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

/-! ### The stated cause, computed -/

/-- **Runs of a list of nodes compose.**

**ノードの並びの前半が成功して終わり、その後のデータベースで後半がある結果になるなら、全体はその結果に
なる。**

変数:
* `sem` — ノードの意味。例: 全件置換
* `pre`、`rest` — ノードの並びの前半と後半。例: `stg.orders` と、`mart.sales`
* `db`、`db'` — 入力のデータベースと、前半の実行後のデータベース
* `o` — 後半の結果。例: 失敗 -/
theorem runDag_append {α : Type} {sem : String → α → Semantics Database Table} :
    ∀ {pre rest : List (String × α)} {db db' : Database} {o : Outcome Database},
      RunDag sem pre db (.success db') → RunDag sem rest db' o → RunDag sem (pre ++ rest) db o
  | [], _, _, _, _, h₁, h₂ => by cases h₁; exact h₂
  | (_, _) :: _, _, _, _, _, h₁, h₂ => by
    cases h₁ with
    | step hs hr => exact .step hs (runDag_append hr h₂)

/-- 題名: 述べた原因がモデルの上で成り立つなら、モデルはその入力に対して失敗を許す

**A stated cause that holds is a reason why the model permits a failure.** Whether the
filter of the query keeps the row or not (`Flowtract.GoogleSql.Query.RowErr`).

**述べた原因がモデルの上で成り立つなら、モデルは、その入力に対して失敗を許す。** WHERE の条件がその行を
残すかどうかには依らない。

変数:
* `m` — 形式モデル。例: `金額 + 1` を出力する `mart.valid_orders` のモデル
* `cx` — 反例のデータ。例: 金額が 9223372036854775807 の注文 1 件
* `c` — 述べた原因。例: SELECT の 2 番目の式が、その行で桁あふれ -/
theorem Counterexample.caused_fails {m : Model} {cx : Counterexample} {c : Cause}
    (h : cx.Caused m c) : ∃ ctx : Ctx, modelSem ctx m cx.db .failure := by
  obtain ⟨ctx, pre, post, q, db, rows, hnodes, hof, hpre, hrows, hr, herr, -⟩ := h
  refine ⟨ctx, ?_⟩
  rw [modelSem_asTables ctx m _ hnodes]
  refine ⟨.failure, runDag_append hpre (.fail ?_), rfl⟩
  show srcSem (coreEnv ctx) q db .failure
  exact (srcSem_failure hof db).2
    ⟨c.error, Or.inr ⟨rows, hrows, c.row, hr, Query.rowErr_of_partErr herr⟩⟩

/-- 題名: 述べた呼び出しのエラーは、その箇所の式全体に許される結果である

**The error of the stated call is a permitted result of the whole expression of the
part.** If the stated cause holds in the model and states a call, the expression `x` of the
stated part contains a call of the stated function that gives the stated error on the stated
argument values, and — because every function of the core registry hands an error of an
argument on (`Flowtract.GoogleSql.Registry.core_propagates`) — that error is a permitted result of
`x` on the stated row (`Flowtract.GoogleSql.Expr.sem_error_of_callErr`).

What is not said: that the error is the only permitted result of `x` on that row (AND and OR
may permit a value next to an error of an operand), that no other call gives an error, and
which of several calls of the same function with the same argument values is meant.

**述べた呼び出しのエラーは、その箇所の式全体に許される結果である。** 述べた原因がモデルの上で成り立ち、
呼び出しを述べているなら、述べた箇所の式 `x` の中に、述べた関数の呼び出しがあって、述べた引数の値で述べた
エラーになり、さらに ― 中核のレジストリのどの関数も引数のエラーを呼び出しの結果として許すので ― その
エラーは、述べた行の上で `x` に許される結果である。述べていないこと: そのエラーが `x` に許される唯一の結果
であること、ほかの呼び出しがエラーにならないこと、同じ関数・同じ引数の値の呼び出しが式に複数あるとき、その
どれであるか。

変数:
* `m`、`cx`、`c` — `Counterexample.caused_fails` と同じ
* `f`、`vs` — 述べた呼び出しの関数と引数の値。例: `$add` と `(9223372036854775807, 1)` -/
theorem Counterexample.caused_call {m : Model} {cx : Counterexample} {c : Cause}
    (h : cx.Caused m c) {f : FnRef} {vs : List Value} (hcall : c.call = some (f, vs)) :
    ∃ (ctx : Ctx) (q : Query) (x : Expr),
      (c.node, ClosureNode.table (⟨q, none⟩ : NodeProgram Query)) ∈ m.nodes ∧
      q.partExpr c.part = some x ∧ x.CallErr (coreEnv ctx) c.row f vs c.error ∧
      x.Sem (coreEnv ctx) c.row (.error c.error) := by
  obtain ⟨ctx, pre, post, q, db, rows, hnodes, -, -, -, -, herr, hc⟩ := h
  obtain ⟨x, hx, ha, hce⟩ := hc f vs hcall
  refine ⟨ctx, q, x, ?_, hx, hce, ?_⟩
  · rw [hnodes]
    simp [asTables]
  · refine Expr.sem_error_of_callErr (env := coreEnv ctx) Registry.core_propagates ha ?_ hce
    cases hp : c.part with
    | filter =>
      rw [hp] at hx herr
      cases hx
      exact ⟨_, herr⟩
    | filterNotBool =>
      rw [hp] at hx
      cases hx
    | select i =>
      rw [hp] at hx herr
      obtain ⟨rs, hrs, -⟩ := herr
      exact Expr.semAll_get hrs hx

/-- 意味: 述べた原因が成り立つかを、テーブルだけのノードの並びについて計算する。原因のノードより前の
ノードは、評価器が計算した出力で置き換える。原因のノードでは、参照元のテーブルが述べた行を持ち、述べた
箇所がその行で述べたエラーになると評価器が計算し、呼び出しが述べられていれば、その呼び出しが述べた引数の
値でそのエラーになると計算されることを確かめる。真なら原因は成り立つ（`causeAt_sound`）。偽は何も意味
しない。 -/
def causeAt (c : Ctx) (cause : Cause) : List (String × NodeProgram Query) → Database → Bool
  | [], _ => false
  | (n, ⟨q, none⟩) :: rest, db =>
    decide q.OrderFree &&
      match db q.source with
      | none => false
      | some rows =>
        if n = cause.node then
          rows.contains cause.row && q.partErrB Registry.core c cause.row cause.part cause.error &&
            (match cause.call with
              | none => true
              | some x =>
                match q.partExpr cause.part with
                | some e =>
                  e.arityOk && e.callErrB Registry.core c cause.row x.1 x.2 cause.error
                | none => false)
        else
          match q.output Registry.core c rows with
          | some t => causeAt c cause rest (setTable db n t)
          | none => false
  | (_, ⟨_, some _⟩) :: _, _ => false

theorem causeAt_sound (c : Ctx) (cause : Cause) :
    ∀ (ns : List (String × NodeProgram Query)) (db : Database), causeAt c cause ns db = true →
      ∃ (pre post : List (String × NodeProgram Query)) (q : Query) (db' : Database) (rows : Table),
        ns = pre ++ (cause.node, (⟨q, none⟩ : NodeProgram Query)) :: post ∧ q.OrderFree ∧
        RunDag (nodeSem (srcSem (coreEnv c))) pre db (.success db') ∧
        db' q.source = some rows ∧ cause.row ∈ rows ∧
        q.PartErr (coreEnv c) cause.row cause.part cause.error ∧
        ∀ f vs, cause.call = some (f, vs) →
          ∃ x, q.partExpr cause.part = some x ∧ x.arityOk = true ∧
            x.CallErr (coreEnv c) cause.row f vs cause.error
  | [], db, h => by simp [causeAt] at h
  | (n, ⟨q, none⟩) :: rest, db, h => by
    simp only [causeAt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hof, h⟩ := h
    cases hdb : db q.source with
    | none => simp [hdb] at h
    | some rows =>
      simp only [hdb] at h
      by_cases hn : n = cause.node
      · simp only [hn, ↓reduceIte, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
        obtain ⟨⟨hrow, hpart⟩, hcall⟩ := h
        refine ⟨[], rest, q, db, rows, by rw [hn]; rfl, hof, .nil db, hdb, hrow,
          Query.partErrB_sound (env := coreEnv c) core_consistent hpart, ?_⟩
        intro f vs hfv
        simp only [hfv] at hcall
        cases hx : q.partExpr cause.part with
        | none => simp [hx] at hcall
        | some x =>
          simp only [hx, Bool.and_eq_true] at hcall
          exact ⟨x, rfl, hcall.1, Expr.callErrB_sound (env := coreEnv c) core_consistent hcall.2⟩
      · simp only [hn, ↓reduceIte] at h
        cases hout : q.output Registry.core c rows with
        | none => simp [hout] at h
        | some t =>
          simp only [hout] at h
          obtain ⟨pre, post, q', db', rows', hns, hof', hpre, hrest⟩ := causeAt_sound c cause rest _ h
          refine ⟨(n, ⟨q, none⟩) :: pre, post, q', db', rows', by rw [hns]; rfl, hof', ?_, hrest⟩
          refine .step ?_ hpre
          show srcSem (coreEnv c) q db (.success t)
          exact srcSem_of_output (env := coreEnv c) core_consistent hof hdb hout
  | (n, ⟨q, some _⟩) :: rest, db, h => by simp [causeAt] at h

/-- **The stated cause of the data, computed**: no cause is stated, or the presented outcome
is `.failure` and the stated cause is computed to hold for the model (`causeAt`, a closure
of tables). `true` implies `Counterexample.CauseHolds`; `false` says nothing.

意味: データが述べた原因についての、計算による判定。原因を述べていないか、提示した結果が失敗で、述べた
原因が成り立つと計算されること。真なら `Counterexample.CauseHolds` が成り立つ。偽は何も意味しない。 -/
def Counterexample.causeChecks (m : Model) (cx : Counterexample) : Bool :=
  match cx.cause with
  | none => true
  | some c =>
    decide (cx.outcome = .failure) &&
      match tablesOf m.nodes with
      | some ns => causeAt cxCtx c ns cx.db
      | none => false

/-- 題名: 原因の計算による判定が真なら、述べた原因はモデルの上で成り立つ -/
theorem Counterexample.causeChecks_sound {m : Model} {cx : Counterexample}
    (h : cx.causeChecks m = true) : cx.CauseHolds m := by
  intro c hc
  simp only [Counterexample.causeChecks, hc, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hout, h⟩ := h
  cases hns : tablesOf m.nodes with
  | none => simp [hns] at h
  | some ns =>
    simp only [hns] at h
    obtain ⟨pre, post, q, db', rows, hsplit, hrest⟩ := causeAt_sound cxCtx c ns cx.db h
    exact ⟨hout, cxCtx, pre, post, q, db', rows, by rw [tablesOf_sound hns, hsplit], hrest⟩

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
    cx.conforms m && decide (m.run cxCtx cx.db = some cx.outcome) && cx.causeChecks m

theorem Counterexample.runs_sound {m : Model} {cx : Counterexample} (h : cx.runs m = true) :
    cx.Presents m [] := by
  simp only [Counterexample.runs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hnd, hin⟩, hconf⟩, hrun⟩, hcause⟩ := h
  exact ⟨⟨hnd, fun x hx => hin x hx⟩,
    ⟨Counterexample.conforms_sound hconf, by simp⟩,
    ⟨cxCtx, Model.run_sound hrun⟩, Counterexample.causeChecks_sound hcause⟩

/-- **The mechanical part of a candidate that presents a failure through its stated cause,
computed**: the names, the declared tables and the schemas as in `Counterexample.runs`; the
presented outcome is `.failure`; a cause is stated; and the stated cause is computed to hold
(`Counterexample.causeChecks`). Unlike `Counterexample.runs` it does not ask that the
evaluator of whole runs computes the failure: the stated cause is itself the reason why the
model permits the failure (`Counterexample.caused_fails`), also on a row the filter of the
query drops.

意味: 述べた原因によって失敗を示す候補について、機械的に計算できる部分の判定。テーブルの名前、宣言、
スキーマは `Counterexample.runs` と同じ。提示した結果が失敗で、原因が述べられていて、その原因が成り立つと
計算されること。実行の全体の評価器が失敗を計算することは求めない（述べた原因そのものが、モデルが失敗を
許す理由になる。WHERE の条件が落とす行の上でも）。 -/
def Counterexample.fails (m : Model) (cx : Counterexample) : Bool :=
  decide (cx.inputs.map (·.1)).Nodup &&
    (cx.inputs.all fun x => (m.inputs.map (·.table)).contains x.1) &&
    cx.conforms m && decide (cx.outcome = .failure) && cx.cause.isSome && cx.causeChecks m

/-- 題名: 失敗の計算による判定が真なら、データは前提なしで反例の入力の条件を満たし、提示した結果は失敗である -/
theorem Counterexample.fails_sound {m : Model} {cx : Counterexample} (h : cx.fails m = true) :
    cx.Presents m [] ∧ cx.outcome = .failure := by
  simp only [Counterexample.fails, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨⟨hnd, hin⟩, hconf⟩, hout⟩, hsome⟩, hcause⟩ := h
  have hholds := Counterexample.causeChecks_sound hcause
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨ctx, hfail⟩ := Counterexample.caused_fails (hholds c hc).2
  exact ⟨⟨⟨hnd, fun x hx => hin x hx⟩,
    ⟨Counterexample.conforms_sound hconf, by simp⟩, ⟨ctx, hout ▸ hfail⟩, hholds⟩, hout⟩

/-- 題名: 計算による判定は、名前・宣言・スキーマ・計算した結果・原因の部分ごとの判定から組み立てられる

**The computed check from its parts.** Each part can be given to the kernel by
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
* `hrun` — 提示した結果が、評価器 `Model.run` の計算した結果そのものであること（行の順序も）
* `hcause` — データが述べた原因が成り立つと計算されること（書かなければ `by decide`。原因を述べていない
  データでは常に真） -/
theorem Counterexample.runs_of_parts {m : Model} {cx : Counterexample}
    (hnames : (cx.inputs.map (·.1)).Nodup)
    (hdeclared : (cx.inputs.all fun x => (m.inputs.map (·.table)).contains x.1) = true)
    (hschema : cx.conforms m = true)
    (hrun : m.run cxCtx cx.db = some cx.outcome)
    (hcause : cx.causeChecks m = true := by decide) : cx.runs m = true := by
  simp only [Counterexample.runs, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨hnames, hdeclared⟩, hschema⟩, hrun⟩, hcause⟩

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

/-- 題名: 計算による判定が真で、前提が成り立ち、提示した成功の出力が文を満たさないなら、事後条件の命題への反例である

**From the computed check to a counterexample to a postcondition proposition.** If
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

/-- 題名: 計算による判定が真で、前提が成り立ち、提示した結果が失敗なら、正常実行への反例である

**From the computed check to a counterexample to normal execution.** If `cx.runs m` is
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

/-- 題名: 原因を述べた失敗の計算による判定が真で、前提がデータの入力で成り立つなら、正常実行への反例である

**From the computed stated cause to a counterexample to normal execution.** If
`cx.fails m` is true (the kernel computes it: `by decide`) and every listed assumption holds
on the input of the data, then `cx` is a counterexample to normal execution — and the cause
its data state is part of what was shown (`runRefutes_cause`). This covers a failure on a
row the filter drops, for a closure of tables of any length.

**述べた原因の計算による判定から、正常実行への反例へ。** `cx.fails m` が真（カーネルが計算する。
`by decide`）で、並べた前提がどれもデータの入力で成り立つなら、`cx` は正常実行への反例である。データが
述べた原因は、示された内容の一部である（`runRefutes_cause`）。WHERE の条件が落とす行の上の失敗も、複数の
テーブルからなる閉包も、これで扱える。

変数:
* `m` — 形式モデル。例: `金額 + 1` を出力するモデル
* `as` — 正常実行の命題の前提（明示された前提のすべて）。例: 無し
* `cx` — 反例のデータ（結果は `.failure`、原因を述べている）。例: 金額が INT64 の最大値の注文 1 件と、
  「SELECT の 2 番目の式が、その行で桁あふれ」 -/
theorem runRefutes_of_cause {m : Model} {as : List AssumptionDef} {cx : Counterexample}
    (h : cx.fails m = true) (has : ∀ a ∈ as, a.holds cx.db) : runRefutes m as cx :=
  have hp := Counterexample.fails_sound h
  ⟨⟨hp.1.1, ⟨hp.1.2.1.1, has⟩, hp.1.2.2⟩, fun t ht => by rw [hp.2] at ht; cases ht⟩

/-- 題名: 正常実行への反例のデータが原因を述べていれば、結果は失敗で、その原因がモデルの上で成り立つ

**A confirmed counterexample confirms the cause its data state.** If the refutation holds
for data that state a cause, the presented outcome is a failure and the stated cause holds
in the model: the node, the part of its query, the row, the kind of the error and, if
stated, the function call and its argument values. Nothing is said about other causes.

**反例が確認されたなら、そのデータが述べた原因も確認されている。** 原因を述べたデータについて反例の命題が
成り立つなら、提示した結果は失敗で、述べた原因（ノード、クエリの箇所、行、エラーの種類、述べていれば
関数の呼び出しと引数の値）がモデルの上で成り立つ。ほかの原因が無いことは述べない。

変数:
* `m`、`as`、`cx` — `runRefutes_of_cause` と同じ
* `c` — データが述べた原因 -/
theorem runRefutes_cause {m : Model} {as : List AssumptionDef} {cx : Counterexample} {c : Cause}
    (h : runRefutes m as cx) (hc : cx.cause = some c) : cx.outcome = .failure ∧ cx.Caused m c :=
  h.1.2.2.2 c hc

/-- 題名: 事後条件の命題への反例のデータは、失敗の原因を述べない

**A counterexample to a postcondition proposition states no cause of a failure**: its
presented outcome is a success.

**事後条件の命題への反例のデータは、失敗の原因を述べていない**（提示した結果が成功だから）。 -/
theorem postRefutes_no_cause {m : Model} {rd : ReqDef} {as : List AssumptionDef}
    {cx : Counterexample} (h : postRefutes m rd as cx) : cx.cause = none := by
  obtain ⟨⟨-, -, -, hcause⟩, t, ht, -⟩ := h
  cases hc : cx.cause with
  | none => rfl
  | some c =>
    have := (hcause c hc).1
    rw [ht] at this
    cases this

/-- 題名: テーブル 1 つで ORDER BY も LIMIT も無いクエリのモデルについて、データの入力が名前の重複の無い宣言された入力だけで、宣言に合い、前提をすべて満たし、提示した結果が原因を述べない失敗のとき、SELECT の式が参照元のある行でエラーになると計算されるなら、WHERE がその行を残すかどうかに関わらず、正常実行への反例である

**A failure of the select list on a row of the source is a counterexample to normal
execution, whether or not the filter keeps the row.** For a model of one table node whose
query has no ORDER BY and no LIMIT, and data whose inputs are declared inputs of the model,
each named once, that conform to the declarations and satisfy every listed assumption, and
whose presented outcome is `.failure` with no cause stated: if the evaluator computes an
error for an expression of the select list on a row of the source table of the data, the
failing run is permitted by the model (`Query.RowErr`), and the data refute normal
execution. The evaluator of whole runs (`Model.run`) evaluates the filter first and computes
no failure when the filter drops the row; this lemma is the way to present such a run. A
counterexample of this kind, on a row the filter drops, most likely does not reproduce on
BigQuery.

**SELECT の式が、元のテーブルのある行で失敗するなら、WHERE がその行を残すかどうかに関わらず、正常実行への
反例である。** テーブルのノード 1 つからなり、ORDER BY と LIMIT の無いクエリのモデルについて、データの入力がモデルの宣言された入力だけで
（名前の重複が無く）、宣言に合い、並べた前提をすべて満たし、提示した結果が原因を述べない失敗であるときについて述べる。実行の
全体の評価器（`Model.run`）は、条件を先に評価するので、条件が落とす行については失敗を計算しない。そのような
実行を反例として示すときに、この補題を使う。条件が落とす行の上のこの種の反例は、実際の BigQuery では
おそらく再現しない。

変数:
* `m` — 形式モデル。例: 生成された `Shop.Goals.model`
* `as` — 正常実行の命題の前提（明示された前提のすべて）。例: 無し
* `cx` — 反例のデータ（結果は `.failure`）。例: 金額が INT64 の最大値の注文 1 件
* `q` — モデルのただ 1 つのノードのクエリ。例: `SELECT x + 1 FROM t WHERE x < 100`
* `rows`、`r` — データが元のテーブルに置く行と、その 1 つ。例: `[[9223372036854775807]]` とその行
* `rs`、`e` — その行の上で SELECT の式を計算した結果と、その中のエラー。例: `[.error .overflow]` と桁あふれ
* `hcause` — データが原因を述べていないこと（書かなければ `rfl`）。原因を述べるデータには
  `runRefutes_of_cause` を使う -/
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
    (hout : cx.outcome = .failure) (hcause : cx.cause = none := by rfl) : runRefutes m as cx := by
  refine ⟨⟨⟨hnames, hdeclared⟩,
    ⟨Counterexample.conforms_sound hschema, has⟩, ⟨cxCtx, ?_⟩,
    fun c hc => by rw [hcause] at hc; cases hc⟩,
    fun t ht => by rw [hout] at ht; cases ht⟩
  rw [modelSem_asTables cxCtx m _ hnodes, hout]
  refine ⟨.failure, .fail ?_, rfl⟩
  show srcSem (coreEnv cxCtx) q cx.db .failure
  simp only [srcSem, horder, ↓reduceIte]
  exact Or.inr ⟨rfl, e, Or.inr ⟨rows, hrows, r, hr, Or.inr (Or.inr
    ⟨rs, Expr.runs_sound (env := coreEnv cxCtx) core_consistent (r := r) (es := q.select)
      (rs := rs) hsel, herr⟩)⟩⟩

/-! ## A limit of the model: a failure on a row the filter drops

`Flowtract.GoogleSql.Query.RowErr` permits the failure of an expression of the select list on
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

/-- 題名: 例: WHERE が行を落とす入力について、評価器は行の無い成功を計算する

**The evaluator computes a success with no row**: the filter `x < 100` drops the row.

**評価器は、この入力について、行の無いテーブルを返す成功を計算する**（WHERE `x < 100` が、その行を
落とす）。 -/
theorem guarded_run : guardedModel.run cxCtx largestX.db = some (.success []) := by decide

/-- 題名: 例: 同じ入力について、モデルは失敗も許し、そのデータは正常実行への反例である

**The model permits a failure on the same input**: `x + 1` overflows on the row, and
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

/-- 意味: 同じ入力に、失敗の原因を述べたデータ。ノード `out` の SELECT の 0 番目の式が、その行で桁あふれ
する。呼び出しは `$add` に（9223372036854775807、1）。 -/
def largestXCause : Counterexample :=
  { largestX with
    cause := some
      { node := "out", part := .select 0, row := [Value.int 9223372036854775807], error := .overflow
        call := some (⟨"$add", false⟩, [Value.int 9223372036854775807, Value.int 1]) } }

/-- 題名: 例: WHERE が落とす行の上の桁あふれを原因に述べた反例は、計算で示せる

**The same counterexample with its cause, by computation**: the stated cause is computed
to hold, although the filter drops the row.

**原因を述べた同じ反例は、計算で示せる**（WHERE がその行を落とすにもかかわらず、述べた原因は成り立つと
計算される）。 -/
theorem guarded_refutes_cause : runRefutes guardedModel [] largestXCause :=
  runRefutes_of_cause (by decide) (by simp)

/-- A cause that does not hold is not computed to hold: another kind of error. -/
theorem guarded_wrong_cause :
    ({ largestXCause with
        cause := some { node := "out", part := .select 0, row := [Value.int 9223372036854775807],
                        error := .typeMismatch } } : Counterexample).fails guardedModel = false := by
  decide

end Example

end Flowtract.Verify
