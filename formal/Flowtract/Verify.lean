import Flowtract.Obligation
import Flowtract.Schema
import Flowtract.Sql.CoreFns

/-!
# Flowtract.Verify — the proof goal as a Lean proposition

A verification proves, for every formal proposition of the requirement system of a final
table, **one Lean proposition** that Flowtract generates from the model of the compiled
SQL of this run. This file defines that proposition. An author proves it; the Lean kernel
checks the proof; nobody but Flowtract writes the goal.

* `Model` — what the translation of this run gives: the target, the declared schemas of
  the external input tables, and the nodes of the dependency closure in dependency order,
  each with its query in the formal model.
* `modelSem` — the meaning of a model: the permitted outcomes for the target table when
  the nodes are run in order, with the core function registry, in an execution context
  `ctx` (time, time zone, user, parameters). **Everything else in this file is stated
  through `modelSem`**, so that a change of the closure semantics is a change of this one
  definition.
* `schemaAssumption`, `inputsConform` — the premise about the external input tables: the
  database has every declared input table, and every row has the columns of the value
  model with values of their types. One `AssumptionDef` per declared table, about that
  table only; it is a stated assumption like any other and is reported for outside
  confirmation with the concrete schema.
* `Admissible` — the inputs a goal speaks about: the input tables conform, and every
  listed assumption holds.
* `postGoal m rd as` — for every execution context and every admissible input, every
  successful result for the target satisfies the statement `rd`.
* `successGoal m rd as` — for every execution context and every admissible input, the run
  has a successful result and no other outcome.
* `satGoal m as` — some input is admissible: the listed assumptions and the schema premise
  can hold together. A proof of a goal counts only together with a proof of this for the
  assumptions stated for the proposition.

The goal quantifies over **every execution context**: a proof holds whatever the time,
the default time zone, the user and the query parameters of a run are. (No function of the
core registry reads the context today; the quantifier is there so that this stays true
when one does.)

What a goal does **not** say: that the model is the meaning of the SQL BigQuery runs (the
translation and its trust boundary, `Flowtract.Translate`), that the assumptions hold in
a real environment (outside confirmation), or that the statement is the right requirement
(judged by people).

These definitions are roots of the semantics digest (`Flowtract.SemanticsDigest.roots`):
a change of any of them, or of anything they refer to, changes the digest.
-/

namespace Flowtract.Verify

open Flowtract.Sql Flowtract.Pipeline

/-- The formal model of one run: the result of the translation, as the goals read it.

意味: 1 回の実行の形式モデル。対象のテーブルの名前、外部入力テーブルの宣言されたスキーマ、依存の順に
並べた依存閉包のノード（名前と、形式モデルでの定義）。コンパイル済み SQL から変換で得られ、人は
書かない。

例: 対象 `mart.valid_orders`、入力 `raw.orders`（6 列の宣言）、ノードは `mart.valid_orders` 1 つ
（`raw.orders` の位置 0・1・2 の列を、取消でなく金額が正の行について選ぶクエリ）。 -/
structure Model where
  target : String
  inputs : List Schema.Table
  nodes : List (String × NodeProgram Query)

/-- The execution environment of the goals: the core function registry and an execution
context.

意味: 証明目標が使う実行環境。中核の関数レジストリと、実行時の文脈（現在時刻、タイムゾーン、
ユーザー、パラメータ）。 -/
def coreEnv (ctx : Ctx) : Env := ⟨Registry.core, ctx⟩

/-- **The meaning of a model**: the outcomes permitted for the target table when the nodes
of the closure are run in dependency order on an input database, each node with the
meaning of its definition (`Pipeline.nodeSem` over `Sql.srcSem`), in the execution
context `ctx`.

意味: 形式モデルの意味。入力のデータベースに対して、依存閉包のノードを依存の順に実行し、対象の
テーブルを取り出したときに許される結果（成功して得られるテーブル、失敗、終わらない）。各ノードは
その定義の意味（`Pipeline.nodeSem`）で実行し、クエリの意味は `Sql.srcSem`、関数は中核のレジストリ、
実行時の文脈は `ctx` である。証明目標は、すべてこの定義を通して述べる。

例: 上のモデルなら、`raw.orders` の内容から、取消でなく金額が正の行の 3 列を、任意の並び順で返して
成功する。 -/
def modelSem (ctx : Ctx) (m : Model) : Semantics Database Table :=
  dagSem (nodeSem (srcSem (coreEnv ctx))) m.nodes m.target

/-- **The schema premise of one declared external input table**, as an assumption about
that table only: the table exists, and every row has the columns of the value model
(`Schema.Table.modelSchema`: the declared columns whose values the formal semantics
covers, in order) with values of their types (NULL is a value of every type).

意味: 宣言された外部入力テーブル 1 つについての、スキーマの前提。そのテーブルだけを対象に宣言した
前提で、内容は「テーブルが存在し、どの行も、値のモデルの列（宣言された列のうち値の意味論が扱える
もの。宣言の順）を持ち、各列の値がその型である（NULL はどの型の値でもある）」。実際の環境の
テーブルがこのスキーマであることは、外部で確認する前提である。

例: `raw.orders` なら「`raw.orders` が存在し、どの行も INT64、INT64、INT64、BOOL の 4 つの値を持つ」
（TIMESTAMP の 2 列は値のモデルに入らない）。 -/
def schemaAssumption (t : Schema.Table) : AssumptionDef :=
  { tables := [t.table]
    pred := fun db => ∃ rows, db t.table = some rows ∧ ∀ r ∈ rows, Row.HasSchema r t.modelSchema }

/-- 意味: 入力のデータベース `db` が、モデルの外部入力テーブルの宣言すべてに合っていること
（宣言ごとの `schemaAssumption` がすべて成り立つこと）。

例: `raw.orders` が存在し、どの行も 4 つの値をその型で持つデータベース。 -/
def inputsConform (m : Model) (db : Database) : Prop :=
  ∀ t ∈ m.inputs, (schemaAssumption t).holds db

/-- The inputs a goal speaks about.

意味: 証明目標が対象にする入力。外部入力テーブルが宣言に合っていて、並べた前提 `as` がどれも
成り立つ入力のデータベース。

例: `raw.orders` が宣言に合っていて、「`order_id` は重複しない」が成り立つデータベース。 -/
def Admissible (m : Model) (as : List AssumptionDef) (db : Database) : Prop :=
  inputsConform m db ∧ ∀ a ∈ as, a.holds db

/-- **The goal of a postcondition proposition.** For every execution context and every
admissible input: whenever the model succeeds with a table for the target, that table
satisfies the statement.

意味: 事後条件の命題の証明目標。どの実行時の文脈でも、対象にするどの入力（`Admissible`）についても、
モデルが成功して返した対象のテーブルは、要件の文 `rd` の条件を満たす。失敗する実行については何も
述べない。

例: 「`raw.orders` が宣言に合っているどの入力でも、`mart.valid_orders` のどの行も金額が正である」。 -/
def postGoal (m : Model) (rd : ReqDef) (as : List AssumptionDef) : Prop :=
  ∀ ctx : Ctx, PartialCorrect (modelSem ctx m) ⟨Admissible m as, rd.post, false⟩

/-- **The goal of a success proposition.** For every execution context and every
admissible input: the model has a successful result, and no failing and no diverging one.

意味: 成功の保証の命題の証明目標。どの実行時の文脈でも、対象にするどの入力についても、モデルの実行は
成功する結果を持ち、失敗する結果も終わらない結果も持たない。

例: 「`raw.orders` が宣言に合っているどの入力でも、`mart.valid_orders` の作成は失敗しない」。 -/
def successGoal (m : Model) (rd : ReqDef) (as : List AssumptionDef) : Prop :=
  ∀ ctx : Ctx, TotalSuccess (modelSem ctx m) ⟨Admissible m as, rd.post, true⟩

/-- **The goal of a satisfiability witness.** Some input database is admissible: the schema
premise and the listed assumptions can hold together. Without a proof of this for the
assumptions stated for a proposition, a proof of its goal is not counted: a goal under
assumptions that cannot hold is true for no reason.

意味: 充足可能性の証明目標。対象にする入力が少なくとも 1 つ在ること（スキーマの前提と、並べた前提が
同時に成り立ちうること）。命題に明示された前提についてこれが証明されていなければ、その命題の証明は
数えない（成り立ちえない前提のもとでは、どんな結論も中身なく成り立つから）。

例: 前提が無ければ、入力テーブルがすべて 0 行のデータベースが証人になる（`satGoal_nil`）。 -/
def satGoal (m : Model) (as : List AssumptionDef) : Prop :=
  ∃ db, Admissible m as db

/-! ## Reading the premise -/

/-- **The schema premise, spelled out.** An input conforms exactly when every declared
input table exists and each of its rows has the value-model columns with values of their
types.

**スキーマの前提を開いた形。** 入力のデータベースが宣言に合っているのは、宣言されたどの入力テーブルも
存在し、その各行が、値のモデルの列を、その型の値で持っているとき、かつそのときに限る。

変数:
* `m` — 形式モデル。例: 入力が `raw.orders` のモデル
* `db` — 入力のデータベース。例: `raw.orders` に 3 行あるデータベース
* `t` — 宣言された入力テーブル。例: `raw.orders` の宣言
* `rows` — そのテーブルの内容。例: その 3 行
* `r` — その任意の行。例: （`7`、`3`、`120`、FALSE） -/
theorem inputsConform_iff (m : Model) (db : Database) :
    inputsConform m db ↔
      ∀ t ∈ m.inputs, ∃ rows, db t.table = some rows ∧ ∀ r ∈ rows, Row.HasSchema r t.modelSchema := by
  simp [inputsConform, schemaAssumption, AssumptionDef.holds, restrictTo]

/-- 意味: モデルの外部入力テーブルの宣言が与える、値のモデルのカタログ（テーブル名から、値の
モデルの列の型）。 -/
def Model.catalog (m : Model) : Catalog :=
  fun name => (m.inputs.find? (·.table == name)).map (·.modelSchema)

/-- **An input that conforms to the declarations conforms to the catalog the model is
typed with.** So the typing theorems of the pipeline model apply to every admissible
input.

**宣言に合っている入力は、モデルの型付けに使うカタログにも合っている。** したがって、パイプラインの
形式モデルの型についての定理は、証明目標が対象にするどの入力にも当てはまる。

変数:
* `m` — 形式モデル。例: 入力が `raw.orders` のモデル
* `db` — 宣言に合っている入力のデータベース。例: `raw.orders` に 3 行あるデータベース -/
theorem inputsConform_catalog (m : Model) (db : Database) (h : inputsConform m db) :
    Conforms m.catalog db := by
  intro name s hs
  simp only [Model.catalog, Option.map_eq_some_iff] at hs
  obtain ⟨t, hfind, rfl⟩ := hs
  have hname : t.table = name := by simpa using List.find?_some hfind
  have := (inputsConform_iff m db).1 h t (List.mem_of_find?_eq_some hfind)
  rw [hname] at this
  exact this

/-- **More assumptions keep an admissible input admissible for fewer.** -/
theorem Admissible.mono {m : Model} {as bs : List AssumptionDef} (h : ∀ a ∈ as, a ∈ bs)
    {db : Database} (hb : Admissible m bs db) : Admissible m as db :=
  ⟨hb.1, fun a ha => hb.2 a (h a ha)⟩

/-- **A goal proved under some assumptions holds under more.** A proof that uses only part
of the stated assumptions proves the goal with all of them.

**一部の前提のもとで証明した目標は、前提を増やしても成り立つ。** 明示された前提の一部だけを使った
証明は、明示された前提すべてのもとでの目標の証明でもある。

変数:
* `m` — 形式モデル。例: `mart.valid_orders` のモデル
* `rd` — 要件の文。例: 「金額はすべて正」
* `as` — 証明が使った前提。例: 前提なし
* `bs` — それを含む前提の並び。例: 「`order_id` は重複しない」 -/
theorem postGoal_mono {m : Model} {rd : ReqDef} {as bs : List AssumptionDef}
    (h : ∀ a ∈ as, a ∈ bs) (hg : postGoal m rd as) : postGoal m rd bs :=
  fun ctx db t hadm hrun => hg ctx db t (hadm.mono h) hrun

theorem successGoal_mono {m : Model} {rd : ReqDef} {as bs : List AssumptionDef}
    (h : ∀ a ∈ as, a ∈ bs) (hg : successGoal m rd as) : successGoal m rd bs :=
  fun ctx db hadm => hg ctx db (hadm.mono h)

/-! ## Lemmas an author needs first -/

/-- **Without stated assumptions, the premises of a goal can hold**: the database in which
every declared input table has no row conforms to every declaration. This theorem is the
satisfiability witness of a proposition for which the author states no assumption.

**前提を明示していなければ、証明目標の前提は成り立ちうる。** 宣言されたどの入力テーブルも 0 行で
あるデータベースは、どの宣言にも合っている。前提を 1 つも明示していない命題の、充足可能性の定理として
そのまま使える。

変数:
* `m` — 形式モデル。例: 入力が `raw.orders` のモデル -/
theorem satGoal_nil (m : Model) : satGoal m [] := by
  refine ⟨fun n => if m.inputs.any (·.table == n) then some [] else none, ?_, by simp⟩
  refine (inputsConform_iff m _).2 fun t ht => ⟨[], ?_, by simp⟩
  have : m.inputs.any (·.table == t.table) = true := List.any_eq_true.2 ⟨t, ht, by simp⟩
  simp [this]

/-- The run of a closure with one node. -/
theorem modelSem_single (ctx : Ctx) (m : Model) (P : NodeProgram Query)
    (hn : m.nodes = [(m.target, P)]) (db : Database) (t : Table) :
    modelSem ctx m db (.success t) ↔ nodeSem (srcSem (coreEnv ctx)) m.target P db (.success t) := by
  unfold modelSem dagSem
  rw [hn]
  constructor
  · rintro ⟨o', hrun, hout⟩
    cases hrun with
    | step hsem hrest =>
      cases hrest
      simp only [output, setTable, ite_true, Outcome.success.injEq] at hout
      subst hout
      exact hsem
    | fail _ => cases hout
    | diverge _ => cases hout
  · intro hsem
    exact ⟨.success (setTable db m.target t), .step hsem (.nil _), by simp [output, setTable]⟩

/-- **The goal of a closure with one table node is a statement about its query.** When the
target is the only node of the closure and is created by replacement from the query `q`,
the postcondition goal says: in every execution context, for every admissible input,
every table the query may return satisfies the statement.

**依存閉包がテーブル 1 つだけのとき、事後条件の証明目標は、そのクエリについての命題である。** 対象が
閉包のただ 1 つのノードで、クエリ `q` による全件置換で作られるなら、証明目標は「どの実行時の文脈でも、
対象にするどの入力についても、クエリ `q` が成功して返しうるどのテーブルも、要件の文の条件を満たす」と
同じである。

変数:
* `m` — 形式モデル。例: ノードが `mart.valid_orders` 1 つのモデル
* `q` — そのノードのクエリ。例: `raw.orders` の 3 列を、条件に合う行について選ぶクエリ
* `rd` — 要件の文。例: 「金額はすべて正」
* `as` — 前提の並び。例: 前提なし
* `ctx` — 実行時の文脈。例: 現在時刻 2026-12-14 09:00 (UTC)
* `db` — 対象にする入力のデータベース。例: `raw.orders` に 3 行
* `t` — クエリが成功して返したテーブル。例: 2 行 -/
theorem postGoal_single (m : Model) (q : Query) (hn : m.nodes = [(m.target, NodeProgram.table q)])
    (rd : ReqDef) (as : List AssumptionDef) :
    postGoal m rd as ↔
      ∀ (ctx : Ctx) (db : Database) (t : Table), Admissible m as db →
        srcSem (coreEnv ctx) q db (.success t) → rd.post db t := by
  unfold postGoal PartialCorrect
  constructor
  · intro h ctx db t hadm hq
    exact h ctx db t hadm ((modelSem_single ctx m _ hn db t).2 (by simpa [nodeSem_table] using hq))
  · intro h ctx db t hadm hrun
    exact h ctx db t hadm (by simpa [nodeSem_table] using (modelSem_single ctx m _ hn db t).1 hrun)

end Flowtract.Verify
