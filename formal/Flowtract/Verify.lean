import Flowtract.Obligation
import Flowtract.Words.Sql
import Flowtract.Schema
import Flowtract.GoogleSql.Lemmas
import Flowtract.Spec

/-!
# Flowtract.Verify — the proof goal as a Lean proposition

A verification proves, for every formal proposition of the requirement system of a final
table, **one Lean proposition** that Flowtract generates from the model of the compiled
SQL of this run. This file defines that proposition. An author proves it; the Lean kernel
checks the proof; nobody but Flowtract writes the goal.

* `Model` — what the translation of this run gives: the target, the declared schemas of
  the external input tables, and the nodes of the dependency closure in dependency order,
  each a table or a logical view with its query in the formal model
  (`Pipeline.ClosureNode`; it is the closure `Translate.Translation.model` delivers).
* `modelSem` — the meaning of a model: `Pipeline.closureSem` with `GoogleSql.srcSem` under the
  core function registry, in an execution context `ctx` (time, time zone, user,
  parameters). For a target table: the permitted outcomes for the stored table after the
  nodes are run in order (a logical view upstream is evaluated when a table reads it).
  For a target view whose closure has only views: the evaluation of the view on the input
  database, so that a goal — which quantifies over every admissible input — speaks about
  every time of reference at which the premises hold. **Everything else in this file is
  stated through `modelSem`**, so that a change of the closure semantics is a change of
  this one definition.
* `schemaAssumption`, `inputsConform` — the premise about the external input tables: the
  database has every declared input table, and every row is a row of the declared table as
  the value model shows it (`InputRow`): exactly the columns of the value model, a value of
  its type in each, and **no NULL in a column declared REQUIRED**. One `AssumptionDef` per
  declared table, about that table only; it is a stated assumption like any other and is
  reported for outside confirmation with the concrete schema. Flowtract derives it from the
  declaration; an author does not state the absence of NULL in a REQUIRED column again.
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

**What the premise about REQUIRED covers.** Only the rows of the external input tables, only
columns the value model keeps (BOOL and INT64, not repeated, not collated). Not covered,
because the model has no value for them and no converted query reads them
(`Flowtract.GoogleSql.Resolved.unread_irrelevant`): a REQUIRED column of another type, a REQUIRED
field inside a STRUCT, the elements of a REPEATED column. Nothing is derived from a
constraint BigQuery does not enforce (PRIMARY KEY, FOREIGN KEY): the declaration of a schema
has no place for one, and uniqueness stays an assumption an author states. Nothing is said
about intermediate results and the target either: their columns are NULLABLE as derived, and
a NULL the SQL itself produces (a literal, an expression, a SAFE function) is a possible
value there even when every input column it was computed from is REQUIRED.

The counterexamples of `Flowtract.Verify.Counterexample` speak about the same inputs: the
input of a confirmed candidate is `Admissible`, and the content of the declared input tables
of every admissible database can be written as the data of a candidate
(`Flowtract.Verify.admissible_data`).

What a goal does **not** say: that the model is the meaning of the SQL BigQuery runs (the
translation and its trust boundary, `Flowtract.Translate`), that the assumptions hold in
a real environment (outside confirmation), or that the statement is the right requirement
(judged by people).

These definitions are roots of the semantics digest (`Flowtract.SemanticsDigest.roots`):
a change of any of them, or of anything they refer to, changes the digest.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql Flowtract.Pipeline

/-- The formal model of one run: the result of the translation, as the goals read it.

意味: 1 回の実行の形式モデル。対象のテーブルまたは論理ビューの名前、外部入力テーブルの宣言された
スキーマ、依存の順に並べた依存閉包のノード（名前と、形式モデルでの定義。テーブルか論理ビューかを
区別する: `Pipeline.ClosureNode`）。コンパイル済み SQL から変換で得られ（`Translate.Translation.model`
そのもの）、人は書かない。

例: 対象 `mart.valid_orders`、入力 `raw.orders`（6 列の宣言）、ノードはテーブル `mart.valid_orders`
1 つ（`raw.orders` の位置 0・1・2 の列を、取消でなく金額が正の行について選ぶクエリ）。 -/
structure Model where
  target : String
  inputs : List Schema.Table
  nodes : List (String × ClosureNode Query)

/-- 意味: モデルのノードを、型付けと依存の検査のために、テーブルの定義として並べたもの（論理ビューは、
そのクエリによる全件置換の定義として見る: `Pipeline.ClosureNode.program`）。意味論には使わない。 -/
def Model.programs (m : Model) : List (String × NodeProgram Query) :=
  m.nodes.map fun x => (x.1, x.2.program)

/-- The execution environment of the goals: the core function registry and an execution
context.

意味: 証明目標が使う実行環境。中核の関数レジストリと、実行時の文脈（現在時刻、タイムゾーン、
ユーザー、パラメータ）。 -/
def coreEnv (ctx : Ctx) : Env := ⟨Registry.core, ctx⟩

/-- **The meaning of a model**: the outcomes permitted for the target by the closure of
tables and logical views (`Pipeline.closureSem`), with the meaning of a query given by
`GoogleSql.srcSem` under the core registry in the execution context `ctx`. A table holds the
result of the evaluation made when its node is run; a logical view is evaluated by the
node that reads it, on the database of that moment. For a target view whose closure has
only views this is the evaluation of the view on the input database. (For a target view
whose closure contains a table every outcome is permitted, so nothing can be proved of
it; `Translate.step` refuses such a target, so no generated model has that shape.)

意味: 形式モデルの意味。テーブルと論理ビューからなる依存閉包の、対象についての意味
（`Pipeline.closureSem`）。対象がテーブルなら、入力のデータベースに対してノードを依存の順に実行した
後の、対象のテーブルについて許される結果（成功して得られるテーブル、失敗、終わらない）。テーブルは
実行したときの評価結果を保持し、論理ビューは、それを読むノードが、その時点のデータベースで評価する。
対象が論理ビューで閉包がビューだけなら、入力のデータベースでそのビューを評価した結果。クエリの意味は
`GoogleSql.srcSem`、関数は中核のレジストリ、実行時の文脈は `ctx` である。証明目標は、すべてこの定義を
通して述べる。（対象が論理ビューで閉包にテーブルがある形は、どの結果も許すので何も証明できない。
変換がその形を断るので、生成されるモデルにその形は無い。）

例: 上のモデルなら、`raw.orders` の内容から、取消でなく金額が正の行の 3 列を、任意の並び順で返して
成功する。 -/
def modelSem (ctx : Ctx) (m : Model) : Semantics Database Table :=
  closureSem (srcSem (coreEnv ctx)) queryReads queryUnfiltered m.nodes m.target

/-- 題名: 論理ビューの無いモデルの意味は、テーブルのノードを依存の順に実行するパイプラインの意味と同じ

**A model without logical views means what the pipeline of its tables means**: the
run of the nodes in dependency order, each replaced by the result of its definition
(`Pipeline.dagSem` over `Pipeline.nodeSem`).

**論理ビューの無いモデルの意味は、テーブルだけのパイプラインの意味（`dagSem` と `nodeSem`）と同じで
ある。**

変数:
* `ctx` — 実行時の文脈。例: 現在時刻 2026-12-14 09:00 (UTC)
* `m` — 形式モデル。例: ノードがテーブル `mart.valid_orders` 1 つのモデル
* `ns` — そのノードの、テーブルの定義としての並び。例: `mart.valid_orders` とそのクエリ -/
theorem modelSem_asTables (ctx : Ctx) (m : Model) (ns : List (String × NodeProgram Query))
    (h : m.nodes = asTables ns) :
    modelSem ctx m = dagSem (nodeSem (srcSem (coreEnv ctx))) ns m.target := by
  unfold modelSem
  rw [h, closureSem_asTables]

/-- **A row of a declared input table, as the value model shows it.** The row has exactly the
columns of the value model (`Schema.Table.modelSchema`: the declared columns whose values the
formal semantics covers, in order), a value of its type in each (NULL is a value of every
type), and no NULL in a column whose declared mode is REQUIRED
(`Schema.Table.modelRequired`).

意味: 行 `r` が、宣言 `t` のテーブルの行の、値のモデルでの見え方でありうること。(1) 値のモデルの列
（宣言された列のうち値の意味論が扱えるもの。宣言の順）のどの位置にも、その型の値がある（NULL は
どの型の値でもある）。(2) 余分な値を持たない（値の数が、値のモデルの列の数と同じ）。(3) 宣言のモードが
REQUIRED の列の値は NULL でない。3 つとも、スキーマの宣言から Flowtract が機械的に導く。作者が同じことを
前提としてもう一度書く必要は無い。

値のモデルに残らない列（TIMESTAMP や STRUCT などの列、REPEATED の列）については、REQUIRED と宣言されていても
何も述べない: その値は、この行に現れない。

例: `raw.orders` の宣言で `amount_cents`（3 番目の列）が INT64 REQUIRED なら、（`7`、`3`、`120`、FALSE）は
満たし、（`7`、`3`、NULL、FALSE）は満たさない。`amount_cents` が NULLABLE なら、どちらも満たす。 -/
structure InputRow (t : Schema.Table) (r : Row) : Prop where
  /-- 意味: 値のモデルのどの列の位置にも、その型の値（NULL を含む）がある。 -/
  typed : Row.HasSchema r t.modelSchema
  /-- 意味: 値の数が、値のモデルの列の数と同じである。 -/
  width : r.length = t.modelSchema.length
  /-- 意味: 宣言のモードが REQUIRED の列の位置の値は、NULL でない。 -/
  required : ∀ p ∈ t.modelRequired, r[p]? ≠ some none

/-- **The schema premise of one declared external input table**, as an assumption about
that table only: the table exists, and every row is a row of the declared table as the value
model shows it (`InputRow`): exactly the columns of the value model, with values of their
types, and no NULL in a column declared REQUIRED.

意味: 宣言された外部入力テーブル 1 つについての、スキーマの前提。そのテーブルだけを対象に宣言した
前提で、内容は「テーブルが存在し、どの行も、値のモデルの列をちょうど持ち、各列の値がその型で、宣言の
モードが REQUIRED の列の値は NULL でない」（`InputRow`）。実際の環境のテーブルがこのスキーマ（モードを
含む）であることは、外部で確認する前提である。

例: `raw.orders` なら「`raw.orders` が存在し、どの行も INT64、INT64、INT64、BOOL の 4 つの値を持つ」
（TIMESTAMP の 2 列は値のモデルに入らない）。`order_id` が REQUIRED なら、加えて「どの行も 1 番目の値は
NULL でない」。 -/
def schemaAssumption (t : Schema.Table) : AssumptionDef :=
  { tables := [t.table]
    pred := fun db => ∃ rows, db t.table = some rows ∧ ∀ r ∈ rows, InputRow t r }

/-- 意味: 入力のデータベース `db` が、モデルの外部入力テーブルの宣言すべてに合っていること
（宣言ごとの `schemaAssumption` がすべて成り立つこと）。

例: `raw.orders` が存在し、どの行も 4 つの値をその型で持ち、REQUIRED と宣言された列に NULL が無い
データベース。 -/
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

/-- 題名: 対象にするどの入力でも、パイプラインの実行は必ず成功し、ほかの終わり方は無い

**The goal of normal execution.** For every execution context and every admissible
input: the model has a successful result, and every outcome the model permits is a
success — no run-time error of the formal SQL semantics and no run without a result. It is
the success goal without a requirement statement (`successGoal_iff_runGoal`). Flowtract
generates one such goal for every requirement system, under all the assumptions the system
states; a verification is established only with a proof of it.

意味: 正常実行の証明目標。どの実行時の文脈でも、対象にするどの入力（`Admissible`）についても、
モデルの実行は成功する結果を持ち、モデルが許すどの結果も成功である（形式意味論の実行時エラーも、
結果の得られない実行も無い）。要件の文を伴わない成功の保証である。Flowtract は、要件体系ごとに
この目標を 1 つ、その要件体系が明示した前提すべてのもとで生成し、その証明が無ければ検証は成立
しない。実行時エラーが起こりうるなら、SQL の側で処理するか、起こらないことを上流から証明するか、
Lean に前提として明示する。

例: 「`raw.orders` が宣言に合っているどの入力でも、`mart.valid_orders` の作成は必ず成功し、失敗する
実行は無い」。 -/
def runGoal (m : Model) (as : List AssumptionDef) : Prop :=
  ∀ ctx : Ctx, TotalSuccess (modelSem ctx m) ⟨Admissible m as, fun _ _ => True, true⟩

/-- The name the requirement systems use for the goal of normal execution is the name of `runGoal`.

正常実行の命題の内容として示す定義（`Spec.normalExecutionGoal`）は、証明目標 `runGoal` である。 -/
theorem normalExecutionGoal_eq : Spec.normalExecutionGoal = ``runGoal := rfl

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

/-- 題名: 入力が宣言に合うのは、宣言されたどの入力テーブルも存在し、どの行も値のモデルの列を型どおりに持ち REQUIRED の列に NULL が無いとき、かつそのときに限る

**The schema premise, spelled out.** An input conforms exactly when every declared
input table exists and each of its rows is a row of the declared table as the value model
shows it (`InputRow`: `.typed` gives `Row.HasSchema`, `.required` the absence of NULL in the
columns declared REQUIRED; `InputRow.int` and `InputRow.bool` give the value itself).

**スキーマの前提を開いた形。** 入力のデータベースが宣言に合っているのは、宣言されたどの入力テーブルも
存在し、その各行が、宣言されたテーブルの行の見え方（`InputRow`: 値のモデルの列をちょうど、その型の値で
持ち、REQUIRED の列に NULL が無い）であるとき、かつそのときに限る。

変数:
* `m` — 形式モデル。例: 入力が `raw.orders` のモデル
* `db` — 入力のデータベース。例: `raw.orders` に 3 行あるデータベース
* `t` — 宣言された入力テーブル。例: `raw.orders` の宣言
* `rows` — そのテーブルの内容。例: その 3 行
* `r` — その任意の行。例: （`7`、`3`、`120`、FALSE） -/
theorem inputsConform_iff (m : Model) (db : Database) :
    inputsConform m db ↔
      ∀ t ∈ m.inputs, ∃ rows, db t.table = some rows ∧ ∀ r ∈ rows, InputRow t r := by
  simp [inputsConform, schemaAssumption, AssumptionDef.holds, restrictTo]

/-- **The value of a REQUIRED INT64 column of an input row is an integer.**

**REQUIRED と宣言された INT64 の列の値は、NULL でない整数である。** 作者が、入力の行から値を取り出すのに
使う。`hs` と `hp` は、宣言がリテラルなら計算（`rfl` と `by decide`）で示せる。

変数:
* `t` — 入力テーブルの宣言。例: `raw.orders` の宣言
* `r` — その行。例: （`7`、`3`、`120`、FALSE）
* `p` — 値のモデルの位置。例: 2
* `i` — その値。例: 120 -/
theorem InputRow.int {t : Schema.Table} {r : Row} {p : Nat} (h : InputRow t r)
    (hs : t.modelSchema[p]? = some .int64) (hp : p ∈ t.modelRequired) :
    ∃ i, r[p]? = some (Value.int i) :=
  Row.int_of_not_null h.typed hs (h.required p hp)

/-- **The value of a REQUIRED BOOL column of an input row is TRUE or FALSE.**

**REQUIRED と宣言された BOOL の列の値は、TRUE か FALSE である（NULL でない）。**

変数:
* `t`、`r`、`p` — `InputRow.int` と同じ。例: `is_cancelled` の位置 3
* `b` — その値。例: FALSE -/
theorem InputRow.bool {t : Schema.Table} {r : Row} {p : Nat} (h : InputRow t r)
    (hs : t.modelSchema[p]? = some .bool) (hp : p ∈ t.modelRequired) :
    ∃ b, r[p]? = some (Value.bool b) :=
  Row.bool_of_not_null h.typed hs (h.required p hp)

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
  obtain ⟨rows, hdb, hrows⟩ := (inputsConform_iff m db).1 h t (List.mem_of_find?_eq_some hfind)
  rw [hname] at hdb
  exact ⟨rows, hdb, fun r hr => (hrows r hr).typed⟩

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

/-- **The goal of normal execution, spelled out.** In every execution context, on every
admissible input, the model has a successful outcome, and every outcome it permits is a
success.

**正常実行の証明目標を開いた形。** どの実行時の文脈でも、対象にするどの入力についても、モデルは
成功する結果を持ち、モデルが許すどの結果も成功である。

変数:
* `m` — 形式モデル。例: `mart.valid_orders` のモデル
* `as` — 前提の並び。例: 前提なし
* `ctx` — 実行時の文脈。例: 現在時刻 2026-12-14 09:00 (UTC)
* `db` — 対象にする入力のデータベース。例: `raw.orders` に 3 行
* `t` — 成功した結果のテーブル。例: 2 行
* `o` — モデルが許す任意の結果。例: 2 行のテーブルを返す成功 -/
theorem runGoal_iff (m : Model) (as : List AssumptionDef) :
    runGoal m as ↔ ∀ (ctx : Ctx) (db : Database), Admissible m as db →
      (∃ t, modelSem ctx m db (.success t)) ∧ ∀ o, modelSem ctx m db o → ∃ t, o = .success t :=
  Iff.rfl

/-- 題名: 成功の保証の証明目標は、要件の文が何であっても、正常実行の証明目標と同値

**The success goal of any statement is the goal of normal execution.** A success goal
does not read its statement.

**成功の保証の証明目標は、文が何であっても、正常実行の証明目標と同じである。** 成功の保証は、要件の
文の条件を読まない。

変数:
* `m` — 形式モデル。例: `mart.valid_orders` のモデル
* `rd` — 要件の文。例: 「金額はすべて正」
* `as` — 前提の並び。例: 前提なし -/
theorem successGoal_iff_runGoal (m : Model) (rd : ReqDef) (as : List AssumptionDef) :
    successGoal m rd as ↔ runGoal m as :=
  Iff.rfl

/-- **A goal of normal execution proved under some assumptions holds under more.**

**一部の前提のもとで証明した正常実行の目標は、前提を増やしても成り立つ。**

変数:
* `m` — 形式モデル。例: `mart.valid_orders` のモデル
* `as` — 証明が使った前提。例: 前提なし
* `bs` — それを含む前提の並び。例: 「金額は 64 ビットに収まる」 -/
theorem runGoal_mono {m : Model} {as bs : List AssumptionDef}
    (h : ∀ a ∈ as, a ∈ bs) (hg : runGoal m as) : runGoal m bs :=
  fun ctx db hadm => hg ctx db (hadm.mono h)

/-! ## Lemmas an author needs first -/

/-- 題名: 前提を明示していなければ、証明目標が対象にする入力は存在する（入力テーブルがすべて 0 行のデータベース）

**Without stated assumptions, the premises of a goal can hold**: the database in which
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

/-- The run of a closure with one table node. -/
theorem modelSem_single (ctx : Ctx) (m : Model) (P : NodeProgram Query)
    (hn : m.nodes = [(m.target, .table P)]) (db : Database) (t : Table) :
    modelSem ctx m db (.success t) ↔ nodeSem (srcSem (coreEnv ctx)) m.target P db (.success t) := by
  rw [modelSem_asTables ctx m [(m.target, P)] (by rw [hn]; rfl)]
  unfold dagSem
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
theorem postGoal_single (m : Model) (q : Query)
    (hn : m.nodes = [(m.target, .table (NodeProgram.table q))])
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

/-- The run of a closure with one table node, for every outcome. -/
theorem modelSem_single_outcome (ctx : Ctx) (m : Model) (P : NodeProgram Query)
    (hn : m.nodes = [(m.target, .table P)]) (db : Database) (o : Outcome Table) :
    modelSem ctx m db o ↔ nodeSem (srcSem (coreEnv ctx)) m.target P db o := by
  rw [modelSem_asTables ctx m [(m.target, P)] (by rw [hn]; rfl)]
  unfold dagSem
  constructor
  · rintro ⟨o', hrun, hout⟩
    cases hrun with
    | step hsem hrest =>
      cases hrest
      simp only [output, setTable, ite_true] at hout
      subst hout
      exact hsem
    | fail h => cases hout; exact h
    | diverge h => cases hout; exact h
  · intro hsem
    cases o with
    | success t => exact ⟨.success (setTable db m.target t), .step hsem (.nil _), by simp [output, setTable]⟩
    | failure => exact ⟨.failure, .fail hsem, rfl⟩
    | divergence => exact ⟨.divergence, .diverge hsem, rfl⟩

/-- **The goal of normal execution of a closure with one table node is a statement about
its query**: in every execution context, for every admissible input, the query has a
successful outcome and no other. `Flowtract.GoogleSql.srcSem_total` and `Query.row_total` show
this for a query whose filter and SELECT list cannot fail.

**依存閉包がテーブル 1 つだけのとき、正常実行の証明目標は、そのクエリについての命題である。** 対象が
閉包のただ 1 つのノードで、クエリ `q` による全件置換で作られるなら、証明目標は「どの実行時の文脈でも、
対象にするどの入力についても、クエリ `q` に成功する結果があり、失敗する結果も終わらない結果も無い」と
同じである。

変数:
* `m` — 形式モデル。例: ノードが `mart.valid_orders` 1 つのモデル
* `q` — そのノードのクエリ。例: `raw.orders` の 3 列を、条件に合う行について選ぶクエリ
* `as` — 前提の並び。例: 前提なし
* `ctx` — 実行時の文脈。例: 現在時刻 2026-12-14 09:00 (UTC)
* `db` — 対象にする入力のデータベース。例: `raw.orders` に 3 行 -/
theorem runGoal_single (m : Model) (q : Query)
    (hn : m.nodes = [(m.target, .table (NodeProgram.table q))]) (as : List AssumptionDef) :
    runGoal m as ↔
      ∀ (ctx : Ctx) (db : Database), Admissible m as db →
        (∃ t, srcSem (coreEnv ctx) q db (.success t)) ∧
          ∀ o, srcSem (coreEnv ctx) q db o → ∃ t, o = .success t := by
  have key : ∀ ctx db o, modelSem ctx m db o ↔ srcSem (coreEnv ctx) q db o := fun ctx db o => by
    simpa [nodeSem_table] using modelSem_single_outcome ctx m _ hn db o
  unfold runGoal TotalSuccess
  constructor
  · intro h ctx db hadm
    obtain ⟨⟨t, ht⟩, hall⟩ := h ctx db hadm
    exact ⟨⟨t, (key ctx db _).1 ht⟩, fun o ho => hall o ((key ctx db o).2 ho)⟩
  · intro h ctx db hadm
    obtain ⟨⟨t, ht⟩, hall⟩ := h ctx db hadm
    exact ⟨⟨t, (key ctx db _).2 ht⟩, fun o ho => hall o ((key ctx db o).1 ho)⟩

/-! ## A closure of several tables

The ordinary shape of a project — a staging table read by the final table — has more than one
node. The two theorems below turn the goals of a closure of any number of tables, each created from
one query, into statements about the queries, one after the other, so that a proof needs neither
the run of the closure (`Pipeline.RunDag`) nor the definition of the model. -/

/-- 意味: クエリで作るテーブルの並び `qs` を、依存の順に実行していくとき、どの成功した結果でも、最後に
対象のテーブル `target` の中身が性質 `Q` を満たすこと。1 つずつ、「そのクエリが返しうるどのテーブル `t`
についても、`t` を置いたデータベースで、残りについて同じことが言える」と述べる。 -/
def TablesPost (env : Env) (target : String) (Q : Table → Prop) :
    List (String × Query) → Database → Prop
  | [], db => ∀ t, db target = some t → Q t
  | (n, q) :: rest, db =>
    ∀ t, srcSem env q db (.success t) → TablesPost env target Q rest (setTable db n t)

/-- 意味: クエリで作るテーブルの並び `qs` を、依存の順に実行していくとき、どのクエリも必ず成功し
（成功する結果があり、ほかの結果が無い）、最後に対象のテーブル `target` があること。 -/
def TablesRun (env : Env) (target : String) : List (String × Query) → Database → Prop
  | [], db => ∃ t, db target = some t
  | (n, q) :: rest, db =>
    ((∃ t, srcSem env q db (.success t)) ∧ ∀ o, srcSem env q db o → ∃ t, o = .success t) ∧
      ∀ t, srcSem env q db (.success t) → TablesRun env target rest (setTable db n t)

theorem dagSem_tables_success (env : Env) (target : String) (Q : Table → Prop) :
    ∀ (qs : List (String × Query)) (db : Database),
      TablesPost env target Q qs db ↔
        ∀ t, dagSem (nodeSem (srcSem env)) (qs.map fun x => (x.1, NodeProgram.table x.2)) target db
          (.success t) → Q t
  | [], db => by
    constructor
    · rintro h t ⟨o', hrun, hout⟩
      cases hrun
      cases ht : db target with
      | none => simp [output, ht] at hout
      | some t' =>
        simp only [output, ht, Outcome.success.injEq] at hout
        subst hout
        exact h _ ht
    · intro h t ht
      exact h t ⟨.success db, .nil _, by simp [output, ht]⟩
  | (n, q) :: rest, db => by
    constructor
    · rintro h t ⟨o', hrun, hout⟩
      cases hrun with
      | step hsem hrest =>
        exact (dagSem_tables_success env target Q rest _).1 (h _ hsem) t ⟨_, hrest, hout⟩
      | fail _ => cases hout
      | diverge _ => cases hout
    · intro h t ht
      refine (dagSem_tables_success env target Q rest _).2 fun u hu => ?_
      obtain ⟨o', hrun, hout⟩ := hu
      exact h u ⟨o', .step ht hrun, hout⟩

theorem dagSem_tables_total (env : Env) (target : String) :
    ∀ (qs : List (String × Query)) (db : Database), TablesRun env target qs db →
      (∃ t, dagSem (nodeSem (srcSem env)) (qs.map fun x => (x.1, NodeProgram.table x.2)) target db
        (.success t)) ∧
      ∀ o, dagSem (nodeSem (srcSem env)) (qs.map fun x => (x.1, NodeProgram.table x.2)) target db o →
        ∃ t, o = .success t
  | [], db, ⟨t, ht⟩ => by
    refine ⟨⟨t, .success db, .nil _, by simp [output, ht]⟩, ?_⟩
    rintro o ⟨o', hrun, hout⟩
    cases hrun
    exact ⟨t, by simpa [output, ht] using hout.symm⟩
  | (n, q) :: rest, db, ⟨⟨⟨t, ht⟩, hall⟩, hrest⟩ => by
    constructor
    · obtain ⟨u, o', hrun, hout⟩ := (dagSem_tables_total env target rest _ (hrest t ht)).1
      exact ⟨u, o', .step ht hrun, hout⟩
    · rintro o ⟨o', hrun, hout⟩
      cases hrun with
      | step hsem hr => exact (dagSem_tables_total env target rest _ (hrest _ hsem)).2 o ⟨_, hr, hout⟩
      | fail h => obtain ⟨_, h⟩ := hall _ h; cases h
      | diverge h => obtain ⟨_, h⟩ := hall _ h; cases h

/-- **The goal of a closure of several tables is a statement about its queries, one after the
other.** `qs` is the list of the nodes with their queries, in the order of the model; `hn` is `rfl`
when they are copied from it. After `refine (postGoal_tables _ qs rfl _ _).2 ?_`, `intro ctx db hadm`,
`simp only [qs, TablesPost]` and `intro t₁ h₁ t₂ h₂ …`, `hₖ` says that query `k` returned `tₖ` on the
database that holds the tables before it, and the last premise (`setTable … target = some t`) is
solved by `simp [setTable]`.

**依存閉包がいくつかのテーブルからなるとき、事後条件の証明目標は、そのクエリを順に実行したときについての
命題である。** ノードがどれも 1 つのクエリによる全件置換で作られるなら、証明目標は「対象にするどの入力でも、
クエリが順に返しうるどのテーブルの列についても、最後に得られる対象のテーブルが要件の文の条件を満たす」と
同じである。

変数:
* `m` — 形式モデル。例: ノードが `staging.stg_orders` と `mart.valid_orders` の 2 つのモデル
* `qs` — ノードの名前とクエリの並び（依存の順）
* `rd` — 要件の文。例: 「金額はすべて正」
* `as` — 前提の並び。例: 前提なし
* `ctx` — 実行時の文脈。例: 現在時刻 2026-12-14 09:00 (UTC)
* `db` — 対象にする入力のデータベース。例: `raw.orders` に 3 行 -/
theorem postGoal_tables (m : Model) (qs : List (String × Query))
    (hn : m.nodes = qs.map fun x => (x.1, .table (NodeProgram.table x.2)))
    (rd : ReqDef) (as : List AssumptionDef) :
    postGoal m rd as ↔
      ∀ (ctx : Ctx) (db : Database), Admissible m as db →
        TablesPost (coreEnv ctx) m.target (rd.post db) qs db := by
  have hm : ∀ ctx, modelSem ctx m = dagSem (nodeSem (srcSem (coreEnv ctx)))
      (qs.map fun x => (x.1, NodeProgram.table x.2)) m.target := fun ctx =>
    modelSem_asTables ctx m _ (by rw [hn]; simp [asTables])
  unfold postGoal PartialCorrect
  constructor
  · intro h ctx db hadm
    refine (dagSem_tables_success _ _ _ qs db).2 fun t ht => h ctx db t hadm ?_
    rw [hm]; exact ht
  · intro h ctx db t hadm hrun
    rw [hm] at hrun
    exact (dagSem_tables_success _ _ _ qs db).1 (h ctx db hadm) t hrun

/-- **Normal execution of a closure of several tables, query by query**: when every query, on the
database that holds the tables before it, has a successful outcome and no other
(`Flowtract.GoogleSql.srcSem_total` and `Query.row_total` show that), the pipeline runs normally.
What the rows of an upstream table are like comes from `Flowtract.GoogleSql.srcSem_mem`.

**依存閉包がいくつかのテーブルからなるとき、どのクエリも、それより前のテーブルを置いたデータベースで必ず
成功するなら、パイプラインは正常に終わる。**

変数:
* `m` — 形式モデル。例: ノードが `staging.stg_orders` と `mart.valid_orders` の 2 つのモデル
* `qs` — ノードの名前とクエリの並び（依存の順）
* `as` — 前提の並び。例: 前提なし
* `ctx` — 実行時の文脈。例: 現在時刻 2026-12-14 09:00 (UTC)
* `db` — 対象にする入力のデータベース。例: `raw.orders` に 3 行 -/
theorem runGoal_tables (m : Model) (qs : List (String × Query))
    (hn : m.nodes = qs.map fun x => (x.1, .table (NodeProgram.table x.2))) (as : List AssumptionDef)
    (h : ∀ (ctx : Ctx) (db : Database), Admissible m as db → TablesRun (coreEnv ctx) m.target qs db) :
    runGoal m as := by
  intro ctx db hadm
  rw [modelSem_asTables ctx m (qs.map fun x => (x.1, NodeProgram.table x.2)) (by rw [hn]; simp [asTables])]
  exact dagSem_tables_total _ _ qs db (h ctx db hadm)

/-! ## What the goals are called in a reading -/

reading_noun modelWords : "形式モデル" note "コンパイル済み SQL から作ったモデル。対象のテーブルまたは論理ビューの名前、外部入力テーブルの宣言、依存閉包の各ノード（テーブルか論理ビューか、形式モデルでのクエリ）を含む。" := Model
/-- Display only: stands for the formal model of the pipeline a catalog page is about. A catalog is made
from the specification, without the compiled artifacts the model is generated from, so the goal of
normal execution of a requirement system is read with this constant in the place of the model. No
definition, goal or proof uses it; its value is a placeholder that is never shown and says nothing about
any pipeline.

意味: カタログの 1 つの要件体系が扱うパイプラインの形式モデル。表示のためだけの定数で、どの証明目標にも現れない。 -/
def pipelineModel : Model := ⟨"", [], []⟩

reading_noun pipelineModelWords : "このパイプラインの形式モデル" note "最終テーブルのコンパイル済み SQL と、それが読む上流の SQL から、検証のたびに作る形式モデル。" := pipelineModel
-- what the goal of normal execution is made of: a project reads its definition without `Flowtract.Words`
reading_phrase vcContractMk {I S : Type} (a : I → Prop) (p : I → S → Prop) (b : Bool) :
    "入力の条件：{a}、事後条件：{p}、成功まで求めるかどうか：{b}からなる契約" := Contract.mk a p b
reading_phrase vdTotalSuccess {I S : Type} (run : Semantics I S) (c : Contract I S) : "{run}は、{c}のもとで必ず成功する"
  note "前提を満たすどの入力にも成功する結果が少なくとも 1 つあり、失敗する結果も停止しない結果も許されないこと。" := TotalSuccess run c
reading_phrase vvModelSem (ctx : Ctx) (m : Model) : "{ctx}のもとで{m}の実行に許される結果"
  note "入力データごとに、対象について許される実行結果（成功して得られるテーブル、失敗、停止しない実行）を定める。テーブルのノードは実行したときの評価結果を保持し、論理ビューはそれを読むノードがその時点で評価する。" := modelSem ctx m
reading_phrase conformWords (m : Model) (db : Database) : "{db}には、{m}の入力テーブルがすべて宣言どおりにある"
  note "宣言されたどの入力テーブルも存在し、どの行も、宣言された型の値を持つ。NULL は許すが、REQUIRED と宣言された列の値は NULL でない。" := inputsConform m db
reading_phrase inputRowWords (t : Schema.Table) (r : Row) : "{r}は、{t}の宣言に合う行である"
  note "値を扱う列（いまは INT64 と BOOL）の数だけ値があり、それぞれが宣言された型の値（NULL を含む）で、REQUIRED と宣言された列の値は NULL でない。" := InputRow t r
reading_phrase admissibleWords (m : Model) (as : List AssumptionDef) (db : Database) : "{db}は、{m}と{as}が定める入力の条件を満たす"
  note "宣言されたどの入力テーブルも存在して宣言に合い（どの行も宣言された型の値を持ち、REQUIRED の列は NULL でない）、並べた前提がどれも成り立つこと。" := Admissible m as db
reading_phrase admissibleFnWords (m : Model) (as : List AssumptionDef) : "{m}と{as}が定める入力の条件" := Admissible m as
reading_phrase runUnderWords (ctx : Ctx) (m : Model) (as : List AssumptionDef) : "{ctx}のもとで、入力テーブルの宣言と{as}を満たすどの入力でも、{m}の実行は必ず成功する"
  note "成功する結果があり、失敗する結果も、結果の得られない実行も無い。" := TotalSuccess (modelSem ctx m) ⟨Admissible m as, fun _ _ => True, true⟩
reading_names runGoal : as => "前提の一覧"
reading_names postGoal : rd => "要件の文", as => "前提の一覧"
reading_names successGoal : rd => "要件の文", as => "前提の一覧"
reading_names satGoal : as => "前提の一覧"
reading_names Admissible : as => "前提の一覧", db => "入力データ", a => "前提"
reading_phrase postGoalWords (m : Model) (rd : ReqDef) (as : List AssumptionDef) : "入力テーブルの宣言に合い前提{as}を満たすどの入力でも、どの SQL の実行環境でも、{m}の実行が成功したときの出力は、{rd}の条件を満たす"
  note "対象は、宣言された入力テーブルがどれも存在して宣言に合い（どの行も宣言された型の値を持ち、REQUIRED の列は NULL でない）、並べた前提がどれも成り立つ入力。許されるどの実行も対象にする。実行が成功することは述べない。" := postGoal m rd as
reading_phrase postGoalAlone (m : Model) (rd : ReqDef) : "入力テーブルの宣言に合うどの入力でも、どの SQL の実行環境でも、{m}の実行が成功したときの出力は、{rd}の条件を満たす（ほかの前提は置かない）"
  note "対象は、宣言された入力テーブルがどれも存在して宣言に合う（どの行も宣言された型の値を持ち、REQUIRED の列は NULL でない）入力。許されるどの実行も対象にする。実行が成功することは述べない。" := postGoal m rd []
reading_phrase successGoalWords (m : Model) (rd : ReqDef) (as : List AssumptionDef) : "入力テーブルの宣言に合い前提{as}を満たすどの入力でも、どの SQL の実行環境でも、{m}の実行は成功する（{rd}の条件は問わない）"
  note "対象は、宣言された入力テーブルがどれも存在して宣言に合い（どの行も宣言された型の値を持ち、REQUIRED の列は NULL でない）、並べた前提がどれも成り立つ入力。成功する実行が少なくとも 1 つあり、許されるどの実行も成功すること。要件の文の条件は問わない。" := successGoal m rd as
reading_phrase successGoalAlone (m : Model) (rd : ReqDef) : "入力テーブルの宣言に合うどの入力でも、どの SQL の実行環境でも、{m}の実行は成功する（ほかの前提は置かず、{rd}の条件は問わない）"
  note "対象は、宣言された入力テーブルがどれも存在して宣言に合う（どの行も宣言された型の値を持ち、REQUIRED の列は NULL でない）入力。成功する実行が少なくとも 1 つあり、許されるどの実行も成功すること。要件の文の条件は問わない。" := successGoal m rd []
reading_phrase runGoalWords (m : Model) (as : List AssumptionDef) : "入力テーブルの宣言に合い前提{as}を満たすどの入力でも、どの SQL の実行環境でも、{m}の実行は正常に終わる"
  note "対象は、宣言された入力テーブルがどれも存在して宣言に合い（どの行も宣言された型の値を持ち、REQUIRED の列は NULL でない）、並べた前提がどれも成り立つ入力。成功する実行が少なくとも 1 つあり、許されるどの実行も成功すること。" := runGoal m as
reading_phrase runGoalAlone (m : Model) : "入力テーブルの宣言に合うどの入力でも、どの SQL の実行環境でも、{m}の実行は正常に終わる（ほかの前提は置かない）"
  note "対象は、宣言された入力テーブルがどれも存在して宣言に合う（どの行も宣言された型の値を持ち、REQUIRED の列は NULL でない）入力。成功する実行が少なくとも 1 つあり、許されるどの実行も成功すること。" := runGoal m []
reading_phrase satGoalAlone (m : Model) : "{m}の入力テーブルの宣言を満たす入力がある" := satGoal m []
reading_phrase satGoalWords (m : Model) (as : List AssumptionDef) : "{m}の入力テーブルの宣言と前提{as}を、同時に満たす入力がある"
  note "前提どうしが矛盾していないことの確認。" := satGoal m as

end Flowtract.Verify
