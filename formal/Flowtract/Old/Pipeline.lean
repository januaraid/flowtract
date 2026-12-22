import Flowtract.GoogleSql.Lowering
import Flowtract.GoogleSql.Exact
import Flowtract.Identity

/-!
# Flowtract.Old.Pipeline — pipeline semantics of a dependency closure

* `nodeSem`: the table of one node after the run. A full-refresh node (`table`, `view`)
  is replaced by the result of its query. An incremental node is created from its creation
  query when its table does not exist yet. When the table exists, the permitted outcomes
  are those of **every run the project's code allows**: the incremental run (the declared
  update method — `UpdateMethod`: append, merge by key — applied to the state before the
  run and the result of the incremental query, which may read that state) and, unless the
  project declares that the table is never rebuilt (`FullRefresh.never`), the full refresh
  (the creation query again). Whether a particular run is a full refresh is not an input:
  a proposition proved for the node holds whichever of the permitted runs happens. The
  state before the run is part of the input database.
* `RunDag`: composed semantics of a checked closure in topological order. Each node
  reads the current database and replaces the table under its own name by its state after
  the run. A failing or diverging node aborts the run; no partial write is observable
  (atomic writes are required by the execution configuration).
* `pipelineNodes`: closure (node name, digest of the compiled definition) mapped to
  resolved node definitions by a trusted resolver (GoogleSQL resolution of compiled SQL;
  external obligation).
* `Runs`, `invariant_after_runs`: what a property "after every run" needs: the initial
  case and the preservation step, both, each for every run the code allows.
* `runDag_lower` / `dagLowering_sound`: per-node lowering preserves the composed semantics.
* `runDag_mono` / `dagSem_mono`: node-level conformance lifts to the pipeline.

## DAG exactness
The exact fragment contains full-refresh nodes only (`tables nodes`); nothing is stated
here about the determinism of an incremental update.
`exactDag g cat nodes` checks that every node is in the exact fragment with respect to
the schemas available at that point (`cat`: schemas of the input tables from the catalog,
extended by each node's output schema). For databases conforming to `cat`:
* the run is total (`exactDag_run`) and its result is unique **up to row order of every
  table** (`exactDag_det`, using permutation invariance `stepExact_perm`).
-/

namespace Flowtract.Old.Pipeline

open Flowtract Flowtract.GoogleSql

def setTable (db : Database) (n : String) (t : Table) : Database :=
  fun x => if x = n then some t else db x

/-! ## Update of a table: the state before the run, the update method, the state after

The input database of a run holds two kinds of tables, told apart by their names: under
the name of a declared source an ordinary input table, and under the name of a pipeline
node the **state of that node's table before the run** (`none`: the table does not exist;
`some []`: it exists and is empty). That the two sets of names are disjoint is checked on
the dependency graph (`Dependency.checkClosure`). The state after the run is the result of
the run and a different value, although it carries the same table name.

This is the formal model. The update method, the keys and the queries are read from real
Dataform / dbt artifacts by the rules of `Flowtract.Adapter` (the operation `read`, since
E1). The product does not translate or verify a closure with an incremental node: `translate`
and `verify` refuse it (`Flowtract.Translate`), so no run of the product reaches the model of
an incremental update. -/

/-- 意味: パイプラインのノードのテーブルの、実行前（更新前）の状態。「なし」はテーブルがまだ
存在しないこと、「あり」はテーブルが存在することで、中身が 0 行でも「あり」である。この 2 つは
別の状態として区別する。

例: 初回の実行の前の `mart.sales` は「なし」。一度作られたが 1 行も入っていない `mart.sales` は
「あり（0 行）」。 -/
abbrev PreState := Option Table

/-- 意味: 入力のデータベース `db` のうち、名前 `n` のテーブルの更新前の状態だけを `pre` に
差し替えたもの。ほかのテーブルは変えない。

例: `withPre db "mart.sales" none` は、`mart.sales` がまだ存在しない入力。 -/
def withPre (db : Database) (n : String) (pre : PreState) : Database :=
  fun x => if x = n then pre else db x

/-- 意味: 入力のデータベース `db` から、名前 `n` のテーブルを「存在しない」にしたもの。作成の
クエリには、自分のテーブルの更新前の状態を見せないために使う。

例: `dropTable db "mart.sales"` では、`mart.sales` を読もうとすると「テーブルが無い」になる。 -/
def dropTable (db : Database) (n : String) : Database := withPre db n none

/-- How the result of the incremental query is applied to the existing table. Declared
data read from the compiled artifact and the run settings; never inferred.

意味: 増分更新のノードで、増分クエリの結果を、既にあるテーブル（更新前の状態）にどう適用
するかという、宣言された更新方式。コンパイル成果物と実行設定に書かれたものをそのまま持ち、
推測で決めない。

例: `uniqueKey` の無い Dataform の増分テーブルは「追加」。 -/
inductive UpdateMethod where
  /-- `INSERT` of the query result into the existing rows (bag union). dbt (BigQuery):
  strategy `merge` without `unique_key` (a `MERGE … ON FALSE` that only inserts). Dataform:
  no `uniqueKey` (`INSERT INTO`).

  意味: 追加。増分クエリの結果の行を、既にある行にそのまま足す（多重集合の和）。重複は調べない。
  dbt（BigQuery）では `unique_key` の無い `merge`、Dataform では `uniqueKey` の無い増分テーブルに
  当たる。

  例: 既に 2 行あるテーブルに、結果 1 行を追加して 3 行にする。 -/
  | append
  /-- `MERGE` on equality of the key columns (positions in the table's columns): update of
  the matched rows with all columns of the source row, insert of the unmatched source rows.
  dbt (BigQuery): `merge` with `unique_key`, without `merge_update_columns`,
  `merge_exclude_columns`, `incremental_predicates`, with `on_schema_change: ignore` and
  plain `=` on the keys. Dataform: `uniqueKey` without `updatePartitionFilter` and
  `incrementalPredicates`, `onSchemaChange: IGNORE`.

  意味: キーによる更新と追加（MERGE）。`keys` はキーの列の位置。既にある行のうち、キーが
  結果の行と一致するものは、その結果の行に置き換える。どの既にある行とも一致しない結果の行は
  追加する。キーに NULL を含む行は何とも一致しない。既にある 1 行に 2 行以上の結果の行が一致
  すれば、実行時エラーである。dbt（BigQuery）では `unique_key` つきの `merge`（更新列の限定・
  述語なし）、Dataform では `uniqueKey` つきの増分テーブル（絞り込みなし）に当たる。

  例: 列 0 をキーとして、注文 2 の行を新しい内容に置き換え、注文 3 の行を追加する。 -/
  | mergeByKey (keys : List Nat)
  /-- Every other update method, with the name the artifact gives it. No meaning is
  formalized for it and it is rejected as unsupported: partition replacement
  (`insert_overwrite`, static, dynamic or by copy), `microbatch`, `delete+insert`, a merge
  with extra predicates, with a subset of update columns or with NULL-matching keys, any
  handling of schema changes. The statements these generate are scripts or several jobs
  whose atomicity and whose behaviour in the managed services could not be confirmed from
  official sources.

  意味: 上のどれでもない更新方式。成果物に書かれている方式の名前をそのまま持つ。意味を
  定めておらず、検査では必ず「対応範囲外」として退ける。パーティションの置換、microbatch、
  delete+insert、述語つき・更新列を限定した・NULL を一致とみなす MERGE、スキーマ変更の扱いが
  これに当たる。これらは生成される文が複数の文やジョブになり、不可分性や実際の挙動を公式の
  資料で確かめられていない。

  例: dbt の `insert_overwrite`。 -/
  | other (name : String)
  deriving DecidableEq, Repr

/-- Whether the project's code allows the table of an incremental node to be rebuilt by a
full refresh. Declared data read from the compiled artifact; never a setting of one run.

意味: 増分更新のノードのテーブルを、全件更新（作成のクエリによる作り直し）で作り直すことを、
プロジェクトのコードが許しているかどうかの宣言。コンパイル成果物に書かれた宣言であり、1 回の
実行の指定ではない。ある実行が全件更新かどうかは、入力に含めない: 許されている実行のすべてを
検証の対象にする。

例: Dataform の `protected: true`、dbt の `full_refresh: false` を宣言したノードは「作り直さない」。
宣言の無いノードは「許される」。 -/
inductive FullRefresh where
  /-- A full refresh may be requested for any run (dbt `--full-refresh`, Dataform
  `--full-refresh`): both the full refresh and the incremental run are permitted runs of an
  existing table, and both are verified.

  意味: 全件更新が許される。どの実行でも、全件更新を指定できる。テーブルが既にあるときの実行は、
  全件更新（作成のクエリ）にも増分実行にもなりうるので、両方を検証の対象にする。 -/
  | allowed
  /-- The project declares that the table is never rebuilt (Dataform `protected: true`,
  dbt `full_refresh: false`): a run on an existing table is always the incremental run.
  The table is still created by the creation query when it does not exist.

  意味: 作り直さない。プロジェクトが、このテーブルを全件更新で作り直さないと宣言している。
  テーブルが既にあるときの実行は、必ず増分実行である。テーブルがまだ無いときは、この宣言が
  あっても、作成のクエリでテーブルを作る。 -/
  | never
  deriving DecidableEq, Repr

/-- 意味: 増分更新のノードの、増分実行のための宣言。増分クエリ、更新方式、全件更新を許すか
どうかの宣言からなる。

例: 増分クエリ `SELECT … FROM stg.orders WHERE …`、方式は「追加」、全件更新は許される。 -/
structure Incremental (α : Type) where
  /-- 意味: 増分実行で評価するクエリ。通常の入力、上流の結果に加えて、自分のテーブルの更新前の
  状態を読める。例: `SELECT … FROM stg.orders WHERE day > (SELECT MAX(day) FROM mart.sales)`。 -/
  query : α
  /-- 意味: 増分クエリの結果を更新前の状態に適用する方式。 -/
  method : UpdateMethod
  /-- Whether the project's code allows a full refresh of this node (`FullRefresh`). It is
  a declaration of the project, not a setting of the run under verification: no run
  setting removes the full refresh or the incremental run from what is verified. When a
  full refresh is in fact made is an operational matter outside Flowtract.

  意味: このノードの全件更新（作り直し）を、プロジェクトのコードが許しているかどうかの宣言。
  検証する実行についての指定ではない: 実行時の指定によって、全件更新か増分実行のどちらかが
  検証の対象から外れることは無い。実際にいつ全件更新を行うかは運用の判断で、Flowtract は
  扱わない。例: 宣言が無ければ「許される」。 -/
  fullRefresh : FullRefresh
  /-- The query of the explicit full refresh, where the compiled artifacts give one of its
  own; `none`: the full refresh runs the creation query. Dataform rebuilds with the creation
  query (`query`), so its nodes have `none`. dbt renders the model once more under the
  full-refresh flag (`flags.FULL_REFRESH`, `should_full_refresh()`): the compile result of
  the explicit full refresh can hold another query than the one of the first creation.
  Like the creation query it is evaluated without the node's own table. It has no effect
  when the project declares that the table is never rebuilt.

  意味: 明示的な全件更新のときに評価するクエリ。成果物が、作成のクエリとは別に、全件更新のための
  クエリを持つときだけ「あり」。「なし」は、全件更新が作成のクエリを評価することを表す。Dataform は
  全件更新でも作成のクエリ（`query`）を使うので「なし」。dbt は、全件更新の指定のもとでモデルを
  もう一度展開するので（`flags.FULL_REFRESH`）、明示的な全件更新のコンパイル結果のクエリが、初回の
  作成のクエリと違うことがある。作成のクエリと同じく、自分のテーブルを見せない入力で評価する。
  プロジェクトが「作り直さない」と宣言しているときは、使われない。
  例: 作成のクエリは全期間を読み、全件更新のクエリは直近 3 年だけを読むモデル。 -/
  refresh : Option α := none
  deriving DecidableEq

/-- The resolved definition of one node: the query that creates its table and, for an
incremental node, the declaration of the incremental run.

意味: ノード 1 つの解決済みの定義。テーブルを作るクエリ（作成のクエリ）と、増分更新のノード
なら増分実行のための宣言からなる。table・view のノードには増分の宣言が無く、実行のたびに
作成のクエリの結果でテーブル全体を置き換える。増分更新のノードでは、作成のクエリは初回の
作成（テーブルがまだ無いとき）と全件更新のときに使う。増分更新のノードの検証は、作成の
クエリと増分クエリの両方を対象にする: どちらか一方だけでは、ノードの定義にならない。
Dataform は両方のクエリをコンパイル結果に持つ。dbt のコンパイル済み SQL は、対象のテーブルの
有無によってどちらか一方になる。

例: 作成のクエリ `SELECT … FROM stg.orders`、増分クエリ
`SELECT … FROM stg.orders WHERE day > (SELECT MAX(day) FROM mart.sales)`、方式「追加」。 -/
structure NodeProgram (α : Type) where
  /-- 意味: テーブルを作るクエリ。table・view ではこれが唯一のクエリ。増分更新のノードでは、
  初回の作成と全件更新のときに使う。自分のテーブルの更新前の状態は読まない。 -/
  create : α
  /-- 意味: 増分実行のための宣言。table・view のノードでは「なし」。 -/
  incremental : Option (Incremental α)
  deriving DecidableEq

/-- 意味: 全件置換のノード（table・view）の定義。クエリが 1 つで、増分の宣言が無い。

例: `NodeProgram.table (SELECT … FROM stg.orders)`。 -/
def NodeProgram.table {α : Type} (q : α) : NodeProgram α := ⟨q, none⟩

/-- 意味: ノードの定義に含まれるクエリの一覧。作成のクエリと、あれば増分クエリ、あれば全件更新の
クエリ。

例: 増分更新のノードなら 2 つ（全件更新のクエリを別に持てば 3 つ）、table のノードなら 1 つ。 -/
def NodeProgram.queries {α : Type} (P : NodeProgram α) : List α :=
  P.create :: (match P.incremental with
    | none => []
    | some inc => inc.query :: inc.refresh.toList)

/-- The query a full refresh of the node evaluates: the full-refresh query of its own if
the node has one, else the creation query.

意味: 全件更新のときに評価するクエリ。増分実行のための宣言が全件更新のクエリを持てばそれ、
持たなければ作成のクエリ。

例: Dataform の増分テーブルでは、作成のクエリ。 -/
def NodeProgram.refreshQuery {α : Type} (P : NodeProgram α) (inc : Incremental α) : α :=
  inc.refresh.getD P.create

/-- 意味: ノードの更新方式に意味が定められていないとき、成果物に書かれているその方式の名前。
増分の宣言が無いノードと、方式が「追加」「キーによる更新と追加」のノードでは「なし」。

例: 方式が `insert_overwrite`（その他）のノードでは `insert_overwrite`。 -/
def NodeProgram.unsupportedMethod {α : Type} (P : NodeProgram α) : Option String :=
  match P.incremental with
  | none => none
  | some inc =>
    match inc.method with
    | .other name => some name
    | _ => none

/-- 意味: ノードの更新方式に意味が定められているかどうか。増分の宣言が無いノードと、方式が
「追加」「キーによる更新と追加」のノードは true。方式が「その他」なら false。

例: 方式が `insert_overwrite`（その他）のノードは false。 -/
def NodeProgram.methodSupported {α : Type} (P : NodeProgram α) : Bool :=
  P.unsupportedMethod.isNone

/-- 意味: 既にある行 `t` と結果の行 `s` が、キーの列で一致するかどうか。キーの列すべてについて、
両方の値が NULL でなく、等しいときだけ true（SQL の `=` と同じく、NULL は何とも一致しない）。

例: キーが列 0 で、`t` の列 0 が 2、`s` の列 0 が 2 なら true。どちらかが NULL なら false。 -/
def matchesKey (keys : List Nat) (t s : Row) : Bool :=
  keys.all fun k =>
    match t[k]?, s[k]? with
    | some (some a), some (some b) => a == b
    | _, _ => false

/-- 意味: キーによる更新と追加が実行時エラーになる場合かどうか。既にある行のどれか 1 つに、
結果の行が 2 行以上一致するなら true（BigQuery の MERGE は、対象の 1 行にソースの複数の行が
一致すると失敗する）。

例: 結果に注文 2 の行が 2 行あり、テーブルに注文 2 の行が既にあるなら true。 -/
def mergeConflict (keys : List Nat) (pre src : Table) : Bool :=
  pre.any fun t => decide (1 < src.countP (matchesKey keys t))

/-- 意味: キーによる更新と追加の結果の行。既にある行は、キーが一致する結果の行があればその行に
置き換え、無ければそのまま残す。どの既にある行とも一致しない結果の行を、その後ろに足す。
実行時エラーにならない場合（`mergeConflict` が false）の結果である。

例: テーブルが注文 1・2、結果が注文 2（新しい内容）・3 なら、注文 1、注文 2（新しい内容）、
注文 3。 -/
def mergeRows (keys : List Nat) (pre src : Table) : Table :=
  pre.map (fun t => (src.find? (matchesKey keys t)).getD t) ++
    src.filter (fun s => !pre.any (fun t => matchesKey keys t s))

/-- The outcomes of applying the update method to the state before the run `pre` and the
result `q` of the incremental query.

意味: 更新前の状態 `pre` に、増分クエリの結果 `q` を、更新方式に従って適用したときに許される
結果。「追加」は必ず成功し、最終状態は `pre` と `q` を合わせた行（順序は問わない）。「キーに
よる更新と追加」は、既にある 1 行に結果の 2 行以上が一致すれば失敗、そうでなければ成功で、
最終状態は `mergeRows` の行（順序は問わない）。「その他」には意味を定めず、どの結果も許される
ものとして扱う（検査では必ず対応範囲外として退ける）。

例: 「追加」で `pre` が 2 行、`q` が 1 行なら、その 3 行からなるテーブルでの成功。 -/
def Updated : UpdateMethod → Table → Table → Outcome Table → Prop
  | .append, pre, q, o => ∃ t, o = .success t ∧ List.Perm (pre ++ q) t
  | .mergeByKey keys, pre, q, o =>
    if mergeConflict keys pre q then o = .failure
    else ∃ t, o = .success t ∧ List.Perm (mergeRows keys pre q) t
  | .other _, _, _, _ => True

/-- 意味: 増分実行 1 回の結果。増分クエリの許される結果 `run` が成功ならその結果に更新方式を
適用し、失敗または終わらないなら、そのまま失敗または終わらない（テーブルは変わらない）。

例: 増分クエリが 1 行を返して成功し、方式が「追加」なら、更新前の行にその 1 行を足したテーブル。 -/
inductive UpdateRun (run : Outcome Table → Prop) (m : UpdateMethod) (pre : Table) :
    Outcome Table → Prop
  | applied {q : Table} {o : Outcome Table} :
      run (.success q) → Updated m pre q o → UpdateRun run m pre o
  | fail : run .failure → UpdateRun run m pre .failure
  | diverge : run .divergence → UpdateRun run m pre .divergence

/-- The table of one node after the run, as permitted outcomes: the outcomes of every run
the project's code allows on the given state before the run.

意味: ノード 1 つの実行の意味。入力のデータベース（通常の入力、上流の結果、このノードの
テーブルの更新前の状態を含む）に対して、実行後のこのノードのテーブル（最終状態）として
許される結果を定める。許される結果は、プロジェクトのコードが許す実行のすべての結果である。

* table・view（増分の宣言が無い）: 作成のクエリの結果そのもの（全件置換）。
* 増分更新のノードで、テーブルがまだ無い（更新前の状態が「なし」）: 作成のクエリの結果
  そのもの（初回の作成）。作成のクエリには自分のテーブルを見せない。ノードが全件更新のクエリを
  別に持ち、全件更新が許されているときは、全件更新のクエリの結果も許される（全件更新の指定を
  付けた実行は、テーブルがまだ無くても、全件更新のクエリを評価する）。
* 増分更新のノードで、テーブルがある: 次の実行のどちらの結果も許される。
  (1) 増分実行 — 増分クエリを、更新前の状態を含む入力で評価し、その結果を更新方式に従って
  更新前の状態に適用したもの。(2) 全件更新 — 全件更新のクエリ（`NodeProgram.refreshQuery`:
  ノードが全件更新のクエリを別に持てばそれ、持たなければ作成のクエリ）を、自分のテーブルを
  見せない入力で評価した結果そのもの。ただし、プロジェクトがこのテーブルを作り直さないと宣言
  している（`FullRefresh.never`）ときは、(1) だけである。

ある実行が全件更新かどうかは、入力に含めない。したがって、このノードについて証明された
命題は、許される実行のどれが行われても成り立ち、実行時の指定によって、作成のクエリか
増分クエリの一方が検証の対象から外れることは無い。

例: `mart.sales` が既に 2 行あり、増分クエリの結果が 1 行、方式が「追加」、全件更新は許される
なら、3 行の最終状態（増分実行）と、作成のクエリの結果（全件更新）の両方が許される。
`mart.sales` がまだ無ければ、最終状態は作成のクエリの結果。 -/
def nodeSem {α : Type} (sem : α → Semantics Database Table) (n : String) (P : NodeProgram α) :
    Semantics Database Table :=
  fun db o =>
    match P.incremental with
    | none => sem P.create db o
    | some inc =>
      match db n with
      | none =>
        sem P.create (dropTable db n) o ∨
          (inc.fullRefresh = .allowed ∧ sem (P.refreshQuery inc) (dropTable db n) o)
      | some pre =>
        (inc.fullRefresh = .allowed ∧ sem (P.refreshQuery inc) (dropTable db n) o) ∨
          UpdateRun (sem inc.query db) inc.method pre o

/-- A full-refresh node means its query. -/
theorem nodeSem_table {α : Type} (sem : α → Semantics Database Table) (n : String) (q : α) :
    nodeSem sem n (.table q) = sem q := rfl

theorem dropTable_withPre (db : Database) (n : String) (pre : PreState) :
    dropTable (withPre db n pre) n = dropTable db n := by
  funext x
  by_cases hx : x = n <;> simp [dropTable, withPre, hx]

theorem withPre_self (db : Database) (n : String) : withPre db n (db n) = db := by
  funext x
  by_cases hx : x = n <;> simp [withPre, hx]

/-- 題名: 増分更新のノードは、テーブルが無いとき、作成のクエリの結果か、全件更新が許されていれば全件更新のクエリの結果を出す

**テーブルがまだ無い増分更新のノードで許される結果は、作成のクエリの結果と、全件更新が
許されているなら全件更新のクエリの結果の、どちらかであり、それに限る。** どちらのクエリも、自分の
テーブルを「存在しない」とした入力で評価される。全件更新の指定を付けた実行は、テーブルがまだ
無くても全件更新のクエリを評価するので、全件更新のクエリを別に持つノードでは、初回の作成に
ついても、両方のクエリについて命題が成り立たなければ証明できない。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — ノードの名前。例: `mart.sales`
* `P` — ノードの解決済みの定義。例: 作成のクエリと増分クエリと全件更新のクエリを持つ定義
* `inc` — そのノードの増分実行のための宣言。例: 方式「追加」、全件更新は許される
* `db` — 入力のデータベース（更新前の状態を含む）。例: `mart.sales` がまだ無い入力
* `o` — このノードのテーブルについての結果。例: 3 行のテーブルでの成功 -/
theorem nodeSem_absent {α : Type} (sem : α → Semantics Database Table) (n : String)
    (P : NodeProgram α) (inc : Incremental α) (hi : P.incremental = some inc) (db : Database)
    (hc : db n = none) (o : Outcome Table) :
    nodeSem sem n P db o ↔
      sem P.create (dropTable db n) o ∨
        (inc.fullRefresh = .allowed ∧ sem (P.refreshQuery inc) (dropTable db n) o) := by
  unfold nodeSem
  simp [hi, hc]

/-- 題名: 全件更新のクエリを別に持たない増分更新のノードは、テーブルが無いとき、作成のクエリの結果を出す

**全件更新のクエリを別に持たない増分更新のノードの初回の作成（テーブルがまだ無い）では、
最終状態は作成のクエリの結果そのものである。** 作成のクエリは、自分のテーブルを「存在しない」と
した入力で評価される。全件更新を許すかどうかの宣言には依らない。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — ノードの名前。例: `mart.sales`
* `P` — ノードの解決済みの定義。例: 作成のクエリと増分クエリを持つ `mart.sales` の定義
* `inc` — そのノードの増分実行のための宣言。例: 方式「追加」の宣言
* `db` — 入力のデータベース（更新前の状態を含む）。例: `mart.sales` がまだ無い入力
* `o` — このノードのテーブルについての結果。例: 3 行のテーブルでの成功 -/
theorem nodeSem_creation {α : Type} (sem : α → Semantics Database Table) (n : String)
    (P : NodeProgram α) (inc : Incremental α) (hi : P.incremental = some inc)
    (hr : inc.refresh = none) (db : Database)
    (hc : db n = none) (o : Outcome Table) :
    nodeSem sem n P db o ↔ sem P.create (dropTable db n) o := by
  unfold nodeSem
  simp [hi, hc, NodeProgram.refreshQuery, hr]

/-- 題名: 増分更新のノードは、テーブルがあるとき、全件更新が許されていれば全件更新のクエリの結果か、増分クエリの結果を宣言された更新方式で既存のテーブルに適用した結果を出す

**テーブルが既にある増分更新のノードで許される結果は、増分実行の結果と、全件更新が
許されているなら全件更新の結果の、どちらかであり、それに限る。** 増分実行の結果は、増分
クエリ（更新前の状態を含む入力で評価する）の結果を、更新方式に従って更新前の状態に適用した
もの。全件更新の結果は、全件更新のクエリ（ノードが別に持てばそれ、持たなければ作成のクエリ。
自分のテーブルを「存在しない」とした入力で評価する）の結果そのもの。ある実行がどちらであるかは
入力に無いので、このノードについての命題は、両方について成り立たなければ証明できない。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — ノードの名前。例: `mart.sales`
* `P` — ノードの解決済みの定義。例: 作成のクエリと増分クエリを持つ `mart.sales` の定義
* `inc` — そのノードの増分実行のための宣言。例: 方式「追加」、全件更新は許される
* `db` — 入力のデータベース（更新前の状態を含む）。例: `mart.sales` に 2 行ある入力
* `pre` — このノードのテーブルの更新前の内容。例: その 2 行
* `o` — このノードのテーブルについての結果。例: 3 行のテーブルでの成功 -/
theorem nodeSem_existing {α : Type} (sem : α → Semantics Database Table) (n : String)
    (P : NodeProgram α) (inc : Incremental α) (hi : P.incremental = some inc) (db : Database)
    (pre : Table) (hn : db n = some pre) (o : Outcome Table) :
    nodeSem sem n P db o ↔
      (inc.fullRefresh = .allowed ∧ sem (P.refreshQuery inc) (dropTable db n) o) ∨
        UpdateRun (sem inc.query db) inc.method pre o := by
  unfold nodeSem
  simp [hi, hn]

/-- 題名: 全件更新が許されていない増分更新のノードは、テーブルがあるとき、増分クエリの結果を宣言された更新方式で既存のテーブルに適用した結果だけを出す

**プロジェクトが作り直さないと宣言した増分更新のノードでは、テーブルが既にあるときの
最終状態は、増分クエリの結果を、更新方式に従って更新前の状態に適用したものである。** 増分
クエリは、更新前の状態を含む入力で評価される。全件更新が許されているノードでは、増分実行の
結果は許される結果の一部であり（`nodeSem_existing`）、ほかに全件更新の結果がある。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — ノードの名前。例: `mart.sales`
* `P` — ノードの解決済みの定義。例: 作成のクエリと増分クエリを持つ `mart.sales` の定義
* `inc` — そのノードの増分実行のための宣言。例: 方式「追加」、作り直さない
* `db` — 入力のデータベース（更新前の状態を含む）。例: `mart.sales` に 2 行ある入力
* `pre` — このノードのテーブルの更新前の内容。例: その 2 行
* `o` — このノードのテーブルについての結果。例: 3 行のテーブルでの成功 -/
theorem nodeSem_incremental {α : Type} (sem : α → Semantics Database Table) (n : String)
    (P : NodeProgram α) (inc : Incremental α) (hi : P.incremental = some inc) (db : Database)
    (pre : Table) (hn : db n = some pre) (hf : inc.fullRefresh = .never) (o : Outcome Table) :
    nodeSem sem n P db o ↔ UpdateRun (sem inc.query db) inc.method pre o := by
  rw [nodeSem_existing sem n P inc hi db pre hn]
  simp [hf]

/-- 題名: 全件更新が許され、そのクエリを別に持たない増分更新のノードでは、テーブルを消してから実行して許される結果は、テーブルがあるときにも許される

**全件更新のクエリを別に持たないノードでは、全件更新の結果は、同じ入力から自分のテーブルを
取り除いた入力での、初回の作成の結果である。** 全件更新が許されていて、全件更新が作成のクエリを
評価する（`refresh` が「なし」）増分更新のノードでは、入力のデータベースからこのノードの
テーブルを「存在しない」にしたものに対して許される結果（初回の作成の結果）は、どれも、もとの
入力のデータベース（テーブルがあってもよい）に対しても許される結果である。

初回の作成と全件更新は、どちらも作成のクエリを、自分のテーブルを見せない入力で評価するので、
結果のテーブルは、ほかの入力から同じように決まる。違うのは入力のデータベースである: 初回の
作成ではテーブルが無く、全件更新ではテーブルがある。明示された前提と要件の条件は入力の
データベースについて述べるので、テーブルが無いことを前提にした証明は、全件更新には及ばない。
更新前の状態に触れる要件の条件は、全件更新では、テーブルがある入力について成り立たなければ
ならない。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — ノードの名前。例: `mart.sales`
* `P` — ノードの解決済みの定義。例: 作成のクエリと増分クエリを持つ `mart.sales` の定義
* `inc` — そのノードの増分実行のための宣言。例: 方式「追加」、全件更新は許される
* `db` — 入力のデータベース（更新前の状態を含む）。例: `mart.sales` に 2 行ある入力
* `o` — このノードのテーブルについての結果。例: 作成のクエリの結果の 3 行での成功 -/
theorem fullRefresh_is_creation {α : Type} (sem : α → Semantics Database Table) (n : String)
    (P : NodeProgram α) (inc : Incremental α) (hi : P.incremental = some inc)
    (hf : inc.fullRefresh = .allowed) (hr : inc.refresh = none) (db : Database)
    (o : Outcome Table)
    (h : nodeSem sem n P (dropTable db n) o) : nodeSem sem n P db o := by
  have hd : dropTable (dropTable db n) n = dropTable db n := dropTable_withPre db n none
  rw [nodeSem_creation sem n P inc hi hr _ (by simp [dropTable, withPre]), hd] at h
  cases hn : db n with
  | none => exact (nodeSem_creation sem n P inc hi hr db hn o).2 h
  | some pre =>
    exact (nodeSem_existing sem n P inc hi db pre hn o).2
      (Or.inl ⟨hf, by simpa [NodeProgram.refreshQuery, hr] using h⟩)

/-- 題名: 全件更新が許され、そのクエリを別に持たない増分更新のノードは、テーブルがあるとき、テーブルを消してから実行した結果か、増分実行の結果を出す

**全件更新のクエリを別に持たない増分更新のノードで、テーブルが既にあるときに許される結果は、
全件更新が許されているなら、テーブルを取り除いた入力での初回の作成の結果か、増分実行の結果で
あり、それに限る。** 全件更新の結果と、同じほかの入力での初回の作成の結果は、同じものである。
全件更新のクエリを別に持つノードでは、この言い換えは成り立たず、全件更新のクエリについての証明が
別に要る（`nodeSem_existing`）。

これは定義の 1 行の言い換えではない: 定義は、テーブルがある入力での全件更新を「テーブルを見せない
入力で作成のクエリを評価する」と書いているだけで、それが「テーブルを取り除いた別の入力に対する、
このノードの意味（初回の作成）」と同じものであることは、2 つの入力でのノードの意味を関係づける
主張である（テーブルを取り除く操作を 2 度行っても同じであることを使う）。したがって、初回の作成の
経路について証明したことは、全件更新の経路についての証明になる。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — ノードの名前。例: `mart.sales`
* `P` — ノードの解決済みの定義。例: 作成のクエリと増分クエリを持つ `mart.sales` の定義
* `inc` — そのノードの増分実行のための宣言。例: 方式「追加」、全件更新は許される
* `db` — 入力のデータベース（更新前の状態を含む）。例: `mart.sales` に 2 行ある入力
* `pre` — このノードのテーブルの更新前の内容。例: その 2 行
* `o` — このノードのテーブルについての結果。例: 3 行のテーブルでの成功 -/
theorem nodeSem_allowed_iff {α : Type} (sem : α → Semantics Database Table) (n : String)
    (P : NodeProgram α) (inc : Incremental α) (hi : P.incremental = some inc)
    (hf : inc.fullRefresh = .allowed) (hr : inc.refresh = none) (db : Database) (pre : Table)
    (hn : db n = some pre) (o : Outcome Table) :
    nodeSem sem n P db o ↔
      nodeSem sem n P (dropTable db n) o ∨ UpdateRun (sem inc.query db) inc.method pre o := by
  have hd : dropTable (dropTable db n) n = dropTable db n := dropTable_withPre db n none
  rw [nodeSem_existing sem n P inc hi db pre hn,
    nodeSem_creation sem n P inc hi hr (dropTable db n) (by simp [dropTable, withPre]), hd]
  simp [hf, NodeProgram.refreshQuery, hr]

/-- 題名: 全件更新のクエリの意味が作成のクエリの意味と同じなら、そのノードの意味は、全件更新のクエリを持たないノードの意味と同じである

**A full-refresh query with the same meaning as the creation query needs no proof of
its own.** If the query of the explicit full refresh means the same as the creation query
— in particular if it is the same query — the node means the same as the node without a
full-refresh query of its own: what is proved for the one holds for the other.

**全件更新のクエリの意味が作成のクエリの意味と同じなら（とくに、同じクエリなら）、そのノードの
意味は、全件更新のクエリを別に持たないノードの意味と同じである。** したがって、初回の作成と
全件更新のクエリが同じノードでは、全件更新のための証明を別に書く必要が無い: 全件更新のクエリを
別に持たないノードについての証明が、そのまま使える。クエリが違い、意味が同じであることも示せ
ないときは、全件更新のクエリについての証明が別に要る。

これは定義の 1 行の言い換えではない: 2 つの別々のノードの定義（全件更新のクエリを別に持つものと、
持たないもの）の意味が、どの入力・どの結果についても同じであることを、クエリの**意味**が等しいと
いう仮定（クエリの文面が同じであることより弱い）のもとで述べている。仮定は、定義の枝を選ぶのでは
なく、全件更新の経路の意味を作成の経路の意味に書き換えるために使う。「全件更新のクエリと、意味に
影響する設定が同じなら、証明を二重に書かせない」という条件を担うのは、この定理である。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — ノードの名前。例: `mart.sales`
* `P` — ノードの解決済みの定義。例: 作成のクエリと増分クエリと全件更新のクエリを持つ `mart.sales` の定義
* `inc` — そのノードの増分実行のための宣言。例: 方式「追加」、全件更新は許される
* `q` — 全件更新のクエリ。例: 作成のクエリと同じ `SELECT … FROM stg.orders`
* `db` — 入力のデータベース（更新前の状態を含む）。例: `mart.sales` に 2 行ある入力
* `o` — このノードのテーブルについての結果。例: 3 行のテーブルでの成功 -/
theorem nodeSem_refresh_same {α : Type} (sem : α → Semantics Database Table) (n : String)
    (P : NodeProgram α) (inc : Incremental α) (hi : P.incremental = some inc) (q : α)
    (hr : inc.refresh = some q) (hq : sem q = sem P.create) (db : Database) (o : Outcome Table) :
    nodeSem sem n P db o ↔
      nodeSem sem n { P with incremental := some { inc with refresh := none } } db o := by
  unfold nodeSem
  simp only [hi]
  cases db n with
  | none => simp [NodeProgram.refreshQuery, hr, hq]
  | some pre => simp [NodeProgram.refreshQuery, hr, hq]

theorem UpdateRun.imp {r₁ r₂ : Outcome Table → Prop} (h : ∀ o, r₁ o → r₂ o) {m : UpdateMethod}
    {pre : Table} {o : Outcome Table} (hr : UpdateRun r₁ m pre o) : UpdateRun r₂ m pre o := by
  cases hr with
  | applied hq hu => exact .applied (h _ hq) hu
  | fail hq => exact .fail (h _ hq)
  | diverge hq => exact .diverge (h _ hq)

/-- Node semantics is monotone in the semantics of the queries. -/
theorem nodeSem_mono {α : Type} {s₁ s₂ : α → Semantics Database Table}
    (h : ∀ a db o, s₁ a db o → s₂ a db o) (n : String) (P : NodeProgram α) (db : Database)
    (o : Outcome Table) (hr : nodeSem s₁ n P db o) : nodeSem s₂ n P db o := by
  unfold nodeSem at hr ⊢
  cases hi : P.incremental with
  | none =>
    rw [hi] at hr
    exact h _ _ _ hr
  | some inc =>
    rw [hi] at hr
    cases hn : db n with
    | none =>
      rw [hn] at hr
      exact hr.imp (h _ _ _) (fun hc => ⟨hc.1, h _ _ _ hc.2⟩)
    | some pre =>
      rw [hn] at hr
      exact hr.imp (fun hc => ⟨hc.1, h _ _ _ hc.2⟩) (fun hu => hu.imp (h _ _))

/-! ### What each update method does to the rows -/

/-- 題名: 更新方式「追加」の結果は、成功して、更新前の行と増分クエリの結果の行を合わせたもの（並び順を除く）だけである

**「追加」の適用は必ず成功し、最終状態は、更新前の行と増分クエリの結果の行を合わせたもの
（順序を除く）である。**

変数:
* `pre` — 更新前のテーブルの行。例: 注文 1・2 の 2 行
* `q` — 増分クエリの結果の行。例: 注文 3 の 1 行
* `o` — 更新の結果。例: 注文 1・2・3 の 3 行での成功
* `t` — 更新後のテーブルの行。例: 注文 1・2・3 の 3 行 -/
theorem updated_append_iff (pre q : Table) (o : Outcome Table) :
    Updated .append pre q o ↔ ∃ t, o = .success t ∧ List.Perm (pre ++ q) t := Iff.rfl

/-- 題名: 更新方式「追加」が成功したなら、更新前のどの行も結果に残る

**「追加」の後のテーブルには、更新前の行がすべて残る。** したがって、更新前の状態が
ある性質を破る行を含んでいれば、更新後の状態も含む。

変数:
* `pre` — 更新前のテーブルの行。例: 金額が負の行を 1 行含む 2 行
* `q` — 増分クエリの結果の行。例: 金額が正の 1 行
* `t` — 更新後のテーブルの行。例: その 3 行
* `r` — 更新前の任意の行。例: 金額が負の行 -/
theorem append_keeps_prestate_rows (pre q t : Table) (h : Updated .append pre q (.success t)) :
    ∀ r ∈ pre, r ∈ t := by
  obtain ⟨t', ht, hp⟩ := h
  cases ht
  exact fun r hr => hp.mem_iff.1 (List.mem_append_left _ hr)

/-- 題名: キーによる更新と追加で、既にある 1 行に増分クエリの結果の 2 行以上が一致すれば、結果は失敗だけである

**「キーによる更新と追加」は、既にある 1 行に結果の 2 行以上が一致するとき、失敗だけが
許される。**

変数:
* `keys` — キーの列の位置。例: 列 0
* `pre` — 更新前のテーブルの行。例: 注文 2 の行を含む 2 行
* `q` — 増分クエリの結果の行。例: 注文 2 の行が 2 行
* `o` — 更新の結果。例: 失敗 -/
theorem updated_merge_conflict (keys : List Nat) (pre q : Table)
    (h : mergeConflict keys pre q = true) (o : Outcome Table) :
    Updated (.mergeByKey keys) pre q o ↔ o = .failure := by
  simp [Updated, h]

/-- 題名: キーによる更新と追加で、既にある行に増分クエリの結果の 2 行以上が一致することが無ければ、結果は、行を合わせた規則どおりの表（並び順を除く）の成功だけである

**「キーによる更新と追加」は、既にあるどの行にも結果の行が高々 1 行しか一致しないとき、
成功し、最終状態は `mergeRows` の行（順序を除く）である。**

変数:
* `keys` — キーの列の位置。例: 列 0
* `pre` — 更新前のテーブルの行。例: 注文 1・2 の 2 行
* `q` — 増分クエリの結果の行。例: 注文 2（新しい内容）と注文 3 の 2 行
* `o` — 更新の結果。例: 注文 1、注文 2（新しい内容）、注文 3 の 3 行での成功
* `t` — 更新後のテーブルの行。例: その 3 行 -/
theorem updated_merge_ok (keys : List Nat) (pre q : Table)
    (h : mergeConflict keys pre q = false) (o : Outcome Table) :
    Updated (.mergeByKey keys) pre q o ↔
      ∃ t, o = .success t ∧ List.Perm (mergeRows keys pre q) t := by
  simp [Updated, h]

/-- 題名: キーの列のどれかが NULL（または列が無い）の行は、どの行ともキーが一致しない

**キーに NULL を含む行は、どの行とも一致しない。** 結果の行のキーの列のどれかが、NULL で
ない値を持たない（NULL であるか、列が無い）なら、その行は既にあるどの行とも一致しない。

変数:
* `keys` — キーの列の位置。例: 列 0
* `t` — 既にある行。例: 注文 2 の行
* `s` — 増分クエリの結果の行。例: キーが NULL の行
* `k` — キーの列の 1 つで、`s` が NULL でない値を持たないもの。例: 列 0
* `d` — NULL でない任意の値。例: 整数 2 -/
theorem matchesKey_null (keys : List Nat) (t s : Row) (k : Nat) (hk : k ∈ keys)
    (hs : ∀ d, s[k]? ≠ some (some d)) : matchesKey keys t s = false := by
  cases hm : matchesKey keys t s with
  | false => rfl
  | true =>
    have := List.all_eq_true.1 hm k hk
    split at this
    · rename_i a b _ hb
      exact absurd hb (hs b)
    · cases this

/-- 題名: 既にあるどの行ともキーが一致しない増分クエリの結果の行は、キーによる更新と追加の結果に入る

**「キーによる更新と追加」では、どの既にある行とも一致しない結果の行は、追加される。**
キーに NULL を含む結果の行はこの場合に当たる（`matchesKey_null`）。同じキーの結果の行が複数
あっても、既にある行と一致しなければ、すべて追加される。

変数:
* `keys` — キーの列の位置。例: 列 0
* `pre` — 更新前のテーブルの行。例: 注文 1・2 の 2 行
* `q` — 増分クエリの結果の行。例: 注文 3 の行を含む
* `s` — 結果の行のうち、既にあるどの行とも一致しないもの。例: 注文 3 の行
* `t` — 既にある任意の行。例: 注文 1 の行 -/
theorem merge_inserts_unmatched (keys : List Nat) (pre q : Table) (s : Row) (hs : s ∈ q)
    (hno : ∀ t ∈ pre, matchesKey keys t s = false) : s ∈ mergeRows keys pre q := by
  refine List.mem_append_right _ (List.mem_filter.2 ⟨hs, ?_⟩)
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false]
  exact fun t ht => by simp [hno t ht]

/-- 題名: 増分クエリの結果のどの行ともキーが一致しない既存の行は、キーによる更新と追加の結果に残る

**「キーによる更新と追加」では、どの結果の行とも一致しない既にある行は、そのまま残る。**

変数:
* `keys` — キーの列の位置。例: 列 0
* `pre` — 更新前のテーブルの行。例: 注文 1・2 の 2 行
* `q` — 増分クエリの結果の行。例: 注文 2・3 の 2 行
* `t` — 既にある行のうち、どの結果の行とも一致しないもの。例: 注文 1 の行
* `s` — 結果の任意の行。例: 注文 2 の行 -/
theorem merge_keeps_unmatched (keys : List Nat) (pre q : Table) (t : Row) (ht : t ∈ pre)
    (hno : ∀ s ∈ q, matchesKey keys t s = false) : t ∈ mergeRows keys pre q := by
  refine List.mem_append_left _ (List.mem_map.2 ⟨t, ht, ?_⟩)
  have : q.find? (matchesKey keys t) = none := List.find?_eq_none.2 fun s hs => by simp [hno s hs]
  simp [this]

/-- 題名: 増分クエリの結果の行とキーが一致する既存の行については、キーが一致する増分クエリの結果の行のどれかが、結果に入る

**「キーによる更新と追加」では、結果の行と一致する既にある行は、キーが一致する結果の行に
置き換わる。**

変数:
* `keys` — キーの列の位置。例: 列 0
* `pre` — 更新前のテーブルの行。例: 注文 1・2 の 2 行
* `q` — 増分クエリの結果の行。例: 注文 2（新しい内容）の 1 行
* `t` — 既にある行のうち、結果の行と一致するもの。例: 注文 2 の行
* `s` — `t` と一致する結果の行。例: 注文 2（新しい内容）の行
* `s'` — `t` に代わって最終状態に入る行。例: 注文 2（新しい内容）の行 -/
theorem merge_replaces_matched (keys : List Nat) (pre q : Table) (t : Row) (ht : t ∈ pre)
    (s : Row) (hs : s ∈ q) (hm : matchesKey keys t s = true) :
    ∃ s' ∈ q, matchesKey keys t s' = true ∧ s' ∈ mergeRows keys pre q := by
  cases hf : q.find? (matchesKey keys t) with
  | none =>
    have := List.find?_eq_none.1 hf s hs
    exact absurd hm this
  | some s' =>
    refine ⟨s', List.mem_of_find?_eq_some hf, List.find?_some hf, ?_⟩
    exact List.mem_append_left _ (List.mem_map.2 ⟨t, ht, by simp [hf]⟩)

/-- 題名: キーによる更新と追加の結果の行数は、既存の行数と、既存のどの行ともキーが一致しない増分クエリの結果の行数の和である

**「キーによる更新と追加」の結果の行数は、既にある行の数に、どの既にある行とも一致しない
結果の行の数を足したものである。** 既にある行は、置き換えられても残っても 1 行のままで、元の行と
新しい行の両方が残ることはない。

変数:
* `keys` — キーの列の位置。例: 列 0
* `pre` — 更新前のテーブルの行。例: 注文 1・2 の 2 行
* `q` — 増分クエリの結果の行。例: 注文 2（新しい内容）と注文 3 の 2 行（結果は 3 行）
* `s` — 結果の行。例: 注文 3 の行
* `t` — 既にある行。例: 注文 1 の行 -/
theorem merge_row_count (keys : List Nat) (pre q : Table) :
    (mergeRows keys pre q).length =
      pre.length + (q.filter (fun s => !pre.any (fun t => matchesKey keys t s))).length := by
  simp [mergeRows]

/-- 題名: 増分クエリの結果の行とキーが一致する既存の行は、増分クエリの結果に同じ行が無ければ、結果に残らない

**「キーによる更新と追加」では、結果の行と一致する行は、それと同じ行が結果に無ければ、
最終状態に残らない。** 置き換えられた元の行そのものが最終状態に含まれるのは、同じ内容の行が
増分クエリの結果にあるときだけである。

変数:
* `keys` — キーの列の位置。例: 列 0
* `pre` — 更新前のテーブルの行。例: 注文 1・2 の 2 行
* `q` — 増分クエリの結果の行。例: 注文 2（新しい内容）の 1 行
* `t` — 結果の行と一致し、同じ内容の行が結果に無い行。例: 注文 2 の元の行
* `s` — `t` と一致する結果の行。例: 注文 2（新しい内容）の行 -/
theorem merge_removes_replaced (keys : List Nat) (pre q : Table) (t : Row)
    (s : Row) (hs : s ∈ q) (hm : matchesKey keys t s = true) (hnq : t ∉ q) :
    t ∉ mergeRows keys pre q := by
  intro hmem
  rcases List.mem_append.1 hmem with h | h
  · obtain ⟨t', _, he⟩ := List.mem_map.1 h
    cases hf : q.find? (matchesKey keys t') with
    | none =>
      simp only [hf, Option.getD_none] at he
      subst he
      have := List.find?_eq_none.1 hf s hs
      exact absurd hm this
    | some s' =>
      simp only [hf, Option.getD_some] at he
      subst he
      exact hnq (List.mem_of_find?_eq_some hf)
  · exact hnq (List.mem_filter.1 h).1

/-- Matching on the key columns is symmetric. -/
theorem matchesKey_symm (keys : List Nat) (a b : Row) (h : matchesKey keys a b = true) :
    matchesKey keys b a = true := by
  simp only [matchesKey, List.all_eq_true] at h ⊢
  intro k hk
  have := h k hk
  split at this
  · rename_i x y hx hy
    simp only [hx, hy]
    simp only [beq_iff_eq] at this ⊢
    exact this.symm
  · cases this

/-- Matching on the key columns is transitive. -/
theorem matchesKey_trans (keys : List Nat) (a b c : Row) (h₁ : matchesKey keys a b = true)
    (h₂ : matchesKey keys b c = true) : matchesKey keys a c = true := by
  simp only [matchesKey, List.all_eq_true] at h₁ h₂ ⊢
  intro k hk
  have e₁ := h₁ k hk
  have e₂ := h₂ k hk
  split at e₁
  · rename_i x y hx hy
    split at e₂
    · rename_i y' z hy' hz
      rw [hy] at hy'
      cases hy'
      simp only [hx, hz]
      simp only [beq_iff_eq] at e₁ e₂ ⊢
      exact e₁.trans e₂
    · cases e₂
  · cases e₁

/-- 意味: テーブル `t` の中に、キーの列で一致する 2 行が無いこと（キーの一意性）。一致は
`matchesKey` のもので、キーの列のどれかが NULL の行は、どの行とも一致しない。したがって、
キーに NULL を含む行が何行あっても、この性質は破れない（SQL の `=` による比較と同じ扱い）。
キーの列の並びが空なら、どの 2 行も一致する（2 行以上のテーブルは満たさない）。キーの位置が列の
範囲の外なら、どの行も一致しない。検証では、どちらの宣言も受け付けない（前者は入力の不備、後者は
型の不整合）。

例: キーが列 0 で、注文 1・2・3 の 3 行からなるテーブルは満たす。注文 2 の行が 2 行あるテーブルは
満たさない。 -/
def KeyUnique (keys : List Nat) (t : Table) : Prop :=
  t.Pairwise fun a b => matchesKey keys a b = false

/-- Uniqueness of the key does not depend on the order of the rows. -/
theorem KeyUnique.perm {keys : List Nat} {t t' : Table} (hp : List.Perm t t')
    (h : KeyUnique keys t) : KeyUnique keys t' := by
  unfold KeyUnique at h ⊢
  refine (hp.pairwise_iff ?_).1 h
  intro a b hab
  cases hm : matchesKey keys b a with
  | false => rfl
  | true => rw [matchesKey_symm keys b a hm] at hab; cases hab

/-- 題名: 既存の表と増分クエリの結果のそれぞれでキーが一意なら、キーによる更新と追加の結果でもキーは一意である

**「キーによる更新と追加」は、キーの一意性を保つ。** 更新前のテーブルの中にキーが一致する
2 行が無く、増分クエリの結果の中にもキーが一致する 2 行が無ければ、同じキーでの更新の結果の
中にも、キーが一致する 2 行は無い。どちらの仮定も必要で、Flowtract が補うことはない: 更新前の
状態についての仮定は、仕様に明示した前提として書く（増分クエリの結果に同じキーの行が複数
あれば、既にある行と一致しないかぎりすべて追加される）。キーに NULL を含む行はどの行とも一致
しないので、ここで言う一意性は、NULL でないキーについてのものである。

変数:
* `keys` — キーの列の位置。例: 列 0
* `pre` — 更新前のテーブルの行。例: 注文 1・2 の 2 行
* `q` — 増分クエリの結果の行。例: 注文 2（新しい内容）と注文 3 の 2 行 -/
theorem merge_preserves_key_uniqueness (keys : List Nat) (pre q : Table)
    (hpre : KeyUnique keys pre) (hq : KeyUnique keys q) :
    KeyUnique keys (mergeRows keys pre q) := by
  unfold KeyUnique mergeRows
  rw [List.pairwise_append]
  refine ⟨?_, hq.sublist List.filter_sublist, ?_⟩
  · rw [List.pairwise_map]
    refine hpre.imp fun {a b} hab => ?_
    cases hm : matchesKey keys ((q.find? (matchesKey keys a)).getD a)
        ((q.find? (matchesKey keys b)).getD b) with
    | false => rfl
    | true =>
      exfalso
      cases ha : q.find? (matchesKey keys a) with
      | none =>
        cases hb : q.find? (matchesKey keys b) with
        | none =>
          simp only [ha, hb, Option.getD_none] at hm
          rw [hm] at hab
          cases hab
        | some s₂ =>
          simp only [ha, hb, Option.getD_none, Option.getD_some] at hm
          have := List.find?_eq_none.1 ha s₂ (List.mem_of_find?_eq_some hb)
          exact this hm
      | some s₁ =>
        have h1 : matchesKey keys a s₁ = true := List.find?_some ha
        cases hb : q.find? (matchesKey keys b) with
        | none =>
          simp only [ha, hb, Option.getD_none, Option.getD_some] at hm
          rw [matchesKey_trans keys a s₁ b h1 hm] at hab
          cases hab
        | some s₂ =>
          simp only [ha, hb, Option.getD_some] at hm
          have h2 : matchesKey keys b s₂ = true := List.find?_some hb
          rw [matchesKey_trans keys a s₂ b (matchesKey_trans keys a s₁ s₂ h1 hm)
            (matchesKey_symm keys b s₂ h2)] at hab
          cases hab
  · intro x hx s hs
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, hun⟩ := List.mem_filter.1 hs
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false] at hun
    cases hm : matchesKey keys ((q.find? (matchesKey keys a)).getD a) s with
    | false => rfl
    | true =>
      exfalso
      cases hf : q.find? (matchesKey keys a) with
      | none =>
        simp only [hf, Option.getD_none] at hm
        exact hun a ha hm
      | some s₁ =>
        simp only [hf, Option.getD_some] at hm
        exact hun a ha (matchesKey_trans keys a s₁ s (List.find?_some hf) hm)

/-! ## Running a closure -/

inductive RunDag {α : Type} (sem : String → α → Semantics Database Table) :
    List (String × α) → Database → Outcome Database → Prop
  | nil (db : Database) : RunDag sem [] db (.success db)
  | step {n : String} {a : α} {rest : List (String × α)} {db : Database} {t : Table}
      {o : Outcome Database} :
      sem n a db (.success t) → RunDag sem rest (setTable db n t) o →
      RunDag sem ((n, a) :: rest) db o
  | fail {n : String} {a : α} {rest : List (String × α)} {db : Database} :
      sem n a db .failure → RunDag sem ((n, a) :: rest) db .failure
  | diverge {n : String} {a : α} {rest : List (String × α)} {db : Database} :
      sem n a db .divergence → RunDag sem ((n, a) :: rest) db .divergence

def output (target : String) : Outcome Database → Outcome Table
  | .success db =>
    match db target with
    | some t => .success t
    | none => .failure
  | .failure => .failure
  | .divergence => .divergence

/-- 意味: パイプライン全体の意味。ノードを並び順に一つずつ実行し（各ノードはその時点の
データベースを読み、自分の名前のテーブルを、そのノードの実行後の状態に置き換える）、最後に
対象のテーブルを取り出したときに、入力のデータベースに対して許される結果（成功した出力
テーブル、失敗、終わらない）を表す。入力のデータベースは、通常の入力テーブルと、各ノードの
テーブルの更新前の状態を含む。成功した結果のテーブルは、対象のテーブルの更新後の最終状態で
ある。途中のノードが失敗すれば全体も失敗し、成功しても対象のテーブルがなければ失敗になる。

例: `stg.orders`、`mart.sales` の順のパイプラインで、対象 `mart.sales` について、入力
`raw.orders` と更新前の `mart.sales` から得られる、更新後の `mart.sales` の内容。 -/
def dagSem {α : Type} (sem : String → α → Semantics Database Table) (nodes : List (String × α))
    (target : String) : Semantics Database Table :=
  fun db o => ∃ o', RunDag sem nodes db o' ∧ output target o' = o

/-- 題名: ノードの並びの実行が成功したなら、並びに無い名前のテーブルは、実行の前と同じである

**実行は、閉包に名前の無いテーブルを変えない。** 実行が成功したとき、ノードの一覧に名前の
無いテーブルは、実行後のデータベースでも、入力のデータベースと同じである。

変数:
* `sem` — ノードの意味。例: 全件置換、または更新前の状態への更新方式の適用
* `nodes` — 実行するノードの並び（名前と定義の組）。例: `stg.orders` と `mart.sales`
* `db` — 入力のデータベース。例: `raw.orders` に 3 行が入ったデータベース
* `db'` — 実行後のデータベース。例: `stg.orders` と `mart.sales` が置き換わったデータベース
* `x` — ノードの一覧に名前の無いテーブル。例: `raw.orders` -/
theorem runDag_frame {α : Type} (sem : String → α → Semantics Database Table) :
    ∀ (nodes : List (String × α)) (db db' : Database), RunDag sem nodes db (.success db') →
      ∀ x, x ∉ nodes.map (·.1) → db' x = db x := by
  intro nodes db db' h
  generalize ho : Outcome.success db' = o at h
  induction h with
  | nil db => cases ho; intro x _; rfl
  | @step n a rest db t o hs hr ih =>
    intro x hx
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    rw [ih ho x hx.2]
    simp [setTable, hx.1]
  | fail _ => cases ho
  | diverge _ => cases ho

/-- A successful run of `front ++ (n, a) :: back`, where no other node has the name `n`:
the node `n` runs on a database in which the table `n` is still the one of the input, and
the table `n` after the whole run is the result of that node. -/
theorem runDag_split {α : Type} (sem : String → α → Semantics Database Table)
    (n : String) (a : α) (back : List (String × α)) (hb : n ∉ back.map (·.1)) :
    ∀ (front : List (String × α)) (db db' : Database), n ∉ front.map (·.1) →
      RunDag sem (front ++ (n, a) :: back) db (.success db') →
      ∃ db₁ t, RunDag sem front db (.success db₁) ∧ db₁ n = db n ∧
        sem n a db₁ (.success t) ∧ db' n = some t
  | [], db, db', _, h => by
    cases h with
    | step hs hr =>
      rename_i t
      refine ⟨db, t, .nil db, rfl, hs, ?_⟩
      rw [runDag_frame sem back _ _ hr n hb]
      simp [setTable]
  | (m, b) :: front, db, db', hf, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at hf
    cases h with
    | step hs hr =>
      obtain ⟨db₁, t, h1, h2, h3, h4⟩ := runDag_split sem n a back hb front _ db' hf.2 hr
      refine ⟨db₁, t, .step hs h1, ?_, h3, h4⟩
      rw [h2]
      simp [setTable, hf.1]

/-- 題名: 名前の重複の無い並びの実行が成功したなら、どのノードも、自分の前までのノードを実行した状態で、自分のテーブルは実行前のままの入力に対して実行され、その結果が最終状態のそのテーブルになる

**ノードが見る自分のテーブルの更新前の状態は、入力のデータベースのものである。** ノードの
名前が重複しない並びの実行が成功したとき、どのノードについても: そのノードは、それより前の
ノードを実行した後のデータベースで実行され、そのデータベースの中のこのノードの名前のテーブルは、
入力のデータベースのもの（更新前の状態）のままである。実行後のデータベースのこのノードの名前の
テーブルは、このノードの実行の結果である。

変数:
* `sem` — ノードの意味。例: 全件置換、または更新前の状態への更新方式の適用
* `nodes` — 実行するノードの並び（名前と定義の組）。例: `stg.orders` と `mart.sales`
* `n` — 並びの中のノードの名前。例: `mart.sales`
* `a` — そのノードの定義。例: `mart.sales` の定義
* `db` — 入力のデータベース（各ノードのテーブルの更新前の状態を含む）。例: `mart.sales` に 2 行ある入力
* `db'` — 実行後のデータベース。例: `mart.sales` が 3 行になったデータベース
* `front` — 並びのうち、このノードより前の部分。例: `stg.orders`
* `back` — 並びのうち、このノードより後の部分。例: 空
* `db₁` — このノードが実行されるときのデータベース。例: `stg.orders` が置き換わり、`mart.sales` は入力のままのデータベース
* `t` — このノードの実行の結果のテーブル。例: 3 行 -/
theorem runDag_node_prestate {α : Type} (sem : String → α → Semantics Database Table)
    (nodes : List (String × α)) (hnd : (nodes.map (·.1)).Nodup) (n : String) (a : α)
    (hm : (n, a) ∈ nodes) (db db' : Database) (h : RunDag sem nodes db (.success db')) :
    ∃ front back db₁ t, nodes = front ++ (n, a) :: back ∧ RunDag sem front db (.success db₁) ∧
      db₁ n = db n ∧ sem n a db₁ (.success t) ∧ db' n = some t := by
  obtain ⟨front, back, rfl⟩ := List.append_of_mem hm
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons,
    List.mem_cons, ne_eq, forall_eq_or_imp] at hnd
  obtain ⟨_, ⟨hb, _⟩, hfb⟩ := hnd
  have hf : n ∉ front.map (·.1) := fun hx => (hfb n (by simpa using hx)).1 rfl
  obtain ⟨db₁, t, h1, h2, h3, h4⟩ := runDag_split sem n a back hb front db db' hf h
  exact ⟨front, back, db₁, t, rfl, h1, h2, h3, h4⟩

/-- 題名: 名前の重複の無い並びで対象テーブルが結果を出したなら、それは、対象テーブルが実行前のままのある入力に対する対象ノードの実行の結果である

**パイプラインの結果である対象テーブルは、対象のノードを、対象テーブルが入力のままの
データベースで実行した結果である。** ノードの名前が重複しない並びで、パイプライン全体の意味が
対象テーブルの成功した結果 `t` を許すなら、対象のノードが `t` を結果として許すデータベースが
あり、そのデータベースの対象テーブルは、入力のデータベースの対象テーブル（更新前の状態）で
ある。要件の文が入力のデータベースの対象テーブルとして述べる更新前の状態と、対象のノードの
意味が使う更新前の状態は、同じものである。そのデータベースのほかのテーブル（上流の結果）が
入力とどう違うかは、ここでは述べない。

変数:
* `sem` — ノードの意味。例: 全件置換、または更新前の状態への更新方式の適用
* `nodes` — 実行するノードの並び（名前と定義の組）。例: `stg.orders` と `mart.sales`
* `target` — 対象テーブルの名前。例: `mart.sales`
* `a` — 対象のノードの定義。例: `mart.sales` の定義
* `db` — 入力のデータベース（更新前の状態を含む）。例: `mart.sales` に 2 行ある入力
* `t` — 対象テーブルの成功した結果（更新後の最終状態）。例: 3 行
* `db₁` — 対象のノードが実行されるときのデータベース。例: `stg.orders` が置き換わり、`mart.sales` は入力のままのデータベース -/
theorem dagSem_target_prestate {α : Type} (sem : String → α → Semantics Database Table)
    (nodes : List (String × α)) (hnd : (nodes.map (·.1)).Nodup) (target : String) (a : α)
    (hm : (target, a) ∈ nodes) (db : Database) (t : Table)
    (h : dagSem sem nodes target db (.success t)) :
    ∃ db₁, db₁ target = db target ∧ sem target a db₁ (.success t) := by
  obtain ⟨o', hr, ho⟩ := h
  cases o' with
  | success db' =>
    obtain ⟨_, _, db₁, t₁, _, _, h2, h3, h4⟩ :=
      runDag_node_prestate sem nodes hnd target a hm db db' hr
    simp only [output, h4, Outcome.success.injEq] at ho
    subst ho
    exact ⟨db₁, h2, h3⟩
  | failure => cases ho
  | divergence => cases ho

/-- 意味: クエリを変換する関数 `f` を、増分実行のための宣言の中のクエリに当てはめる。変換
できなければ「なし」。更新方式と、全件更新を許すかどうかの宣言は変えない。 -/
def Incremental.mapM {α β : Type} (f : α → Option β) (i : Incremental α) :
    Option (Incremental β) :=
  match f i.query, i.refresh with
  | some q, none => some ⟨q, i.method, i.fullRefresh, none⟩
  | some q, some r => (f r).map fun r' => ⟨q, i.method, i.fullRefresh, some r'⟩
  | none, _ => none

/-- 意味: クエリを変換する関数 `f` を、ノードの定義のすべてのクエリ（作成のクエリと、あれば
増分クエリ）に当てはめる。一つでも変換できなければ「なし」。更新方式などは変えない。 -/
def NodeProgram.mapM {α β : Type} (f : α → Option β) (P : NodeProgram α) :
    Option (NodeProgram β) :=
  match f P.create, P.incremental with
  | some c, none => some ⟨c, none⟩
  | some c, some i => (i.mapM f).map fun i' => ⟨c, some i'⟩
  | none, _ => none

theorem NodeProgram.mapM_some {α β : Type} {f : α → Option β} {P : NodeProgram α}
    {P' : NodeProgram β} (h : P.mapM f = some P') :
    f P.create = some P'.create ∧
      ((P.incremental = none ∧ P'.incremental = none) ∨
        ∃ i q, P.incremental = some i ∧ f i.query = some q ∧
          ((i.refresh = none ∧ P'.incremental = some ⟨q, i.method, i.fullRefresh, none⟩) ∨
            ∃ r r', i.refresh = some r ∧ f r = some r' ∧
              P'.incremental = some ⟨q, i.method, i.fullRefresh, some r'⟩)) := by
  unfold NodeProgram.mapM at h
  cases hc : f P.create with
  | none => simp [hc] at h
  | some c =>
    cases hi : P.incremental with
    | none =>
      simp only [hc, hi, Option.some.injEq] at h
      subst h
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    | some i =>
      simp only [hc, hi, Incremental.mapM] at h
      cases hq : f i.query with
      | none => simp [hq] at h
      | some q =>
        cases hr : i.refresh with
        | none =>
          simp only [hq, hr, Option.map_some, Option.some.injEq] at h
          subst h
          exact ⟨rfl, Or.inr ⟨i, q, rfl, hq, Or.inl ⟨hr, rfl⟩⟩⟩
        | some r =>
          cases hr' : f r with
          | none => simp [hq, hr, hr'] at h
          | some r' =>
            simp only [hq, hr, hr', Option.map_some, Option.some.injEq] at h
            subst h
            exact ⟨rfl, Or.inr ⟨i, q, rfl, hq, Or.inr ⟨r, r', hr, hr', rfl⟩⟩⟩

/-- If a program is mapped, every one of its queries is. -/
theorem NodeProgram.mapM_queries {α β : Type} {f : α → Option β} {P : NodeProgram α}
    {P' : NodeProgram β} (h : P.mapM f = some P') : ∀ q ∈ P.queries, ∃ p, f q = some p := by
  obtain ⟨hc, hi⟩ := NodeProgram.mapM_some h
  intro q hq
  simp only [NodeProgram.queries, List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact ⟨_, hc⟩
  · rcases hi with ⟨hn, _⟩ | ⟨i, p, hi, hp, hrest⟩
    · simp [hn] at hq
    · simp only [hi, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨p, hp⟩
      · rcases hrest with ⟨hr, _⟩ | ⟨r, r', hr, hr', _⟩
        · simp [hr] at hq
        · simp only [hr, Option.toList_some, List.mem_singleton] at hq
          exact ⟨r', hq ▸ hr'⟩

/-- If a program is not mapped, one of its queries is not. -/
theorem NodeProgram.mapM_none {α β : Type} {f : α → Option β} {P : NodeProgram α}
    (h : P.mapM f = none) : ∃ q ∈ P.queries, f q = none := by
  unfold NodeProgram.mapM at h
  cases hc : f P.create with
  | none => exact ⟨P.create, by simp [NodeProgram.queries], hc⟩
  | some c =>
    cases hi : P.incremental with
    | none => simp [hc, hi] at h
    | some i =>
      simp only [hc, hi, Option.map_eq_none_iff] at h
      unfold Incremental.mapM at h
      cases hq : f i.query with
      | none => exact ⟨i.query, by simp [NodeProgram.queries, hi], hq⟩
      | some q =>
        cases hr : i.refresh with
        | none => simp [hq, hr] at h
        | some r =>
          simp only [hq, hr, Option.map_eq_none_iff] at h
          exact ⟨r, by simp [NodeProgram.queries, hi, hr], h⟩

/-- Mapping the queries of a node by a meaning-preserving translation preserves the
meaning of the node, whatever its update method and whether or not a full refresh is
allowed: the creation query, the incremental query and the full-refresh query (where the
node has one of its own) are all translated, and the permitted runs are the same before
and after. -/
theorem nodeSem_mapM {α β : Type} {s₁ : α → Semantics Database Table}
    {s₂ : β → Semantics Database Table} {f : α → Option β}
    (hf : ∀ a b, f a = some b → ∀ db o, s₁ a db o ↔ s₂ b db o) (n : String)
    {P : NodeProgram α} {P' : NodeProgram β} (h : P.mapM f = some P') (db : Database)
    (o : Outcome Table) : nodeSem s₁ n P db o ↔ nodeSem s₂ n P' db o := by
  obtain ⟨hc, hi⟩ := NodeProgram.mapM_some h
  have hcs := hf _ _ hc
  unfold nodeSem
  rcases hi with ⟨h1, h2⟩ | ⟨i, q, h1, hq, hrest⟩
  · rw [h1, h2]
    exact hcs db o
  · have hqs := hf _ _ hq
    have hupd : ∀ pre, UpdateRun (s₁ i.query db) i.method pre o ↔
        UpdateRun (s₂ q db) i.method pre o := fun pre =>
      ⟨fun hr => hr.imp fun o' => (hqs db o').1, fun hr => hr.imp fun o' => (hqs db o').2⟩
    rcases hrest with ⟨hr, h2⟩ | ⟨r, r', hr, hr', h2⟩
    · rw [h1, h2]
      cases db n with
      | none =>
        simp only [NodeProgram.refreshQuery, hr, Option.getD_none]
        exact or_congr (hcs _ o) (and_congr_right fun _ => hcs _ o)
      | some pre =>
        simp only [NodeProgram.refreshQuery, hr, Option.getD_none]
        exact or_congr (and_congr_right fun _ => hcs _ o) (hupd pre)
    · rw [h1, h2]
      cases db n with
      | none =>
        simp only [NodeProgram.refreshQuery, hr, Option.getD_some]
        exact or_congr (hcs _ o) (and_congr_right fun _ => hf _ _ hr' _ o)
      | some pre =>
        simp only [NodeProgram.refreshQuery, hr, Option.getD_some]
        exact or_congr (and_congr_right fun _ => hf _ _ hr' _ o) (hupd pre)

/-- 意味: ノードの定義を、SQL のクエリから検証用の中間表現（実行計画）へ変換する。作成の
クエリと増分クエリのどちらかが変換できなければ「なし」。 -/
def lowerP (g : Registry) (P : NodeProgram Query) : Option (NodeProgram IR.Plan) :=
  P.mapM (lowerQ g)

/-- 意味: パイプラインの全ノードを、SQL のクエリから検証用の中間表現（実行計画）へ変換する。
一つでも変換できないクエリがあれば、全体として「なし」になる。更新方式は変えない。

例: `stg.orders` と `mart.sales` のクエリがどれも変換できれば、同じ名前と順序の実行計画の
並びが得られる。 -/
def lowerDag (g : Registry) :
    List (String × NodeProgram Query) → Option (List (String × NodeProgram IR.Plan))
  | [] => some []
  | (n, P) :: rest =>
    match lowerP g P, lowerDag g rest with
    | some p, some ps => some ((n, p) :: ps)
    | _, _ => none

theorem runDag_lower (env : Env) (g : Registry) :
    ∀ (nodes : List (String × NodeProgram Query)) (plans : List (String × NodeProgram IR.Plan)),
      lowerDag g nodes = some plans →
      ∀ db o, RunDag (nodeSem (srcSem env)) nodes db o ↔ RunDag (nodeSem (IR.irSem env)) plans db o
  | [], plans, h, db, o => by
    simp only [lowerDag, Option.some.injEq] at h
    subst h
    constructor <;> intro hr <;> cases hr <;> exact .nil _
  | (n, q) :: rest, plans, h, db, o => by
    cases hq : lowerP g q with
    | none => simp [lowerDag, hq] at h
    | some p =>
      cases hr : lowerDag g rest with
      | none => simp [lowerDag, hq, hr] at h
      | some ps =>
        simp only [lowerDag, hq, hr, Option.some.injEq] at h
        subst h
        have hs := nodeSem_mapM (s₁ := srcSem env) (s₂ := IR.irSem env)
          (fun a b hab => lowerQ_sound env g a b hab) n hq
        have ih := runDag_lower env g rest ps hr
        constructor
        · intro hrun
          cases hrun with
          | step hsem hrest => exact .step ((hs _ _).1 hsem) ((ih _ _).1 hrest)
          | fail hsem => exact .fail ((hs _ _).1 hsem)
          | diverge hsem => exact .diverge ((hs _ _).1 hsem)
        · intro hrun
          cases hrun with
          | step hsem hrest => exact .step ((hs _ _).2 hsem) ((ih _ _).2 hrest)
          | fail hsem => exact .fail ((hs _ _).2 hsem)
          | diverge hsem => exact .diverge ((hs _ _).2 hsem)

/-- 題名: パイプライン全体の実行計画への変換に成功したとき、対象テーブルの許される結果は変換の前後で同じ

**パイプライン全体（DAG）の変換も、意味を保存する。** すべてのノードのすべてのクエリ
（作成のクエリと増分クエリ）の変換に成功したとき、対象のテーブルについて、変換前の DAG と
変換後の DAG は、どの入力（更新前の状態を含む）に対しても許される結果が同じである。更新方式の
適用は変換の前後で同じである。

変数:
* `env` — SQL の意味を定める環境（関数や演算子の登録簿を含む）。例: BigQuery の標準の関数と演算子を登録した環境
* `g` — 変換に使う、関数や演算子の登録簿。例: BigQuery の標準の関数と演算子の登録簿
* `nodes` — 変換前のパイプライン（ノード名とノードの定義の組を実行順に並べたもの）。例: `stg.orders`、`mart.sales` とそれぞれのクエリ
* `plans` — 変換後のパイプライン（ノード名と、実行計画からなるノードの定義の組の並び）。例: `stg.orders`、`mart.sales` とそれぞれの実行計画
* `target` — 結果を見る対象のテーブルの名前。例: `mart.sales`
* `db` — 任意の入力のデータベース。例: `raw.orders` に注文 3 行が入ったデータベース
* `o` — 対象のテーブルについての任意の結果（成功した出力テーブル、失敗、終わらない）。例: 日別の売上合計 2 行のテーブルでの成功 -/
theorem dagLowering_sound (env : Env) (g : Registry) (nodes : List (String × NodeProgram Query))
    (plans : List (String × NodeProgram IR.Plan)) (h : lowerDag g nodes = some plans)
    (target : String) :
    ∀ db o, dagSem (nodeSem (srcSem env)) nodes target db o ↔
      dagSem (nodeSem (IR.irSem env)) plans target db o := by
  intro db o
  constructor
  · rintro ⟨o', hr, ho⟩
    exact ⟨o', (runDag_lower env g nodes plans h db o').1 hr, ho⟩
  · rintro ⟨o', hr, ho⟩
    exact ⟨o', (runDag_lower env g nodes plans h db o').2 hr, ho⟩

theorem runDag_mono {α : Type} {s₁ s₂ : String → α → Semantics Database Table}
    (h : ∀ n a db o, s₁ n a db o → s₂ n a db o) :
    ∀ {nodes : List (String × α)} {db : Database} {o : Outcome Database},
      RunDag s₁ nodes db o → RunDag s₂ nodes db o := by
  intro nodes db o hr
  induction hr with
  | nil db => exact .nil db
  | step hsem _ ih => exact .step (h _ _ _ _ hsem) ih
  | fail hsem => exact .fail (h _ _ _ _ hsem)
  | diverge hsem => exact .diverge (h _ _ _ _ hsem)

theorem dagSem_mono {α : Type} {s₁ s₂ : String → α → Semantics Database Table}
    (h : ∀ n a db o, s₁ n a db o → s₂ n a db o) (nodes : List (String × α)) (target : String) :
    ∀ db o, dagSem s₁ nodes target db o → dagSem s₂ nodes target db o := by
  rintro db o ⟨o', hr, ho⟩
  exact ⟨o', runDag_mono h hr, ho⟩

/-! ## From a closure to nodes -/

/-- A closure that lowers has no query that does not lower. -/
theorem lowerDag_mem {g : Registry} : ∀ {nodes : List (String × NodeProgram Query)}
    {plans : List (String × NodeProgram IR.Plan)}, lowerDag g nodes = some plans →
    ∀ np ∈ nodes, ∀ q ∈ np.2.queries, ∃ p, lowerQ g q = some p
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (n, P) :: rest, plans, h, np, hm => by
    cases hq : lowerP g P with
    | none => simp [lowerDag, hq] at h
    | some p =>
      cases hr : lowerDag g rest with
      | none => simp [lowerDag, hq, hr] at h
      | some ps =>
        rcases List.mem_cons.1 hm with rfl | hm
        · exact NodeProgram.mapM_queries hq
        · exact lowerDag_mem hr np hm

/-- Closure entries resolved to node definitions by a trusted resolver.

意味: 依存先の一覧（ノード名とコンパイル済みの定義の識別値の組）の各ノードを、識別値から
ノードの定義を引く関数 `resolve` で定義に置き換えたもの。一つでも定義を引けないノードがあれば
「なし」になる。

例: （`stg.orders`, `h0`）、（`mart.sales`, `h1`）から、`stg.orders` と `mart.sales` それぞれの
定義（クエリと、増分更新なら更新方式）の並びを得る。 -/
def pipelineNodes {α : Type} (resolve : Digest → Option α) (closure : List (String × Digest)) :
    Option (List (String × α)) :=
  closure.mapM fun nd => (resolve nd.2).map fun q => (nd.1, q)

/-- 意味: クエリだけの並びを、全件置換のノード（table・view）の定義の並びにしたもの。

例: `stg.orders` と `mart.sales` のクエリの並びから、どちらも全件置換のノードである
パイプライン。 -/
def tables {α : Type} (nodes : List (String × α)) : List (String × NodeProgram α) :=
  nodes.map fun nq => (nq.1, NodeProgram.table nq.2)

theorem tables_cons {α : Type} (n : String) (q : α) (rest : List (String × α)) :
    tables ((n, q) :: rest) = (n, NodeProgram.table q) :: tables rest := rfl

/-! ## Runs in sequence: the initial state and the preservation step

A property of the table "after every run" is not what one proof goal states. A proof goal
speaks about one run: an input (with the state before the run) and the state after it. The
definitions and theorems below make explicit what has to be established, and by which
goals, before anything can be said about a sequence of runs. The sequence is a
mathematical object of these theorems only: no run history is kept or managed.

What the sequence models, and what it does not:

* It is a sequence of **successful runs of the model**, each of which may be any run the
  project's code allows (first creation, incremental run, full refresh where allowed:
  `nodeSem`). It is not the execution history of a real table.
* The table before run k+1 is the result of run k. Everything else in the input of a run
  — the source tables, and the tables of upstream nodes before the run — is given anew
  for every run and may differ from run to run; it only has to satisfy the stated
  condition `adm` at each run. That the tables of upstream incremental nodes are in fact
  carried over between runs is not modelled (an over-approximation: more sequences).
* A failed or diverging run is not an element of the sequence. The model gives such a run
  no database after it (`RunDag`, `output`: the outcome is `failure` or `divergence`
  without a state), so the model itself does not say that the table is unchanged after a
  failed run. For the node that fails this is the atomic-write requirement of the
  execution configuration (a trust boundary); upstream nodes that succeeded before the
  failure have written their tables. The theorems therefore apply to a real table only if
  the table before each run is the result of the previous successful run — or, after any
  other event, again satisfies what the preservation step assumes of it. -/

/-- 意味: 同じ対象テーブルについての実行の列。状態 `s` から始めて、各回の入力（通常の入力
テーブルなど）の列 `dbs` で順に実行し、成功するたびに結果のテーブルを次の回の更新前の状態と
したとき、最後の状態が `s'` であること。各回の入力（更新前の状態を差し込んだもの）は、外部に
ついての条件 `adm` を満たすものに限る。対象テーブル以外の入力（ソースのテーブル、上流の
ノードのテーブルの更新前の状態）は、回ごとに与えられ、回ごとに違ってよい。列に入るのは、
形式モデルの上で成功した実行だけである（各回は、許される実行のどれでもよい）。失敗した実行や
終わらない実行は列に入らず、その後のテーブルの状態を形式モデルは与えない。定理の中で使う
数学的な対象であり、実在のテーブルの実行の履歴ではなく、実行の履歴を保存したり管理したり
するものでもない。

例: テーブルが無い状態から、1 日目と 2 日目の入力で 2 回実行した後の `mart.sales` の状態。 -/
inductive Runs (sem : Semantics Database Table) (target : String) (adm : Database → Prop) :
    PreState → List Database → PreState → Prop
  | nil (s : PreState) : Runs sem target adm s [] s
  | cons {s s' : PreState} {db : Database} {t : Table} {dbs : List Database} :
      adm (withPre db target s) → sem (withPre db target s) (.success t) →
      Runs sem target adm (some t) dbs s' → Runs sem target adm s (db :: dbs) s'

/-- 題名: ある入力の条件のもとで、初回の実行で性質が成り立ち、性質の成り立つ更新前の状態からの実行でも成り立つなら、テーブルが無い状態から始めてその条件を満たす入力で何回成功した実行の後でも、その性質が成り立つ

**初期状態についての証明と、保存についての証明の両方があって初めて、テーブルが無い状態から
始まるどの実行の列の後でも、性質が成り立つ。** 次の 2 つの、通常の証明目標と同じ形の命題が
両方成り立つとする: (1) 初期状態について — テーブルがまだ無い入力（外部についての条件 `adm` を
満たすもの）での実行が成功したら、結果は `P` を満たす。(2) 保存について — 更新前の状態が `P` を
満たす入力（`adm` を満たすもの）での実行が成功したら、結果も `P` を満たす。このとき、テーブルが
無い状態から始まり、毎回の入力が `adm` を満たす実行の列の後にテーブルがあれば、それは `P` を
満たす。(2) の「更新前の状態が `P` を満たす」は前提であり、(2) だけからは、実際の更新前の状態が
`P` を満たすことは出てこない（`preservation_alone_insufficient`）。

(1) と (2) は、許される実行のすべてについての命題である: テーブルが既にあるときに全件更新が
許されているなら、(2) は、増分実行の結果だけでなく、全件更新の結果についても成り立たなければ
ならない。毎回の入力が `adm` を満たすことは、この定理の仮定（実行の列の定義の中）であり、
証明されない: 外部で確かめる事柄である。述べているのは形式モデルの上の成功した実行の列に
ついてであり、実在のテーブルの実行の履歴についてではない。失敗した実行の後のテーブルの状態は
形式モデルが与えないので、この定理が実在のテーブルに当てはまるのは、各回の更新前の状態が、
直前の成功した実行の結果であるときに限る。

変数:
* `sem` — 対象テーブルについてのパイプラインの意味。例: `mart.sales` を作る依存閉包の意味
* `target` — 対象テーブルの名前。例: `mart.sales`
* `adm` — 毎回の入力に求める、外部についての条件（明示された前提）。例: `raw.orders` の注文 ID が重複しない
* `P` — テーブルの性質。例: 注文 ID が重複しない
* `dbs` — 各回の実行の入力の列。例: 1 日目と 2 日目の入力
* `s'` — 最後の実行の後の状態。例: 2 日目の実行の後の `mart.sales`
* `t` — 最後の実行の後のテーブルの内容。例: 注文 5 行 -/
theorem invariant_after_runs (sem : Semantics Database Table) (target : String)
    (adm : Database → Prop) (P : Table → Prop)
    (hinit : PartialCorrect sem ⟨fun db => adm db ∧ db target = none, fun _ t => P t, false⟩)
    (hstep : PartialCorrect sem
      ⟨fun db => adm db ∧ ∃ pre, db target = some pre ∧ P pre, fun _ t => P t, false⟩) :
    ∀ dbs s', Runs sem target adm none dbs s' → ∀ t, s' = some t → P t := by
  have key : ∀ s dbs s', Runs sem target adm s dbs s' → (∀ pre, s = some pre → P pre) →
      ∀ t, s' = some t → P t := by
    intro s dbs s' hr
    induction hr with
    | nil s => exact fun h => h
    | @cons s₀ _ db t _ ha hrun _ ih =>
      intro hs
      refine ih fun pre hpre => ?_
      cases hpre
      cases s₀ with
      | none => exact hinit _ _ ⟨ha, by simp [withPre]⟩ hrun
      | some pre₀ => exact hstep _ _ ⟨ha, pre₀, by simp [withPre], hs pre₀ rfl⟩ hrun
  exact fun dbs s' hr => key none dbs s' hr (fun _ h => by cases h)

/-- 意味: 例のための意味論。テーブルがまだ無ければ `created` を作り、あれば、更新前の内容に
`added` の行を足す（「追加」）。クエリの結果を固定した、作り直さないと宣言された増分更新の
ノード 1 つのパイプラインに当たる。

例: `appendOnly "t" [] [[none]]` は、最初の実行で空のテーブルを作り、以後の実行のたびに
1 行を足す。 -/
def appendOnly (target : String) (created added : Table) : Semantics Database Table :=
  nodeSem (fun (t : Table) _ o => o = .success t) target
    ⟨created, some ⟨added, .append, .never, none⟩⟩

/-- 題名: 保存についての証明だけでは、何回実行した後の性質は言えない（反例がある）

**保存の証明だけでは、実行の後に性質が成り立つとは言えない。** 性質「テーブルが空である」は、
何も足さない「追加」の実行で保存される（更新前に空なら、更新後も空）。しかし、作成の実行が
1 行を作るなら、テーブルが無い状態からの最初の実行の後、テーブルは空でない。保存の証明は、
更新前の状態が性質を満たすことを前提としており、その前提が成り立つことは別に確かめなければ
ならない。 -/
theorem preservation_alone_insufficient :
    ∃ (sem : Semantics Database Table) (target : String) (P : Table → Prop),
      PartialCorrect sem
        ⟨fun db => True ∧ ∃ pre, db target = some pre ∧ P pre, fun _ t => P t, false⟩ ∧
      ∃ dbs s' t, Runs sem target (fun _ => True) none dbs s' ∧ s' = some t ∧ ¬ P t := by
  refine ⟨appendOnly "t" [[none]] [], "t", fun t => t = [], ?_, [fun _ => none], some [[none]],
    [[none]], ?_, rfl, by simp⟩
  · rintro db t ⟨-, pre, hpre, rfl⟩ hrun
    have hrun' := (nodeSem_incremental _ "t" _ ⟨[], .append, .never, none⟩ rfl db [] hpre rfl _).1 hrun
    cases hrun' with
    | applied hq hu =>
      cases hq
      obtain ⟨t', ht', hp⟩ := hu
      cases ht'
      simpa using hp.symm
  · refine .cons trivial ?_ (.nil _)
    exact (nodeSem_creation _ "t" _ ⟨[], .append, .never, none⟩ rfl rfl _ (by simp [withPre]) _).2
      rfl

/-- 題名: 初期状態についての証明だけでは、何回実行した後の性質は言えない（反例がある）

**初期状態の証明だけでは、後の実行の後にも性質が成り立つとは言えない。** 作成の実行が
空のテーブルを作るなら、性質「テーブルが空である」は最初の実行の後に成り立つ。しかし、
1 行を足す「追加」の実行を続けると、2 回目の実行の後、テーブルは空でない。 -/
theorem initial_alone_insufficient :
    ∃ (sem : Semantics Database Table) (target : String) (P : Table → Prop),
      PartialCorrect sem ⟨fun db => True ∧ db target = none, fun _ t => P t, false⟩ ∧
      ∃ dbs s' t, Runs sem target (fun _ => True) none dbs s' ∧ s' = some t ∧ ¬ P t := by
  refine ⟨appendOnly "t" [] [[none]], "t", fun t => t = [], ?_, [fun _ => none, fun _ => none],
    some [[none]], [[none]], ?_, rfl, by simp⟩
  · rintro db t ⟨-, hpre⟩ hrun
    exact Outcome.success.inj
      ((nodeSem_creation _ "t" _ ⟨[[none]], .append, .never, none⟩ rfl rfl db hpre _).1 hrun)
  · refine .cons (t := []) trivial ?_ (.cons (t := [[none]]) trivial ?_ (.nil _))
    · exact (nodeSem_creation _ "t" _ ⟨[[none]], .append, .never, none⟩ rfl rfl _
        (by simp [withPre]) _).2 rfl
    · exact (nodeSem_incremental _ "t" _ ⟨[[none]], .append, .never, none⟩ rfl _ [] (by simp [withPre])
        rfl _).2 (.applied rfl ⟨_, rfl, List.Perm.refl _⟩)

/-! ## DAG exactness -/

/-- Schema of each available table. -/
abbrev Catalog := String → Option Schema

def Catalog.set (cat : Catalog) (n : String) (s : Schema) : Catalog :=
  fun x => if x = n then some s else cat x

/-- The database has every table of the catalog, and every row has the declared schema. -/
def Conforms (cat : Catalog) (db : Database) : Prop :=
  ∀ t s, cat t = some s → ∃ rows, db t = some rows ∧ ∀ r ∈ rows, Row.HasSchema r s

/-- Equality of databases up to row order of every table. -/
def DbEq (db db' : Database) : Prop :=
  ∀ x, (db x = none ∧ db' x = none) ∨ ∃ a b, db x = some a ∧ db' x = some b ∧ List.Perm a b

theorem DbEq.refl (db : Database) : DbEq db db := by
  intro x
  cases h : db x with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some a => exact Or.inr ⟨a, a, rfl, rfl, List.Perm.refl _⟩

theorem conforms_of_dbEq {cat : Catalog} {db db' : Database} (hc : Conforms cat db)
    (he : DbEq db db') : Conforms cat db' := by
  intro t k hk
  obtain ⟨rows, hr, hl⟩ := hc t k hk
  rcases he t with ⟨h1, _⟩ | ⟨a, b, ha, hb, hp⟩
  · rw [hr] at h1
    cases h1
  · rw [hr] at ha
    cases ha
    exact ⟨b, hb, fun r hr' => hl r (hp.mem_iff.2 hr')⟩

theorem dbEq_set {db db' : Database} {t t' : Table} (n : String) (he : DbEq db db')
    (hp : List.Perm t t') : DbEq (setTable db n t) (setTable db' n t') := by
  intro x
  by_cases hx : x = n
  · exact Or.inr ⟨t, t', by simp [setTable, hx], by simp [setTable, hx], hp⟩
  · simpa [setTable, hx] using he x

theorem conforms_set {cat : Catalog} {db : Database} {t : Table} {k : Schema} (n : String)
    (hc : Conforms cat db) (hl : ∀ r ∈ t, Row.HasSchema r k) :
    Conforms (cat.set n k) (setTable db n t) := by
  intro x k' hk
  by_cases hx : x = n
  · simp only [Catalog.set, hx, ↓reduceIte, Option.some.injEq] at hk
    subst hk
    exact ⟨t, by simp [setTable, hx], hl⟩
  · simp only [Catalog.set, hx, ↓reduceIte] at hk
    simpa [setTable, hx] using hc x k' hk

/-- Every node is in the exact fragment with respect to the schemas available at that
point: the catalog, extended by the output schema of each node. -/
def exactDag (g : Registry) (cat : Catalog) : List (String × Query) → Bool
  | [] => true
  | (n, q) :: rest =>
    match cat q.source with
    | some s =>
      match q.outSchema g s with
      | some os => q.exactB g s && exactDag g (cat.set n os) rest
      | none => false
    | none => false

/-- Canonical result of one exact node. -/
def stepExact (g : Registry) (q : Query) (db : Database) : Table :=
  match db q.source with
  | some rows => rows.filterMap (rowResult g q)
  | none => []

def runExact (g : Registry) : List (String × Query) → Database → Database
  | [], db => db
  | (n, q) :: rest, db => runExact g rest (setTable db n (stepExact g q db))

section
variable (env : Env) (hg : env.reg.Consistent)
include hg

theorem node_char (q : Query) (k : Schema) (hq : q.ExactIn env.reg k) (cat : Catalog)
    (hk : cat q.source = some k) (db : Database) (hc : Conforms cat db) :
    ∀ o, srcSem env q db o ↔ ∃ t, o = .success t ∧ List.Perm (stepExact env.reg q db) t := by
  obtain ⟨rows, hr, hl⟩ := hc _ _ hk
  have := exact_sem env hg q k hq db rows hr hl
  simpa [stepExact, hr] using this

omit hg in
theorem stepExact_perm (q : Query) (k : Schema) (cat : Catalog) (hk : cat q.source = some k)
    (db db' : Database) (hc : Conforms cat db) (he : DbEq db db') :
    List.Perm (stepExact env.reg q db) (stepExact env.reg q db') := by
  obtain ⟨rows, hr, _⟩ := hc _ _ hk
  rcases he q.source with ⟨h1, _⟩ | ⟨a, b, ha, hb, hp⟩
  · rw [hr] at h1
    cases h1
  · simp only [stepExact, ha, hb]
    exact hp.filterMap _

/-- 題名: 登録簿が整合しているとき、入力がカタログに適合するなら、失敗し得ないクエリのノードが出すどの行も、そのノードの出力の列の型に合う

With a consistent registry and an input that conforms to the catalogue, the result of an
exact node has the node's output schema. -/
theorem stepExact_schema (q : Query) (k os : Schema) (hq : q.ExactIn env.reg k) (cat : Catalog)
    (hk : cat q.source = some k) (hos : q.outSchema env.reg k = some os) (db : Database)
    (hc : Conforms cat db) : ∀ r ∈ stepExact env.reg q db, Row.HasSchema r os := by
  intro r hr
  obtain ⟨rows, hrows, hl⟩ := hc _ _ hk
  simp only [stepExact, hrows] at hr
  obtain ⟨a, ha, har⟩ := List.mem_filterMap.1 hr
  exact (exact_row hg hq (hl a ha)).2.2 r os har hos

omit hg in
theorem exactDag_cons {cat : Catalog} {n : String} {q : Query} {rest : List (String × Query)}
    (h : exactDag env.reg cat ((n, q) :: rest) = true) :
    ∃ k os, cat q.source = some k ∧ q.ExactIn env.reg k ∧ q.outSchema env.reg k = some os ∧
      exactDag env.reg (cat.set n os) rest = true := by
  simp only [exactDag] at h
  cases hk : cat q.source with
  | none => rw [hk] at h; cases h
  | some k =>
    cases hos : q.outSchema env.reg k with
    | none => simp [hk, hos] at h
    | some os =>
      simp only [hk, hos, Bool.and_eq_true] at h
      exact ⟨k, os, rfl, (Query.exactB_iff env.reg q k).1 h.1, hos, h.2⟩

/-- 題名: 登録簿が整合しているとき、結果が厳密に決まる範囲の全件置換のノードの並びは、カタログに適合するどの入力でも、成功して実行できる

With a consistent registry, an exact DAG succeeds on every input that conforms to the
catalogue (liveness of the model). The nodes are full-refresh nodes. -/
theorem exactDag_run :
    ∀ (nodes : List (String × Query)) (cat : Catalog), exactDag env.reg cat nodes = true →
      ∀ db, Conforms cat db →
        RunDag (nodeSem (srcSem env)) (tables nodes) db (.success (runExact env.reg nodes db))
  | [], _, _, db, _ => .nil db
  | (n, q) :: rest, cat, h, db, hc => by
    obtain ⟨k, os, hk, hq, hos, hrest⟩ := exactDag_cons env h
    rw [tables_cons]
    refine .step (a := NodeProgram.table q) ((node_char env hg q k hq cat hk db hc _).2 ⟨_, rfl, List.Perm.refl _⟩)
      (exactDag_run rest _ hrest _
        (conforms_set n hc (stepExact_schema env hg q k os hq cat hk hos db hc)))

/-- 題名: 登録簿が整合しているとき、結果が厳密に決まる範囲のノードの並びでは、カタログに適合する入力と、それと同じとみなせる入力に対する実行は、どちらも成功し、同じとみなせる結果になる

With a consistent registry, every run of an exact DAG from an input that conforms to the
catalogue, and from an input row-order-equal to it, succeeds with row-order-equal
results. -/
theorem exactDag_det :
    ∀ (nodes : List (String × Query)) (cat : Catalog), exactDag env.reg cat nodes = true →
      ∀ db db', Conforms cat db → DbEq db db' → ∀ o o',
        RunDag (nodeSem (srcSem env)) (tables nodes) db o →
        RunDag (nodeSem (srcSem env)) (tables nodes) db' o' →
        ∃ d d', o = .success d ∧ o' = .success d' ∧ DbEq d d'
  | [], _, _, db, db', _, he, o, o', h1, h2 => by
    cases h1
    cases h2
    exact ⟨_, _, rfl, rfl, he⟩
  | (n, q) :: rest, cat, h, db, db', hc, he, o, o', h1, h2 => by
    obtain ⟨k, os, hk, hq, hos, hrest⟩ := exactDag_cons env h
    have hc' := conforms_of_dbEq hc he
    have ch := node_char env hg q k hq cat hk db hc
    have ch' := node_char env hg q k hq cat hk db' hc'
    have hp := stepExact_perm env q k cat hk db db' hc he
    rw [tables_cons] at h1 h2
    cases h1 with
    | step hs1 hr1 =>
      cases h2 with
      | step hs2 hr2 =>
        obtain ⟨t, ht, hpt⟩ := (ch _).1 hs1
        cases ht
        obtain ⟨t', ht', hpt'⟩ := (ch' _).1 hs2
        cases ht'
        exact exactDag_det rest _ hrest _ _
          (conforms_set n hc fun r hr =>
            stepExact_schema env hg q k os hq cat hk hos db hc r (hpt.mem_iff.2 hr))
          (dbEq_set n he (hpt.symm.trans (hp.trans hpt'))) _ _ hr1 hr2
      | fail hf =>
        obtain ⟨_, hfe, _⟩ := (ch' _).1 hf
        cases hfe
      | diverge hf =>
        obtain ⟨_, hfe, _⟩ := (ch' _).1 hf
        cases hfe
    | fail hf =>
      obtain ⟨_, hfe, _⟩ := (ch _).1 hf
      cases hfe
    | diverge hf =>
      obtain ⟨_, hfe, _⟩ := (ch _).1 hf
      cases hfe

end

/-! ## Typing of a whole closure -/

/-- 意味: クエリ 1 つを、その時点で使えるテーブルのスキーマ（カタログ）に照らして型付けし、
出力の列の型の並びを返す。読むテーブルがカタログに無い、WHERE の条件の型が BOOL でない、
SELECT の式に型が付かない、のいずれかなら「なし」。

例: `SELECT amount FROM stg.orders` は、`stg.orders` が INT64 の 1 列なら、INT64 の 1 列。 -/
def typeQ (g : Registry) (cat : Catalog) (q : Query) : Option Schema :=
  match cat q.source with
  | some s => if q.filter.typeOf g s = some .bool then q.outSchema g s else none
  | none => none

/-- 意味: 増分実行のための宣言が、作成のクエリの出力の列 `os` に合っているかどうか。増分クエリを、
自分のテーブル `n` に列 `os` を与えたカタログで型付けした出力の列が `os` と同じであり、方式が
「キーによる更新と追加」ならキーの列がどれも `os` の列であること。更新前のテーブル、作成の
クエリ、増分クエリの列が同じであることを前提にした形式モデルであり、列の違い（スキーマの変更）は
扱わない。

例: 作成のクエリが 2 列、増分クエリが 3 列を出すなら false。キーが列 5 で列が 2 つなら false。 -/
def incrementalTyped (g : Registry) (cat : Catalog) (n : String) (os : Schema)
    (inc : Incremental Query) : Bool :=
  typeQ g (cat.set n os) inc.query == some os &&
    match inc.method with
    | .mergeByKey keys => keys.all fun k => decide (k < os.length)
    | _ => true

/-- 意味: 全件更新のクエリを別に持つ増分更新のノードで、そのクエリが、作成のクエリの出力の列
`os` に合っているかどうか。全件更新のクエリを、作成のクエリと同じカタログ（自分のテーブルを
含まない）で型付けした出力の列が `os` と同じであること。全件更新のクエリを別に持たなければ true。

例: 作成のクエリが 2 列、全件更新のクエリが 3 列を出すなら false。 -/
def refreshTyped (g : Registry) (cat : Catalog) (os : Schema) (inc : Incremental Query) : Bool :=
  match inc.refresh with
  | none => true
  | some r => typeQ g cat r == some os

/-- Every node is well typed with respect to the schemas available at that point (the
catalog, extended by the output schema of each node): the filter has type BOOL and the
SELECT list is well typed; an incremental query is typed with the node's own table having
the output schema of the creation query, and gives the same schema; a full-refresh query
of its own is typed like the creation query and gives the same schema. The result is the
catalog after the run. -/
def typeDag (g : Registry) (cat : Catalog) : List (String × NodeProgram Query) → Option Catalog
  | [] => some cat
  | (n, P) :: rest =>
    match typeQ g cat P.create with
    | some os =>
      if (match P.incremental with
          | none => true
          | some inc => incrementalTyped g cat n os inc && refreshTyped g cat os inc) then
        typeDag g (cat.set n os) rest
      else none
    | none => none

/-! ### Where the typing of a closure fails

`typeDag` answers only whether the whole closure is well typed. `typeCulprit` goes through
the nodes in the same order with the same catalogue and names the first node whose typing
fails, with the reason. -/

/-- 意味: ノード 1 つの型付けが失敗する理由。作成のクエリに型が付かない、増分クエリの出力の列が
作成のクエリの出力の列と違う（増分クエリに型が付かない場合を含む）、「キーによる更新と追加」の
キーが列の位置でない、のいずれか。

例: 作成のクエリが 2 列、増分クエリが 3 列を出すなら「増分クエリ」。キーが列 5 で列が 2 つなら
「キー 5 が列でない」。 -/
inductive TypeFault where
  /-- 意味: 作成のクエリに、その時点のカタログ（入力テーブルと、前のノードの出力の列）のもとで
  型が付かない。読むテーブルがカタログに無い、WHERE の条件が BOOL でない、SELECT の式に型が
  付かない、のいずれか。 -/
  | createQuery
  /-- 意味: 増分クエリを、自分のテーブルに作成のクエリの出力の列を与えたカタログで型付けした結果が、
  作成のクエリの出力の列と同じにならない（型が付かない場合を含む）。 -/
  | incrementalQuery
  /-- 意味: 「キーによる更新と追加」のキー `key` が、テーブルの列の位置でない（列の数以上である）。
  増分クエリの出力の列は作成のクエリのものと合っている。 -/
  | keyOutOfRange (key : Nat)
  /-- 意味: 全件更新のクエリ（ノードが別に持つもの）を、作成のクエリと同じカタログで型付けした
  結果が、作成のクエリの出力の列と同じにならない（型が付かない場合を含む）。増分クエリとキーは
  合っている。 -/
  | refreshQuery
  deriving DecidableEq, Repr

/-- 意味: 増分実行のための宣言 `inc` が作成のクエリの出力の列 `os` に合わない理由を求める。合って
いれば「なし」。先に増分クエリの出力の列を見て、それが合っていれば、列の位置でない最初のキーを
見る。

例: 増分クエリの出力の列が違えば「増分クエリ」。列は合っていて、キーが列 0 と列 5、列が 2 つなら
「キー 5 が列でない」。 -/
def incrementalFault (g : Registry) (cat : Catalog) (n : String) (os : Schema)
    (inc : Incremental Query) : Option TypeFault :=
  if typeQ g (cat.set n os) inc.query ≠ some os then some .incrementalQuery
  else
    match inc.method with
    | .mergeByKey keys => (keys.find? fun k => !decide (k < os.length)).map .keyOutOfRange
    | _ => none

/-- 意味: ノード 1 つ（名前 `n`、定義 `P`）を、その時点のカタログ `cat` のもとで型付けする。型が
付けば出力の列の型の並び、付かなければその理由。`typeDag` がノードごとに行う検査と同じ内容を、
理由つきで返す（`typeNode_ok_iff`）。

例: 作成のクエリが読むテーブルがカタログに無ければ、理由「作成のクエリ」。 -/
def typeNode (g : Registry) (cat : Catalog) (n : String) (P : NodeProgram Query) :
    Except TypeFault Schema :=
  match typeQ g cat P.create with
  | none => .error .createQuery
  | some os =>
    match P.incremental with
    | none => .ok os
    | some inc =>
      match incrementalFault g cat n os inc with
      | none => if refreshTyped g cat os inc then .ok os else .error .refreshQuery
      | some f => .error f

/-- 意味: 依存の順に並んだノードの一覧を、`typeDag` と同じ順・同じカタログの更新でたどり、型付けに
最初に失敗するノードの名前と理由を返す。どのノードも型が付けば「なし」。

例: `stg.orders` は型が付き、次の `mart.sales` の増分クエリの列が合わなければ、
（`mart.sales`、「増分クエリ」）。 -/
def typeCulprit (g : Registry) (cat : Catalog) :
    List (String × NodeProgram Query) → Option (String × TypeFault)
  | [] => none
  | (n, P) :: rest =>
    match typeNode g cat n P with
    | .ok os => typeCulprit g (cat.set n os) rest
    | .error f => some (n, f)

/-- 題名: 増分更新の型の誤りが無いのは型が合うとき、かつそのときに限り、誤りが「増分クエリ」になるのは増分クエリの出力の型が合わないとき、かつそのときに限り、「キーの範囲外」ならそのキーは列の数以上である

**増分の宣言が合わない理由が無いのは、`incrementalTyped` が成り立つとき、ちょうどそのとき
である。** 理由があるとき、それは次のとおりである: 「増分クエリ」は増分クエリの出力の列が作成の
クエリのものと違うとき。「キー k が列でない」は、増分クエリの列は合っていて、方式が「キーによる
更新と追加」で、k がそのキーの一つであり列の位置でないとき。

変数:
* `g` — 関数の登録簿。例: 製品の関数レジストリ
* `cat` — その時点で使えるテーブルの列の型の表。例: 入力テーブルと前のノードの出力の列
* `n` — ノードの名前。例: `mart.sales`
* `os` — 作成のクエリの出力の列の型の並び。例: INT64 の 2 列
* `inc` — 増分実行のための宣言。例: 増分クエリと方式「キーによる更新と追加」（キーは列 0）
* `k` — 列の位置でないと報告されたキー。例: 5
* `keys` — 宣言されたキーの一覧。例: 列 0 と列 5 -/
theorem incrementalFault_spec (g : Registry) (cat : Catalog) (n : String) (os : Schema)
    (inc : Incremental Query) :
    (incrementalFault g cat n os inc = none ↔ incrementalTyped g cat n os inc = true) ∧
    (incrementalFault g cat n os inc = some .incrementalQuery ↔
      typeQ g (cat.set n os) inc.query ≠ some os) ∧
    (∀ k, incrementalFault g cat n os inc = some (.keyOutOfRange k) →
      typeQ g (cat.set n os) inc.query = some os ∧
        ∃ keys, inc.method = .mergeByKey keys ∧ k ∈ keys ∧ ¬ k < os.length) := by
  unfold incrementalFault incrementalTyped
  by_cases hq : typeQ g (cat.set n os) inc.query = some os
  · cases hm : inc.method with
    | append => simp [hq]
    | other name => simp [hq]
    | mergeByKey keys =>
      refine ⟨?_, by simp [hq], fun k hk => ?_⟩
      · simp [hq, List.find?_eq_none]
      · simp only [hq, ne_eq, not_true_eq_false, ↓reduceIte, Option.map_eq_some_iff,
          TypeFault.keyOutOfRange.injEq] at hk
        obtain ⟨k', hf, rfl⟩ := hk
        have hmem := List.mem_of_find?_eq_some hf
        have hp := List.find?_some hf
        exact ⟨hq, keys, rfl, hmem, by simpa using hp⟩
  · simp [hq]

/-- 題名: ノードの出力の型がある並びになるのは、作成のクエリの出力の型がその並びで、増分更新があればその増分クエリと全件更新のクエリにも型が合うとき、かつそのときに限る

**ノードの型付けが成功するのは、`typeDag` がそのノードについて確かめる条件が成り立つとき、
ちょうどそのときである。** すなわち、作成のクエリに型が付き、増分の宣言があればそれが作成の
クエリの出力の列に合っていて（`incrementalTyped`）、全件更新のクエリを別に持てばそれも作成の
クエリの出力の列に合っている（`refreshTyped`）とき。

変数:
* `g` — 関数の登録簿。例: 製品の関数レジストリ
* `cat` — その時点で使えるテーブルの列の型の表。例: 入力テーブルと前のノードの出力の列
* `n` — ノードの名前。例: `mart.sales`
* `P` — ノードの定義。例: 作成のクエリと増分の宣言
* `os` — 出力の列の型の並び。例: INT64 の 2 列
* `inc` — 増分実行のための宣言（あれば）。例: 増分クエリと方式「追加」 -/
theorem typeNode_ok_iff (g : Registry) (cat : Catalog) (n : String) (P : NodeProgram Query)
    (os : Schema) :
    typeNode g cat n P = .ok os ↔
      typeQ g cat P.create = some os ∧
        ∀ inc, P.incremental = some inc →
          incrementalTyped g cat n os inc = true ∧ refreshTyped g cat os inc = true := by
  unfold typeNode
  cases hc : typeQ g cat P.create with
  | none => simp
  | some os' =>
    cases hi : P.incremental with
    | none => simp
    | some inc =>
      cases hf : incrementalFault g cat n os' inc with
      | none =>
        have hty := (incrementalFault_spec g cat n os' inc).1.1 hf
        cases hr : refreshTyped g cat os' inc with
        | true =>
          simp only [hf, hr, ↓reduceIte, Except.ok.injEq]
          constructor
          · intro h
            subst h
            exact ⟨rfl, fun inc' hinc' => by cases hinc'; exact ⟨hty, hr⟩⟩
          · rintro ⟨hos, _⟩
            cases hos
            simp
        | false =>
          simp only [hf, hr]
          constructor
          · intro h
            simp at h
          · rintro ⟨hos, hall⟩
            cases hos
            have h2 := (hall inc rfl).2
            rw [hr] at h2
            cases h2
      | some f =>
        simp only [hf]
        constructor
        · intro h
          simp at h
        · rintro ⟨hos, hall⟩
          cases hos
          rw [(incrementalFault_spec g cat n _ inc).1.2 (hall inc rfl).1] at hf
          cases hf

/-- 題名: 型の合わない最初のノードとして挙がるノードは、それより前のノードには型が付き、そのノード自身で型の誤りが起きるノードである

**型付けに失敗したノードがあるとき、そのノードは一覧のノードであり、それより前のノードは
すべて型が付き、そのノードは、前のノードの出力の列を加えたカタログのもとで、示された理由で型が
付かない。** `typeCulprit` が（`n`、`f`）を返すなら、一覧は `pre ++ (n, P) :: post` と分けられ、
`pre` は同じカタログ `cat` から始めて型が付き（`typeDag` が成功し、カタログ `cat'` を与える）、
ノード `n` の型付けは `cat'` のもとで理由 `f` で失敗する。

変数:
* `g` — 関数の登録簿。例: 製品の関数レジストリ
* `cat` — 入力テーブルの列の型の表。例: コンパイル成果物のカタログ
* `ns` — 依存の順に並んだノードの一覧。例: `stg.orders`、`mart.sales`
* `n` — 型付けに最初に失敗するノードの名前。例: `mart.sales`
* `f` — 失敗の理由。例: 「増分クエリ」
* `pre` — そのノードより前のノードの並び。例: `stg.orders`
* `P` — そのノードの定義。例: 作成のクエリと増分の宣言
* `post` — そのノードより後のノードの並び。例: 空
* `cat'` — 前のノードの出力の列を加えたカタログ。例: `stg.orders` の列を加えたカタログ -/
theorem typeCulprit_spec (g : Registry) :
    ∀ (ns : List (String × NodeProgram Query)) (cat : Catalog) (n : String) (f : TypeFault),
      typeCulprit g cat ns = some (n, f) →
      ∃ pre P post cat', ns = pre ++ (n, P) :: post ∧ typeDag g cat pre = some cat' ∧
        typeNode g cat' n P = .error f
  | [], cat, n, f, h => by simp [typeCulprit] at h
  | (m, Q) :: rest, cat, n, f, h => by
    unfold typeCulprit at h
    cases ht : typeNode g cat m Q with
    | error f' =>
      simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], Q, rest, cat, rfl, rfl, ht⟩
    | ok os =>
      simp only [ht] at h
      obtain ⟨pre, P, post, cat', hsplit, hpre, hfail⟩ := typeCulprit_spec g rest _ n f h
      obtain ⟨hq, hinc⟩ := (typeNode_ok_iff g cat m Q os).1 ht
      refine ⟨(m, Q) :: pre, P, post, cat', by rw [hsplit]; rfl, ?_, hfail⟩
      unfold typeDag
      cases hi : Q.incremental with
      | none => simp [hq, hpre]
      | some inc => simp [hq, hinc inc hi, hpre]

/-- 題名: ノードの並びに型が付かないのは、型の合わない最初のノードがあるとき、かつそのときに限る

**閉包の型付けが失敗するのは、型付けに失敗するノードが見つかるとき、ちょうどそのとき
である。** `typeDag` が「なし」を返すことと、`typeCulprit` がノードと理由を返すことは同値である。
型が合わない閉包には、必ず原因のノードがあり、原因のノードが報告されるのは型が合わない閉包だけ
である。

変数:
* `g` — 関数の登録簿。例: 製品の関数レジストリ
* `ns` — 依存の順に並んだノードの一覧。例: `stg.orders`、`mart.sales`
* `cat` — 入力テーブルの列の型の表。例: コンパイル成果物のカタログ
* `x` — 型付けに最初に失敗するノードの名前と理由。例: （`mart.sales`、「増分クエリ」） -/
theorem typeDag_none_iff_culprit (g : Registry) :
    ∀ (ns : List (String × NodeProgram Query)) (cat : Catalog),
      typeDag g cat ns = none ↔ ∃ x, typeCulprit g cat ns = some x
  | [], cat => by simp [typeDag, typeCulprit]
  | (m, Q) :: rest, cat => by
    unfold typeDag typeCulprit
    cases ht : typeNode g cat m Q with
    | error f =>
      have hno : ∀ os, ¬ (typeQ g cat Q.create = some os ∧
          ∀ inc, Q.incremental = some inc →
            incrementalTyped g cat m os inc = true ∧ refreshTyped g cat os inc = true) := by
        intro os hok
        rw [(typeNode_ok_iff g cat m Q os).2 hok] at ht
        cases ht
      cases hq : typeQ g cat Q.create with
      | none => simp
      | some os =>
        cases hi : Q.incremental with
        | none => exact absurd ⟨hq, by simp [hi]⟩ (hno os)
        | some inc =>
          have : (incrementalTyped g cat m os inc && refreshTyped g cat os inc) = false := by
            cases hb : (incrementalTyped g cat m os inc && refreshTyped g cat os inc) with
            | false => rfl
            | true =>
              exact absurd ⟨hq, fun inc' hinc' => by
                rw [hi] at hinc'
                cases hinc'
                simpa using hb⟩ (hno os)
          simp [this]
    | ok os =>
      obtain ⟨hq, hinc⟩ := (typeNode_ok_iff g cat m Q os).1 ht
      have ih := typeDag_none_iff_culprit g rest (cat.set m os)
      cases hi : Q.incremental with
      | none => simpa [hq, hi] using ih
      | some inc => simpa [hq, hi, hinc inc hi] using ih

/-! ## The expected schema of the existing table of an incremental node

An incremental run starts from a table that already exists. The model types that table —
the state before the run — with the output schema of the node's creation query
(`typeDag`, `incrementalTyped`): the incremental query is typed with the node's own table
at that schema and must give the same schema. This section names that schema as a thing
of its own, so that the verification report can say **which table must have which
schema** (`expectedTables`).

* **Derived, never declared a second time.** The expected schema of an incremental node is
  computed from the output of its creation query: the column types in order from the
  typing of the closure, the column names from the SQL analysis (the translation derives
  the output column names of a translated node, `GoogleSql.Resolved.derivedColumns`, and does not
  connect them to the expected tables, because it translates no incremental node; they are
  "not provided" here, never invented), the kind of
  relation (always a table: only incremental nodes have an expected table, and an
  incremental node is a table), and whether a column
  may hold NULL (every column may: the value model lets NULL have every type). Other
  attributes of a table that change the result of an update — partitioning, clustering,
  partition filters — are declared features without formal meaning and make the node
  unsupported, so the expected table has none.
* **An outside confirmation, and today report content only.** That the real table has this
  schema is not established by Flowtract, which never reads a warehouse: it is a premise
  about the state before the run, to be confirmed outside (adding a column to the
  production table, back-filling it, are outside Flowtract). The report lists the expected
  tables; nothing ever states that an actual schema was compared. **The premise is not a
  hypothesis of any generated proof goal**: `Verification.genGoal` does not mention
  `PreConforms`, so a proof cannot use it, and what it expresses is a premise about the
  fidelity of the model (the formal model gives the existing table the columns of the
  creation query) that the report names. Whether the generated goal is to get the shape
  hypothesis is an open item for the owner.
* **Shape only.** The premise (`PreConforms`) says that the rows of the existing table have
  the expected column types. It says nothing about which rows there are
  (`preConforms_shape_only`, a supporting theorem that follows almost directly from the
  definition). A property of the rows of the state before the run is a stated assumption
  of the specification, as before.
* **Kept by one run, within the exact fragment.** For one node whose queries are in the
  exact fragment and well typed, and one run: if the input of that run has the schemas of
  the catalogue (a hypothesis) and the existing table has the expected schema, the table
  after the run — first creation, incremental run or full refresh — has it again
  (`exactNode_keeps_schema`). That this lifts to repeated runs and to the whole closure
  (the outputs of upstream nodes conforming to the catalogue) is not proved; and no
  theorem connects `expectedTables_derived` with it (it needs that the catalogue does not
  contain the node's own table, which `expectedTables_derived` does not give). Outside
  the exact fragment nothing of the kind is proved (a query whose ORDER BY/LIMIT
  the model leaves open has every outcome in the model).
* **Not available is said, not shown as empty.** If the closure is not well typed, no
  expected table is computed: `expectedTables` answers "not available", never a partial
  list (`expectedTables_available_iff`).
* **Matching of columns (open; not built in E2, E3 or E4).** The statements the frameworks generate match
  the columns of the incremental query to those of the table by name; the model appends
  and merges rows by position. The conservative rule for now: the output columns of the
  incremental query — and of a full-refresh query of its own — must equal the expected
  columns in names, order and types; anything else is unsupported. Types and order are
  checked by `incrementalTyped` / `refreshTyped`; the comparison of names needs the
  analysed SQL of the incremental query and is not defined: the translation refuses every
  closure with an incremental node before any query is analysed (`Flowtract.TrustBoundary`). -/

/-- 意味: 既にあるリレーションの種別。期待するスキーマを持つのは増分更新のノードだけで、その
更新前の状態は必ずテーブルなので、値は「テーブル」だけである（報告書が種別を明示するために置く）。

例: `mart.orders_current` はテーブル。 -/
inductive RelationKind where
  /-- 意味: テーブル。 -/
  | table
  deriving DecidableEq, Repr

/-- 意味: 既にあるテーブルに期待する列一つ。列の名前（SQL の解析から得られるまでは「提供されて
いない」）、型、NULL を持ちうるかどうか。

例: 名前 `order_id`、型 INT64、NULL を持ちうる。 -/
structure ExpectedColumn where
  /-- 意味: 列の名前。SQL の解析（E2）が作成のクエリの出力の列の名前を与えるまでは「なし」
  （提供されていない。推測で埋めない）。 -/
  name : Option String
  /-- 意味: 列の型。作成のクエリの出力の、その位置の列の型。 -/
  type : SqlType
  /-- 意味: この列が NULL を持ちうるかどうか。現在の値のモデルでは、NULL はどの型にも属するので、
  どの列も「持ちうる」。 -/
  nullable : Bool
  deriving DecidableEq, Repr

/-- The schema the existing table of an incremental node is expected to have.

意味: 増分更新のノードの、既にあるテーブル（更新前の状態）に期待するスキーマ。どのテーブルか、
リレーションの種別、列の並び（名前、型、NULL を持ちうるか。順序も含む）。成果物と SQL から
導出するもので、利用者が別に宣言するものではない。実際のテーブルがこのとおりであることは、
Flowtract は確かめない（外部で確認する事項）。

例: テーブル `mart.orders_current`、種別はテーブル、列は（`order_id` INT64）、（`amount_cents`
INT64）の順。 -/
structure ExpectedTable where
  /-- 意味: 期待を当てはめるテーブルの名前（増分更新のノードの名前）。 -/
  table : String
  /-- 意味: リレーションの種別。増分更新のノードでは、テーブル。 -/
  kind : RelationKind
  /-- 意味: 期待する列の並び（順序を含む）。 -/
  columns : List ExpectedColumn
  deriving DecidableEq, Repr

/-- 意味: 期待するテーブルの、列の型の並び（形式モデルのスキーマ）。 -/
def ExpectedTable.schema (e : ExpectedTable) : Schema := e.columns.map (·.type)

/-- 意味: 増分更新のノード `n` の、既にあるテーブルに期待するスキーマを、作成のクエリの出力の列の
型の並び `os` と、列の名前 `names`（SQL の解析から。まだ得られなければ「なし」）から作る。名前は、
数が列の数と合うときだけ付ける。合わなければ、名前は「提供されていない」とする（別の名前を
当てはめない）。

例: `os` が（INT64、INT64）、名前が `order_id`、`amount_cents` なら、その 2 列。 -/
def expectedTable (n : String) (names : Option (List String)) (os : Schema) : ExpectedTable :=
  { table := n, kind := .table
    columns :=
      match names with
      | some ns =>
        if ns.length = os.length then (ns.zip os).map fun x => ⟨some x.1, x.2, true⟩
        else os.map fun t => ⟨none, t, true⟩
      | none => os.map fun t => ⟨none, t, true⟩ }

/-- 題名: 期待するテーブルのスキーマは、それを作るときに与えた出力の型そのものである

補助定理: 期待するテーブルの列の型の並びは、作成のクエリの出力の列の型の並びそのもので
ある（列の名前が得られているかどうかに依らない）。

変数:
* `n` — 増分更新のノードの名前。例: `mart.orders_current`
* `names` — 作成のクエリの出力の列の名前（あれば）。例: `order_id`、`amount_cents`
* `os` — 作成のクエリの出力の列の型の並び。例: INT64 の 2 列 -/
theorem expectedTable_schema (n : String) (names : Option (List String)) (os : Schema) :
    (expectedTable n names os).schema = os := by
  unfold expectedTable ExpectedTable.schema
  cases names with
  | none => simp [List.map_map, Function.comp_def]
  | some ns =>
    by_cases h : ns.length = os.length
    · simp only [h, ↓reduceIte, List.map_map, Function.comp_def]
      exact List.map_snd_zip (Nat.le_of_eq h.symm)
    · simp [h, List.map_map, Function.comp_def]

/-- The expected tables of a closure: one for every incremental node, in dependency order,
each with the output schema of its creation query. The nodes are gone through as `typeDag`
does, with the same catalogue. If the typing of a node fails, the answer is "not
available": no partial list is given.

意味: 依存閉包の増分更新のノードそれぞれについて、既にあるテーブルに期待するスキーマの一覧
（依存の順）。`typeDag` と同じ順・同じカタログの更新でノードをたどり、増分更新のノードごとに、
作成のクエリの出力の列から期待するテーブルを作る。型付けに失敗するノードがあれば、答えは
「提供できない」（`none`）であり、途中までの一覧を返すことはない（一部だけの一覧を、全部であるかの
ように見せない）。`names` は、ノードの名前から、その作成のクエリの出力の列の名前を与える（SQL の
解析から。得られなければ「なし」）。

例: `stg.orders`（ビュー）、`mart.orders_current`（増分更新）の閉包なら、`mart.orders_current` の
1 件。`mart.orders_current` の増分クエリの列が合わなければ「提供できない」。 -/
def expectedTables (g : Registry) (names : String → Option (List String)) (cat : Catalog) :
    List (String × NodeProgram Query) → Option (List ExpectedTable)
  | [] => some []
  | (n, P) :: rest =>
    match typeNode g cat n P with
    | .ok os =>
      (expectedTables g names (cat.set n os) rest).map fun es =>
        (if P.incremental.isSome then [expectedTable n (names n) os] else []) ++ es
    | .error _ => none

/-- 題名: 先頭のノードに型が付けば、並び全体の型付けは、そのノードの出力をカタログに加えて残りを型付けしたものである

補助定理: ノード 1 つの型付けが成功するとき、`typeDag` は、そのノードの出力の列を加えた
カタログで残りのノードを調べた結果と同じである。

変数:
* `g` — 関数の登録簿。例: 製品の関数レジストリ
* `cat` — その時点のカタログ。例: 入力テーブルの列の型の表
* `n` — ノードの名前。例: `stg.orders`
* `P` — ノードの定義。例: 作成のクエリだけを持つ定義
* `rest` — 後のノードの並び。例: `mart.orders_current`
* `os` — そのノードの出力の列の型の並び。例: INT64 の 2 列 -/
theorem typeDag_cons_ok (g : Registry) (cat : Catalog) (n : String) (P : NodeProgram Query)
    (rest : List (String × NodeProgram Query)) (os : Schema) (h : typeNode g cat n P = .ok os) :
    typeDag g cat ((n, P) :: rest) = typeDag g (cat.set n os) rest := by
  obtain ⟨hq, hinc⟩ := (typeNode_ok_iff g cat n P os).1 h
  conv => lhs; unfold typeDag
  cases hi : P.incremental with
  | none => simp [hq]
  | some inc => simp [hq, hinc inc hi]

/-- 題名: 既存のテーブルの期待するスキーマを導出できるのは、ノードの並び全体に型が付くとき、かつそのときに限る

**期待するテーブルの一覧が提供されるのは、閉包の型付けが成功するとき、ちょうどそのときで
ある。** 型の合わない閉包について、途中までの一覧が返ることは無い。

変数:
* `g` — 関数の登録簿。例: 製品の関数レジストリ
* `names` — ノードの名前から、作成のクエリの出力の列の名前を与える対応。例: SQL の解析の結果
* `nodes` — 依存の順に並んだノードの一覧。例: `stg.orders`、`mart.orders_current`
* `cat` — 入力テーブルの列の型の表。例: コンパイル成果物のカタログ -/
theorem expectedTables_available_iff (g : Registry) (names : String → Option (List String)) :
    ∀ (nodes : List (String × NodeProgram Query)) (cat : Catalog),
      (expectedTables g names cat nodes).isSome = (typeDag g cat nodes).isSome
  | [], cat => by simp [expectedTables, typeDag]
  | (n, P) :: rest, cat => by
    unfold expectedTables
    cases ht : typeNode g cat n P with
    | ok os =>
      rw [typeDag_cons_ok g cat n P rest os ht]
      simpa using expectedTables_available_iff g names rest (cat.set n os)
    | error f =>
      have hne : ∀ os, typeNode g cat n P ≠ .ok os := by simp [ht]
      cases hd : typeDag g cat ((n, P) :: rest) with
      | none => rfl
      | some c =>
        exfalso
        unfold typeDag at hd
        cases hq : typeQ g cat P.create with
        | none => simp [hq] at hd
        | some os =>
          refine hne os ((typeNode_ok_iff g cat n P os).2 ⟨hq, ?_⟩)
          intro inc hi
          simp only [hq, hi] at hd
          by_cases hc : incrementalTyped g cat n os inc && refreshTyped g cat os inc
          · simpa using hc
          · simp [hc] at hd

/-- 題名: 期待するテーブルの一覧は、依存の順に並んだ増分更新のノードを、ちょうど 1 回ずつ残らず挙げる

**提供された期待するテーブルの一覧の名前の並びは、閉包のノードのうち増分更新のものの名前の並びと
同じである。** 挙がらない増分更新のノードは無い。

変数:
* `g` — 関数の登録簿。例: 製品の関数レジストリ
* `names` — ノードの名前から、作成のクエリの出力の列の名前を与える対応。例: SQL の解析の結果
* `nodes` — 依存の順に並んだノードの一覧。例: `stg.orders`、`mart.orders_current`
* `cat` — 入力テーブルの列の型の表。例: コンパイル成果物のカタログ
* `es` — 提供された一覧。例: `mart.orders_current` の 1 件 -/
theorem expectedTables_complete (g : Registry) (names : String → Option (List String)) :
    ∀ (nodes : List (String × NodeProgram Query)) (cat : Catalog) (es : List ExpectedTable),
      expectedTables g names cat nodes = some es →
      es.map (·.table) = (nodes.filter fun x => x.2.incremental.isSome).map (·.1)
  | [], cat, es, h => by
    simp only [expectedTables, Option.some.injEq] at h
    subst h
    rfl
  | (n, P) :: rest, cat, es, h => by
    unfold expectedTables at h
    split at h
    · rename_i os _
      cases hr : expectedTables g names (cat.set n os) rest with
      | none => simp [hr] at h
      | some es' =>
        simp only [hr, Option.map_some, Option.some.injEq] at h
        subst h
        have ih := expectedTables_complete g names rest _ es' hr
        by_cases hi : P.incremental.isSome <;> simp [hi, ih, expectedTable]
    · cases h

/-- 題名: 型の付く増分更新のノードでは、増分クエリと全件更新のクエリの出力の列の型は、数も順序も、作成のクエリのものと同じである

**ノードの型付けが成功したなら、増分クエリの出力の列の型の並びも、別に持つ全件更新のクエリの出力の
列の型の並びも、作成のクエリの出力の列の型の並びとちょうど同じである。** 既にあるテーブルに期待する
列の型の並びは、この並びである（`expectedTables_derived`）。

述べていないこと: 列の名前。形式モデルのクエリは、出力の列の名前を持たない。

変数:
* `g` — 関数の登録簿。例: 製品の関数レジストリ
* `cat` — その時点で使えるテーブルの列の型の表。例: 入力テーブルと前のノードの出力の列
* `n` — ノードの名前。例: `mart.orders_current`
* `P` — ノードの定義。例: 作成のクエリと増分の宣言
* `os` — 作成のクエリの出力の列の型の並び。例: INT64 の 2 列
* `inc` — 増分実行のための宣言。例: 増分クエリと方式「追加」
* `r` — 別に持つ全件更新のクエリ。例: 全件更新の指定つきで描画した SELECT -/
theorem typeNode_same_columns (g : Registry) (cat : Catalog) (n : String)
    (P : NodeProgram Query) (os : Schema) (h : typeNode g cat n P = .ok os)
    (inc : Incremental Query) (hi : P.incremental = some inc) :
    typeQ g cat P.create = some os ∧ typeQ g (cat.set n os) inc.query = some os ∧
      ∀ r, inc.refresh = some r → typeQ g cat r = some os := by
  obtain ⟨hc, hinc⟩ := (typeNode_ok_iff g cat n P os).1 h
  obtain ⟨h1, h2⟩ := hinc inc hi
  simp only [incrementalTyped, Bool.and_eq_true, beq_iff_eq] at h1
  refine ⟨hc, h1.1, fun r hr => ?_⟩
  simpa [refreshTyped, hr] using h2

/-- 題名: 導出した既存のテーブルの期待するスキーマは、どれも、増分更新のノードの、作成のクエリの出力の型から導いたテーブルの型である

**提供された期待するテーブルの一覧に挙がるのは、閉包の増分更新のノードだけであり、その列の型の
並びは、そのノードの作成のクエリを、その時点のカタログ（入力テーブルと、前のノードの出力の列）で
型付けした出力の列そのものである。** 種別は必ずテーブルである。利用者が宣言した値や、要件の文から
取った値は入らない。

変数:
* `g` — 関数の登録簿。例: 製品の関数レジストリ
* `names` — ノードの名前から、作成のクエリの出力の列の名前を与える対応。例: SQL の解析の結果
* `nodes` — 依存の順に並んだノードの一覧。例: `stg.orders`、`mart.orders_current`
* `cat` — 入力テーブルの列の型の表。例: コンパイル成果物のカタログ
* `es` — 提供された一覧。例: `mart.orders_current` の 1 件
* `e` — 一覧に挙がった、期待するテーブル。例: `mart.orders_current` の 2 列
* `pre` — そのノードより前のノードの並び。例: `stg.orders`
* `P` — そのノードの定義。例: 作成のクエリと増分の宣言
* `post` — そのノードより後のノードの並び。例: 空
* `cat'` — 前のノードの出力の列を加えたカタログ。例: `stg.orders` の列を加えたカタログ -/
theorem expectedTables_derived (g : Registry) (names : String → Option (List String)) :
    ∀ (nodes : List (String × NodeProgram Query)) (cat : Catalog) (es : List ExpectedTable)
      (e : ExpectedTable), expectedTables g names cat nodes = some es → e ∈ es →
      ∃ pre P post cat', nodes = pre ++ (e.table, P) :: post ∧ P.incremental.isSome = true ∧
        e.kind = .table ∧ typeDag g cat pre = some cat' ∧
        typeNode g cat' e.table P = .ok e.schema ∧ typeQ g cat' P.create = some e.schema
  | [], cat, es, e, hes, h => by
    simp only [expectedTables, Option.some.injEq] at hes
    subst hes
    cases h
  | (n, P) :: rest, cat, es, e, hes, h => by
    unfold expectedTables at hes
    cases ht : typeNode g cat n P with
    | error f => simp [ht] at hes
    | ok os =>
      simp only [ht, Option.map_eq_some_iff] at hes
      obtain ⟨es', hes', rfl⟩ := hes
      rcases List.mem_append.1 h with hl | hr
      · by_cases hinc : P.incremental.isSome = true
        · simp only [hinc, ↓reduceIte, List.mem_singleton] at hl
          subst hl
          refine ⟨[], P, rest, cat, rfl, hinc, rfl, rfl, ?_, ?_⟩
          · rw [expectedTable_schema]
            exact ht
          · rw [expectedTable_schema]
            exact ((typeNode_ok_iff g cat n P os).1 ht).1
        · simp [hinc] at hl
      · obtain ⟨pre, P', post, cat', hsplit, hinc', hkind, hpre, hnode, hq'⟩ :=
          expectedTables_derived g names rest _ es' e hes' hr
        refine ⟨(n, P) :: pre, P', post, cat', by rw [hsplit]; rfl, hinc', hkind, ?_, hnode, hq'⟩
        rw [typeDag_cons_ok g cat n P pre os ht]
        exact hpre

/-- The premise about the tables that already exist: where an expected table exists in the
input database, its rows have the expected column types. A table that does not exist
satisfies it.

意味: 既にあるテーブルについての前提。入力のデータベースで、期待するテーブルの一覧のどのテーブルに
ついても、それが存在するなら、そのどの行も、期待する列の型の並びに合っている。テーブルが存在
しない場合は、何も求めない。行の内容（どの行があるか、値が何か）については、型のほかには何も
述べない。実際のテーブルがこの前提を満たすことは、Flowtract は確かめない（外部で確認する事項）。

例: `mart.orders_current` に 2 行あり、どちらも（INT64、INT64）の行なら成り立つ。0 行でも、
テーブルが無くても成り立つ。 -/
def PreConforms (E : List ExpectedTable) (db : Database) : Prop :=
  ∀ e ∈ E, ∀ pre, db e.table = some pre → ∀ r ∈ pre, Row.HasSchema r e.schema

/-- 題名: 既存のテーブルについてのスキーマの前提から言える性質は、同じテーブルに別の形の期待が並んでいなければ、期待するスキーマの形を持つどの表にも成り立つ（形以外のことは持ち込まない）

補助定理（定義からほぼ直接に従う）。**The premise about the existing tables constrains
their shape only.** When no other entry of the list expects
another schema of the same table, whatever follows from it about the existing table of an
incremental node holds for every table whose rows have the expected column types — whichever rows these are, an empty table included.

**同じテーブルに別の形の期待が一覧に並んでいなければ、既にあるテーブルについての前提から、そのテーブルについて
導けることは、期待する列の型に合う行からなるどのテーブルについても成り立つ。** したがって、この前提は、行の内容についての性質
（どの行があるか、重複が無い、ある値の範囲にある、など）を、型のほかには何も与えない。そうした
性質は、仕様に明示した前提として書かなければ使えない。これは `PreConforms` の定義（行の型だけを
述べる）を言い換えたものに近く、要件の条件を成立させる定理としては数えない。また、`PreConforms` は、
現在、生成される証明目標（`Verification.genGoal`）のどの仮定にも現れない。

変数:
* `E` — 期待するテーブルの一覧。例: `mart.orders_current` の 2 列
* `db` — 前提を満たす、ある入力のデータベース。例: `mart.orders_current` に 2 行ある入力
* `e` — 一覧の、期待するテーブルの一つ。例: `mart.orders_current`
* `e'` — 一覧の、同じテーブルについての項目（あれば、列の型の並びが同じ）。例: 同じ項目
* `Q` — 既にあるテーブルの内容についての任意の性質。例: 「注文 ID に重複が無い」
* `db'` — 前提を満たす任意の入力のデータベース。例: `mart.orders_current` に 3 行ある入力
* `t` — 期待する列の型に合う行からなる任意のテーブル。例: 同じ注文 ID の行を 2 つ持つテーブル -/
theorem preConforms_shape_only (E : List ExpectedTable) (db : Database) (h : PreConforms E db)
    (e : ExpectedTable) (hE : ∀ e' ∈ E, e'.table = e.table → e'.schema = e.schema)
    (Q : Table → Prop)
    (hQ : ∀ db', PreConforms E db' → ∀ t, db' e.table = some t → Q t)
    (t : Table) (ht : ∀ r ∈ t, Row.HasSchema r e.schema) : Q t := by
  refine hQ (withPre db e.table (some t)) ?_ t (by simp [withPre])
  intro e' he' pre hpre r hr
  by_cases hx : e'.table = e.table
  · simp only [withPre, hx, ↓reduceIte, Option.some.injEq] at hpre
    subst hpre
    rw [hE e' he' hx]
    exact ht r hr
  · simp only [withPre, hx, ↓reduceIte] at hpre
    exact h e' he' pre hpre r hr

/-- 題名: 意味のある更新方式では、既存の行と増分クエリの結果の行がスキーマに合えば、成功した結果の行もスキーマに合う

補助定理: 意味を定めている更新方式（追加、キーによる更新と追加）の適用が成功したとき、更新前の
行と増分クエリの結果の行がどれもスキーマ `s` に合っていれば、更新後の行もどれも `s` に合っている
（`nodeSem_keeps_schema` の証明に使う）。

変数:
* `m` — 更新方式。例: 追加
* `s` — 列の型の並び。例: INT64 の 2 列
* `pre` — 更新前の行。例: 2 行
* `q` — 増分クエリの結果。例: 1 行
* `t` — 更新後の行。例: 3 行
* `name` — 意味を定めていない方式の名前（`m` はそうした方式ではない）。例: `insert_overwrite` -/
theorem updated_keeps_schema (m : UpdateMethod) (s : Schema) (pre q t : Table)
    (hm : ∀ name, m ≠ .other name)
    (hpre : ∀ r ∈ pre, Row.HasSchema r s) (hq : ∀ r ∈ q, Row.HasSchema r s)
    (h : Updated m pre q (.success t)) : ∀ r ∈ t, Row.HasSchema r s := by
  intro r hr
  cases m with
  | append =>
    obtain ⟨t', ht', hp⟩ := h
    cases ht'
    rcases List.mem_append.1 (hp.mem_iff.2 hr) with h1 | h1
    · exact hpre r h1
    · exact hq r h1
  | mergeByKey keys =>
    have h' : if mergeConflict keys pre q then Outcome.success t = .failure
        else ∃ t', Outcome.success t = .success t' ∧ List.Perm (mergeRows keys pre q) t' := h
    by_cases hc : mergeConflict keys pre q = true
    · simp only [hc, ↓reduceIte] at h'
      cases h'
    · simp only [hc] at h'
      obtain ⟨t', ht', hp⟩ := h'
      cases ht'
      rcases List.mem_append.1 (hp.mem_iff.2 hr) with h1 | h1
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h1
        cases hf : q.find? (matchesKey keys a) with
        | none => simpa using hpre a ha
        | some b => simpa using hq b (List.mem_of_find?_eq_some hf)
      · exact hq r (List.mem_filter.1 h1).1
  | other name => exact absurd rfl (hm name)

/-- 題名: 意味のある更新方式のノードで、各クエリの結果と既存の行がスキーマに合えば、成功した結果の行もスキーマに合う

補助定理: ノードの実行の後のテーブルのスキーマ。ノードが**この入力で**評価するクエリ（作成の
クエリと全件更新のクエリは、自分のテーブルを見せない入力で。増分クエリは、入力そのもので）の
結果の行がスキーマ `s` に合い、更新方式に意味が定められていて、更新前の状態（テーブルがあれば）の
行が `s` に合っていれば、成功した実行の後のテーブルの行は、どれも `s` に合う。クエリについての
仮定は、この入力についてだけ置く（どの入力についても、ではない）。これを満たすことを、型付けと
入力の適合から導くのが `exactNode_keeps_schema` である。

変数:
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — ノードの名前。例: `mart.orders_current`
* `P` — ノードの解決済みの定義。例: 作成のクエリと増分クエリを持つ定義
* `s` — 期待する列の型の並び。例: INT64 の 2 列
* `db` — 入力のデータベース（更新前の状態を含む）。例: `mart.orders_current` に 2 行ある入力
* `inc` — 増分実行のための宣言（あれば）。例: 増分クエリと方式「追加」
* `pre` — このノードのテーブルの更新前の内容（あれば）。例: その 2 行
* `t` — 実行後のこのノードのテーブル。例: 3 行 -/
theorem nodeSem_keeps_schema {α : Type} (sem : α → Semantics Database Table) (n : String)
    (P : NodeProgram α) (s : Schema) (db : Database)
    (hcreate : ∀ t, sem P.create (if P.incremental.isSome then dropTable db n else db) (.success t) →
      ∀ r ∈ t, Row.HasSchema r s)
    (hrefresh : ∀ inc, P.incremental = some inc → ∀ t,
      sem (P.refreshQuery inc) (dropTable db n) (.success t) → ∀ r ∈ t, Row.HasSchema r s)
    (hinc : ∀ inc pre, P.incremental = some inc → db n = some pre → ∀ t,
      sem inc.query db (.success t) → ∀ r ∈ t, Row.HasSchema r s)
    (hm : P.methodSupported = true)
    (hpre : ∀ pre, db n = some pre → ∀ r ∈ pre, Row.HasSchema r s)
    (t : Table) (h : nodeSem sem n P db (.success t)) : ∀ r ∈ t, Row.HasSchema r s := by
  unfold nodeSem at h
  cases hi : P.incremental with
  | none =>
    rw [hi] at h
    simp only [hi, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hcreate
    exact hcreate t h
  | some inc =>
    rw [hi] at h
    simp only [hi, Option.isSome_some, ↓reduceIte] at hcreate
    cases hn : db n with
    | none =>
      rw [hn] at h
      rcases h with h | ⟨-, h⟩
      · exact hcreate t h
      · exact hrefresh inc hi t h
    | some pre =>
      rw [hn] at h
      rcases h with ⟨-, h⟩ | h
      · exact hrefresh inc hi t h
      · cases h with
        | applied hrun hu =>
          refine updated_keeps_schema inc.method s pre _ t ?_ (hpre pre hn) (hinc inc pre hi hn _ hrun) hu
          intro name hname
          simp [NodeProgram.methodSupported, NodeProgram.unsupportedMethod, hi, hname] at hm

section
variable (env : Env) (hg : env.reg.Consistent)
include hg

/-- 題名: 登録簿が整合しているとき、入力がカタログに適合するなら、型の付いた、正確に扱える範囲のクエリの成功した結果の行は、型付けで求めた出力の型に合う

補助定理: 関数の登録簿が整合しているとき、型の付いた、正確に扱える範囲のクエリを、カタログに適合する入力で評価して成功した
結果の行は、型付けが与える出力の列の型の並びに合う。

変数:
* `q` — クエリ。例: `stg.orders` から 2 列を取り出すクエリ
* `cat` — テーブルの列の型の表。例: `stg.orders` が INT64 の 2 列
* `os` — 型付けが与える出力の列の型の並び。例: INT64 の 2 列
* `k` — クエリが読むテーブルの列の型の並び。例: INT64 の 2 列
* `db` — カタログに適合する入力。例: `stg.orders` に 2 行ある入力
* `t` — クエリの結果。例: 2 行 -/
theorem typedExact_schema (q : Query) (cat : Catalog) (os : Schema)
    (ht : typeQ env.reg cat q = some os)
    (hx : ∀ k, cat q.source = some k → q.ExactIn env.reg k)
    (db : Database) (hc : Conforms cat db) (t : Table) (h : srcSem env q db (.success t)) :
    ∀ r ∈ t, Row.HasSchema r os := by
  unfold typeQ at ht
  cases hk : cat q.source with
  | none => simp [hk] at ht
  | some k =>
    simp only [hk] at ht
    have hos : q.outSchema env.reg k = some os := by
      by_cases hf : q.filter.typeOf env.reg k = some .bool
      · simpa [hf] using ht
      · simp [hf] at ht
    obtain ⟨t', ht', hp⟩ := (node_char env hg q k (hx k hk) cat hk db hc _).1 h
    cases ht'
    intro r hr
    exact stepExact_schema env hg q k os (hx k hk) cat hk hos db hc r (hp.mem_iff.2 hr)

/-- 題名: 登録簿が整合しているとき、正確に扱える範囲の、型の付いた、更新方式に意味が定められているノードの 1 回の実行では、カタログにノード自身のテーブルが無く、入力がカタログに適合し既存のテーブルが期待する形なら、結果も期待する形である

**One run of one node keeps the expected schema**: if the registry is consistent, the
catalogue does not contain the node's own table, the input of the run has the schemas of
the catalogue and the existing table has the expected schema, the table after the run —
whichever run the code permits — has the expected schema again; for a well-typed node
whose queries are in the exact fragment and whose update method has a meaning
(`methodSupported`).

**1 つのノードの 1 回の実行について: 関数の登録簿が整合していて、入力のテーブルがカタログの列の型に合い、既にあるテーブルが
期待するスキーマに合っていれば、その実行（許されるどの実行でも）の後のテーブルも、同じスキーマに
合っている。** 対象は、型付けに成功し
（`typeNode`。出力の列は `os`）、どのクエリも正確に扱える範囲にあり、更新方式に意味が定められて
いるノードである。成功した実行（初回の作成、全件更新、増分実行のどれでも）の後のテーブルの行は、
どれも `os` に合う。クエリの結果がスキーマに合うことは、仮定ではなく、型付けの健全性
（`stepExact_schema`）から導いている。したがって、実際のテーブルが期待するスキーマに合うことの
外部での確認が要るのは、その実行の前の状態についてである。正確に扱える範囲の外のクエリ（並び順や
件数の制限をモデルが定めないもの）については、この性質は証明していない。

この定理が述べるのは、1 つのノードの 1 回の実行である。その実行の入力がカタログに適合すること
（`Conforms cat db`）と、カタログがこのノード自身のテーブルを含まないこと（`cat n = none`）は
仮定であり、この定理からは出ない。実行を繰り返したとき、または依存の順に並んだ閉包の全体で
成り立つことを述べる定理（上流のノードの出力がカタログに適合することを含む持ち上げ）は、まだ
無い: 繰り返しについては、各回の入力が適合することを別に示したうえで、この定理を回ごとに使う
ことになる。また、`expectedTables_derived` が与えるのは型付けの事実であって `cat n = none` では
ないので、期待するテーブルの一覧とこの定理をつなぐ定理も、まだ無い。

変数:
* `n` — ノードの名前。例: `mart.orders_current`
* `P` — ノードの解決済みの定義。例: 作成のクエリと増分クエリを持つ定義
* `cat` — その時点のカタログ（入力テーブルと、前のノードの出力の列。自分のテーブルは含まない）。
  例: `stg.orders` が INT64 の 2 列
* `os` — 期待する列の型の並び（作成のクエリの出力の列）。例: INT64 の 2 列
* `q` — ノードのクエリの一つ（作成のクエリか全件更新のクエリ）。例: 作成のクエリ
* `inc` — 増分実行のための宣言（あれば）。例: 増分クエリと方式「追加」
* `k` — クエリが読むテーブルの列の型の並び。例: INT64 の 2 列
* `db` — 入力のデータベース（更新前の状態を含む）。例: `mart.orders_current` に 2 行ある入力
* `pre` — このノードのテーブルの更新前の内容（あれば）。例: その 2 行
* `t` — 実行後のこのノードのテーブル。例: 3 行 -/
theorem exactNode_keeps_schema (n : String) (P : NodeProgram Query) (cat : Catalog) (os : Schema)
    (ht : typeNode env.reg cat n P = .ok os) (hn : cat n = none)
    (hx : ∀ q, (q = P.create ∨ ∃ inc, P.incremental = some inc ∧ q = P.refreshQuery inc) →
      ∀ k, cat q.source = some k → q.ExactIn env.reg k)
    (hxi : ∀ inc, P.incremental = some inc →
      ∀ k, (cat.set n os) inc.query.source = some k → inc.query.ExactIn env.reg k)
    (hm : P.methodSupported = true)
    (db : Database) (hc : Conforms cat db)
    (hpre : ∀ pre, db n = some pre → ∀ r ∈ pre, Row.HasSchema r os)
    (t : Table) (h : nodeSem (srcSem env) n P db (.success t)) : ∀ r ∈ t, Row.HasSchema r os := by
  obtain ⟨hq, hinc⟩ := (typeNode_ok_iff env.reg cat n P os).1 ht
  have hdrop : Conforms cat (dropTable db n) := by
    intro x k hk
    have hx' : x ≠ n := fun e => by rw [e, hn] at hk; cases hk
    simpa [dropTable, withPre, hx'] using hc x k hk
  refine nodeSem_keeps_schema (srcSem env) n P os db ?_ ?_ ?_ hm hpre t h
  · intro t' h'
    by_cases hi : P.incremental.isSome = true
    · simp only [hi, ↓reduceIte] at h'
      exact typedExact_schema env hg P.create cat os hq (hx _ (Or.inl rfl)) _ hdrop t' h'
    · simp only [hi] at h'
      exact typedExact_schema env hg P.create cat os hq (hx _ (Or.inl rfl)) _ hc t' h'
  · intro inc hi t' h'
    have hr : typeQ env.reg cat (P.refreshQuery inc) = some os := by
      have := (hinc inc hi).2
      unfold refreshTyped at this
      unfold NodeProgram.refreshQuery
      cases hrf : inc.refresh with
      | none => simpa [hrf] using hq
      | some r => simpa [hrf] using this
    exact typedExact_schema env hg _ cat os hr (hx _ (Or.inr ⟨inc, hi, rfl⟩)) _ hdrop t' h'
  · intro inc pre hi hdb t' h'
    have hti : typeQ env.reg (cat.set n os) inc.query = some os := by
      have := (hinc inc hi).1
      simp only [incrementalTyped, Bool.and_eq_true, beq_iff_eq] at this
      exact this.1
    have hci : Conforms (cat.set n os) db := by
      intro x k hk
      by_cases hx' : x = n
      · simp only [Catalog.set, hx', ↓reduceIte, Option.some.injEq] at hk
        subst hk
        exact ⟨pre, by rw [hx']; exact hdb, hpre pre hdb⟩
      · simp only [Catalog.set, hx', ↓reduceIte] at hk
        exact hc x k hk
    exact typedExact_schema env hg inc.query _ os hti (hxi inc hi) db hci t' h'

end

/-! ## Tables and logical views in a closure

A **table** holds the result of the evaluation of its query made when its node was run,
and keeps it until it is rewritten. A **logical view** holds its query: running the node
of a view evaluates nothing, and a node that reads the view evaluates the query of the
view at that moment, on the database of that moment. So a view whose query would fail
does not make the run fail by itself; the failure is a failure of the node that reads
the view. A view may read views defined before it.

* `ClosureNode` — a node of a closure: a table (`NodeProgram`) or a view (a query).
* `readViews`, `withViews` — the meaning of a query read in the presence of view
  definitions: the views first and then the query (`readViews`), and in addition the
  failures of the query on the rows the views have without their filters.
* `RunClosure`, `closureSem` — the run of a closure and its meaning for a target.
* `closureSem_asTables` — for a closure without views this is exactly
  `dagSem (nodeSem sem)`: every theorem about closures of tables stays usable.

## The meaning of a closure for a target

* **The target is a table**: its stored content after the run of the closure (views
  upstream are evaluated when the tables that read them are run).
* **The target is a view and every node of the closure is a view**: the evaluation of the
  view on the input database. Nothing is stored, so the result is a function of one
  database: the inputs at the time of the reference. A proposition that quantifies over
  every input database that satisfies its premises therefore says "at every time of
  reference at which the premises hold".
* **The target is a view and the closure contains a table**: `closureSem` permits every
  outcome (nothing can be concluded from it; such a target is refused by the product).
  The meaning would need **two** input states: the inputs at the time the tables of the
  closure were run (which fix the stored tables) and the inputs at the time of the
  reference (on which the views are evaluated, together with the stored tables). A
  definition over one database would silently assume that the inputs did not change
  between the run and the reference; it is therefore not given.

## What `withViews` does and does not say

The engine runs a reader of a view as **one statement** with the query of the view in
the place of the view, and may evaluate the expressions of that statement in any order.
`withViews` says of it: the successful results are those of "the view first, then the
reader"; the reader fails when the view fails, and may also fail when one of its own
expressions fails on a row the view has **without its filter** (and without the filters
of the views below it) — a row the filter drops is still a row on which the engine may
evaluate the reader's expressions. This is the freedom the model of one statement gives
to one statement (`Query.RowErr`, `Conn.Out`); `Pipeline.inlined_permitted`
(`Flowtract.Old.Pipeline.Inline`) proves, for one reader over one view of the exact fragment,
that every outcome of the inlined statement is permitted. Not covered by a theorem: a
chain of views (the definition removes every filter of the chain), and a view whose own
filter can fail on a row a view below it drops when it is read without filters (such a
view is outside the exact fragment and is refused).

Every direct reference of a query to a view is one evaluation of the view, and a view
that reads another view evaluates it on its own: two readers of one view do not share an
evaluation. A query that names the same view several times (a self-join, which the
supported fragment does not have: a query reads one table) would here get one evaluation
for all its references to that view; that case is outside what the definition is used
for. Views are listed latest first, and a view sees only the views defined before it. -/

/-- A node of a closure: a table, or a logical view.

意味: 閉包のノード 1 つ。テーブル（`table`。定義は `NodeProgram`。実行したときの評価結果を保持し、
次に書き換えるまで保つ）か、論理ビュー（`view`。クエリの定義だけを保持し、参照されたときに、その
時点のデータベースで評価される）。

例: `ClosureNode.view (SELECT … FROM raw.orders)`。 -/
inductive ClosureNode (α : Type) where
  | table (P : NodeProgram α)
  | view (q : α)
  deriving DecidableEq

/-- 意味: ノードが論理ビューかどうか。 -/
def ClosureNode.isView {α : Type} : ClosureNode α → Bool
  | .view _ => true
  | .table _ => false

/-- 意味: 型付けのために、ノードをテーブルの定義として見たもの。論理ビューは、そのクエリによる
全件置換の定義として見る（出力の列は同じである）。意味論には使わない。 -/
def ClosureNode.program {α : Type} : ClosureNode α → NodeProgram α
  | .table P => P
  | .view q => .table q

/-- 意味: クエリが読むテーブル・ビューの名前。対応範囲のクエリは、1 つのテーブルを読む。

例: `SELECT … FROM stg.orders` は `stg.orders`。 -/
def queryReads (q : Query) : List String := [q.source]

/-- 意味: クエリから WHERE の条件を外したもの（条件を、常に TRUE のリテラルに置き換える）。ビューの
クエリについて、「ビューの絞り込みで落ちる行も含めた、ビューの行」を表すのに使う（`withViews`）。

例: `SELECT order_id FROM raw.orders WHERE NOT is_cancelled` は `SELECT order_id FROM raw.orders`
（条件は TRUE）になる。 -/
def queryUnfiltered (q : Query) : Query := { q with filter := .lit .bool (Value.bool true) }

/-- **A query evaluated after the views it reads, each view evaluated as written.**
`views` lists the view definitions that exist at that moment, latest first. A view the
query reads is evaluated first (with the views defined before it), on the database of
that moment; its result stands under the name of the view while the query is evaluated.
If the evaluation of the view fails or does not end, so does the query. A view the query
does not read is not evaluated. This is one part of the meaning of a reader of views
(`withViews`), not the whole of it: it never evaluates an expression of the reader on a
row that the filter of a view dropped.

意味: ビューの定義を、書かれたとおりに先に評価してから、クエリを評価したときの結果。`views` は、
その時点で定義されているビュー（名前とクエリ）を、新しいものから順に並べたもの。クエリが読むビューは、
その時点のデータベースで、先に評価する（そのビューより前に定義されたビューを使ってよい）。評価の
結果を、ビューの名前のテーブルとして置いた上で、クエリを評価する。ビューの評価が失敗すれば、クエリも
失敗する。クエリが読まないビューは評価しない。これは、ビューを読むクエリの意味（`withViews`）の
一部であって、全部ではない: この評価では、ビューの絞り込みで落ちた行の上で、読む側の式が評価される
ことがない。

例: ビュー `stg.open`（`SELECT … FROM raw.orders WHERE …`）があるとき、
`SELECT … FROM stg.open` は、その時点の `raw.orders` から `stg.open` の結果を求め、それを読む。 -/
def readViews {α : Type} (sem : α → Semantics Database Table) (reads : α → List String) :
    List (String × α) → α → Semantics Database Table
  | [], a => sem a
  | (v, av) :: earlier, a => fun db o =>
    if v ∈ reads a then
      ∃ ov, readViews sem reads earlier av db ov ∧
        match ov with
        | .success t => readViews sem reads earlier a (setTable db v t) o
        | .failure => o = .failure
        | .divergence => o = .divergence
    else readViews sem reads earlier a db o

/-- 意味: ビューの定義の一覧の、どのビューのクエリからも絞り込みを外したもの（`unf` が、クエリから
絞り込みを外す操作。SQL のクエリでは `queryUnfiltered`）。

例: `stg.open`（`… WHERE NOT is_cancelled`）の一覧は、`stg.open`（条件なし）の一覧になる。 -/
def unfilteredViews {α : Type} (unf : α → α) (views : List (String × α)) : List (String × α) :=
  views.map fun x => (x.1, unf x.2)

/-- **The meaning of a query read in the presence of views.** `views` lists the view
definitions that exist at that moment, latest first; `unf` removes the filter of a query
(`queryUnfiltered`). For a query that reads the latest view, the permitted outcomes are

* (A) the view is evaluated first (itself read through the views before it, with this
  same meaning), on the database of that moment, and the query is evaluated with the
  result under the name of the view; a failure of the view is a failure of the query;
* (B) in addition **failure**, whenever the query fails on the rows the view has when
  **no filter is applied** — the view's query without its filter, read through the views
  before it without their filters (`readViews` on `unfilteredViews`).

(B) is there because the engine does not evaluate a view first: it inlines the query of
the view into its reader and may evaluate the expressions of the one statement in any
order, so an expression of the reader may be evaluated, and fail, on a row that the
filter of the view drops. The model of one statement says the same of one statement
(`Query.RowErr`: an error of the select list on a row the filter drops; `Conn.Out`:
`FALSE AND <error>` may be the error). (B) adds failures only: the successful results are
those of (A). For one reader over one view of the exact fragment every outcome of the
inlined statement is permitted (`inlined_permitted`). A view the query does not read is
not evaluated.

意味: ビューの定義があるときの、クエリの意味。`views` は、その時点で定義されているビュー（名前と
クエリ）を、新しいものから順に並べたもの。`unf` は、クエリから絞り込みを外す操作
（`queryUnfiltered`）。クエリがいちばん新しいビューを読むとき、許される結果は次の 2 つである。
(A) そのビューを、その時点のデータベースで先に評価し（ビュー自身も、それより前のビューを、この同じ
意味で読む）、結果をビューの名前のテーブルとして置いた上で、クエリを評価した結果。ビューの評価が
失敗すれば、クエリも失敗する。(B) それに加えて、**絞り込みを適用しないときにビューが持つ行**（ビューの
クエリから絞り込みを外し、それより前のビューも絞り込みを外して読んだ結果）の上でクエリが失敗するなら、
**失敗**。(B) があるのは、実行エンジンがビューを先に評価するのではなく、ビューのクエリを読む側に
展開して 1 つの文として実行し、その文の式をどの順で評価してもよいからである: 読む側の式が、ビューの
絞り込みで落ちる行の上で評価されて失敗することがありうる（1 つの文のモデルも、1 つの文について同じ
ことを言う）。(B) が加えるのは失敗だけで、成功した結果は (A) のものだけである。クエリが読まない
ビューは評価しない。

例: ビュー `stg.open`（`SELECT amount FROM raw.orders WHERE keep`）があるとき、
`SELECT ABS(amount) FROM stg.open` は、`keep` が FALSE の行の `amount` で `ABS` があふれるなら、
失敗してよい（その行は結果には現れないが、式が評価されうる）。 -/
def withViews {α : Type} (sem : α → Semantics Database Table) (reads : α → List String)
    (unf : α → α) : List (String × α) → α → Semantics Database Table
  | [], a => sem a
  | (v, av) :: earlier, a => fun db o =>
    if v ∈ reads a then
      (∃ ov, withViews sem reads unf earlier av db ov ∧
        match ov with
        | .success t => withViews sem reads unf earlier a (setTable db v t) o
        | .failure => o = .failure
        | .divergence => o = .divergence) ∨
      (o = .failure ∧ ∃ tu,
        readViews sem reads (unfilteredViews unf earlier) (unf av) db (.success tu) ∧
          withViews sem reads unf earlier a (setTable db v tu) .failure)
    else withViews sem reads unf earlier a db o

/-- **The run of a closure of tables and views.** The nodes are run in the given order.
A table node evaluates its definition on the database of that moment — reading the views
defined so far through `withViews` — and replaces the table under its name. A view node
evaluates nothing: its query joins the view definitions (`views`, latest first).

意味: テーブルと論理ビューからなる閉包の実行。ノードを並び順に実行する。テーブルのノードは、
その時点のデータベースで自分の定義を評価し（それまでに定義されたビューは `withViews` で読む）、
自分の名前のテーブルを置き換える。失敗すれば全体が失敗する。ビューのノードは何も評価せず、その
クエリがビューの定義の一覧に加わるだけである（クエリが失敗するビューがあっても、それだけでは
実行は失敗しない）。

例: ビュー `stg.open`、テーブル `mart.sales` の順の閉包。`stg.open` のノードでは何も評価されず、
`mart.sales` のノードが `stg.open` を読むときに、その時点の入力で `stg.open` のクエリが評価される。 -/
inductive RunClosure {α : Type} (sem : α → Semantics Database Table) (reads : α → List String)
    (unf : α → α) :
    List (String × α) → List (String × ClosureNode α) → Database → Outcome Database → Prop
  | nil (views : List (String × α)) (db : Database) : RunClosure sem reads unf views [] db (.success db)
  | table {views : List (String × α)} {n : String} {P : NodeProgram α}
      {rest : List (String × ClosureNode α)} {db : Database} {t : Table} {o : Outcome Database} :
      nodeSem (withViews sem reads unf views) n P db (.success t) →
      RunClosure sem reads unf views rest (setTable db n t) o →
      RunClosure sem reads unf views ((n, .table P) :: rest) db o
  | tableFail {views : List (String × α)} {n : String} {P : NodeProgram α}
      {rest : List (String × ClosureNode α)} {db : Database} :
      nodeSem (withViews sem reads unf views) n P db .failure →
      RunClosure sem reads unf views ((n, .table P) :: rest) db .failure
  | tableDiverge {views : List (String × α)} {n : String} {P : NodeProgram α}
      {rest : List (String × ClosureNode α)} {db : Database} :
      nodeSem (withViews sem reads unf views) n P db .divergence →
      RunClosure sem reads unf views ((n, .table P) :: rest) db .divergence
  | view {views : List (String × α)} {n : String} {q : α}
      {rest : List (String × ClosureNode α)} {db : Database} {o : Outcome Database} :
      RunClosure sem reads unf ((n, q) :: views) rest db o →
      RunClosure sem reads unf views ((n, .view q) :: rest) db o

/-- 意味: 対象 `target` が閉包の中の論理ビューであるとき、そのクエリと、それより前に定義された
ビューの一覧（新しいものから順）。対象がテーブルであるか、閉包に無ければ「なし」。`views` は、
ここまでに見たビュー。

例: ビュー `stg.open`、ビュー `mart.open_ids` の順の閉包で、対象 `mart.open_ids` なら、
（`stg.open` の定義、`mart.open_ids` のクエリ）。 -/
def viewTarget? {α : Type} : List (String × α) → List (String × ClosureNode α) → String →
    Option (List (String × α) × α)
  | _, [], _ => none
  | views, (n, .table _) :: rest, target =>
    if n = target then none else viewTarget? views rest target
  | views, (n, .view q) :: rest, target =>
    if n = target then some (views, q) else viewTarget? ((n, q) :: views) rest target

/-- 意味: 対象についての閉包の意味（`closureSem`）が定義されている形かどうか。対象がテーブルで
あるか（閉包に無い名前を含む）、対象が論理ビューで、閉包のノードがすべて論理ビューであること。
対象が論理ビューで、閉包にテーブルがある形は、入力の状態が 2 つ要るので、対応範囲の外である。

例: ビュー `stg.open` とテーブル `mart.sales` の閉包で、対象 `mart.sales` は true、対象 `stg.open`
は false。 -/
def targetSupported {α : Type} (nodes : List (String × ClosureNode α)) (target : String) : Bool :=
  (viewTarget? ([] : List (String × α)) nodes target).isNone || nodes.all (·.2.isView)

/-- **The meaning of a closure of tables and views for a target.**

* The target is a table (or no node of the closure): the nodes are run in order
  (`RunClosure`) and the table of the target is taken from the database after the run.
* The target is a view and every node is a view: the evaluation of the view on the input
  database, with the views defined before it (`withViews`). Nothing is stored.
* The target is a view and the closure contains a table: every outcome is permitted, so
  that nothing can be concluded (`targetSupported` is false; see the section text for the
  two input states its meaning would need).

意味: テーブルと論理ビューからなる閉包の、対象についての意味。対象がテーブルなら、ノードを並び順に
実行した後の、対象のテーブルの内容（実行の途中で読まれるビューは、その時点で評価される）。対象が
論理ビューで、閉包がビューだけなら、入力のデータベースでそのビューを評価した結果（何も保持されない
ので、参照する時点の入力だけで決まる）。対象が論理ビューで、閉包にテーブルがあるときは、意味を
定めない（どの結果も許す。何も結論できない）。その意味には、テーブルを実行した時点の入力と、ビューを
参照する時点の入力の、2 つの状態が要る。

例: ビュー `stg.open`、テーブル `mart.sales` の順の閉包で、対象 `mart.sales` について、入力
`raw.orders` から得られる `mart.sales` の内容。 -/
def closureSem {α : Type} (sem : α → Semantics Database Table) (reads : α → List String)
    (unf : α → α) (nodes : List (String × ClosureNode α)) (target : String) : Semantics Database Table :=
  match viewTarget? [] nodes target with
  | none => fun db o => ∃ o', RunClosure sem reads unf [] nodes db o' ∧ output target o' = o
  | some (views, q) =>
    if nodes.all (·.2.isView) then withViews sem reads unf views q else fun _ _ => True

/-- 意味: テーブルの定義だけの並びを、テーブルと論理ビューの閉包として見たもの（ビューは無い）。 -/
def asTables {α : Type} (nodes : List (String × NodeProgram α)) : List (String × ClosureNode α) :=
  nodes.map fun x => (x.1, .table x.2)

theorem readViews_cons {α : Type} (sem : α → Semantics Database Table) (reads : α → List String)
    (v : String) (av : α) (earlier : List (String × α)) (a : α) (db : Database)
    (o : Outcome Table) :
    readViews sem reads ((v, av) :: earlier) a db o ↔
      if v ∈ reads a then
        ∃ ov, readViews sem reads earlier av db ov ∧
          match ov with
          | .success t => readViews sem reads earlier a (setTable db v t) o
          | .failure => o = .failure
          | .divergence => o = .divergence
      else readViews sem reads earlier a db o := Iff.rfl

theorem withViews_nil {α : Type} (sem : α → Semantics Database Table) (reads : α → List String) (unf : α → α) :
    withViews sem reads unf [] = sem := by
  funext a
  rfl

theorem withViews_cons {α : Type} (sem : α → Semantics Database Table) (reads : α → List String)
    (unf : α → α)
    (v : String) (av : α) (earlier : List (String × α)) (a : α) (db : Database)
    (o : Outcome Table) :
    withViews sem reads unf ((v, av) :: earlier) a db o ↔
      if v ∈ reads a then
        (∃ ov, withViews sem reads unf earlier av db ov ∧
          match ov with
          | .success t => withViews sem reads unf earlier a (setTable db v t) o
          | .failure => o = .failure
          | .divergence => o = .divergence) ∨
        (o = .failure ∧ ∃ tu,
          readViews sem reads (unfilteredViews unf earlier) (unf av) db (.success tu) ∧
            withViews sem reads unf earlier a (setTable db v tu) .failure)
      else withViews sem reads unf earlier a db o := Iff.rfl

theorem runClosure_table_iff {α : Type} (sem : α → Semantics Database Table)
    (reads : α → List String) (unf : α → α) (views : List (String × α)) (n : String) (P : NodeProgram α)
    (rest : List (String × ClosureNode α)) (db : Database) (o : Outcome Database) :
    RunClosure sem reads unf views ((n, .table P) :: rest) db o ↔
      (∃ t, nodeSem (withViews sem reads unf views) n P db (.success t) ∧
        RunClosure sem reads unf views rest (setTable db n t) o) ∨
      (o = .failure ∧ nodeSem (withViews sem reads unf views) n P db .failure) ∨
      (o = .divergence ∧ nodeSem (withViews sem reads unf views) n P db .divergence) := by
  constructor
  · intro h
    cases h with
    | table hs hr => exact Or.inl ⟨_, hs, hr⟩
    | tableFail hf => exact Or.inr (Or.inl ⟨rfl, hf⟩)
    | tableDiverge hd => exact Or.inr (Or.inr ⟨rfl, hd⟩)
  · rintro (⟨t, hs, hr⟩ | ⟨rfl, hf⟩ | ⟨rfl, hd⟩)
    · exact .table hs hr
    · exact .tableFail hf
    · exact .tableDiverge hd

theorem runClosure_view_iff {α : Type} (sem : α → Semantics Database Table)
    (reads : α → List String) (unf : α → α) (views : List (String × α)) (n : String) (q : α)
    (rest : List (String × ClosureNode α)) (db : Database) (o : Outcome Database) :
    RunClosure sem reads unf views ((n, .view q) :: rest) db o ↔
      RunClosure sem reads unf ((n, q) :: views) rest db o := by
  constructor
  · intro h
    cases h with
    | view hr => exact hr
  · exact fun h => .view h

theorem runClosure_asTables {α : Type} (sem : α → Semantics Database Table)
    (reads : α → List String) (unf : α → α) : ∀ (nodes : List (String × NodeProgram α)) (db : Database)
    (o : Outcome Database),
    RunClosure sem reads unf [] (asTables nodes) db o ↔ RunDag (fun n P => nodeSem sem n P) nodes db o
  | [], db, o => by
    constructor
    · intro h
      cases h
      exact .nil db
    · intro h
      cases h
      exact .nil [] db
  | (n, P) :: rest, db, o => by
    have ih := fun db' => runClosure_asTables sem reads unf rest db' o
    have hcons : asTables ((n, P) :: rest) = (n, .table P) :: asTables rest := rfl
    rw [hcons, runClosure_table_iff, withViews_nil]
    constructor
    · rintro (⟨t, hs, hr⟩ | ⟨rfl, hf⟩ | ⟨rfl, hd⟩)
      · exact .step hs ((ih _).1 hr)
      · exact .fail hf
      · exact .diverge hd
    · intro h
      cases h with
      | step hs hr => exact Or.inl ⟨_, hs, (ih _).2 hr⟩
      | fail hf => exact Or.inr (Or.inl ⟨rfl, hf⟩)
      | diverge hd => exact Or.inr (Or.inr ⟨rfl, hd⟩)

theorem viewTarget?_asTables {α : Type} (views : List (String × α)) (target : String) :
    ∀ nodes : List (String × NodeProgram α), viewTarget? views (asTables nodes) target = none
  | [] => rfl
  | (n, P) :: rest => by
    have hcons : asTables ((n, P) :: rest) = (n, .table P) :: asTables rest := rfl
    rw [hcons]
    simp only [viewTarget?]
    split
    · rfl
    · exact viewTarget?_asTables views target rest

/-- 題名: 論理ビューの無い閉包の意味は、テーブルだけのパイプラインの意味と同じ

**論理ビューの無い閉包では、テーブルと論理ビューを区別した意味は、これまでのパイプラインの
意味（`dagSem` と `nodeSem`）とまったく同じである。** したがって、テーブルだけの閉包についての
定理と証明は、そのまま使える。

変数:
* `sem` — クエリの意味。例: `GoogleSql.srcSem env`
* `reads` — クエリが読むテーブルの名前。例: `queryReads`
* `nodes` — テーブルの定義の並び（依存の順）。例: `stg.orders` と `mart.sales`
* `target` — 対象のテーブルの名前。例: `mart.sales` -/
theorem closureSem_asTables {α : Type} (sem : α → Semantics Database Table)
    (reads : α → List String) (unf : α → α) (nodes : List (String × NodeProgram α)) (target : String) :
    closureSem sem reads unf (asTables nodes) target = dagSem (fun n P => nodeSem sem n P) nodes target := by
  funext db o
  simp only [closureSem, viewTarget?_asTables, dagSem]
  apply propext
  constructor
  · rintro ⟨o', h, ho⟩
    exact ⟨o', (runClosure_asTables sem reads unf nodes db o').1 h, ho⟩
  · rintro ⟨o', h, ho⟩
    exact ⟨o', (runClosure_asTables sem reads unf nodes db o').2 h, ho⟩

/-- 題名: クエリが読まない最も新しいビューは、そのクエリの意味を変えない

**クエリが読まないビューは、評価されない（その定義は、クエリの結果に関わらない）。** いちばん
新しいビューをクエリが読まなければ、そのビューの定義があっても無くても、クエリの意味は同じである。
とくに、クエリが失敗するビューがあっても、それを読まないクエリは、そのために失敗しない。

変数:
* `sem` — クエリの意味。例: `GoogleSql.srcSem env`
* `reads` — クエリが読むテーブルの名前。例: `queryReads`
* `v`、`av` — いちばん新しいビューの名前とクエリ。例: `stg.broken` と、必ず失敗するクエリ
* `earlier` — それより前に定義されたビュー。例: `stg.open`
* `a` — 評価するクエリ。例: `SELECT … FROM stg.open` -/
theorem withViews_unread {α : Type} (sem : α → Semantics Database Table)
    (reads : α → List String) (unf : α → α) (v : String) (av : α) (earlier : List (String × α)) (a : α)
    (h : v ∉ reads a) :
    withViews sem reads unf ((v, av) :: earlier) a = withViews sem reads unf earlier a := by
  funext db o
  simp only [withViews, h, ite_false]

/-- 題名: 最も新しいビューを読むクエリは、そのビューの評価が失敗し得るなら失敗し得る

**ビューを読むクエリは、ビューのクエリが失敗するなら、失敗しうる。** クエリがいちばん新しい
ビューを読み、そのビューの評価（その時点のデータベースで、それより前のビューを使う）が失敗を
許すなら、クエリの失敗も許される。ビューの失敗は、ビューのノードの実行ではなく、それを読む側の
失敗である。

変数:
* `v`、`av` — ビューの名前とクエリ。例: `stg.open` と、ある行で失敗しうるクエリ
* `earlier` — それより前に定義されたビュー
* `a` — ビューを読むクエリ。例: `SELECT … FROM stg.open`
* `db` — その時点のデータベース -/
theorem withViews_view_failure {α : Type} (sem : α → Semantics Database Table)
    (reads : α → List String) (unf : α → α) (v : String) (av : α) (earlier : List (String × α)) (a : α)
    (db : Database) (h : v ∈ reads a) (hf : withViews sem reads unf earlier av db .failure) :
    withViews sem reads unf ((v, av) :: earlier) a db .failure := by
  simp only [withViews, h, ite_true]
  exact Or.inl ⟨.failure, hf, trivial⟩

/-- 意味: テーブルと論理ビューからなる閉包の全体を型付けする。論理ビューも、そのクエリを、その
時点のカタログ（入力テーブルと、前のノードの出力の列）のもとで型付けし、出力の列をカタログに
加える（`typeDag` に、ビューを全件置換の定義として渡す）。

例: ビュー `stg.open`（INT64 の 1 列）の後のノードは、`stg.open` を INT64 の 1 列として読む。 -/
def typeClosure (g : Registry) (cat : Catalog) (nodes : List (String × ClosureNode Query)) :
    Option Catalog :=
  typeDag g cat (nodes.map fun x => (x.1, x.2.program))

/-! ### Views whose query cannot fail

`withViews` evaluates the query of a view first and its reader on the result, and makes a
failure of the view's query a failure of the reader. For a view whose query **can fail**
that is too narrow: real BigQuery was observed (a finite number of cases) to run a reader
successfully although an expression of the view's select list fails on some row — when
the reader does not select that column, or its WHERE drops that row (the view is inlined
and pruned). A model that forbids a run the engine can make would let statements about
successful runs hold vacuously. Therefore:

* **No meaning is claimed for a view whose query may fail.** The product refuses a
  closure that contains such a view (`inexactView?`; outside the supported range).
* A view is supported when its query, read through the views before it, is in the
  **exact fragment** (`GoogleSql.Query.ExactIn`: well typed, every call an entry of the registry
  that never fails) — `exactOut`. On a database that has the tables of the catalog with
  their schemas, such a view has exactly one outcome up to row order, a success
  (`exactView_read`), so "the view at the moment it is read" is well defined.

**Trust boundary.** That a successful run of a reader of a view whose query cannot fail
returns the rows of the view's query followed by the reader is assumed; it was observed
in a finite number of cases and is not proved. That the reader may fail exactly when the
view's query fails or one of the reader's expressions fails on a row of the view without
the filters of the views (`withViews`) is assumed as well: the first half is the freedom
of evaluation order of one statement, the second half ("in no other case") was neither
proved nor observed. A reader of a view of the exact fragment can still fail when a
table the view reads is absent; the model then fails too. A reader that is itself in
the exact fragment cannot fail on typed rows, with or without the filters
(`exactView_read`). -/

/-- 意味: クエリ `a` を、ビューの定義 `views`（新しいものから順）のもとで読むときに、`a` と、`a` が
（直接・間接に）読むビューのクエリがすべて、失敗しない範囲（`GoogleSql.Query.ExactIn`）にあれば、`a` の
出力の列の型。そうでなければ「なし」。`cat` は、その時点でデータを持つテーブルの列の型。評価の順は
`withViews` と同じである。

例: ビュー `stg.open`（`SELECT order_id FROM raw.orders WHERE NOT is_cancelled`）は失敗しない範囲に
ある。`SELECT amount + 1 …` を含むビューは、`+` があふれて失敗しうるので「なし」。 -/
def exactOut (g : Registry) : Catalog → List (String × Query) → Query → Option Schema
  | cat, [], a =>
    match cat a.source with
    | some s => if a.exactB g s then a.outSchema g s else none
    | none => none
  | cat, (v, qv) :: earlier, a =>
    if v ∈ queryReads a then
      match exactOut g cat earlier qv with
      | some os => exactOut g (cat.set v os) earlier a
      | none => none
    else exactOut g cat earlier a

theorem queryUnfiltered_exactIn {g : Registry} {q : Query} {k : Schema} (hq : q.ExactIn g k) :
    (queryUnfiltered q).ExactIn g k := by
  have ht : Value.HasType (Value.bool true) .bool := Value.ofBool_hasType (some true)
  exact ⟨hq.1, by simp [queryUnfiltered, Expr.typeOf, ht], rfl, hq.2.2.2.1, hq.2.2.2.2⟩

/-- Removing the filters keeps a query and the views it reads in the exact fragment, with
the same output columns. -/
theorem exactOut_unfiltered (g : Registry) :
    ∀ (views : List (String × Query)) (a : Query) (cat : Catalog) (os : Schema),
    exactOut g cat views a = some os →
      exactOut g cat (unfilteredViews queryUnfiltered views) a = some os ∧
      exactOut g cat (unfilteredViews queryUnfiltered views) (queryUnfiltered a) = some os
  | [], a, cat, os, h => by
    refine ⟨h, ?_⟩
    simp only [exactOut] at h
    simp only [unfilteredViews, List.map_nil, exactOut]
    have hsrc : (queryUnfiltered a).source = a.source := rfl
    rw [hsrc]
    cases hk : cat a.source with
    | none => simp [hk] at h
    | some k =>
      simp only [hk] at h ⊢
      by_cases hx : a.exactB g k = true
      · simp only [hx, ↓reduceIte] at h
        have hu := (Query.exactB_iff _ _ _).2 (queryUnfiltered_exactIn ((Query.exactB_iff _ _ _).1 hx))
        simp only [hu, ↓reduceIte]
        exact h
      · simp [hx] at h
  | (v, qv) :: earlier, a, cat, os, h => by
    simp only [exactOut] at h
    have hcons : unfilteredViews queryUnfiltered ((v, qv) :: earlier) =
        (v, queryUnfiltered qv) :: unfilteredViews queryUnfiltered earlier := rfl
    have hreads : queryReads (queryUnfiltered a) = queryReads a := rfl
    rw [hcons]
    simp only [exactOut, hreads]
    by_cases hread : v ∈ queryReads a
    · simp only [hread, ↓reduceIte] at h ⊢
      cases hv : exactOut g cat earlier qv with
      | none => simp [hv] at h
      | some osv =>
        simp only [hv] at h
        rw [(exactOut_unfiltered g earlier qv cat osv hv).2]
        exact exactOut_unfiltered g earlier a (cat.set v osv) os h
    · simp only [hread, ↓reduceIte] at h ⊢
      exact exactOut_unfiltered g earlier a cat os h

/-- A query of the exact fragment evaluated after the views it reads (`readViews`): every
outcome is a success with rows of the output columns. -/
theorem exactRead_success (env : Env) (hg : env.reg.Consistent) :
    ∀ (views : List (String × Query)) (a : Query) (cat : Catalog) (os : Schema),
    exactOut env.reg cat views a = some os → ∀ db, Conforms cat db →
    ∀ o, readViews (srcSem env) queryReads views a db o →
      ∃ t, o = .success t ∧ ∀ r ∈ t, Row.HasSchema r os
  | [], a, cat, os, h, db, hc => by
    simp only [exactOut] at h
    cases hk : cat a.source with
    | none => simp [hk] at h
    | some k =>
      simp only [hk] at h
      by_cases hx : a.exactB env.reg k = true
      · simp only [hx, ↓reduceIte] at h
        have hq := (Query.exactB_iff _ _ _).1 hx
        have hch := node_char env hg a k hq cat hk
        intro o ho
        obtain ⟨t, rfl, hp⟩ := (hch db hc o).1 ho
        exact ⟨t, rfl, fun r hr =>
          stepExact_schema env hg a k os hq cat hk h db hc r (hp.mem_iff.2 hr)⟩
      · simp [hx] at h
  | (v, qv) :: earlier, a, cat, os, h, db, hc => by
    simp only [exactOut] at h
    by_cases hread : v ∈ queryReads a
    · simp only [hread, ↓reduceIte] at h
      cases hv : exactOut env.reg cat earlier qv with
      | none => simp [hv] at h
      | some osv =>
        simp only [hv] at h
        intro o ho
        rw [readViews_cons] at ho
        simp only [hread, ↓reduceIte] at ho
        obtain ⟨ov, h1, h2⟩ := ho
        obtain ⟨t1, rfl, hsch⟩ := exactRead_success env hg earlier qv cat osv hv db hc ov h1
        exact exactRead_success env hg earlier a (cat.set v osv) os h (setTable db v t1)
          (conforms_set v hc hsch) o h2
    · simp only [hread, ↓reduceIte] at h
      intro o ho
      rw [readViews_cons] at ho
      simp only [hread, ↓reduceIte] at ho
      exact exactRead_success env hg earlier a cat os h db hc o ho

/-- 題名: 登録簿が整合しているとき、読むビューも含めて失敗し得ないクエリは、カタログに適合するどの入力でも、読まれる時点で行の順を除きただ1つの成功の結果を持つ

**関数の登録簿が整合しているとき、失敗しない範囲のビューは、読まれる時点で、行の並び順を除いてただ 1 つの結果（成功）を持つ。**
クエリ `a` と、`a` が読むビューのクエリがすべて失敗しない範囲にあり（`exactOut`）、データベースが
カタログのテーブルをその列の型で持つとき: `a` をビューを通して評価すると、成功する結果があり、
許される結果はどれも成功で、その行は出力の列の型を持ち、行の並び順だけが違う 2 つのデータベースで
成功した 2 つの結果は、行の並び順だけが違う。したがって「読まれる時点のビューの内容」が定まる。

変数:
* `env` — 実行環境（関数レジストリは整合している）。例: 中核の関数のレジストリ
* `views` — それまでに定義されたビュー（新しいものから順）。例: `stg.open`
* `a` — 読むクエリ（ビューのクエリ）。例: `SELECT order_id FROM stg.open`
* `cat` — その時点でデータを持つテーブルの列の型。例: `raw.orders` の 4 列
* `os` — `a` の出力の列の型。例: （INT64）
* `db`、`db'` — その時点のデータベースと、行の並び順だけが違うデータベース -/
theorem exactView_read (env : Env) (hg : env.reg.Consistent) :
    ∀ (views : List (String × Query)) (a : Query) (cat : Catalog) (os : Schema),
    exactOut env.reg cat views a = some os → ∀ db, Conforms cat db →
    (∃ t, withViews (srcSem env) queryReads queryUnfiltered views a db (.success t)) ∧
    (∀ o, withViews (srcSem env) queryReads queryUnfiltered views a db o →
      ∃ t, o = .success t ∧ ∀ r ∈ t, Row.HasSchema r os) ∧
    (∀ db' t t', DbEq db db' → withViews (srcSem env) queryReads queryUnfiltered views a db (.success t) →
      withViews (srcSem env) queryReads queryUnfiltered views a db' (.success t') → List.Perm t t')
  | [], a, cat, os, h, db, hc => by
    simp only [exactOut] at h
    cases hk : cat a.source with
    | none => simp [hk] at h
    | some k =>
      simp only [hk] at h
      by_cases hx : a.exactB env.reg k = true
      · simp only [hx, ↓reduceIte] at h
        have hq := (Query.exactB_iff _ _ _).1 hx
        have hch := node_char env hg a k hq cat hk
        refine ⟨⟨_, (hch db hc _).2 ⟨_, rfl, List.Perm.refl _⟩⟩, ?_, ?_⟩
        · intro o ho
          obtain ⟨t, rfl, hp⟩ := (hch db hc o).1 ho
          exact ⟨t, rfl, fun r hr =>
            stepExact_schema env hg a k os hq cat hk h db hc r (hp.mem_iff.2 hr)⟩
        · intro db' t t' he h1 h2
          obtain ⟨_, h1e, hp1⟩ := (hch db hc _).1 h1
          obtain ⟨_, h2e, hp2⟩ := (hch db' (conforms_of_dbEq hc he) _).1 h2
          cases h1e
          cases h2e
          exact hp1.symm.trans ((stepExact_perm env a k cat hk db db' hc he).trans hp2)
      · simp [hx] at h
  | (v, qv) :: earlier, a, cat, os, h, db, hc => by
    simp only [exactOut] at h
    by_cases hread : v ∈ queryReads a
    · simp only [hread, ↓reduceIte] at h
      cases hv : exactOut env.reg cat earlier qv with
      | none => simp [hv] at h
      | some osv =>
        simp only [hv] at h
        obtain ⟨⟨tv, htv⟩, hvall, hvperm⟩ := exactView_read env hg earlier qv cat osv hv db hc
        have iha := fun (d : Database) (t : Table) (hd : Conforms cat d)
            (ht : ∀ r ∈ t, Row.HasSchema r osv) =>
          exactView_read env hg earlier a (cat.set v osv) os h (setTable d v t)
            (conforms_set v hd ht)
        have hunf : ∀ (d : Database), Conforms cat d → ∀ tu,
            readViews (srcSem env) queryReads (unfilteredViews queryUnfiltered earlier)
              (queryUnfiltered qv) d (.success tu) →
            ¬ withViews (srcSem env) queryReads queryUnfiltered earlier a (setTable d v tu)
              .failure := by
          intro d hd tu htu hfail
          obtain ⟨_, hteq, htsch⟩ := exactRead_success env hg _ _ cat osv
            (exactOut_unfiltered env.reg earlier qv cat osv hv).2 d hd _ htu
          cases hteq
          obtain ⟨_, hne, -⟩ := (iha d tu hd htsch).2.1 _ hfail
          cases hne
        refine ⟨?_, ?_, ?_⟩
        · obtain ⟨_, hteq, htsch⟩ := hvall _ htv
          cases hteq
          obtain ⟨⟨t, ht⟩, -, -⟩ := iha db tv hc htsch
          refine ⟨t, (withViews_cons _ _ _ _ _ _ _ _ _).2 ?_⟩
          simp only [hread, ↓reduceIte]
          exact Or.inl ⟨.success tv, htv, ht⟩
        · intro o ho
          rw [withViews_cons] at ho
          simp only [hread, ↓reduceIte] at ho
          rcases ho with ⟨ov, h1, h2⟩ | ⟨-, tu, htu, hfail⟩
          · obtain ⟨t1, rfl, hsch⟩ := hvall ov h1
            exact (iha db t1 hc hsch).2.1 o h2
          · exact absurd hfail (hunf db hc tu htu)
        · intro db' t t' he h1 h2
          rw [withViews_cons] at h1 h2
          simp only [hread, ↓reduceIte] at h1 h2
          rcases h1 with ⟨ov, a1, b1⟩ | ⟨hne, -⟩
          rotate_left
          · cases hne
          rcases h2 with ⟨ov', a2, b2⟩ | ⟨hne, -⟩
          rotate_left
          · cases hne
          have hc' := conforms_of_dbEq hc he
          obtain ⟨-, hvall', -⟩ := exactView_read env hg earlier qv cat osv hv db' hc'
          obtain ⟨t1, rfl, hs1⟩ := hvall ov a1
          obtain ⟨t2, rfl, -⟩ := hvall' ov' a2
          have hp := hvperm db' t1 t2 he a1 a2
          exact (iha db t1 hc hs1).2.2 (setTable db' v t2) t t' (dbEq_set v he hp) b1 b2
    · simp only [hread, ↓reduceIte] at h
      rw [withViews_unread _ _ _ v qv earlier a hread]
      exact exactView_read env hg earlier a cat os h db hc

/-- 意味: テーブルと論理ビューの閉包の全体が、失敗しない範囲にあること。テーブルのノードは全件置換で、
その作成のクエリを、それまでに定義されたビューを通して読んだものが失敗しない範囲（`exactOut`）にある。
ビューのクエリも、それより前のビューを通して読んだものがその範囲にある。`cat` は、その時点でデータを
持つテーブルの列の型、`views` は、それまでに定義されたビュー。

例: ビュー `stg.open`（絞り込みだけ）と、それを読むテーブル `mart.sales`（列の選択だけ）の閉包。 -/
def exactClosure (g : Registry) :
    Catalog → List (String × Query) → List (String × ClosureNode Query) → Bool
  | _, _, [] => true
  | cat, views, (n, .table P) :: rest =>
    P.incremental.isNone &&
      match exactOut g cat views P.create with
      | some os => exactClosure g (cat.set n os) views rest
      | none => false
  | cat, views, (n, .view q) :: rest =>
    (exactOut g cat views q).isSome && exactClosure g cat ((n, q) :: views) rest

/-- 題名: 登録簿が整合しているとき、失敗し得ないクエリだけからなるテーブルと論理ビューの閉包は、カタログに適合するどの入力でも必ず成功し、結果は行の順を除いて 1 つに決まる

**関数の登録簿が整合していて、閉包の全体が失敗しない範囲にある（`exactClosure`）とき、カタログに
適合するどの入力でも、閉包の実行には成功する結果がある。その入力と、行の並び順だけが違う入力に対する
どの 2 つの実行も、ともに成功し、実行の後のデータベースは行の並び順だけが違う。** テーブルと論理
ビューを区別した閉包の意味（`RunClosure`）についての定理であり、テーブルがビューを読む閉包も含む。

変数:
* `env` — 実行環境（関数レジストリは整合している）。例: 中核の関数のレジストリ
* `nodes` — 依存の順に並んだ閉包のノード。例: ビュー `stg.open`、テーブル `mart.sales`
* `cat` — その時点でデータを持つテーブルの列の型。例: `raw.orders` の 4 列
* `views` — それまでに定義されたビュー。例: 無し
* `db`、`db'` — 入力のデータベースと、行の並び順だけが違うデータベース
* `o`、`o'` — それぞれの実行の結果。例: 成功 -/
theorem exactClosure_run_det (env : Env) (hg : env.reg.Consistent) :
    ∀ (nodes : List (String × ClosureNode Query)) (cat : Catalog) (views : List (String × Query)),
    exactClosure env.reg cat views nodes = true → ∀ db, Conforms cat db →
    (∃ d, RunClosure (srcSem env) queryReads queryUnfiltered views nodes db (.success d)) ∧
    ∀ db' o o', DbEq db db' →
      RunClosure (srcSem env) queryReads queryUnfiltered views nodes db o →
      RunClosure (srcSem env) queryReads queryUnfiltered views nodes db' o' →
      ∃ d d', o = .success d ∧ o' = .success d' ∧ DbEq d d'
  | [], cat, views, _, db, _ => by
    refine ⟨⟨db, .nil views db⟩, fun db' o o' he h1 h2 => ?_⟩
    cases h1
    cases h2
    exact ⟨_, _, rfl, rfl, he⟩
  | (n, .view q) :: rest, cat, views, h, db, hc => by
    simp only [exactClosure, Bool.and_eq_true] at h
    obtain ⟨⟨d, hd⟩, hdet⟩ := exactClosure_run_det env hg rest cat _ h.2 db hc
    refine ⟨⟨d, .view hd⟩, fun db' o o' he h1 h2 => ?_⟩
    cases h1 with
    | view h1 =>
      cases h2 with
      | view h2 => exact hdet db' o o' he h1 h2
  | (n, .table P) :: rest, cat, views, h, db, hc => by
    simp only [exactClosure, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨hinc, h⟩ := h
    cases ho : exactOut env.reg cat views P.create with
    | none => simp [ho] at h
    | some os =>
      simp only [ho] at h
      obtain ⟨⟨t, ht⟩, hall, hperm⟩ := exactView_read env hg views P.create cat os ho db hc
      have hnode : ∀ d o, nodeSem (withViews (srcSem env) queryReads queryUnfiltered views) n P d o ↔
          withViews (srcSem env) queryReads queryUnfiltered views P.create d o := by
        intro d o
        simp [nodeSem, hinc]
      obtain ⟨_, he0, hs⟩ := hall _ ht
      cases he0
      have key := fun (u : Table) (hu : ∀ r ∈ u, Row.HasSchema r os) =>
        exactClosure_run_det env hg rest (cat.set n os) views h (setTable db n u)
          (conforms_set n hc hu)
      obtain ⟨d, hd⟩ := (key t hs).1
      refine ⟨⟨d, .table ((hnode _ _).2 ht) hd⟩, fun db' o o' he h1 h2 => ?_⟩
      have hall' := (exactView_read env hg views P.create cat os ho db'
        (conforms_of_dbEq hc he)).2.1
      cases h1 with
      | table hs1 hr1 =>
        obtain ⟨_, e1, hs1'⟩ := hall _ ((hnode _ _).1 hs1)
        cases e1
        cases h2 with
        | table hs2 hr2 =>
          have hp := hperm db' _ _ he ((hnode _ _).1 hs1) ((hnode _ _).1 hs2)
          exact (key _ hs1').2 _ o o' (dbEq_set n he hp) hr1 hr2
        | tableFail hf => obtain ⟨_, e, _⟩ := hall' _ ((hnode _ _).1 hf); cases e
        | tableDiverge hf => obtain ⟨_, e, _⟩ := hall' _ ((hnode _ _).1 hf); cases e
      | tableFail hf => obtain ⟨_, e, _⟩ := hall _ ((hnode _ _).1 hf); cases e
      | tableDiverge hf => obtain ⟨_, e, _⟩ := hall _ ((hnode _ _).1 hf); cases e

/-- 意味: 閉包の中で、クエリが失敗しうる（失敗しない範囲 `exactOut` に無い）最初の論理ビューの
名前。無ければ「なし」。`typed` は閉包の全体を型付けした後のカタログ（テーブルのノードの出力の列の
型を得るために使う）、`cat` はその時点でデータを持つテーブルの列の型、`views` はそれまでに定義された
ビュー。出力の列の型が分からないテーブルのノードがあれば、その名前を返す。

例: `SELECT amount + 1 AS a FROM raw.orders` を定義とするビュー `stg.plus` があれば `stg.plus`。 -/
def inexactView? (g : Registry) (typed : Catalog) :
    Catalog → List (String × Query) → List (String × ClosureNode Query) → Option String
  | _, _, [] => none
  | cat, views, (n, .table _) :: rest =>
    match typed n with
    | some os => inexactView? g typed (cat.set n os) views rest
    | none => some n
  | cat, views, (n, .view q) :: rest =>
    if (exactOut g cat views q).isSome then inexactView? g typed cat ((n, q) :: views) rest
    else some n

theorem exactOut_of_viewTarget (g : Registry) (typed : Catalog) (target : String)
    (vs : List (String × Query)) (q : Query) :
    ∀ (nodes : List (String × ClosureNode Query)) (cat : Catalog) (views : List (String × Query)),
    inexactView? g typed cat views nodes = none → nodes.all (·.2.isView) = true →
    viewTarget? views nodes target = some (vs, q) → (exactOut g cat vs q).isSome = true
  | [], _, _, _, _, h => by cases h
  | (n, .table P) :: rest, _, _, _, hall, _ => by
    simp [ClosureNode.isView] at hall
  | (n, .view q') :: rest, cat, views, hx, hall, h => by
    simp only [inexactView?] at hx
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [viewTarget?] at h
    by_cases he : (exactOut g cat views q').isSome = true
    · simp only [he, ↓reduceIte] at hx
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact he
      · exact exactOut_of_viewTarget g typed target vs q rest cat _ hx hall.2 h
    · simp [he] at hx

/-- 題名: 登録簿が整合しているとき、論理ビューだけの閉包でどのビューも失敗し得ず対象がビューなら、カタログに適合するどの入力でも、対象のビューは行の順を除きただ1つの成功の結果を持つ

**関数の登録簿が整合していて、論理ビューだけの閉包で、どのビューのクエリも失敗しない範囲にあり、対象がビューであるとき、対象のビューの意味は、
行の並び順を除いてただ 1 つの結果（成功）である。** 入力のデータベースがカタログのテーブルをその列の
型で持つなら、対象のビューを評価した結果が存在し、許される結果はどれも成功で、成功した 2 つの結果は
行の並び順だけが違う。参照する時点の入力ごとに、ビューの内容が定まる。

変数:
* `env` — 実行環境（関数レジストリは整合している）
* `typed` — 閉包の全体を型付けした後のカタログ（ビューだけの閉包では使われない）
* `cat` — 入力テーブルの列の型。例: `raw.orders` の 4 列
* `nodes` — 論理ビューだけの閉包（依存の順）。例: `stg.open` と `mart.open_ids`
* `target` — 対象のビューの名前。例: `mart.open_ids`
* `db` — 参照する時点の入力のデータベース -/
theorem closureSem_views_exact (env : Env) (hg : env.reg.Consistent) (typed cat : Catalog)
    (nodes : List (String × ClosureNode Query)) (target : String)
    (hx : inexactView? env.reg typed cat [] nodes = none)
    (hall : nodes.all (·.2.isView) = true)
    (hv : (viewTarget? ([] : List (String × Query)) nodes target).isSome = true)
    (db : Database) (hc : Conforms cat db) :
    (∃ t, closureSem (srcSem env) queryReads queryUnfiltered nodes target db (.success t)) ∧
    (∀ o, closureSem (srcSem env) queryReads queryUnfiltered nodes target db o → ∃ t, o = .success t) ∧
    (∀ t t', closureSem (srcSem env) queryReads queryUnfiltered nodes target db (.success t) →
      closureSem (srcSem env) queryReads queryUnfiltered nodes target db (.success t') → List.Perm t t') := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hv
  obtain ⟨vs, q⟩ := p
  obtain ⟨os, hos⟩ := Option.isSome_iff_exists.1
    (exactOut_of_viewTarget env.reg typed target vs q nodes cat [] hx hall hp)
  obtain ⟨h1, h2, h3⟩ := exactView_read env hg vs q cat os hos db hc
  have hsem : closureSem (srcSem env) queryReads queryUnfiltered nodes target =
      withViews (srcSem env) queryReads queryUnfiltered vs q := by
    simp only [closureSem, hp, hall, ↓reduceIte]
  rw [hsem]
  exact ⟨h1, fun o ho => (h2 o ho).imp fun _ h => h.1, fun t t' => h3 db t t' (DbEq.refl db)⟩

/-- 意味: 元のテーブル `src` の 0 番目の列だけを、すべての行について取り出すクエリ。例に使う。

例: `keepAll "raw.orders"` は、`raw.orders` の各行の 0 番目の列からなるテーブルを作る。 -/
def keepAll (src : String) : Query :=
  { source := src, select := [.col 0], filter := .lit .bool (Value.bool true) }

end Flowtract.Old.Pipeline
