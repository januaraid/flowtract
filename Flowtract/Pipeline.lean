import Flowtract.GoogleSql.Core.Paths
import Flowtract.Core.Outcome
import Flowtract.Identity

/-!
# Flowtract.Pipeline — the nodes of a closure, and the state of a table before a run

The input database of a run holds two kinds of tables, told apart by their names: under the name of a declared source an
ordinary input table, and under the name of an incremental node the **state of that node's table before the run** (`none`: the
table does not exist; `some []`: it exists and is empty). That the two sets of names are disjoint is checked on the dependency
graph (`Dependency.checkClosure`). What the node makes has another name in the model (`GoogleSql.Core.after`), although it is the
same table.

The meaning of the nodes is `GoogleSql.Core.Stages` (`Core.Paths`).
-/
namespace Flowtract.Pipeline

open Flowtract Flowtract.GoogleSql.Core

def setTable (db : Database) (n : String) (t : Table) : Database :=
  fun x => if x = n then some t else db x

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

theorem withPre_self (db : Database) (n : String) : withPre db n (db n) = db := by
  funext x
  by_cases hx : x = n <;> simp [withPre, hx]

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

/-- 意味: 列の型の、順序どおりの並び。 -/
abbrev Schema := List SqlType

/-- 意味: テーブルの名前から、列の型の並びへの対応。 -/
abbrev Catalog := String → Option Schema

/-- Closure entries resolved to node definitions by a trusted resolver.

意味: 依存先の一覧（ノード名とコンパイル済みの定義の識別値の組）の各ノードを、識別値から
ノードの定義を引く関数 `resolve` で定義に置き換えたもの。一つでも定義を引けないノードがあれば
「なし」になる。

例: （`stg.orders`, `h0`）、（`mart.sales`, `h1`）から、`stg.orders` と `mart.sales` それぞれの
定義（クエリと、増分更新なら更新方式）の並びを得る。 -/
def pipelineNodes {α : Type} (resolve : Digest → Option α) (closure : List (String × Digest)) :
    Option (List (String × α)) :=
  closure.mapM fun nd => (resolve nd.2).map fun q => (nd.1, q)

/-- A column an existing table is expected to have.

意味: 既にあるテーブルに期待する列 1 つ。名前（SQL の解析が与えないときは「提供されていない」）と型。 -/
structure ExpectedColumn where
  name : Option String
  type : SqlType
  deriving DecidableEq, Repr

/-- The schema the table of an incremental node is expected to have, if it is there.

意味: 増分更新のノードのテーブルが、実行の前に在るなら持っているはずのスキーマ。テーブルの名前と、列の並び。どれも、そのノードを
作る処理の結果の列から決まり、人は書かない。実際のテーブルがこのとおりであることは、外部で確かめる。どの行があるか、重複が無いか
など、内容については何も述べない。 -/
structure ExpectedTable where
  table : String
  columns : List ExpectedColumn
  deriving DecidableEq, Repr

/-- 意味: 閉包のノードのうち、実行の前の状態を持つものの、期待するスキーマの一覧。`names` は、ノードの名前から出力の列の名前への対応。
数の合わない名前は使わない。 -/
def expectedTables (names : String → Option (List String)) (es : Stages) : List ExpectedTable :=
  es.states.map fun x => ⟨x.1, match names x.1 with
    | some ns => if ns.length = x.2.cols.length then (ns.zip x.2.cols).map fun c => ⟨some c.1, c.2⟩ else x.2.cols.map (⟨none, ·⟩)
    | none => x.2.cols.map (⟨none, ·⟩)⟩

/-- 題名: 期待するスキーマの一覧は、実行の前の状態を持つノードを、過不足なく、そのノードが作る列の型とともに挙げる -/
theorem expectedTables_complete (names : String → Option (List String)) (es : Stages) :
    (expectedTables names es).map (fun e => (e.table, e.columns.map (·.type))) = es.states.map fun x => (x.1, x.2.cols) := by
  simp only [expectedTables, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp, Prod.mk.injEq, true_and]
  split
  · split
    · rename_i h; simp only [List.map_map, Function.comp_def]; exact List.map_snd_zip (by omega)
    · simp [Function.comp_def]
  · simp [Function.comp_def]

end Flowtract.Pipeline
