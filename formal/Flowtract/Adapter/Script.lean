import Flowtract.Adapter.Json

/-!
# Flowtract.Adapter.Script — what a run of a node sends to the engine

The compiled artifact holds the query of a node, and beside it the SQL the tool sends around
that query (operations before and after, hooks, a header) and the settings from which the tool
writes the statement that changes an existing table. This module says, for each state of the
node's own table (`RunPath`), which texts are sent, in which order and in which job (`Runs`), and
writes the update statement as the tool does (`UpdateStatement.jobs`).

* **Jobs.** Dataform sends everything of one node as one script. dbt sends every hook as a job
  of its own; the statement that writes the table is one job, or two if the tool creates an
  intermediate table first. Declared variables and temporary functions live as long as a job.
* **What is not in the texts.** (1) `OPTIONS(...)` of an intermediate table (description, labels
  and an expiry of twelve hours): no effect on the result. (2) The statement that removes a table
  of the other kind before a creation. (3) With a schema change policy other than "ignore" the
  tools first compare the columns of the query with those of the existing table. The texts are
  those sent when the two agree, which is a stated premise of the reading; for Dataform they are
  the statements inside its script without the comparison and without `EXECUTE IMMEDIATE`. A
  statement sent through it sees no variable of the script but those it is given: an update that
  reads another one is refused (`RawNode.dynamicSource`, `Translate.Script.leaks`).
* **Names of intermediate tables** contain a random or time dependent part; the caller gives one.
* That the tools send these texts is a trust boundary. They were read in the sources of Dataform
  3.2.1 and of dbt-core 1.12.8 with dbt-bigquery 1.12.5. For the update methods, the schema change
  policies, headers, contracts and hooks named above they were compared once with the statements
  these versions sent, up to white space, comments, semicolons, the clauses between the table
  name and `AS` of a creation, and `OPTIONS(...)`: with the script itself where the text is the
  whole script, otherwise as parts that occur in it in this order. That is a finite comparison
  and no proof (docs/implementation-notes.md, "Reading compiled artifacts"). Not in the texts,
  and seen in that comparison: the statements by which dbt asks for the columns of a contract
  (they return no row), its `GRANT` statements, and the view it writes under the unversioned name of the
  latest version of a versioned model.
-/

namespace Flowtract.Adapter

/-! ## Texts, pieces, jobs -/

/-- Which run of the node.

意味: ノードの実行の種類。自分のテーブルがまだ無いときの作成、明示的な全件更新、既存のテーブルへの
増分更新。テーブルとビューのノードは、どの実行でも同じものを送る。

例: Dataform の増分テーブルは、`create` では `preOps`、`incremental` では `incrementalPreOps` を送る。 -/
inductive RunPath where
  /-- 意味: 自分のテーブルがまだ無いときの作成。 -/
  | create
  /-- 意味: 明示的な全件更新。 -/
  | refresh
  /-- 意味: 既存のテーブルへの増分更新。 -/
  | incremental
  deriving DecidableEq, Repr

/-- What an SQL text is for.

意味: クエリのまわりで送られる SQL の役割。

例: Dataform の `preOps` と dbt の `pre_hook` は `before`、dbt の `sql_header` は `header`。 -/
inductive Role where
  /-- 意味: 本体の文の前に実行する SQL。 -/
  | before
  /-- 意味: 本体の文の後に実行する SQL。 -/
  | after
  /-- 意味: 本体の文と同じジョブの先頭に置かれる SQL。 -/
  | header
  /-- 意味: ツールが自分で加える変数の宣言。 -/
  | declaration
  /-- 意味: 操作のノードの SQL。 -/
  | operation
  deriving DecidableEq, Repr

/-- 意味: 役割を、報告のために文字にしたもの。 -/
def Role.name : Role → String
  | .before => "before"
  | .after => "after"
  | .header => "header"
  | .declaration => "declaration"
  | .operation => "operation"

/-- One text sent to the engine.

意味: 実行エンジンに送る SQL の一部分。`main` はノードのクエリの結果を自分のテーブルに書く文で、
作成と全件更新では `CREATE OR REPLACE TABLE`（ビューなら `VIEW`）`… AS <クエリ>`、増分更新では
`UpdateStatement.jobs` が書く文。`sql` はそれ以外の SQL で、文を複数含むことがある。

例: 前処理が一つあるテーブルでは、`sql before "DECLARE x INT64"`、`main` の順。 -/
inductive Piece where
  /-- 意味: ノードのクエリの結果を自分のテーブルに書く文。 -/
  | main
  /-- 意味: そのほかの SQL。`text` は送られる文字列。 -/
  | sql (role : Role) (text : String)
  deriving DecidableEq, Repr

/-- The jobs of a node per path, each a list of pieces in the order they are sent.

意味: ノードの実行で送るもの。実行の種類ごとに、ジョブを送る順に並べ、各ジョブは部分を送る順に
並べたもの。変数の宣言と一時的な関数は、同じジョブの中でだけ有効である。何も宣言されていなければ、
どの実行でも `main` だけからなる一つのジョブである。

例: dbt で `pre_hook` が一つあるテーブルでは、フックだけのジョブと `main` のジョブの 2 つ。 -/
structure Runs where
  /-- 意味: 作成の実行のジョブ。 -/
  create : List (List Piece) := [[.main]]
  /-- 意味: 全件更新の実行のジョブ。 -/
  refresh : List (List Piece) := [[.main]]
  /-- 意味: 増分更新の実行のジョブ。 -/
  incremental : List (List Piece) := [[.main]]
  deriving DecidableEq, Repr

/-- 意味: 実行の種類に応じたジョブの並び。 -/
def Runs.on (r : Runs) : RunPath → List (List Piece)
  | .create => r.create
  | .refresh => r.refresh
  | .incremental => r.incremental

/-- 意味: どの実行でも同じジョブを送るもの。例: テーブルとビューのノード。 -/
def Runs.always (jobs : List (List Piece)) : Runs := ⟨jobs, jobs, jobs⟩

/-- 意味: どの実行でも、本体の文だけを送るかどうか。 -/
def Runs.onlyMain (r : Runs) : Bool :=
  r.create == [[.main]] && r.refresh == [[.main]] && r.incremental == [[.main]]

/-- 意味: どれかの実行で送る SQL（本体の文を除く）の、役割と文字列の一覧。 -/
def Runs.sqls (r : Runs) : List (Role × String) :=
  (r.create ++ r.refresh ++ r.incremental).flatten.filterMap fun
    | .main => none
    | .sql role text => some (role, text)

/-! ## The end of a text -/

/-- 意味: SQL の文字列を先頭から見ていくときの、いまいる場所。 -/
inductive Lex where
  /-- 意味: 注釈と引用符の外。 -/
  | code
  /-- 意味: 行末までの注釈の中。 -/
  | line
  /-- 意味: `/*` から `*/` までの注釈の中。 -/
  | block
  /-- 意味: 引用符 `q` の中。`triple` は三重の引用符。 -/
  | quote (q : Char) (triple : Bool)
  deriving DecidableEq, Repr

/-- 意味: SQL の文字列の、注釈と空白を除いた最後の文字。`last` はそれまでに見た最後の文字。引用符か
`/*` が閉じないまま終わる文字列では「なし」。注釈と空白だけの文字列では「最後の文字が無い」。

例: `SELECT 1; -- end` では `;`。`SELECT 'a` では「なし」。 -/
def lastCode : Lex → Option Char → List Char → Option (Option Char)
  | .code, last, [] => some last
  | .line, last, [] => some last
  | .block, _, [] => none
  | .quote _ _, _, [] => none
  | .line, last, c :: r => lastCode (if c == '\n' || c == '\r' then .code else .line) last r
  | .block, last, '*' :: '/' :: r => lastCode .code last r
  | .block, last, _ :: r => lastCode .block last r
  | .quote _ _, _, '\\' :: [] => none
  | .quote q t, last, '\\' :: _ :: r => lastCode (.quote q t) last r
  | .quote q true, last, a :: b :: c :: r =>
    if a == q && b == q && c == q then lastCode .code (some q) r
    else lastCode (.quote q true) last (b :: c :: r)
  | .quote q true, last, _ :: r => lastCode (.quote q true) last r
  | .quote q false, last, c :: r =>
    if c == q then lastCode .code (some q) r else lastCode (.quote q false) last r
  | .code, last, '-' :: '-' :: r => lastCode .line last r
  | .code, last, '#' :: r => lastCode .line last r
  | .code, last, '/' :: '*' :: r => lastCode .block last r
  | .code, last, '\'' :: '\'' :: '\'' :: r => lastCode (.quote '\'' true) last r
  | .code, last, '"' :: '"' :: '"' :: r => lastCode (.quote '"' true) last r
  | .code, last, c :: r =>
    if c == '\'' || c == '"' || c == '`' then lastCode (.quote c false) last r
    else lastCode .code (if c.isWhitespace then last else some c) r

/-- 意味: 文字列が、注釈・引用符・引用された名前の途中で終わっていないこと。途中で終わる文字列は、
後ろに続く SQL を飲み込むので、部分に分けて扱えない。 -/
def wholeText (s : String) : Bool := (lastCode .code none s.toList).isSome

/-- 意味: 文字列の後ろにそのまま別の文を続けても、文の区切りが変わらないこと。すなわち、最後の文字が
`;` であるか、注釈と空白だけである。

例: `create temp function f() as (1);` は真。最後の `;` が無ければ偽。 -/
def endsStatement (s : String) : Bool :=
  match lastCode .code none s.toList with
  | some none => true
  | some (some c) => c == ';'
  | none => false

/-- 意味: 空白だけの文字列かどうか。ツールは、空白だけの SQL を送らない。 -/
def blankText (s : String) : Bool := s.toList.all Char.isWhitespace

/-! ## The update statement: what is declared -/

/-- 意味: 列名を、BigQuery の引用符で囲んだもの。 -/
def backquoted (s : String) : String := "`" ++ s ++ "`"

/-- 意味: 列名を引用符で囲み、`, ` で並べたもの。 -/
def columnList (names : List String) : String := ", ".intercalate (names.map backquoted)

/-- How Dataform changes the existing table.

意味: Dataform が既存のテーブルを変える方法。

例: `uniqueKey: ["id"]` では `merge ["id"]`。 -/
inductive DataformMethod where
  /-- 意味: クエリの行をすべて加える `INSERT`。 -/
  | insert
  /-- 意味: キー（書かれたままの文字列の一覧）の等しい行を更新し、無い行を加える `MERGE`。 -/
  | merge (keys : List String)
  /-- 意味: クエリの行が属するパーティションを、クエリの行で置き換える。`partitionBy` は書かれた
  ままの分割の式。 -/
  | overwrite (partitionBy : String)
  deriving DecidableEq, Repr

/-- What a Dataform artifact declares about the update of an incremental table.

意味: Dataform の増分テーブルの、更新の文を書くのに要る宣言。値はどれも書かれたまま。

例: `uniqueKey: ["id"]`、`updatePartitionFilter: "d > '2026-01-01'"`。 -/
structure DataformUpdate where
  /-- 意味: 既存のテーブルを変える方法。 -/
  method : DataformMethod
  /-- 意味: 増分クエリの行を絞る条件（`where`）。 -/
  condition : Option String := none
  /-- 意味: 更新先を絞る条件（`updatePartitionFilter`）。 -/
  partitionFilter : Option String := none
  /-- 意味: 更新先を絞る追加の条件（`incrementalPredicates`）。空白だけのものは送られない。 -/
  predicates : List String := []
  /-- 意味: 列の違いを確かめてから更新するか（`onSchemaChange` が `IGNORE` 以外）。真のとき、クエリの
  結果をいったん中間テーブルに置き、既存のテーブルを変える文を `EXECUTE IMMEDIATE` で実行する。 -/
  compared : Bool := false
  deriving DecidableEq, Repr

/-- The partition of a dbt model.

意味: dbt のモデルのパーティションの宣言（`partition_by`）。dbt は、文字列の値をすべて小文字に
してから使う。値は小文字にしたもの。

例: `{"field": "d", "data_type": "date", "granularity": "month"}`。 -/
structure PartitionSpec where
  /-- 意味: 分割に使う列。 -/
  field : String
  /-- 意味: 列の型。`date`、`timestamp`、`datetime`、`int64` のどれか。書かれていなければ `date`。 -/
  dataType : String := "date"
  /-- 意味: 分割の細かさ。書かれていなければ `day`。 -/
  granularity : String := "day"
  /-- 意味: 整数の列の、範囲の始まり・終わり・幅。 -/
  range : Option (String × String × String) := none
  deriving DecidableEq, Repr

/-- 意味: 時刻の列を、分割の細かさに切り捨てる必要があるか。 -/
def PartitionSpec.truncated (p : PartitionSpec) : Bool :=
  !(p.dataType == "int64" || (p.dataType == "date" && p.granularity == "day"))

/-- 意味: 分割の値を表す式。`qualifier` は列の前に付ける `別名.`（無ければ空）。

例: `timestamp_trunc(ts, day)`。 -/
def PartitionSpec.rendered (p : PartitionSpec) (qualifier : String) : String :=
  if p.truncated then p.dataType ++ "_trunc(" ++ qualifier ++ p.field ++ ", " ++ p.granularity ++ ")"
  else qualifier ++ p.field

/-- 意味: 分割の値を、分割の境界にそろえた式。整数の範囲では範囲の始まりに切り下げ、`date` の列では
`date(…)` で囲む。 -/
def PartitionSpec.wrapped (p : PartitionSpec) (qualifier : String) : String :=
  let column := p.rendered qualifier
  match p.dataType == "int64", p.range with
  | true, some (start, _, interval) =>
    if interval == "1" then column
    else "(" ++ column ++ " - MOD(" ++ column ++ " - " ++ start ++ ", " ++ interval ++ "))"
  | true, none => column
  | false, _ => if p.truncated then column else p.dataType ++ "(" ++ column ++ ")"

/-- 意味: テーブルを作る文の `partition by` の句。 -/
def PartitionSpec.clause (p : PartitionSpec) : String :=
  match p.dataType == "int64", p.range with
  | true, some (start, stop, interval) =>
    "partition by range_bucket(" ++ p.field ++ ", generate_array(" ++ start ++ ", " ++ stop ++ ", " ++
      interval ++ "))"
  | _, _ => "partition by " ++ p.rendered ""

/-- One column of an enforced dbt contract.

意味: dbt の契約（`contract.enforced`）に書かれた列。`name` は引用の指定に従って書いた名前。

例: 名前 `order_id`、型 `int64`、NULL を許さない。 -/
structure ContractColumn where
  name : String
  /-- 意味: 列の型（書かれたまま）。 -/
  dataType : String
  /-- 意味: NULL を許さない列（制約 `not_null`）かどうか。 -/
  notNull : Bool
  deriving DecidableEq, Repr

/-- 意味: 契約を強制するとき、dbt がクエリを包んだもの。列を契約に書かれた順に選ぶ。契約が無ければ
クエリのまま。

例: `select v, k from (…) as model_subq`。 -/
def contractQuery (columns : List ContractColumn) (query : String) : String :=
  if columns.isEmpty then query
  else "select " ++ ", ".intercalate (columns.map (·.name)) ++ "\nfrom (\n" ++ query ++ "\n) as model_subq"

/-- 意味: 契約を強制するとき、テーブルを作る文に書く列の一覧。主キーと外部キーは、BigQuery が強制
しないので書かない。 -/
def contractColumns (columns : List ContractColumn) : String :=
  if columns.isEmpty then ""
  else " (" ++ ", ".intercalate (columns.map fun c =>
    c.name ++ " " ++ c.dataType ++ if c.notNull then " not null" else "") ++ ")"

/-- The unique key of a dbt model, as the MERGE uses it.

意味: dbt のキーの使われ方。

例: `unique_key: "id"` は `expression "id"`、`unique_key: ["id"]` は `columns ["id"]`。 -/
inductive DbtKey where
  /-- 意味: キーなし（空の一覧と空の文字列を含む）。どの行も対応せず、クエリの行をすべて加える。 -/
  | none
  /-- 意味: 一覧で書かれたキー。どの要素も `=` で比べる。 -/
  | columns (names : List String)
  /-- 意味: 文字列で書かれたキー。NULL どうしを等しいとみなすかどうかは、成果物に書かれていない dbt の
  設定（`enable_truthy_nulls_equals_macro`）で決まる。 -/
  | expression (written : String)
  deriving DecidableEq, Repr

/-- How dbt changes the existing table.

意味: dbt が既存のテーブルを変える方法。 -/
inductive DbtMethod where
  /-- 意味: キーの等しい行を更新し、無い行を加える `MERGE`。 -/
  | merge (key : DbtKey)
  /-- 意味: クエリの行が属するパーティションを、クエリの行で置き換える（`insert_overwrite`、
  `partitions` なし）。 -/
  | overwriteDynamic (partition : PartitionSpec)
  /-- 意味: `partitions` に書かれたパーティションを、クエリの行で置き換える。 -/
  | overwriteStatic (partition : PartitionSpec) (partitions : List String)
  deriving DecidableEq, Repr

/-- What a dbt artifact declares about the update of an incremental model.

意味: dbt の増分モデルの、更新の文を書くのに要る宣言。 -/
structure DbtUpdate where
  /-- 意味: 既存のテーブルを変える方法。 -/
  method : DbtMethod
  /-- 意味: 更新先を絞る追加の条件（`predicates`、無ければ `incremental_predicates`）。 -/
  predicates : List String := []
  /-- 意味: パーティションの宣言。 -/
  partition : Option PartitionSpec := none
  /-- 意味: 分割の列の条件を必須にする設定（`require_partition_filter`）。 -/
  requireFilter : Bool := false
  /-- 意味: `merge_update_columns`（空なら、すべての列を更新する）。 -/
  updateColumns : List String := []
  /-- 意味: `merge_exclude_columns`。 -/
  excludeColumns : List String := []
  /-- 意味: 列の違いを確かめてから更新するか（`on_schema_change` が `ignore` 以外）。真のとき、
  クエリの結果を、別のジョブで中間テーブルに置く。 -/
  compared : Bool := false
  /-- 意味: `sql_header`（増分のコンパイル結果のもの）。 -/
  header : Option String := none
  /-- 意味: 契約の列。契約を強制していなければ空。 -/
  contract : List ContractColumn := []
  /-- 意味: 中間テーブルの `cluster by` の列（書かれたまま）。 -/
  clusterBy : List String := []
  deriving DecidableEq, Repr

/-- The declaration from which the update statement is written.

意味: 更新の文を書くもとになる宣言。ツールごとに形が違う。

例: Dataform の `INSERT`、dbt の `MERGE`。 -/
inductive UpdateStatement where
  | dataform (declared : DataformUpdate)
  | dbt (declared : DbtUpdate)
  /-- 意味: 更新の文を正確に書けない。`reason` は理由。 -/
  | unknown (reason : String)
  deriving DecidableEq, Repr

/-! ## The update statement: its text -/

/-- What the text of an update needs beside the declaration.

意味: 更新の文を書くのに、宣言のほかに要るもの。

例: 対象 `` `p.mart.t` ``、中間テーブル `` `staging` ``、列 `id`、`d`。 -/
structure Destination where
  /-- 意味: 対象のテーブルの、ツールが書く形の名前（引用符を含む）。 -/
  table : String
  /-- 意味: 中間テーブルの名前（引用符を含む）。 -/
  temp : String
  /-- 意味: 既存のテーブルの列名（引用符なし、並び順のまま）。 -/
  columns : List String
  /-- 意味: 文字列で書かれた dbt のキーで、NULL どうしを等しいとみなすか。成果物からは分からないので、既定は「なし」。そのときは、
  どちらでもありうる文を書く（`nullsFlag`）。ほかの宣言では使わない。 -/
  nullsMatch : Option Bool := none
  deriving DecidableEq, Repr

/-- 意味: Dataform が、更新先を絞る条件を `and` で続けて書いたもの。 -/
def DataformUpdate.restriction (d : DataformUpdate) : String :=
  let kept := d.predicates.filter (!blankText ·)
  ((d.partitionFilter.map fun f => " and DATAFORM_DEST." ++ f).getD "") ++
    if kept.isEmpty then "" else "\n and " ++ " and ".intercalate (kept.map fun p => "(" ++ p ++ ")")

/-- 意味: Dataform が、増分クエリの行を `where` の条件で絞ったもの。条件が無ければクエリのまま。 -/
def DataformUpdate.source (d : DataformUpdate) (query : String) : String :=
  match d.condition with
  | none => query
  | some w => "\n  select * from (" ++ query ++ ") as subquery\n    where " ++ w

/-- The statements of the script by which Dataform changes the existing table, in order.

意味: Dataform が、既存のテーブルを変えるために送る文の並び。どれも同じジョブ（スクリプト）の中に
ある。`BEGIN … END` は一つの文として数える。 -/
def DataformUpdate.statements (d : DataformUpdate) (t : Destination) (query : String) : List String :=
  let cols := ",".intercalate (t.columns.map backquoted)
  let staged (body : List String) : List String :=
    ["CREATE OR REPLACE TEMP TABLE " ++ t.temp ++ " AS (\n  " ++ d.source query ++ "\n)"] ++ body ++
      ["DROP TABLE IF EXISTS " ++ t.temp]
  let insert (source : String) : String :=
    "insert into " ++ t.table ++ "\n(" ++ cols ++ ")\nselect " ++ cols ++ "\nfrom " ++ source
  let merge (keys : List String) (source : String) : String :=
    "merge " ++ t.table ++ " DATAFORM_DEST\nusing " ++ source ++ " DATAFORM_SOURCE\non " ++
      " and ".intercalate (keys.map fun k => "DATAFORM_DEST." ++ k ++ " = DATAFORM_SOURCE." ++ k) ++
      d.restriction ++ "\nwhen matched then\n  update set " ++
      ",".intercalate (t.columns.map fun c => backquoted c ++ " = DATAFORM_SOURCE." ++ backquoted c) ++
      "\nwhen not matched then\n  insert (" ++ cols ++ ") values (" ++ cols ++ ")"
  match d.method, d.compared with
  | .insert, false => [insert ("(" ++ d.source query ++ "\n) as insertions")]
  | .insert, true => staged [insert t.temp]
  | .merge keys, false => [merge keys ("(" ++ d.source query ++ "\n)")]
  | .merge keys, true => staged [merge keys t.temp]
  | .overwrite by_, _ => staged [
      "BEGIN\n  DECLARE dataform_partitions_for_replacement DEFAULT (\n    ARRAY(\n      SELECT DISTINCT " ++
        by_ ++ "\n      FROM " ++ t.temp ++ "\n      WHERE " ++ by_ ++ " IS NOT NULL\n    )\n  );\n\n  MERGE " ++
        t.table ++ " DATAFORM_DEST\n  USING " ++ t.temp ++
        " DATAFORM_SOURCE\n  ON FALSE\n  WHEN NOT MATCHED BY SOURCE AND " ++ by_ ++
        " IN UNNEST(dataform_partitions_for_replacement)" ++ d.restriction ++
        "\n  THEN\n    DELETE\n  WHEN NOT MATCHED BY TARGET THEN\n    INSERT (" ++ cols ++ ") VALUES (" ++
        cols ++ ");\nEND"]

/-- 意味: dbt が、クエリの中で `_dbt_max_partition` を使うモデルに加える変数の宣言。使っていない
クエリと、分割の宣言が無いモデルでは「なし」。

例: `declare _dbt_max_partition date default (select max(d) from … where d is not null)`。 -/
def maxPartition (partition : Option PartitionSpec) (table query : String) : Option String :=
  if (query.splitOn "_dbt_max_partition").length ≤ 1 then none
  else partition.map fun p =>
    "declare _dbt_max_partition " ++ p.dataType ++ " default (\n  select max(" ++ p.field ++ ") from " ++ table ++
      "\n  where " ++ p.field ++ " is not null\n)"

/-- Whether two NULL keys are equal, where the artifact does not say it.

意味: 文字列で書かれた dbt のキーで、NULL どうしを等しいとみなすかどうかを表す変数の名前。dbt の設定
（`enable_truthy_nulls_equals_macro`）で決まり、成果物に書かれていない。Flowtract は、値の分からない変数として文に書くので、
検証はどちらの設定についても行われる。dbt が送る文に、この変数は無い。 -/
def nullsFlag : String := "flowtract_nulls_match"

/-- 意味: `nullsFlag` の宣言。値は `rand()` から作るので、TRUE も FALSE も許される。 -/
def nullsFlagDeclaration : String := "declare " ++ nullsFlag ++ " bool default (rand() < 0.5)"

/-- 意味: dbt が、更新の条件（`on`）に書く条件の一覧。追加の条件、分割の列についての常に真の条件、
キーの条件の順。 -/
def DbtUpdate.matching (d : DbtUpdate) (key : DbtKey) (nullsMatch : Option Bool) : List String :=
  d.predicates ++
  (match d.requireFilter, d.partition with
    | true, some p =>
      let column := "`DBT_INTERNAL_DEST`.`" ++ p.field ++ "`"
      ["(" ++ column ++ " is null or " ++ column ++ " is not null)"]
    | _, _ => []) ++
  match key with
  | .none => ["FALSE"]
  | .columns names => names.map fun k => "DBT_INTERNAL_SOURCE." ++ k ++ " = DBT_INTERNAL_DEST." ++ k
  | .expression k =>
    let source := "DBT_INTERNAL_SOURCE." ++ k
    let dest := "DBT_INTERNAL_DEST." ++ k
    match nullsMatch with
    | some true => ["((" ++ source ++ " is null and " ++ dest ++ " is null) or (" ++ source ++ " = " ++ dest ++ "))"]
    | some false => ["(" ++ source ++ " = " ++ dest ++ ")"]
    | none => ["((" ++ nullsFlag ++ " and " ++ source ++ " is null and " ++ dest ++ " is null) or (" ++ source ++ " = " ++ dest ++ "))"]

/-- 意味: dbt が `MERGE` で更新する列（書く形のまま）。 -/
def DbtUpdate.updated (d : DbtUpdate) (columns : List String) : List String :=
  if !d.updateColumns.isEmpty then d.updateColumns
  else
    let excluded := d.excludeColumns.map String.toLower
    (columns.filter fun c => !excluded.contains c.toLower).map backquoted

/-- The jobs by which dbt changes the existing table, each a list of statements in order.

意味: dbt が、既存のテーブルを変えるために送るジョブの並び。各ジョブは文の並び。`sql_header` は、
ツールが書く位置に、書かれたまま置く。 -/
def DbtUpdate.jobs (d : DbtUpdate) (t : Destination) (query : String) : List (List String) :=
  let header := d.header.toList
  let cols := columnList t.columns
  let createTemp : List String :=
    (maxPartition d.partition t.table query).toList ++ header ++
      ["create or replace table " ++ t.temp ++ contractColumns d.contract ++
        ((d.partition.map fun p => "\n" ++ p.clause).getD "") ++
        (if d.clusterBy.isEmpty then "" else "\ncluster by " ++ ", ".intercalate d.clusterBy) ++
        "\nas (\n" ++ contractQuery d.contract query ++ "\n)"]
  let fromTemp := "(\nselect * from " ++ t.temp ++ "\n)"
  let source := if d.compared then fromTemp else "(\n" ++ query ++ "\n)"
  let inserted := "\nwhen not matched then insert\n  (" ++ cols ++ ")\nvalues\n  (" ++ cols ++ ")"
  let into (source condition : String) : String :=
    "merge into " ++ t.table ++ " as DBT_INTERNAL_DEST\nusing " ++ source ++ " as DBT_INTERNAL_SOURCE\non " ++
      condition
  let replaced (source predicate : String) : String :=
    into source "FALSE" ++ "\nwhen not matched by source\n and " ++ predicate ++ "\n then delete" ++ inserted
  let before : List (List String) := if d.compared then [createTemp] else []
  match d.method with
  | .merge key =>
    before ++ [(match key, t.nullsMatch with
      | .expression _, none => [nullsFlagDeclaration]
      | _, _ => []) ++ header ++ [into source ("(" ++ ") and (".intercalate (d.matching key t.nullsMatch) ++ ")") ++
      (match key with
        | .none => ""
        | _ => "\nwhen matched then update set\n  " ++
          ", ".intercalate ((d.updated t.columns).map fun c => c ++ " = DBT_INTERNAL_SOURCE." ++ c)) ++ inserted]]
  | .overwriteDynamic p =>
    before ++ [["declare dbt_partitions_for_replacement array<" ++ p.dataType ++ ">"] ++
      (if d.compared then [] else createTemp) ++
      ["set (dbt_partitions_for_replacement) = (\n  select as struct\n    array_agg(distinct " ++ p.wrapped "" ++
          " IGNORE NULLS)\n  from " ++ t.temp ++ "\n)",
        replaced fromTemp (p.wrapped "DBT_INTERNAL_DEST." ++ " in unnest(dbt_partitions_for_replacement)"),
        "drop table if exists " ++ t.temp]]
  | .overwriteStatic p partitions =>
    before ++ [(if d.compared then [] else header) ++
      [replaced source (p.wrapped "dbt_internal_dest." ++ " in (\n" ++ ", ".intercalate partitions ++ "\n)")] ++
      if d.compared then ["drop table if exists " ++ t.temp] else []]

/-- The jobs of the statement that changes the existing table.

意味: 既存のテーブルを変える文を、ジョブごとに、送る順に並べたもの。`query` は成果物に書かれた増分
クエリ。Dataform では一つのジョブで、前処理と後処理も同じジョブに入る。文を正確に書けない宣言では空。

例: dbt の `merge` では、`MERGE` 一文だけのジョブ一つ。 -/
def UpdateStatement.jobs (u : UpdateStatement) (t : Destination) (query : String) : List (List String) :=
  match u with
  | .dataform d => [d.statements t query]
  | .dbt d => d.jobs t query
  | .unknown _ => []

/-- 意味: 既存のテーブルを変えるために送る文を、ジョブの区切りを除いて並べたもの。 -/
def updateText (u : UpdateStatement) (t : Destination) (query : String) : List String :=
  (u.jobs t query).flatten

/-- 意味: 名前の最後の部分に接尾辞を付けたもの。引用符で終わる名前では、引用符の内側に付ける。
dbt の中間テーブルは対象と同じデータセットに作られる。

例: `` `p`.`d`.`t` `` と `__dbt_tmp` から `` `p`.`d`.`t__dbt_tmp` ``。 -/
def suffixed (table suffix : String) : String :=
  match table.toList.reverse with
  | '`' :: r => String.ofList r.reverse ++ suffix ++ "`"
  | _ => table ++ suffix

/-! ## Hooks of dbt -/

/-- The SQL of a dbt hook after the only substitution that is made.

意味: dbt のフックの SQL。成果物には Jinja を展開する前の形で書かれている。`{{ this }}` は、そのノードの
テーブルの名前に置き換える。それ以外の Jinja を含むものは、値が実行時に決まるので「なし」。

例: `delete from {{ this }} where d is null` は、`{{ this }}` を `` `p`.`d`.`t` `` に置き換えたもの。 -/
def hookText (relation raw : String) : Option String :=
  let parts := (raw.splitOn "{{ this }}").flatMap (·.splitOn "{{this}}")
  if parts.any fun s => ["{{", "{%", "{#"].any fun m => (s.splitOn m).length > 1 then none
  else some (relation.intercalate parts)

/-! ## What the texts keep -/

/-- 題名: 文を正確に書けない宣言からは、更新の文は一つも作られない

変数:
* `reason` — 書けない理由。例: `microbatch`
* `t` — 対象のテーブル。例: `` `p.mart.t` ``
* `query` — 増分クエリ。例: `SELECT 1 AS id` -/
theorem updateText_unknown (reason : String) (t : Destination) (query : String) :
    updateText (.unknown reason) t query = [] := rfl

/-- 題名: 文を書ける宣言からは、送るジョブが必ず一つ以上あり、どのジョブにも文がある

変数:
* `u` — 更新の宣言。例: dbt の `merge`
* `t` — 対象のテーブル。例: `` `p`.`mart`.`t` ``
* `query` — 増分クエリ。例: `SELECT 1 AS id` -/
theorem UpdateStatement.jobs_nonempty (u : UpdateStatement) (t : Destination) (query : String)
    (h : ∀ reason, u ≠ .unknown reason) :
    u.jobs t query ≠ [] ∧ ∀ job ∈ u.jobs t query, job ≠ [] := by
  cases u with
  | unknown r => exact absurd rfl (h r)
  | dataform d =>
    refine ⟨by simp [UpdateStatement.jobs], fun job hj => ?_⟩
    simp only [UpdateStatement.jobs, List.mem_singleton] at hj
    subst hj
    unfold DataformUpdate.statements
    cases d.method <;> cases d.compared <;> simp
  | dbt d =>
    simp only [UpdateStatement.jobs]
    unfold DbtUpdate.jobs
    cases d.method <;> cases d.compared <;> simp

/-- 題名: Jinja を含まないフックの SQL は、成果物に書かれたまま渡される

変数:
* `relation` — ノードのテーブルの名前。例: `` `p`.`d`.`t` ``
* `raw` — 成果物に書かれたフックの SQL。例: `select 1` -/
theorem hookText_verbatim (relation raw : String) (h : raw.splitOn "{{ this }}" = [raw])
    (h' : raw.splitOn "{{this}}" = [raw]) (s : String) (hs : hookText relation raw = some s) :
    s = raw := by
  simp only [hookText, h, h', List.flatMap_cons, List.flatMap_nil, List.append_nil] at hs
  split at hs
  · cases hs
  · simpa using hs.symm

end Flowtract.Adapter
