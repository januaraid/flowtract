import Flowtract.Adapter.Json
import Flowtract.GoogleSql.Ground
import Flowtract.Studied
import Flowtract.GoogleSql.Lex
import Flowtract.GoogleSql.Added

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
* **Names of intermediate tables** contain a random or time dependent part; the caller gives one. dbt writes the time of day to the microsecond
  into the name, and the table expires after twelve hours, so that a run never replaces the intermediate table an earlier run left behind,
  which could have another partitioning.
* **Snapshots of dbt** (`SnapshotUpdate`): the query of the creation and the two jobs of the update. The columns are those of
  the table the creation makes. Not in the texts: the statement that drops the intermediate table afterwards, and the statements
  by which dbt asks for columns. That the existing table has these columns is a premise the reading states.
* That the tools send these texts is a trust boundary. They were read in the sources of Dataform
  3.2.1 and of dbt-core 1.12.8 with dbt-bigquery 1.12.5. For the update methods, the schema change
  policies, headers, contracts and hooks named above they were compared once with the statements
  these versions sent, up to white space, comments, semicolons, the clauses between the table
  name and `AS` of a creation, and `OPTIONS(...)`: with the script itself where the text is the
  whole script, otherwise as parts that occur in it in this order. That is a finite comparison
  and no proof (docs/implementation-notes.md, "Reading compiled artifacts"). Not in the texts,
  and seen in that comparison: the statements by which dbt asks for the columns of a contract, its `GRANT` statements, and the view it
  writes under the unversioned name of the latest version of a versioned model. The first and the last contain the `sql_header` of the
  model once more, and the first its query without the variables dbt declares. They can fail, and a header can change a table; a model
  where that is possible is refused (`Dbt.repeatProblems`).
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
  /-- 意味: ノードが呼ぶ、残る関数を定義する、別の操作の SQL。ノードが送るものではなく、読むために前に置く（`Adapter.Library`）。 -/
  | library
  deriving DecidableEq, Repr

/-- 意味: 役割を、報告のために文字にしたもの。 -/
def Role.name : Role → String
  | .before => "before"
  | .after => "after"
  | .header => "header"
  | .declaration => "declaration"
  | .operation => "operation"
  | .library => "library"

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

/-! ## Names of the texts, for a reader -/

/-- 意味: もとの文字列の呼び名の、番号の前と後。役割の無いものは、Flowtract が書いた文のジョブ。 -/
def placeWords : Option Role → String × String
  | some .before => ("SQL text ", " the artifact gives to run before the query")
  | some .after => ("SQL text ", " the artifact gives to run after the query")
  | some .header => ("SQL header ", " the artifact gives for the query")
  | some .declaration => ("declaration ", " the tool adds")
  | some .operation => ("SQL text ", " of the operation in the artifact")
  | some .library => ("SQL text ", " of the operations in the artifact that make the functions it calls")
  | none => ("job ", " of the statements Flowtract writes for the query, which contain its sql_header, if it has one")

/-- 意味: 実行の種類を、呼び名の終わりに付ける形で書いたもの。 -/
def runWords : RunPath → String
  | .create => ""
  | .refresh => ", full refresh"
  | .incremental => ", incremental run"

/-- 意味: もとの文字列の呼び名。`k` は、同じ役割の中の番号。 -/
def placeName (r : Option Role) (k : Nat) (run : String) : String := (placeWords r).1 ++ toString k ++ (placeWords r).2 ++ run

/-! ## The end of a text -/

/-- 意味: SQL の文字列の、注釈と空白を除いた最後の文字。引用符か `/*` が閉じないまま終わる文字列では「なし」。注釈と空白だけの
文字列では「最後の文字が無い」。

例: `SELECT 1; -- end` では `;`。`SELECT 'a` では「なし」。 -/
def lastCode (cs : List Char) : Option (Option Char) :=
  let ps := GoogleSql.Lex.lex cs
  if GoogleSql.Lex.isOpen ps then none else some ((GoogleSql.Lex.solid ps).getLast?.bind (·.chars.getLast?))

/-- 意味: 文字列が、注釈・引用符・引用された名前の途中で終わっていないこと。途中で終わる文字列は、
後ろに続く SQL を飲み込むので、部分に分けて扱えない。 -/
def wholeText (s : String) : Bool := (lastCode s.toList).isSome

/-- 意味: 文字列の後ろにそのまま別の文を続けても、文の区切りが変わらないこと。すなわち、最後の文字が
`;` であるか、注釈と空白だけである。

例: `create temp function f() as (1);` は真。最後の `;` が無ければ偽。 -/
def endsStatement (s : String) : Bool :=
  match lastCode s.toList with
  | some none => true
  | some (some c) => c == ';'
  | none => false

/-- 意味: 空白だけの文字列かどうか。ツールは、空白だけの SQL を送らない。 -/
def blankText (s : String) : Bool := s.toList.all Char.isWhitespace

/-- BigQuery answers a job whose text is only a comment, only `;`, or both, with a syntax error (tried once for each form, 2026-12-28; an observation, not a statement of the documentation). A comment beside a statement is harmless.

意味: 空白だけではないが、文を 1 つも含まない文字列であること。注釈と `;` だけからなる。これだけを 1 つのジョブとして送る実行は、いつも失敗する。

例: `-- note`、`/* note */ ;`。 -/
def noStatement (s : String) : Bool := !blankText s && (GoogleSql.Lex.solid (GoogleSql.Lex.lex s.toList)).all (·.is ';')

/-- The grammar of GoogleSQL has no empty statement, so that a semicolon without one is a mistake also beside other statements. Neither tool takes such a semicolon away.

意味: 注釈のほかには `;` しか含まない文字列であること。ほかの文と同じジョブで送られても、その `;` の前に文が無い。

例: `; -- note`。 -/
def emptyStatement (s : String) : Bool := noStatement s && !(GoogleSql.Lex.solid (GoogleSql.Lex.lex s.toList)).isEmpty

#guard ["-- note", "/* note */", ";", "-- note\n;"].all noStatement && !noStatement "-- note\nselect 1" && !noStatement " \n" && emptyStatement "/* a */ ;" && !emptyStatement "-- note"

/-- What `str.isspace` of Python says of one character; `str.strip`, by which dbt trims a hook, takes these off.

意味: Python が空白とみなす文字。`Char.isWhitespace` のほかに、改行しない空白（U+00A0）や全角の空白（U+3000）を含む。 -/
def pythonBlank (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (28 ≤ n && n ≤ 32) || n == 0x85 || n == 0xA0 || n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F || n == 0x3000

/-- 意味: 文字列の両端から、Python が空白とみなす文字を除いたもの。dbt は、フックを、こうしてから送る。

例: 改行と全角の空白で囲んだ `select 1` では、`select 1`。 -/
def trimmed (s : String) : String := String.ofList ((s.toList.dropWhile pythonBlank).reverse.dropWhile pythonBlank).reverse

#guard trimmed "\n\u3000select 1; \n" == "select 1;"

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

/-- 意味: 設定から、テーブルを作る文の、列の一覧と `as` の間に書く文字列を作ったもの（`RawNode.clauses`）。`partition` は、`partition by` で始まる句、`cluster` は、クラスタ化の句に
書く文字列の一覧。

例: ` partition by day cluster by customer_id`。 -/
def storedAs (partition : Option String) (cluster : List String) : String :=
  ((partition.map (" " ++ ·)).getD "") ++ if cluster.isEmpty then "" else " cluster by " ++ ", ".intercalate cluster

/-- 意味: テーブルを作る文の `OPTIONS` の句。`options` は、設定の名前と、SQL の式としての値の文字列。設定が無ければ空。

例: ` options (description = 'orders')`。 -/
def optionsText (options : List (String × String)) : String :=
  if options.isEmpty then "" else " options (" ++ ", ".intercalate (options.map fun o => o.1 ++ " = " ++ o.2) ++ ")"

/-- One column of an enforced dbt contract.

意味: dbt の契約（`contract.enforced`）に書かれた列。`name` は引用の指定に従って書いた名前。

例: 名前 `order_id`、型 `int64`、NULL を許さない。 -/
structure ContractColumn where
  name : String
  /-- 意味: 列の型（書かれたまま）。 -/
  dataType : String
  /-- 意味: NULL を許さない列（制約 `not_null`）かどうか。 -/
  notNull : Bool
  /-- 意味: 列に書かれた制約を、列の横に書く形にしたもの。書かれた順。外部キーは含まない。例: `["not null", "primary key not enforced"]`。 -/
  beside : List String := if notNull then ["not null"] else []
  deriving DecidableEq, Repr

/-- 意味: 主キーを列の横に書く形。 -/
def besideKey : String := "primary key not enforced"

/-- 意味: 列を、テーブルを作る文に書く形にしたもの。名前、型、制約の順。例: `id int64 not null`。 -/
def ContractColumn.text (c : ContractColumn) : String := " ".intercalate ((c.name ++ " " ++ c.dataType) :: c.beside)

/-- 意味: 列に書かれた主キーを、列の一覧の後に置く形にしたもの。無ければ空。キーの宣言を読むために使い、文には書かない。 -/
def ContractColumn.keyApart (c : ContractColumn) : List String := (c.beside.filter (· == besideKey)).map fun _ => "primary key (" ++ c.name ++ ") not enforced"

/-- 意味: 強制される契約の外部キー。`name` は制約の名前（無ければ空）、`columns` はキーの列、`to` は参照先のテーブル（`p.mart.t` の形。文にプロジェクトが無ければ、ノードのプロジェクト）、`refers` は、参照先の列。 -/
structure ForeignKey where
  name : String
  columns : List String
  to : String
  refers : List String
  deriving DecidableEq, Repr

/-- 意味: 契約を強制するとき、dbt が、テーブルのクエリの前に書く文字列。 -/
def contractBefore (columns : List ContractColumn) : String := "select " ++ ", ".intercalate (columns.map (·.name)) ++ "\nfrom (\n"

/-- 意味: 契約を強制するとき、dbt が、テーブルのクエリの後に書く文字列。 -/
def contractAfter : String := "\n) as model_subq"

/-- 意味: 契約の列の名前と型を持つ、値がどれも NULL の STRUCT の式。

例: `struct(cast(null as int64) as id)`。 -/
def contractTypes (columns : List ContractColumn) : String :=
  "struct(" ++ ", ".intercalate (columns.map fun c => "cast(null as " ++ c.dataType ++ ") as " ++ c.name) ++ ")"

/-- 意味: 契約を強制するとき、dbt がクエリを包んだもの。列を契約に書かれた順に選ぶ。契約が無ければ
クエリのまま。

例: `select v, k from (…) as model_subq`。 -/
def contractQuery (columns : List ContractColumn) (query : String) : String :=
  if columns.isEmpty then query else contractBefore columns ++ query ++ contractAfter

/-- 意味: `contractQuery` で包んだもの `sent` から、包む前のクエリを取り出したもの。 -/
def contractInner (columns : List ContractColumn) (sent : String) : String :=
  if columns.isEmpty then sent
  else String.ofList ((sent.toList.drop (contractBefore columns).toList.length).take
    (sent.toList.length - (contractBefore columns).toList.length - contractAfter.toList.length))

/-- 題名: 契約の列を選ぶ形に包んだものから、包む前のクエリが、そのまま取り出せる

変数:
* `cs` — 契約の列
* `q` — 包む前のクエリ -/
theorem contractInner_query (cs : List ContractColumn) (q : String) : contractInner cs (contractQuery cs q) = q := by
  unfold contractInner contractQuery
  split
  · rfl
  · have h : (contractBefore cs ++ q ++ contractAfter).toList = (contractBefore cs).toList ++ (q.toList ++ contractAfter.toList) := by simp [String.toList_append]
    rw [h, List.drop_left, List.length_append, List.length_append, Nat.add_sub_cancel_left, Nat.add_sub_cancel, List.take_left, String.ofList_toList]

/-- **The columns dbt compares.** Before it creates the table or the view, dbt sends the query of the model, without rows, and `select cast(null as <data_type>) as <name>, …`, and compares the
columns of the two answers. The answers are not used otherwise. The analyzer says these columns, too: the two stand in the analysed statement as two more options, which no tool sends and which
are taken out before the statement is read (`Tree.undecorated`). What is compared is `Tree.contractReasons`.

意味: 強制される契約の列 `columns` を、クエリの列と比べるために、解析する文の `OPTIONS` に書き足す設定の、名前と値。`dbt_contract` は、契約の列を持つ STRUCT。`dbt_query` は、クエリ `query` の列を持つ
STRUCT。dbt と同じくクエリを括弧で囲むので、終わりに `;` のあるクエリは、ビューでも構文の誤りになる。どちらも、dbt が作る文には無い。契約の列が無ければ空。

例: `dbt_contract = struct(cast(null as int64) as id)`、`dbt_query = (select as struct * from (select 1 as id))`。 -/
def contractOptions (columns : List ContractColumn) (query : String) : List (String × String) :=
  if columns.isEmpty then [] else
    [("dbt_contract", contractTypes columns), ("dbt_query", "(select as struct * from (" ++ query ++ "\n))")]

/-- A foreign key is not written: the analyzer would need the other table. What it says is checked in the settings (`Dbt.constraintOk`).

意味: 契約を強制するとき、テーブルを作る文に書く、列と主キーの一覧。`keys` は、モデルに書かれた主キーの指定の文字列。列に書かれたものは、dbt と同じく、列の横に書く。外部キーは書かない。

例: ` (id int64 not null, primary key (id) not enforced)`。 -/
def contractColumns (columns : List ContractColumn) (keys : List String) : String :=
  if columns.isEmpty then ""
  else " (" ++ ", ".intercalate (columns.map (·.text) ++ keys) ++ ")"

#guard contractColumns [⟨"id", "int64", true, ["primary key not enforced", "not null"]⟩, { name := "v", dataType := "string", notNull := true }] [] == " (id int64 primary key not enforced not null, v string not null)"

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
  /-- 意味: 契約の主キーを、文に書く形にしたもの（`contractColumns`）。 -/
  keys : List String := []
  /-- 意味: 中間テーブルの `cluster by` の列（書かれたまま）。 -/
  clusterBy : List String := []
  /-- 意味: クエリを使うジョブの先頭に Flowtract が置く変数の宣言（`windowDeclarations`）。dbt が送る文には無い。`microbatch` でなければ空。 -/
  declarations : List String := []
  /-- 意味: パーティションを、文ではなく、1 つずつ複製のジョブで置き換えるか（`copy_partitions`）。 -/
  copied : Bool := false
  deriving DecidableEq, Repr

/-- How a dbt snapshot tells that a row has changed.

意味: dbt の `snapshot` が、行が変わったことを見分ける方法（`strategy`）。

例: `strategy: timestamp`、`updated_at: updated_at` では `timestamp "updated_at"`。 -/
inductive SnapshotStrategy where
  /-- 意味: 更新の時刻の式 `updatedAt` が、記録の `dbt_valid_from` より後なら、変わったとみなす。 -/
  | timestamp (updatedAt : String)
  /-- 意味: 列の値を比べる。`columns` が「なし」なら、クエリのすべての列（`check_cols: all`）。`updatedAt` が「なし」なら、
  更新の時刻として、いまの時刻を使う。 -/
  | check (columns : Option (List String)) (updatedAt : Option String)
  deriving DecidableEq, Repr

/-- What a dbt snapshot does with a key that the query no longer returns.

意味: dbt の `snapshot` が、クエリの結果から消えたキーをどう扱うか（`hard_deletes`）。

例: `hard_deletes: new_record` では `newRecord`。 -/
inductive HardDeletes where
  /-- 意味: 何もしない（既定）。 -/
  | ignore
  /-- 意味: 開いている記録を、いまの時刻で閉じる。 -/
  | invalidate
  /-- 意味: 開いている記録を閉じて、削除を表す新しい記録を加える。 -/
  | newRecord
  deriving DecidableEq, Repr

/-- The key of a dbt snapshot.

意味: dbt の `snapshot` のキー（`unique_key`）。文字列で書かれたものと、一覧で書かれたものでは、dbt の書く文が違う。

例: `unique_key: order_id` は `one "order_id"`。 -/
inductive SnapshotKey where
  /-- 意味: 文字列で書かれた式。 -/
  | one (expression : String)
  /-- 意味: 一覧で書かれた式の並び。 -/
  | listed (expressions : List String)
  deriving DecidableEq, Repr

/-- The names of the columns that dbt adds to a snapshot.

意味: dbt が `snapshot` のテーブルに加える列の名前（`snapshot_meta_column_names`）。書かれていなければ、dbt の決めた名前。

例: `dbt_valid_from` を `valid_from` に替えたもの。 -/
structure SnapshotNames where
  /-- 意味: 記録が有効になった時刻の列。 -/
  validFrom : String := "dbt_valid_from"
  /-- 意味: 記録が無効になった時刻の列。 -/
  validTo : String := "dbt_valid_to"
  /-- 意味: 記録の識別子の列。 -/
  scdId : String := "dbt_scd_id"
  /-- 意味: 更新の時刻の列。 -/
  updatedAt : String := "dbt_updated_at"
  /-- 意味: 削除を表す記録かどうかの列。`hard_deletes: new_record` のときだけ在る。 -/
  isDeleted : String := "dbt_is_deleted"
  deriving DecidableEq, Repr

/-- What a dbt artifact declares about a snapshot.

意味: dbt の `snapshot` の、テーブルを作る文と更新の文を書くのに要る宣言。式はどれも書かれたまま。

例: 方法 `timestamp "updated_at"`、キー `one "order_id"`、消えたキーは無視。 -/
structure SnapshotUpdate where
  /-- 意味: 行が変わったことを見分ける方法。 -/
  strategy : SnapshotStrategy
  /-- 意味: キー。 -/
  key : SnapshotKey
  /-- 意味: クエリの結果から消えたキーの扱い。 -/
  hardDeletes : HardDeletes := .ignore
  /-- 意味: 開いている記録の、無効になった時刻として書く式（`dbt_valid_to_current`）。「なし」なら NULL。 -/
  validToCurrent : Option String := none
  /-- 意味: dbt が加える列の名前。 -/
  names : SnapshotNames := {}
  /-- 意味: パーティションの宣言。中間テーブルにも付く。 -/
  partition : Option PartitionSpec := none
  /-- 意味: `cluster by` の列（書かれたまま）。中間テーブルにも付く。 -/
  clusterBy : List String := []
  deriving DecidableEq, Repr

/-- The declaration from which the update statement is written.

意味: 更新の文を書くもとになる宣言。ツールごとに形が違う。

例: Dataform の `INSERT`、dbt の `MERGE`。 -/
inductive UpdateStatement where
  | dataform (declared : DataformUpdate)
  | dbt (declared : DbtUpdate)
  /-- 意味: dbt の `snapshot`。 -/
  | snapshot (declared : SnapshotUpdate)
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
  どちらでもありうる文を書く（`nullsFlag`）。`snapshot` の、一覧で書かれたキーと `dbt_valid_to_current` にも使う。 -/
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

/-- 意味: 変数 `_dbt_max_partition` の宣言。分割の宣言が `p` のテーブル `table` の、分割の列の最大の値を持つ。 -/
def PartitionSpec.maxDeclaration (p : PartitionSpec) (table : String) : String :=
  "declare _dbt_max_partition " ++ p.dataType ++ " default (\n  select max(" ++ p.field ++ ") from " ++ table ++
    "\n  where " ++ p.field ++ " is not null\n)"

/-- 意味: dbt が、クエリの中で `_dbt_max_partition` を使うモデルに加える変数の宣言。使っていない
クエリと、分割の宣言が無いモデルでは「なし」。

例: `declare _dbt_max_partition date default (select max(d) from … where d is not null)`。 -/
def maxPartition (partition : Option PartitionSpec) (table query : String) : Option String :=
  if (query.splitOn "_dbt_max_partition").length ≤ 1 then none
  else partition.map (·.maxDeclaration table)

/-- 意味: 送る SQL から、Flowtract が加えた宣言を除いたもの。宣言はいつも SQL の始めにある。 -/
def withoutAdded (sql : String) : String :=
  ((addedDeclarations.findSome? fun d => (sql.dropPrefix? (d ++ ";")).map (·.toString)).getD sql)

#guard withoutAdded (runIdDeclaration ++ ";\nselect 1") == "\nselect 1" && withoutAdded "select rand()" == "select rand()"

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

/-- dbt compares with `lower` of Python. Outside ASCII only the Kelvin sign becomes an ASCII letter; a name in
`merge_exclude_columns` with a letter outside ASCII that has two forms, or into which such a letter is turned, is refused (`Dbt.listProblems`).

意味: 列の名前を、dbt が除く列と比べるときの形にしたもの。例: `Order_ID` は `order_id`。 -/
def loweredName (s : String) : List Char :=
  s.toList.flatMap fun c => if c = '\u212a' then ['k'] else [c.toLower]

/-- 意味: dbt が `MERGE` で更新する列（書く形のまま）。`merge_exclude_columns` に、テーブルに無い列の名前があっても、dbt は誤りにせず、読み飛ばす。 -/
def DbtUpdate.updated (d : DbtUpdate) (columns : List String) : List String :=
  if !d.updateColumns.isEmpty then d.updateColumns
  else
    let excluded := d.excludeColumns.map loweredName
    (columns.filter fun c => !excluded.contains (loweredName c)).map backquoted

/-- The rows for which the copy jobs of `copy_partitions` cannot be written. dbt sends no such statement. It reads the partitions of the
temporary table and writes the name of each with `strftime`: for a NULL partition the run stops, and a year before 1000 gets a
name with fewer digits. Without such rows, copying each partition of the temporary table over that of the same name leaves the
rows the statement of `insert_overwrite` leaves.

意味: `copy_partitions` で、dbt が複製のジョブを書けない行が、中間テーブル `temp` に無いことを確かめる文と、その根拠。Flowtract が加える文で、dbt は送らない。
分割の値が NULL の行があると dbt は止まり、1000 年より前の行ではパーティションの名前が正しく書けない。どちらも、検証では実行時エラーになる。 -/
def copyRows (p : PartitionSpec) (temp : String) : Grounded String where
  rule :=
    let first := if p.dataType == "timestamp" then "timestamp '1000-01-01 00:00:00+00'" else p.dataType ++ " '1000-01-01'"
    "assert not exists (\n  select 1 from " ++ temp ++ " where " ++ p.field ++ " is null or " ++ p.field ++ " < " ++ first ++ "\n)"
  grounds := [.source "macros/materializations/incremental_strategy/insert_overwrite.sql (bq_copy_partitions)" Studied.Product.dbtBigquery.text,
    .conservative "what a copy job does with the name of a year before 1000 was not established, so that it counts as an error"]

/-- 意味: `copyRows` の文。 -/
def copyable (p : PartitionSpec) (temp : String) : String := (copyRows p temp).rule

/-- 意味: 途中のテーブル `temp` を作る文に、設定 `added` を書き足したもの。dbt が送る文には、`added` は無い。 -/
def DbtUpdate.temporaryWith (d : DbtUpdate) (added : List (String × String)) (temp query : String) : String :=
  "create or replace table " ++ temp ++ contractColumns d.contract d.keys ++
    ((d.partition.map fun p => "\n" ++ p.clause).getD "") ++
    (if d.clusterBy.isEmpty then "" else "\ncluster by " ++ ", ".intercalate d.clusterBy) ++ optionsText added ++
    "\nas (\n" ++ contractQuery d.contract query ++ "\n)"

/-- 意味: 途中のテーブル `temp` を作る文の、解析する形。契約を強制するとき、dbt はここでも列を比べるので、そのための設定（`contractOptions`）を持つ。 -/
def DbtUpdate.temporary (d : DbtUpdate) (temp query : String) : String := d.temporaryWith (contractOptions d.contract query) temp query

/-- 意味: 途中のテーブルを作るジョブの文の並び。変数の宣言と `sql_header` が、前に付く。 -/
def DbtUpdate.createTemp (d : DbtUpdate) (t : Destination) (query : String) : List String :=
  (maxPartition d.partition t.table query).toList ++ (d.declarations ++ d.header.toList) ++ [d.temporary t.temp query]

/-- The jobs by which dbt changes the existing table, each a list of statements in order.

意味: dbt が、既存のテーブルを変えるために送るジョブの並び。各ジョブは文の並び。`sql_header` は、
ツールが書く位置に、書かれたまま置く。 -/
def DbtUpdate.jobs (d : DbtUpdate) (t : Destination) (query : String) : List (List String) :=
  let createTemp := d.createTemp t query
  let header := d.declarations ++ d.header.toList
  let cols := columnList t.columns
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
    -- with `copy_partitions` the query is a job of its own as well
    let apart := d.compared || d.copied
    (if apart then [createTemp] else []) ++ [["declare dbt_partitions_for_replacement array<" ++ p.dataType ++ ">"] ++
      (if apart then [] else createTemp) ++ (if d.copied then [copyable p t.temp] else []) ++
      ["set (dbt_partitions_for_replacement) = (\n  select as struct\n    array_agg(distinct " ++ p.wrapped "" ++
          " IGNORE NULLS)\n  from " ++ t.temp ++ "\n)",
        replaced fromTemp (p.wrapped "DBT_INTERNAL_DEST." ++ " in unnest(dbt_partitions_for_replacement)"),
        "drop table if exists " ++ t.temp]]
  | .overwriteStatic p partitions =>
    before ++ [(if d.compared then [] else header) ++
      [replaced source (p.wrapped "dbt_internal_dest." ++ " in (\n" ++ ", ".intercalate partitions ++ "\n)")] ++
      if d.compared then ["drop table if exists " ++ t.temp] else []]

/-! ## Snapshots of dbt

The texts are those of the macros `snapshot_staging_table`, `build_snapshot_table`, `snapshot_merge_sql`,
`snapshot_timestamp_strategy`, `snapshot_check_strategy` of dbt-core 1.12.8 and `snapshot_hash_arguments` of dbt-bigquery 1.12.5, up
to white space and comments. The order of the columns in the parts of the `UNION ALL` is dbt's: the parts for deleted keys
write the start of the validity before the time of the update, the other parts the other way round, and the union goes by position. -/

/-- 意味: dbt が、いまの時刻として書く式。 -/
def snapshotClock : String := "current_timestamp()"

/-- Equality as the macro `equals` of dbt writes it. Whether two NULLs are equal is a project flag no artifact records.

意味: dbt が 2 つの式 `a`、`b` の等しさを書いたもの。NULL どうしを等しいとみなすかが分からなければ（「なし」）、どちらでもありうる変数
（`nullsFlag`）で書き分ける。 -/
def snapshotEquals (nullsMatch : Option Bool) (a b : String) : String :=
  match nullsMatch with
  | some true => "(" ++ a ++ " is not distinct from " ++ b ++ ")"
  | some false => "(" ++ a ++ " = " ++ b ++ ")"
  | none => "if(" ++ nullsFlag ++ ", " ++ a ++ " is not distinct from " ++ b ++ ", " ++ a ++ " = " ++ b ++ ")"

/-- The identifier of a record: the MD5 of the texts of its arguments. Nothing says that two records have different
identifiers.

意味: 記録の識別子の式。引数を文字列に変え、`|` でつないだものの MD5。違う記録の識別子が同じことはありうる。 -/
def snapshotHash (args : List String) : String :=
  "to_hex(md5(concat(" ++ ", '|',".intercalate (args.map fun a => "coalesce(cast(" ++ a ++ " as string), '')") ++ ")))"

/-- 意味: 更新の時刻の式。 -/
def SnapshotStrategy.updated : SnapshotStrategy → String
  | .timestamp u => u
  | .check _ u => u.getD snapshotClock

/-- 意味: キーの式の一覧。 -/
def SnapshotKey.expressions : SnapshotKey → List String
  | .one e => [e]
  | .listed es => es

/-- 意味: キーの式と、それに dbt が付ける列の名前の組の一覧。

例: 一覧 `["a", "b"]` では、`a` と `dbt_unique_key_1`、`b` と `dbt_unique_key_2`。 -/
def SnapshotKey.named : SnapshotKey → List (String × String)
  | .one e => [(e, "dbt_unique_key")]
  | .listed es => es.zipIdx.map fun x => (x.1, "dbt_unique_key_" ++ toString (x.2 + 1))

/-- 意味: キーの列を SELECT 句に書いたもの。 -/
def SnapshotKey.fields (k : SnapshotKey) : String :=
  ", ".intercalate (k.named.map fun x => x.1 ++ " as " ++ x.2)

/-- 意味: 記録とクエリの行を、キーで結び付ける条件。一覧で書かれたキーでは、dbt の `equals` で比べる。 -/
def SnapshotKey.join (k : SnapshotKey) (nullsMatch : Option Bool) : String :=
  match k with
  | .one _ => "snapshotted_data.dbt_unique_key = source_data.dbt_unique_key"
  | .listed _ => " and ".intercalate (k.named.map fun x =>
      snapshotEquals nullsMatch ("snapshotted_data." ++ x.2) ("source_data." ++ x.2))

/-- 意味: 結び付く行の有無を見分けるために、dbt が NULL かどうかを調べる列。一覧で書かれたキーでは、最初の列だけ。 -/
def SnapshotKey.first : SnapshotKey → String
  | .one _ => "dbt_unique_key"
  | .listed _ => "dbt_unique_key_1"

/-- 意味: キーが一覧で書かれているか。 -/
def SnapshotKey.isListed : SnapshotKey → Bool
  | .one _ => false
  | .listed _ => true

/-- 意味: 消えたキーについて、削除を表す記録を加えるか。 -/
def SnapshotUpdate.recordsDeletes (u : SnapshotUpdate) : Bool := u.hardDeletes == .newRecord

/-- 意味: dbt がクエリの列の後に加える列の名前。テーブルを作る文での順。 -/
def SnapshotUpdate.metaColumns (u : SnapshotUpdate) : List String :=
  [u.names.scdId, u.names.updatedAt, u.names.validFrom, u.names.validTo] ++
    if u.recordsDeletes then [u.names.isDeleted] else []

/-- 意味: 作られるテーブルの列 `created` のうち、クエリの列。dbt の加える列を後ろから除いたもの。 -/
def SnapshotUpdate.sourceColumns (u : SnapshotUpdate) (created : List String) : List String :=
  created.take (created.length - u.metaColumns.length)

/-- 意味: 記録の識別子の式。キーと更新の時刻から作る。 -/
def SnapshotUpdate.scdId (u : SnapshotUpdate) : String := snapshotHash (u.key.expressions ++ [u.strategy.updated])

/-- 意味: 開いている記録の、無効になった時刻として書く式。 -/
def SnapshotUpdate.openEnd (u : SnapshotUpdate) : String :=
  "coalesce(nullif(" ++ u.strategy.updated ++ ", " ++ u.strategy.updated ++ "), " ++ u.validToCurrent.getD "null" ++ ")"

/-- 意味: `snapshot` のテーブルを作るクエリの、`select` から `from` の前までの部分。設定から組み立てる。 -/
def SnapshotUpdate.selected (u : SnapshotUpdate) : String :=
  "select *,\n  " ++ u.scdId ++ " as " ++ u.names.scdId ++ ",\n  " ++ u.strategy.updated ++ " as " ++ u.names.updatedAt ++
    ",\n  " ++ u.strategy.updated ++ " as " ++ u.names.validFrom ++ ",\n  " ++ u.openEnd ++ " as " ++ u.names.validTo ++
    (if u.recordsDeletes then ",\n  'False' as " ++ u.names.isDeleted else "")

/-- The query of the statement that creates the table of a snapshot.

意味: `snapshot` のテーブルを作る文のクエリ。書かれたクエリ `query` の行に、識別子と時刻の列を加える。

例: ``select *, to_hex(…) as dbt_scd_id, updated_at as dbt_updated_at, … from (…) sbq``。 -/
def SnapshotUpdate.creation (u : SnapshotUpdate) (query : String) : String := u.selected ++ "\nfrom (\n" ++ query ++ "\n) sbq"

/-- 意味: 開いている記録と、同じキーのクエリの行が違うという条件。`source` は、クエリの列。 -/
def SnapshotUpdate.changed (u : SnapshotUpdate) (source : List String) : String :=
  match u.strategy with
  | .timestamp at_ => "(snapshotted_data." ++ u.names.validFrom ++ " < source_data." ++ at_ ++ ")"
  | .check columns _ => "(" ++ " or ".intercalate ((columns.getD source).map fun c =>
      let old := "snapshotted_data." ++ backquoted c
      let new := "source_data." ++ backquoted c
      old ++ " != " ++ new ++ " or (((" ++ old ++ " is null) and not (" ++ new ++ " is null)) or ((not " ++ old ++
        " is null) and (" ++ new ++ " is null)))") ++ ")"

/-- The query of the intermediate table: which records are added and which are closed.

意味: 中間テーブルのクエリ。加える記録（`insert`）、閉じる記録（`update`、`delete`）を、`UNION ALL` で並べる。 -/
def SnapshotUpdate.staging (u : SnapshotUpdate) (t : Destination) (query : String) : String :=
  let source := u.sourceColumns t.columns
  let n := u.names
  let at_ := u.strategy.updated
  let deletes := u.hardDeletes != .ignore
  let on_ := u.key.join t.nullsMatch
  let first := u.key.first
  let changed := u.changed source ++
    (if u.recordsDeletes then " or snapshotted_data." ++ n.isDeleted ++ " = 'True'" else "")
  let isOpen := match u.validToCurrent with
    | some v => "(" ++ snapshotEquals t.nullsMatch n.validTo v ++ " or " ++ n.validTo ++ " is null)"
    | none => n.validTo ++ " is null"
  let gone := "\n  from snapshotted_data left join deletes_source_data as source_data on " ++ on_ ++
    "\n  where source_data." ++ first ++ " is null" ++
    (if u.recordsDeletes then "\n  and not (snapshotted_data." ++ n.isDeleted ++ " = 'True' and snapshotted_data." ++ n.validTo ++
      (match u.validToCurrent with
        | some v => " = " ++ v
        | none => " is null") ++ ")" else "")
  "with snapshot_query as (\n" ++ query ++ "\n),\nsnapshotted_data as (\n  select *, " ++ u.key.fields ++ "\n  from " ++ t.table ++
    "\n  where " ++ isOpen ++ "\n),\ninsertions_source_data as (\n  select *, " ++ u.key.fields ++ ", " ++ at_ ++ " as " ++
    n.updatedAt ++ ", " ++ at_ ++ " as " ++ n.validFrom ++ ", " ++ u.openEnd ++ " as " ++ n.validTo ++ ", " ++ u.scdId ++ " as " ++
    n.scdId ++ "\n  from snapshot_query\n),\nupdates_source_data as (\n  select *, " ++ u.key.fields ++ ", " ++ at_ ++ " as " ++
    n.updatedAt ++ ", " ++ at_ ++ " as " ++ n.validFrom ++ ", " ++ at_ ++ " as " ++ n.validTo ++ "\n  from snapshot_query\n),\n" ++
    (if deletes then "deletes_source_data as (\n  select *, " ++ u.key.fields ++ "\n  from snapshot_query\n),\n" else "") ++
    "insertions as (\n  select 'insert' as dbt_change_type, source_data.*" ++
    (if u.recordsDeletes then ", 'False' as " ++ n.isDeleted else "") ++
    "\n  from insertions_source_data as source_data left outer join snapshotted_data on " ++ on_ ++
    "\n  where snapshotted_data." ++ first ++ " is null or (snapshotted_data." ++ first ++ " is not null and (" ++ changed ++
    "))\n),\nupdates as (\n  select 'update' as dbt_change_type, source_data.*, snapshotted_data." ++ n.scdId ++
    (if u.recordsDeletes then ", snapshotted_data." ++ n.isDeleted else "") ++
    "\n  from updates_source_data as source_data join snapshotted_data on " ++ on_ ++ "\n  where (" ++ changed ++ ")\n)" ++
    (if deletes then ",\ndeletes as (\n  select 'delete' as dbt_change_type, source_data.*, " ++ snapshotClock ++ " as " ++
      n.validFrom ++ ", " ++ snapshotClock ++ " as " ++ n.updatedAt ++ ", " ++ snapshotClock ++ " as " ++ n.validTo ++
      ", snapshotted_data." ++ n.scdId ++ (if u.recordsDeletes then ", snapshotted_data." ++ n.isDeleted else "") ++ gone ++
      "\n)" else "") ++
    (if u.recordsDeletes then ",\ndeletion_records as (\n  select 'insert' as dbt_change_type, " ++
      String.join (source.map fun c => "snapshotted_data." ++ backquoted c ++ ", ") ++
      (match u.key with
        | .one _ => "snapshotted_data.dbt_unique_key as dbt_unique_key, "
        | .listed _ => String.join (u.key.named.map fun x => "snapshotted_data." ++ x.1 ++ " as " ++ x.2 ++ ", ")) ++
      snapshotClock ++ " as " ++ n.validFrom ++ ", " ++ snapshotClock ++ " as " ++ n.updatedAt ++ ", snapshotted_data." ++
      n.validTo ++ " as " ++ n.validTo ++ ", " ++ snapshotHash [n.scdId, snapshotClock] ++ " as " ++ n.scdId ++ ", 'True' as " ++
      n.isDeleted ++ gone ++ "\n)" else "") ++
    "\nselect * from insertions\nunion all\nselect * from updates" ++
    (if deletes then "\nunion all\nselect * from deletes" else "") ++
    (if u.recordsDeletes then "\nunion all\nselect * from deletion_records" else "")

/-- 意味: 中間テーブルの行を、テーブルに反映する `MERGE`。開いている記録だけを閉じ、新しい記録を加える。 -/
def SnapshotUpdate.merge (u : SnapshotUpdate) (t : Destination) : String :=
  let n := u.names
  let dest := "DBT_INTERNAL_DEST." ++ n.validTo
  let cols := columnList t.columns
  "merge into " ++ t.table ++ " as DBT_INTERNAL_DEST\nusing " ++ t.temp ++ " as DBT_INTERNAL_SOURCE\non DBT_INTERNAL_SOURCE." ++
    n.scdId ++ " = DBT_INTERNAL_DEST." ++ n.scdId ++ "\nwhen matched and " ++
    (match u.validToCurrent with
      | some v => "(" ++ snapshotEquals t.nullsMatch dest v ++ " or " ++ dest ++ " is null)"
      | none => dest ++ " is null") ++
    " and DBT_INTERNAL_SOURCE.dbt_change_type in ('update', 'delete')\n  then update set " ++ n.validTo ++
    " = DBT_INTERNAL_SOURCE." ++ n.validTo ++
    "\nwhen not matched and DBT_INTERNAL_SOURCE.dbt_change_type = 'insert'\n  then insert (" ++ cols ++ ")\n  values (" ++ cols ++ ")"

/-- The two jobs by which dbt updates the table of a snapshot. Each job that compares with `equals` declares the variable of the
unknown flag for itself, so the model also has runs in which the two jobs differ in it: more than dbt can do, never less.

意味: `snapshot` のテーブルを更新するジョブ。中間テーブルを作るジョブと、`MERGE` のジョブの 2 つ。NULL の比べ方の変数はジョブごとに宣言する
ので、2 つのジョブで違う場合も、許される実行に入る。 -/
def SnapshotUpdate.jobs (u : SnapshotUpdate) (t : Destination) (query : String) : List (List String) :=
  let flag (used : Bool) : List String := if used && t.nullsMatch.isNone then [nullsFlagDeclaration] else []
  [flag (u.key.isListed || u.validToCurrent.isSome) ++
      ["create or replace table " ++ t.temp ++ ((u.partition.map fun p => "\n" ++ p.clause).getD "") ++
        (if u.clusterBy.isEmpty then "" else "\ncluster by " ++ ", ".intercalate u.clusterBy) ++
        "\nas (\n" ++ u.staging t query ++ "\n)"],
    flag u.validToCurrent.isSome ++ [u.merge t]]

/-- Why the update of a snapshot cannot be written for a table with these columns. The macros of dbt take columns of the query and
columns of their own by name out of one list; a query with a column of such a name gives another statement or none.

意味: 作られるテーブルの列が `created` のとき、更新の文を正確に書けない理由。無ければ「なし」。クエリの列が、dbt の加える列と同じ名前か、
dbt が途中で使う名前（`dbt_change_type`、`dbt_unique_key` で始まるもの）であるときと、`check_cols` に書かれた名前が、クエリの列の名前と
大文字・小文字まで同じでないとき。

例: クエリが列 `dbt_valid_to` を出力すれば、その名前を挙げる。 -/
def SnapshotUpdate.fault? (u : SnapshotUpdate) (created : List String) : Option String :=
  let source := u.sourceColumns created
  if source ++ u.metaColumns != created then
    some "the columns of the table are not those of the query followed by those dbt adds"
  else
    match source.find? fun c => ("dbt_change_type" :: u.metaColumns.map String.toLower).contains c.toLower ||
        c.toLower.startsWith "dbt_unique_key" with
    | some c => some ("the query of the snapshot has a column with a name that dbt uses itself: " ++ c)
    | none =>
      match u.strategy with
      | .check (some columns) _ =>
        (columns.find? fun c => !source.contains c).map fun c =>
          "check_cols names no column of the query, compared letter by letter: " ++ c
      | _ => none

/-- 題名: snapshot の更新は、中間テーブルを作るジョブと、MERGE のジョブの、2 つで行う

変数:
* `u` — 宣言。例: 方法が `timestamp` のもの
* `t` — 対象のテーブル
* `query` — 書かれたクエリ -/
theorem SnapshotUpdate.jobs_two (u : SnapshotUpdate) (t : Destination) (query : String) :
    (u.jobs t query).length = 2 := rfl

/-- 題名: 作られる列から dbt の加える列を除くと、クエリの列がちょうど残る

変数:
* `u` — 宣言
* `columns` — クエリの列。例: `order_id`、`updated_at` -/
theorem SnapshotUpdate.sourceColumns_created (u : SnapshotUpdate) (columns : List String) :
    u.sourceColumns (columns ++ u.metaColumns) = columns := by
  unfold SnapshotUpdate.sourceColumns
  rw [List.length_append, Nat.add_sub_cancel, List.take_left]

/-- The jobs of the statement that changes the existing table.

意味: 既存のテーブルを変える文を、ジョブごとに、送る順に並べたもの。`query` は成果物に書かれた増分
クエリ。Dataform では一つのジョブで、前処理と後処理も同じジョブに入る。文を正確に書けない宣言では空。

例: dbt の `merge` では、`MERGE` 一文だけのジョブ一つ。 -/
def UpdateStatement.jobs (u : UpdateStatement) (t : Destination) (query : String) : List (List String) :=
  match u with
  | .dataform d => [d.statements t query]
  | .dbt d => d.jobs t query
  | .snapshot d => d.jobs t query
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

/-! ## Hooks of dbt

dbt writes the text of a hook into the manifest as the author wrote it and renders it when the model
runs. This is no interpreter of Jinja: a closed list of names is read, and any other expression
or statement refuses the hook. -/

/-- The marks at which dbt renders a text; a text without one is sent as it is
(`_HAS_RENDER_CHARS_PAT` of dbt).

意味: 文字の並びに、Jinja の始まり（`{{`、`{%`、`{#`）か終わり（`}}`、`%}`、`#}`）の印があること。無ければ、dbt は文字列を
そのまま使う。 -/
def isRendered : List Char → Bool
  | [] => false
  | a :: r =>
    (a == '{' && (r.head? == some '{' || r.head? == some '%' || r.head? == some '#')) ||
      ((a == '}' || a == '%' || a == '#') && r.head? == some '}') || isRendered r

/-- A part of a hook.

意味: フックの文字列の部分。そのまま送る 1 文字、`{{ … }}` の中身、`{# … #}` の中身のどれか。 -/
inductive HookPiece where
  | text (c : Char)
  | value (s : List Char)
  | comment (s : List Char)
  deriving DecidableEq, Repr

/-- 意味: 部分を、フックに書かれた形に戻した文字の並び。 -/
def HookPiece.written : HookPiece → List Char
  | .text c => [c]
  | .value s => '{' :: '{' :: (s ++ ['}', '}'])
  | .comment s => '{' :: '#' :: (s ++ ['#', '}'])

/-- 意味: 文字の並びを、最初に `c` と `}` が続くところの、前と後に分けたもの。無ければ「なし」。 -/
def closedBy (c : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | a :: r =>
    if a == c && r.head? == some '}' then some ([], r.drop 1)
    else (closedBy c r).map fun x => (a :: x.1, x.2)

/-- 意味: フックの文字の並びを部分に分けたもの。`{% … %}` があるか、閉じない `{{`、`{#` があれば「なし」。最初の数は、繰り返しの
上限（文字の数で足りる）。

例: `drop table {{ this }}` は、`drop table ` の 11 文字と、中身が ` this ` の `{{ … }}`。 -/
def hookPieces : Nat → List Char → Option (List HookPiece)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, a :: r =>
    if a == '{' && r.head? == some '{' then
      (closedBy '}' (r.drop 1)).bind fun x => (hookPieces n x.2).map (.value x.1 :: ·)
    else if a == '{' && r.head? == some '#' then
      (closedBy '#' (r.drop 1)).bind fun x => (hookPieces n x.2).map (.comment x.1 :: ·)
    else if a == '{' && r.head? == some '%' then none
    else (hookPieces n r).map (.text a :: ·)

/-- 意味: `{{ … }}` の中の語。名前、引用符で囲んだ文字列、記号（`(`、`)`、`,`、`.`）のどれか。 -/
inductive HookWord where
  | name (s : String)
  | text (s : String)
  | mark (c : Char)
  deriving DecidableEq, Repr

/-- 意味: 読みかけの名前（逆順の文字の並び）を、語の並びの先頭に加えたもの。空なら何もしない。 -/
def withHookName (word : List Char) (rest : List HookWord) : List HookWord :=
  if word.isEmpty then rest else .name (String.ofList word.reverse) :: rest

/-- 意味: `{{ … }}` の中身を語に分けたもの。`quote` は、読んでいる文字列を囲む引用符、`word` は読みかけの語。名前・文字列・4 つの
記号・空白のほかの文字、文字列の中の逆斜線か改行、閉じない文字列があれば「なし」。空白を削る印（`{{-`）と絞り込み（`|`）も、これで断る。 -/
def hookWords (quote : Option Char) (word : List Char) : List Char → Option (List HookWord)
  | [] => if quote.isSome then none else some (withHookName word [])
  | c :: r =>
    match quote with
    | some q =>
      if c == q then (hookWords none [] r).map (.text (String.ofList word.reverse) :: ·)
      else if c == '\\' || c == '\n' then none
      else hookWords (some q) (c :: word) r
    | none =>
      if c.isAlphanum || c == '_' then hookWords none (c :: word) r
      else if c.isWhitespace then (hookWords none [] r).map (withHookName word)
      else if c == '\'' || c == '"' then (hookWords (some c) [] r).map (withHookName word)
      else if c == '(' || c == ')' || c == ',' || c == '.' then
        (hookWords none [] r).map fun ws => withHookName word (.mark c :: ws)
      else none

/-- 意味: フックの中で値が決まる名前。`this`（とその部分）、`ref`、`source`、`target` と `model` の項目、`invocation_id` に限る。

例: `this.schema` は、部分が `schema` の `this`。 -/
inductive HookName where
  /-- 意味: 自分のテーブル。部分の指定があれば、名前のその部分。 -/
  | own (part : Option String)
  /-- 意味: モデルの参照。パッケージの指定は無くてもよい。 -/
  | ref (package : Option String) (model : String)
  /-- 意味: ソースの参照。 -/
  | source (source table : String)
  /-- 意味: 実行先の設定の項目。例: `target.schema`。 -/
  | target (key : String)
  /-- 意味: モデル自身の記述の項目。例: `model.name`。 -/
  | model (key : String)
  /-- 意味: 実行ごとに違う識別の値（`invocation_id`）。 -/
  | run
  deriving DecidableEq, Repr

/-- 意味: 語の並びが表す名前。`this`、`this.部分`、`ref('モデル')`、`ref('パッケージ', 'モデル')`、`source('ソース', 'テーブル')`、`target.項目`、
`model.項目`、`invocation_id` の形にちょうど一致しなければ「なし」。 -/
def hookName : List HookWord → Option HookName
  | [.name w] => if w == "this" then some (.own none) else if w == "invocation_id" then some .run else none
  | [.name w, .mark p, .name k] =>
    if p == '.' then
      if w == "this" then some (.own (some k)) else if w == "target" then some (.target k) else if w == "model" then some (.model k) else none
    else none
  | [.name w, .mark o, .text a, .mark c] =>
    if w == "ref" && o == '(' && c == ')' then some (.ref none a) else none
  | [.name w, .mark o, .text a, .mark m, .text b, .mark c] =>
    if o == '(' && m == ',' && c == ')' then
      if w == "ref" then some (.ref (some a) b) else if w == "source" then some (.source a b) else none
    else none
  | _ => none

/-- 意味: フックが名前で指せるテーブル。`group` はパッケージかソースの名前、`text` は SQL での書き方（テーブルを持たないか、決まった
形でなければ「なし」）。`eventTime` は、テーブルに宣言された `event_time` の、SQL での書き方（宣言が無ければ「なし」、読めない宣言では空の文字列）で、
`microbatch` のモデルの本文だけが使う。 -/
structure HookTable where
  group : Option String
  name : String
  text : Option String
  eventTime : Option String := none
  deriving DecidableEq, Repr

/-- What the names of a hook stand for, for one model.

意味: モデル一つのフックの中で使える名前と、その値。

例: `this` の値 `own` が `` `p`.`mart`.`sales` ``、参照できるモデルが `orders` だけ。 -/
structure HookNames where
  /-- 意味: 自分のテーブルの、SQL での書き方。 -/
  own : String
  /-- 意味: `this` の部分の名前と値。 -/
  parts : List (String × String)
  /-- 意味: `ref` で指せるモデルなど。 -/
  refs : List HookTable
  /-- 意味: `source` で指せるソースのテーブル。 -/
  sources : List HookTable
  /-- 意味: 実行先の設定の項目のうち、成果物から決まるものと、その値。 -/
  target : List (String × String) := []
  /-- 意味: モデル自身の記述の項目と、その値。 -/
  model : List (String × String) := []
  /-- 意味: プロジェクトのマクロかパッケージが同じ名前を持つので、意味が決まらない語。 -/
  shadowed : List String

/-- 意味: テーブルの名前が `name` で、`group` の指定があればそれとも一致すること。 -/
def HookTable.named (group : Option String) (name : String) (t : HookTable) : Bool :=
  t.name == name && group.all fun g => t.group == some g

/-- 意味: 名前に合うテーブルがちょうど一つのときの、その書き方。 -/
def theTable (ts : List HookTable) (group : Option String) (name : String) : Option String :=
  match ts.filter (·.named group name) with
  | [t] => t.text
  | _ => none

/-- 意味: 名前の値。同じ名前のマクロかパッケージがあれば「なし」。 -/
def HookNames.value (n : HookNames) : HookName → Option String
  | .own part =>
    if n.shadowed.contains "this" then none
    else match part with
      | none => some n.own
      | some k => n.parts.lookup k
  | .ref g name => if n.shadowed.contains "ref" then none else theTable n.refs g name
  | .source s name => if n.shadowed.contains "source" then none else theTable n.sources (some s) name
  | .target k => if n.shadowed.contains "target" then none else n.target.lookup k
  | .model k => if n.shadowed.contains "model" then none else n.model.lookup k
  | .run => if n.shadowed.contains "invocation_id" then none else some runId

/-- 意味: 文字が、Jinja の空白の扱いを変える印（`-` か `+`）であること。 -/
def trimMark (c : Option Char) : Bool := c == some '-' || c == some '+'

/-- 意味: 部分の代わりに送る文字列。`{{ … }}` は名前の値、注釈は空。値が決まらなければ「なし」。 -/
def HookPiece.sent (n : HookNames) : HookPiece → Option String
  | .text c => some (String.singleton c)
  | .value s => ((hookWords none [] s).bind hookName).bind n.value
  | .comment s => if trimMark s.head? || trimMark s.getLast? then none else some ""

/-- 意味: 部分の並びの代わりに送る文字列の並び。一つでも決まらなければ「なし」。 -/
def sentPieces (n : HookNames) : List HookPiece → Option (List String)
  | [] => some []
  | p :: ps => (p.sent n).bind fun s => (sentPieces n ps).map (s :: ·)

/-- 意味: 部分が `{{ invocation_id }}` であること。 -/
def HookPiece.isRun : HookPiece → Bool
  | .value s => (hookWords none [] s).bind hookName == some .run
  | _ => false

/-- 意味: 文字の並びに、変数の名前 `runId` が、大文字と小文字を区別せずに現れること。 -/
def namesRunId (cs : List Char) : Bool := ((String.ofList (cs.map Char.toLower)).splitOn runId).length != 1

/-- The value of `invocation_id` is a new UUID in every run, so it stands in no artifact. Where it is a whole string of the SQL, that string is replaced by a
variable with any value of that form; a hook that puts it anywhere else but in a comment is refused. Statements of one hook see one value, as in dbt. Two hooks have a
variable each: that dbt gives them the same value is not used (nothing is lost by it but what a proof may rest on).

意味: 文字の並びの中の、ちょうど `runId` だけを引用符で囲んだ文字列を、変数 `runId` に替え、その宣言を先頭に置いたもの。`runId` が、注釈と、そのような文字列のほかの
所にもあれば「なし」。

例: `insert into log values ('{{ invocation_id }}')` は、`declare flowtract_invocation_id …; insert into log values (flowtract_invocation_id)`。 -/
def withRunId (cs : List Char) : Option String :=
  let id := runId.toList
  let whole (p : GoogleSql.Lex.Piece) : Bool := p.kind == .text && (p.chars == '\'' :: (id ++ ['\'']) || p.chars == '"' :: (id ++ ['"']))
  let ps := GoogleSql.Lex.lex cs
  if ps.all fun p => p.kind == .comment || whole p || !namesRunId p.chars then
    some (runIdDeclaration ++ ";\n" ++ String.ofList (ps.flatMap fun p => if whole p then id else p.chars))
  else none

#guard withRunId "insert t values ('flowtract_invocation_id', 1)".toList ==
  some "declare flowtract_invocation_id string default (generate_uuid());\ninsert t values (flowtract_invocation_id, 1)"
#guard withRunId "select 'run flowtract_invocation_id'".toList == none && withRunId "select flowtract_invocation_id".toList == none

/-- 意味: 部分の並びから送る SQL。部分の代わりに送る文字列をつなぎ、`{{ invocation_id }}` があれば、その値を変数にする（`withRunId`）。書かれた文字列が、その変数の名前を
すでに含めば「なし」。 -/
def hookSent (n : HookNames) (raw : List Char) (ps : List HookPiece) : Option String :=
  ((sentPieces n ps).map String.join).bind fun s =>
    if ps.any HookPiece.isRun then if namesRunId raw then none else withRunId s.toList else some s

/-- The SQL of a dbt hook after the only substitutions that are made. Rendering also makes every line end a
line feed; a text where that would change something is refused.

意味: dbt のフックの SQL。成果物には Jinja を展開する前の形で書かれている。Jinja の印が無ければ、書かれたまま。あれば、
`{{ this }}`、`{{ ref(…) }}`、`{{ source(…) }}`、`{{ target.項目 }}`、`{{ model.項目 }}` を値に置き換え、`{{ invocation_id }}` を値の分からない変数にし、注釈を除く。それ以外の Jinja を含むものは、値が実行時に決まるので「なし」。

例: `delete from {{ this }} where d is null` は、`{{ this }}` を `` `p`.`d`.`t` `` に置き換えたもの。 -/
def hookText (n : HookNames) (raw : String) : Option String :=
  if isRendered raw.toList = false then some raw
  else if raw.toList.contains '\r' then none
  else (hookPieces raw.toList.length raw.toList).bind (hookSent n raw.toList)

/-! ## The text of a dbt model, once per batch

A `microbatch` model is rendered again for every batch. The rendering in the compile result is the one without a batch: it has no filter. The
model is therefore rendered here a second time, from `raw_code`, by the rules for hooks and one more: a call of `config` gives nothing. The rendering
without filters has to be the compiled code; otherwise nothing is known of the text of a batch. -/

/-- 意味: 名前に合うテーブルがちょうど一つのときの、その `event_time` の書き方。 -/
def theEventTime (ts : List HookTable) (group : Option String) (name : String) : Option String :=
  match ts.filter (·.named group name) with
  | [t] => t.eventTime
  | _ => none

/-- 意味: 名前が指すテーブルに宣言された `event_time` の書き方。`this` には、dbt が条件を付けないので「なし」。テーブルを指さない名前でも「なし」。 -/
def HookNames.eventTime (n : HookNames) : HookName → Option String
  | .own _ => none
  | .ref g name => theEventTime n.refs g name
  | .source s name => theEventTime n.sources (some s) name
  | _ => none

/-- What dbt writes in the place of a table with an `event_time`, with the variables of the window in the place of the two times.

意味: dbt が、`event_time` の宣言されたテーブルの代わりに書く、期間で絞った問い合わせ。時刻の文字列の位置に、期間の変数を置く。

例: `` (select * from `p`.`raw`.`ev` where cast(at as timestamp) >= flowtract_batch_start and cast(at as timestamp) < flowtract_batch_end) ``。 -/
def batchFilter (table field : String) : String :=
  "(select * from " ++ table ++ " where cast(" ++ field ++ " as timestamp) >= " ++ batchStart ++ " and cast(" ++ field ++
    " as timestamp) < " ++ batchEnd ++ ")"

/-- 意味: 開いた括弧（と、その中の `depth` 段の括弧）が閉じた後の文字の並び。`quote` は、読んでいる文字列を囲む引用符。閉じなければ「なし」。 -/
def callEnds (quote : Option Char) (depth : Nat) : List Char → Option (List Char)
  | [] => none
  | '\\' :: [] => none
  | '\\' :: c :: r => if quote.isSome then callEnds quote depth r else callEnds quote depth (c :: r)
  | c :: r =>
    match quote with
    | some q => callEnds (if c == q then none else some q) depth r
    | none =>
      if c == '\'' || c == '"' then callEnds (some c) depth r
      else if c == '(' || c == '[' || c == '{' then callEnds none (depth + 1) r
      else if c == ')' || c == ']' || c == '}' then
        match depth with
        | 0 => some r
        | d + 1 => callEnds none d r
      else callEnds none depth r

/-- 意味: `{{ … }}` の中身が、`config(…)` の呼び出し一つだけであること。展開すると空になる。

例: ` config(materialized='incremental') ` は真、` config.get('x') ` は偽。 -/
def configCall (s : List Char) : Bool :=
  let s := s.dropWhile (·.isWhitespace)
  s.take 6 == ['c', 'o', 'n', 'f', 'i', 'g'] &&
    match (s.drop 6).dropWhile (·.isWhitespace) with
    | '(' :: r => (callEnds none 0 r).any fun rest => rest.all (·.isWhitespace)
    | _ => false

/-- 意味: 部分が指すテーブルの名前。`{{ … }}` でないか、名前として読めなければ「なし」。 -/
def HookPiece.tableName : HookPiece → Option HookName
  | .value s => (hookWords none [] s).bind hookName
  | _ => none

/-- 意味: モデルの本文の部分の代わりに書かれるもの。バッチの無い展開（コンパイル結果）での文字列と、バッチごとの展開での文字列の組。2 つが違うのは、
`event_time` の宣言されたテーブルを指す `ref` と `source` だけである。値が決まらないか、`event_time` の宣言が読めなければ「なし」。 -/
def HookPiece.batched (n : HookNames) (p : HookPiece) : Option (String × String) :=
  match p with
  | .value s =>
    if configCall s then if n.shadowed.contains "config" then none else some ("", "")
    else p.tableName.bind fun x => (n.value x).bind fun v =>
      match n.eventTime x with
      | none => some (v, v)
      | some f => if f.isEmpty then none else some (v, batchFilter v f)
  | _ => (p.sent n).map fun s => (s, s)

/-- 意味: 部分の並びの代わりに書かれるものの並び。一つでも決まらなければ「なし」。 -/
def batchedPieces (n : HookNames) : List HookPiece → Option (List (String × String))
  | [] => some []
  | p :: ps => (p.batched n).bind fun s => (batchedPieces n ps).map (s :: ·)

/-- 意味: 改行の書き方を `\n` にそろえた文字の並び。展開すると、どの改行も `\n` になる。 -/
def lineFeeds : List Char → List Char
  | [] => []
  | '\r' :: '\n' :: r => '\n' :: lineFeeds r
  | '\r' :: r => '\n' :: lineFeeds r
  | c :: r => c :: lineFeeds r

/-- 意味: 両端の空白を除いた文字の並び。 -/
def trimSpace (cs : List Char) : List Char :=
  ((cs.dropWhile (·.isWhitespace)).reverse.dropWhile (·.isWhitespace)).reverse

/-- 意味: バッチごとの展開で変わる部分が、どれも、文字列、引用符で囲んだ名前、`/* */` の注釈の途中に無いこと。行末までの注釈の中にあってもよい: 条件は改行を含まないので、注釈の中に収まる。
`before` は、それまでの展開。 -/
def filtersInCode (before : String) : List (String × String) → Bool
  | [] => true
  | p :: ps => (p.1 == p.2 || wholeText before) && filtersInCode (before ++ p.1) ps

/-- The code of a `microbatch` model with the filter of a batch, from the text of the model.

意味: `microbatch` のモデルの、バッチごとの展開。`raw` は書かれた本文、`compiled` はコンパイル結果のコード（条件が無い）。書かれた本文を規則で展開し、条件を
除いたものが、両端の空白を除いてコンパイル結果のコードと同じで、条件を付けたものの引用符と `/*` が閉じているときだけ、条件を付けたものを渡す。Jinja の文、マクロの呼び出し、`var` などがあれば「なし」。

例: `` select * from {{ source('raw', 'ev') }} `` では、`from` の後が、期間で絞った問い合わせになる。 -/
def batchCode (n : HookNames) (raw compiled : String) : Option String :=
  ((hookPieces (lineFeeds raw.toList).length (lineFeeds raw.toList)).bind (batchedPieces n)).bind fun ps =>
    if trimSpace (String.join (ps.map (·.1))).toList = trimSpace compiled.toList ∧ filtersInCode "" ps = true ∧ wholeText (String.join (ps.map (·.2))) = true then
      some (String.join (ps.map (·.2)))
    else none

/-! ## What the texts keep -/

/-- 題名: 文を正確に書けない宣言からは、更新の文は一つも作られない

変数:
* `reason` — 書けない理由。例: `delete+insert`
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
    cases d.method <;> cases d.compared <;> cases d.copied <;> simp [DbtUpdate.createTemp]
  | snapshot d =>
    simp only [UpdateStatement.jobs]
    unfold SnapshotUpdate.jobs
    simp

/-- 題名: Jinja の印の無いフックの SQL は、成果物に書かれたまま渡される

変数:
* `n` — フックの中で使える名前。例: `this` が `` `p`.`d`.`t` ``
* `raw` — 成果物に書かれたフックの SQL。例: `select 1` -/
theorem hookText_verbatim (n : HookNames) (raw : String) (h : isRendered raw.toList = false) :
    hookText n raw = some raw := by
  simp [hookText, h]

private theorem closedBy_written {c : Char} : ∀ {l : List Char} {x : List Char × List Char},
    closedBy c l = some x → l = x.1 ++ c :: '}' :: x.2
  | [], x, h => by simp [closedBy] at h
  | a :: r, x, h => by
    simp only [closedBy] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, hr⟩ := hc
      cases h
      cases r with
      | nil => simp at hr
      | cons b r =>
        have hb : b = '}' := by simpa using hr
        subst hb
        rfl
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      show a :: r = a :: (y.1 ++ c :: '}' :: y.2)
      rw [← closedBy_written hy]

private theorem opened {a c : Char} {r : List Char} (h : (a == '{' && r.head? == some c) = true) :
    a :: r = '{' :: c :: r.drop 1 := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, hr⟩ := h
  cases r with
  | nil => simp at hr
  | cons b r =>
    have hb : b = c := by simpa using hr
    subst hb
    rfl

/-- 題名: フックを分けた部分を、書かれた形に戻してつなぐと、もとの文字の並びになる

変数:
* `n` — 繰り返しの上限。例: 文字の数
* `raw` — フックの文字の並び。例: `drop table {{ this }}`
* `ps` — 分けた部分。例: 11 文字と、`{{ this }}` -/
theorem hookPieces_written : ∀ {n : Nat} {raw : List Char} {ps : List HookPiece},
    hookPieces n raw = some ps → ps.flatMap HookPiece.written = raw
  | n, [], ps, h => by
    have h' : some ([] : List HookPiece) = some ps := by cases n <;> simpa [hookPieces] using h
    cases h'
    rfl
  | 0, _ :: _, ps, h => by simp [hookPieces] at h
  | n + 1, a :: r, ps, h => by
    simp only [hookPieces] at h
    split at h
    · rename_i hc
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [List.flatMap_cons, hookPieces_written hq, opened hc, closedBy_written hx]
      simp [HookPiece.written]
    · split at h
      · rename_i _ hc
        obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.1 h
        rw [List.flatMap_cons, hookPieces_written hq, opened hc, closedBy_written hx]
        simp [HookPiece.written]
      · split at h
        · cases h
        · obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.1 h
          rw [List.flatMap_cons, hookPieces_written hq]
          rfl

private theorem sentPieces_each {n : HookNames} : ∀ {ps : List HookPiece} {ts : List String}, sentPieces n ps = some ts →
    ∃ parts : List (HookPiece × String), parts.map (·.1) = ps ∧ (∀ x ∈ parts, x.1.sent n = some x.2) ∧ parts.map (·.2) = ts
  | [], ts, h => by
    have h' : some ([] : List String) = some ts := h
    cases h'
    exact ⟨[], rfl, by simp, rfl⟩
  | p :: ps, ts, h => by
    simp only [sentPieces] at h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨parts, h1, h2, h3⟩ := sentPieces_each hq
    refine ⟨(p, s) :: parts, by simp [h1], fun x hx => ?_, by simp [h3]⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hs
    · exact h2 x hx

/-- 題名: Jinja の印のあるフックから送る SQL は、書かれた文字列を余さず部分に分け、どの部分も値の決まるものに置き換えて、順につないだものである。`invocation_id` の値だけは、変数にする

**Nothing of the text is passed over**: the parts written one after the other are the text of the artifact, and each
part has a value (`HookPiece.sent`): a character itself, one of the known names, or a comment.

変数:
* `n` — フックの中で使える名前。例: `this` が `` `p`.`d`.`t` ``
* `raw` — 成果物に書かれたフックの SQL。例: `drop table {{ this }}`
* `s` — 送る SQL。例: `` drop table `p`.`d`.`t` ``
* `parts` — 書かれた部分と、その代わりに送る文字列の並び。例: `{{ this }}` と `` `p`.`d`.`t` `` -/
theorem hookText_rendered (n : HookNames) (raw s : String) (h : isRendered raw.toList = true) (hs : hookText n raw = some s) :
    ∃ parts : List (HookPiece × String), (parts.flatMap fun x => x.1.written) = raw.toList ∧
      (∀ x ∈ parts, x.1.sent n = some x.2) ∧
      ((∀ x ∈ parts, x.1.isRun = false) → s = String.join (parts.map (·.2))) ∧
      ((∃ x ∈ parts, x.1.isRun = true) → withRunId (String.join (parts.map (·.2))).toList = some s) := by
  have hn : ¬ isRendered raw.toList = false := by simp [h]
  unfold hookText at hs
  rw [ite_eq_right hn] at hs
  split at hs
  · cases hs
  · obtain ⟨ps, hps, hs⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨u, hu, hs⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.1 hu
    obtain ⟨parts, h1, h2, h3⟩ := sentPieces_each hts
    have h4 := hookPieces_written hps
    rw [← h1, List.flatMap_map] at h4
    refine ⟨parts, h4, h2, fun hr => ?_, fun ⟨x, hx, hr⟩ => ?_⟩
    · have ha : ps.any HookPiece.isRun = false := by
        rw [← h1, List.any_map]
        exact List.any_eq_false.2 fun x hx => by simp [hr x hx]
      rw [ha] at hs
      cases hs
      rw [h3]
    · have ha : ps.any HookPiece.isRun = true := by
        rw [← h1, List.any_map]
        exact List.any_eq_true.2 ⟨x, hx, hr⟩
      rw [ha, ite_eq_left rfl] at hs
      split at hs
      · cases hs
      · rw [h3]
        exact hs

private theorem batchedPieces_each {n : HookNames} : ∀ {ps : List HookPiece} {ts : List (String × String)}, batchedPieces n ps = some ts →
    ∃ parts : List (HookPiece × String × String),
      parts.map (·.1) = ps ∧ (∀ x ∈ parts, x.1.batched n = some x.2) ∧ parts.map (·.2) = ts
  | [], ts, h => by
    have h' : some ([] : List (String × String)) = some ts := h
    cases h'
    exact ⟨[], rfl, by simp, rfl⟩
  | p :: ps, ts, h => by
    simp only [batchedPieces] at h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨parts, h1, h2, h3⟩ := batchedPieces_each hq
    refine ⟨(p, s) :: parts, by simp [h1], fun x hx => ?_, by simp [h3]⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hs
    · exact h2 x hx

/-- 題名: dbt の microbatch のモデルの、バッチごとの展開は、書かれた本文の部分を順に置き換えたもので、期間の条件を除けば、コンパイル結果のコードと同じである

**The text of a batch is the text of the model, part by part, and without the filters it is the compiled code** (up to blanks at both ends).
What a part becomes is `HookPiece.batched`; that the two renderings differ in filters only is `HookPiece.batched_value`.

変数:
* `n` — 本文の中で使える名前。例: `source('raw', 'ev')` が `` `p`.`raw`.`ev` ``
* `raw` — 書かれた本文。例: `select * from {{ source('raw', 'ev') }}`
* `compiled` — コンパイル結果のコード。例: `` select * from `p`.`raw`.`ev` ``
* `s` — バッチごとの展開。例: `from` の後に期間の条件が付いたもの
* `parts` — 書かれた部分と、その 2 通りの展開の並び。例: `s` と、（`s`、`s`） -/
theorem batchCode_written {n : HookNames} {raw compiled s : String} (h : batchCode n raw compiled = some s) :
    ∃ parts : List (HookPiece × String × String), (parts.flatMap fun x => x.1.written) = lineFeeds raw.toList ∧
      (∀ x ∈ parts, x.1.batched n = some x.2) ∧
      trimSpace (String.join (parts.map (·.2.1))).toList = trimSpace compiled.toList ∧ s = String.join (parts.map (·.2.2)) := by
  unfold batchCode at h
  obtain ⟨ps, hps, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨qs, hq, hb⟩ := Option.bind_eq_some_iff.1 hps
  obtain ⟨parts, h1, h2, h3⟩ := batchedPieces_each hb
  split at h
  · rename_i hc
    cases h
    refine ⟨parts, ?_, h2, ?_, ?_⟩
    · have h4 := hookPieces_written hq
      rw [← h1, List.flatMap_map] at h4
      exact h4
    · have h5 := hc.1
      rw [← h3, List.map_map] at h5
      exact h5
    · rw [← h3, List.map_map]
      rfl
  · cases h

/-- 題名: dbt の microbatch のモデルの本文の部分は、event_time の宣言されたテーブルを指す名前のほかは、バッチごとの展開でもコンパイル結果と同じになる

変数:
* `n` — 本文の中で使える名前。例: `source('raw', 'ev')` が `` `p`.`raw`.`ev` ``
* `p` — 書かれた部分。例: `{{ source('raw', 'ev') }}`
* `a` — コンパイル結果での文字列。例: `` `p`.`raw`.`ev` ``
* `b` — バッチごとの展開での文字列。例: `` (select * from `p`.`raw`.`ev` where …) ``
* `x` — 部分が指すテーブルの名前。例: ソース `raw` のテーブル `ev`
* `f` — そのテーブルの `event_time`。例: `at` -/
theorem HookPiece.batched_value {n : HookNames} {p : HookPiece} {a b : String} (h : p.batched n = some (a, b)) :
    a = b ∨ ∃ x f, p.tableName = some x ∧ n.value x = some a ∧ n.eventTime x = some f ∧ b = batchFilter a f := by
  cases p with
  | value s =>
    simp only [HookPiece.batched] at h
    split at h
    · split at h
      · cases h
      · cases h; exact .inl rfl
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · cases h; exact .inl rfl
      · rename_i f hf
        split at h
        · cases h
        · cases h; exact .inr ⟨x, f, hx, hv, hf, rfl⟩
  | text c =>
    change ((HookPiece.text c).sent n).map (fun s => (s, s)) = some (a, b) at h
    obtain ⟨t, -, e⟩ := Option.map_eq_some_iff.1 h
    cases e; exact .inl rfl
  | comment c =>
    change ((HookPiece.comment c).sent n).map (fun s => (s, s)) = some (a, b) at h
    obtain ⟨t, -, e⟩ := Option.map_eq_some_iff.1 h
    cases e; exact .inl rfl

/-- A name that a table is found for is the name of exactly one table that has a text. -/
theorem theTable_mem {ts : List HookTable} {g : Option String} {name s : String} (h : theTable ts g name = some s) :
    ∃ t ∈ ts, t.name = name ∧ (∀ p, g = some p → t.group = some p) ∧ t.text = some s := by
  unfold theTable at h
  split at h
  · rename_i t hf
    have ht : t ∈ ts.filter (·.named g name) := by rw [hf]; exact List.mem_singleton.2 rfl
    obtain ⟨hm, hn⟩ := List.mem_filter.1 ht
    simp only [HookTable.named, Bool.and_eq_true] at hn
    refine ⟨t, hm, by simpa using hn.1, fun p hp => ?_, h⟩
    subst hp
    simpa using hn.2
  · cases h

end Flowtract.Adapter
