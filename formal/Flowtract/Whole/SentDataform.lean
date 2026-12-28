import Flowtract.Adapter.Json

/-!
# Flowtract.Whole.SentDataform — what the command line tool of Dataform 3.2.1 sends for an action

A definition of its own, read off the published source of the tool (github.com/dataform-co/dataform, tag `3.2.1`; the record of the reading is `docs/sent-dataform.md`). It rests on the artifact as JSON alone. No function by which
Flowtract reads an entry, plans a run or writes a statement is used here, so that a comparison of the two says something. The citations name files below `cli/api/`: ES is `dbadapters/execution_sql.ts`, BQ `dbadapters/bigquery.ts`, RUN
`commands/run.ts`, QT `utils/query_transforms.ts`.

It says what is sent and nothing of success or of values. It is total: for every entry and every state of the warehouse there is an answer, and a case it does not describe is named (`Answer.uncovered`).

* What the tool looks at: once before the run, for the entries of `tables` (`commands/build.ts` 16-27). A materialized view, an external table or a snapshot is of a kind the tool does not know, and it goes on as if the name were free (BQ 324-365, `commands/state.ts` 11-13):
  `Found.unknown`
* The texts of a job are given one by one. How the tool joins them (`;` in front of trailing comments, line breaks; QT 71-114) is not described
* Dataform on Google Cloud is another program. This source says nothing about it
-/

namespace Flowtract.Whole.Cli

open Adapter (Json)

/-! ## What the tool sees -/

/-- 意味: 実行の前に、ツールが、名前の下に見たもの。`table` は、列の名前（並び順）を持つ。`unknown` は、ツールの知らない種類のもの（マテリアライズドビュー、外部テーブル、スナップショット）。ツールは、それを、何も無いのと同じに扱う。 -/
inductive Found where
  | absent
  | table (columns : List String)
  | view
  | unknown
  deriving DecidableEq, Repr

/-- 意味: 実行を頼むときの指定。`full` は全件更新（`--full-refresh`）、`override` は、`protected` を無視すること（`--override-protected`）。 -/
structure Asked where
  full : Bool := false
  override : Bool := false
  deriving DecidableEq, Repr

/-- 意味: 1 つのジョブ。`dataset` は、同じジョブの中で先に作るデータセット。あれば、文の全体は `create schema if not exists` の後のブロックの中に置かれる。`statements` は、送る文字列の並び。 -/
structure Job where
  dataset : Option String := none
  statements : List String
  deriving DecidableEq, Repr

/-- 意味: ツールが送るもの。`uncovered` は、この定義が述べない場合と、その理由。 -/
inductive Answer where
  | jobs (js : List Job)
  | uncovered (why : String)
  deriving DecidableEq, Repr

/-! ## The entry -/

/-- 意味: 文字列の項目。無ければ、空の文字列（protocol buffers の既定値）。 -/
def text (o : Json) (k : String) : String := (o.getStr? k).getD ""

/-- 意味: 文字列の一覧の項目。無ければ、空。 -/
def texts (o : Json) (k : String) : List String := ((o.get? k).bind Json.strs?).getD []

/-- 意味: 真偽値の項目。無ければ、偽。 -/
def flag (o : Json) (k : String) : Bool := ((o.get? k).bind Json.bool?).getD false

/-- 意味: `bigquery` の項目。無ければ、空のオブジェクト。 -/
def bigquery (t : Json) : Json := (t.get? "bigquery").getD (.obj [])

/-- 意味: JavaScript の `trim` が除く文字。 -/
def trims (c : Char) : Bool :=
  [0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x20, 0xa0, 0x1680, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000, 0xfeff].contains c.toNat || (0x2000 ≤ c.toNat && c.toNat ≤ 0x200a)

/-- 意味: `trim` をすると空になる文字列。ツールは、こうした文を送らない（QT 93-114、ES 242）。 -/
def empty (s : String) : Bool := s.toList.all trims

/-- 意味: 引用符の中に書く名前の文字（`core/compilation_sql/index.ts` 12-19）。 -/
def escaped : Char → List Char
  | '\\' => ['\\', '\\']
  | '`' => ['\\', '`']
  | '\n' => ['\\', 'n']
  | '\r' => ['\\', 'r']
  | c => [c]

/-- 意味: 逆引用符で囲んだ名前。 -/
def quoted (path : String) : String := "`" ++ String.ofList (path.toList.flatMap escaped) ++ "`"

/-- 意味: 名前を表すオブジェクト `o` の、データセットの名前。プロジェクトかデータセットが書かれていなければ、ツールは、プロジェクトの設定の値を使う（`core/compilation_sql/index.ts` 27-33）。その場合は述べないので「なし」。 -/
def dataset? (o : Json) : Option String :=
  if text o "database" = "" ∨ text o "schema" = "" then none else some (text o "database" ++ "." ++ text o "schema")

/-- 意味: アクション `a` の書く対象の、引用符で囲んだ名前。 -/
def target? (a : Json) : Option String := (a.get? "target").bind fun o => (dataset? o).map fun d => quoted (d ++ "." ++ text o "name")

/-- 意味: アクション `a` の対象のデータセットの、引用符で囲んだ名前。 -/
def home? (a : Json) : Option String := ((a.get? "target").bind dataset?).map quoted

/-! ## The statement that makes a table or a view -/

/-- 意味: `OPTIONS` に書かれる項目（ES 584-598）。分割の期限と絞り込みの必須化は、`partitionBy` があり、値が 0 でも偽でもないときだけ。その後に、`additionalOptions` の項目が、書かれた順に続く。 -/
def options (t : Json) : List String :=
  (if text (bigquery t) "partitionBy" = "" then [] else
    (match (bigquery t).get? "partitionExpirationDays" with
      | some (.num d) => if d = "0" then [] else ["partition_expiration_days=" ++ d]
      | _ => []) ++
    if flag (bigquery t) "requirePartitionFilter" then ["require_partition_filter=true"] else []) ++
  (((bigquery t).get? "additionalOptions").getD (.obj [])).fields.map fun kv => kv.1 ++ "=" ++ (kv.2.str?).getD ""

/-- 意味: テーブルかビューを作り直す文のうち、クエリの前（ES 600-608）。句とオプションは、ビューにも書く。 -/
def head (t : Json) (kind name : String) : String :=
  "create or replace " ++ (if flag t "materialized" then "materialized " else "") ++ kind ++ " " ++ name ++ " " ++
    (if text (bigquery t) "partitionBy" = "" then "" else "partition by " ++ text (bigquery t) "partitionBy" ++ " ") ++
    (if texts (bigquery t) "clusterBy" = [] then "" else "cluster by " ++ ", ".intercalate (texts (bigquery t) "clusterBy") ++ " ") ++
    (if options t = [] then "" else "OPTIONS(" ++ ",".intercalate (options t) ++ ")") ++ "as "

/-- 意味: テーブルかビューを作り直す文。 -/
def creating (t : Json) (kind name : String) : String := head t kind name ++ text t "query"

/-- 意味: 名前の下に、別の種類のものを見たときに、先に送る文（ES 165-171、196-202、277-279）。`kind` は、これから作る種類。 -/
def dropping (kind name : String) : Found → List String
  | .view => if kind = "table" then ["drop view if exists " ++ name] else []
  | .table _ => if kind = "view" then ["drop table if exists " ++ name] else []
  | _ => []

/-- **What the tool does not see.** Before the run there is, under the name of each table and logical view of the closure, nothing, a table or a logical view (no materialized view, external table or snapshot). Not asked of a node that is itself a materialized view: from
the second run on its own object stands there, the tool takes it for nothing, drops nothing and sends `create or replace materialized view`, which replaces it. What is asked there is that no external table and no snapshot has the name. The tool takes such an object for nothing (STATE 11-13), so that
the statement that makes the table fails or does something else. Whether it holds is confirmed outside; `dropping_leaves` is what it is needed for.

意味: 名前の下に見たものが、ツールの知らない種類のものでないこと。テーブルと論理ビューのノードについての前提で、マテリアライズドビューのノードについては求めない。 -/
def Found.Known (f : Found) : Prop := f ≠ .unknown

/-- 意味: 名前の下に、種類 `kind`（`table` か `view`）のものとは別の種類のものがあること。 -/
def Found.Other (kind : String) : Found → Prop
  | .absent => False
  | .table _ => kind ≠ "table"
  | .view => kind ≠ "view"
  | .unknown => True

/-- 題名: 名前の下にあるものの種類をツールが知っているなら、別の種類のものがあるとき、そのときに限り、ツールはそれを先に消す

変数:
* `kind` — 作るものの種類。`table` か `view`
* `name` — 対象の、文の中での名前
* `f` — 名前の下に見たもの -/
theorem dropping_leaves {kind : String} (hk : kind = "table" ∨ kind = "view") (name : String) {f : Found} (h : f.Known) : dropping kind name f ≠ [] ↔ f.Other kind := by
  cases f with
  | absent => simp [dropping, Found.Other]
  | unknown => exact absurd rfl h
  | table | view => rcases hk with rfl | rfl <;> simp [dropping, Found.Other]

/-! ## The statements that change a table that is there -/

/-- 意味: 列の一覧（ES 707-711）。 -/
def listed (columns : List String) : String := ",".intercalate (columns.map fun c => "`" ++ c ++ "`")

/-- 意味: 更新のクエリ（ES 82-88、138-140）。`incrementalQuery` が無いか空なら、`query`。 -/
def updating (t : Json) : String :=
  let q := if text t "incrementalQuery" = "" then text t "query" else text t "incrementalQuery"
  if text t "where" = "" then q else "\n  select * from (" ++ q ++ ") as subquery\n    where " ++ text t "where"

/-- 意味: `incrementalPredicates` から書く条件（ES 281-289）。空白だけのものは除く。 -/
def predicates (t : Json) : String :=
  match (texts (bigquery t) "incrementalPredicates").filter (!empty ·) with
  | [] => ""
  | ps => "and " ++ " and ".intercalate (ps.map fun p => "(" ++ p ++ ")")

/-- 意味: `updatePartitionFilter` から書く条件。 -/
def narrowing (t : Json) : String :=
  if text (bigquery t) "updatePartitionFilter" = "" then "" else "and DATAFORM_DEST." ++ text (bigquery t) "updatePartitionFilter"

/-- 意味: 前に空白を 1 つ置いたもの。空なら、空。 -/
def spaced (s : String) : String := if s = "" then "" else " " ++ s

/-- 意味: 行を追加する文（ES 60-69）。 -/
def inserting (name : String) (columns : List String) (source : String) : String :=
  "\t\ninsert into " ++ name ++ "\n(" ++ listed columns ++ ")\nselect " ++ listed columns ++ "\nfrom " ++ source

/-- 意味: キーで照らし合わせる文（ES 637-665）。 -/
def merging (t : Json) (name : String) (columns : List String) (source : String) : String :=
  "\n" ++ "merge " ++ name ++ " DATAFORM_DEST\nusing " ++ source ++ " DATAFORM_SOURCE\non " ++
    " and ".intercalate ((texts t "uniqueKey").map fun k => "DATAFORM_DEST." ++ k ++ " = DATAFORM_SOURCE." ++ k) ++ " " ++ narrowing t ++ "\n" ++ spaced (predicates t) ++
    "\n" ++ "when matched then\n  update set " ++ ",".intercalate (columns.map fun c => "`" ++ c ++ "` = DATAFORM_SOURCE.`" ++ c ++ "`") ++
    "\nwhen not matched then\n  insert (" ++ listed columns ++ ") values (" ++ listed columns ++ ")"

/-- 意味: 分割を置き換える 3 つの文（ES 624-635、667-705）。`staging` は、途中の一時テーブルの、引用符で囲んだ名前。 -/
def overwriting (t : Json) (name staging : String) (columns : List String) (query : String) : List String :=
  let by_ := text (bigquery t) "partitionBy"
  ["CREATE OR REPLACE TEMP TABLE " ++ staging ++ " AS (\n  " ++ query ++ "\n)",
    "BEGIN\n  DECLARE dataform_partitions_for_replacement DEFAULT (\n    ARRAY(\n      SELECT DISTINCT " ++ by_ ++ "\n      FROM " ++ staging ++ "\n      WHERE " ++ by_ ++
      " IS NOT NULL\n    )\n  );\n\n  MERGE " ++ name ++ " DATAFORM_DEST\n  USING " ++ staging ++ " DATAFORM_SOURCE\n  ON FALSE\n  WHEN NOT MATCHED BY SOURCE AND " ++ by_ ++
      " IN UNNEST(dataform_partitions_for_replacement) " ++ narrowing t ++ "\n  " ++ spaced (predicates t) ++
      "\n" ++ "  THEN\n    DELETE\n  WHEN NOT MATCHED BY TARGET THEN\n    INSERT (" ++ listed columns ++ ") VALUES (" ++ listed columns ++ ");\nEND",
    "-- Cleanup staging table\nDROP TABLE IF EXISTS " ++ staging]

/-- 意味: 既存のテーブルを変える文（ES 740-757）。`suffix` は、ツールが決める、途中のテーブルの名前の終わり。知らない方法と、`partitionBy` の無い置き換えでは「なし」。 -/
def changing (t : Json) (name suffix : String) (columns : List String) : Option (List String) :=
  let source := "(" ++ updating t ++ "\n)"
  if text t "incrementalStrategy" = "INSERT_OVERWRITE" then
    if text (bigquery t) "partitionBy" = "" then none else some (overwriting t name ("`staging_table_temp_" ++ suffix ++ "`") columns (updating t))
  else if text t "incrementalStrategy" ∈ ["", "INCREMENTAL_STRATEGY_UNSPECIFIED", "MERGE"] then
    some [if texts t "uniqueKey" = [] then inserting name columns (source ++ " as insertions") else merging t name columns source]
  else none

/-! ## An entry of `tables` -/

/-- 意味: 既存のテーブルを更新すること（ES 90-100）。真なら、そのテーブルの列。 -/
def updated? (t : Json) (asked : Asked) : Found → Option (List String)
  | .table columns => if text t "enumType" = "INCREMENTAL" ∧ (asked.full = false ∨ flag t "protected" = true ∧ asked.override = false) then some columns else none
  | _ => none

/-- 意味: 版の文字列の、初めの 3 つの数。3 つに読めなければ「なし」。 -/
def numbers? (v : String) : Option (Nat × Nat × Nat) :=
  match (v.splitOn ".").take 3 |>.map fun s => (String.ofList (s.toList.takeWhile Char.isDigit)).toNat? with
  | [some a, some b, some c] => some (a, b, c)
  | _ => none

/-- 意味: 1.4.8 より新しい版の文書であること（ES 102-132）。古い版では、更新の前後には、代わりに `preOps` と `postOps` を送る。 -/
def modern (v : Nat × Nat × Nat) : Bool := 1 < v.1 || (v.1 == 1 && (4 < v.2.1 || (v.2.1 == 4 && 8 < v.2.2)))

/-- 意味: 前後の文の間に、本体の文を置いて、空の文を除いたもの（ES 142-154、QT 93-114）。何も残らなければ、ジョブは無い。 -/
def job (dataset : Option String) (before main after : List String) : List Job :=
  match (before ++ main ++ after).filter (!empty ·) with
  | [] => []
  | ss => [⟨dataset, ss⟩]

/-- **What is sent for an entry of `tables`** (ES 134-233). Everything is one job, without a transaction.

意味: 版 `version` の文書の `tables` の要素 `t` について送るもの。`found` は、名前の下に見たもの、`missing` は、対象のデータセットが無く、このアクションの文が、データセットを作る文と一緒に送られること（RUN 698-781、QT 144-152）。そこに書く最初のものと、それが失敗したときは、待っていた次のもの、`suffix` は、途中のテーブルの名前のためにツールが作る文字列。

例: ビューが見えた通常のテーブルでは、`preOps`、`drop view if exists`、`create or replace table`、`postOps` の順の、1 つのジョブ。 -/
def ofTable (version : String) (t : Json) (found : Found) (asked : Asked) (missing : Bool) (suffix : String) : Answer :=
  if flag t "disabled" then .jobs [] else
  if (t.get? "jitCode").isSome ∨ ((t.get? "actionDescriptor").bind (·.getStr? "compilationMode")) = some "ACTION_COMPILATION_MODE_JIT" then .uncovered "a program makes the text at run time" else
  match target? t, numbers? version with
  | none, _ => .uncovered "the target names no project or no dataset"
  | _, none => .uncovered "the version of the document is not three numbers"
  | some name, some v =>
    let dataset := if missing then home? t else none
    let creation (kind : String) := Answer.jobs (job dataset (texts t "preOps") (dropping kind name found ++ [creating t kind name]) (texts t "postOps"))
    if text t "enumType" = "VIEW" then creation "view"
    else if text t "enumType" = "TABLE" then creation "table"
    else if text t "enumType" = "INCREMENTAL" then
      match updated? t asked found with
      | none => creation "table"
      | some columns =>
        if text t "onSchemaChange" ∈ ["", "IGNORE"] then
          match changing t name suffix columns with
          | none => .uncovered "a way of updating the source does not know, or a replacement of partitions without partitionBy"
          | some main => .jobs (if modern v then job dataset (texts t "incrementalPreOps") main (texts t "incrementalPostOps") else job dataset (texts t "preOps") main (texts t "postOps"))
        else .uncovered "an update that compares the columns first (onSchemaChange): one block with statements made at run time (ES 301-582)"
    else .uncovered "a type of table the source does not know"

/-! ## The other actions -/

/-- 意味: 操作 `a` について送るもの（ES 238-248）。出力を宣言していても、文は変わらず、前にあるものも消さない。データセットを作るのは、出力を宣言しているときだけ（RUN 408-443）。 -/
def ofOperation (a : Json) (missing : Bool) : Answer :=
  if flag a "disabled" then .jobs [] else .jobs (job (if missing && flag a "hasOutput" then home? a else none) [] (texts a "queries") [])

/-- 意味: アサーション `a` について送るもの（ES 259-275、611-614）。ビューを作るジョブと、その行を数えるジョブ。データセットを作るのは、初めのジョブだけ。 -/
def ofAssertion (a : Json) (missing : Bool) : Answer :=
  if flag a "disabled" then .jobs [] else
  match target? a with
  | none => .uncovered "the target names no project or no dataset"
  | some name => .jobs [⟨if missing then home? a else none, ["\n      create or replace view " ++ name ++ " as " ++ text a "query"]⟩, ⟨none, ["select sum(1) as row_count from " ++ name]⟩]

/-- **What is sent for an action of the document**, by the section it stands in. The tool runs no notebook and no data preparation (`commands/build.ts` 56-67).

意味: 文書の節 `kind` の要素 `a` について送るもの。 -/
def sends (version kind : String) (a : Json) (found : Found) (asked : Asked) (missing : Bool) (suffix : String) : Answer :=
  if kind = "tables" then ofTable version a found asked missing suffix
  else if kind = "operations" then ofOperation a missing
  else if kind = "assertions" then ofAssertion a missing
  else if kind ∈ ["notebooks", "dataPreparations", "declarations", "tests"] then .jobs []
  else .uncovered "a kind of action this definition does not describe, such as a property graph"

end Flowtract.Whole.Cli
