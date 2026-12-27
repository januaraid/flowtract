import Flowtract.GoogleSql.Analyzer.Pinned
import Flowtract.Proto.Decode
import Flowtract.Schema

/-!
# Flowtract.GoogleSql.Analyzer.Request — the requests sent to the analyzer

Every byte the analyzer module receives is built here, from the pinned settings
(`Flowtract.GoogleSql.Analyzer.settings`), the SQL text of one node and the catalog of the tables
that statement may read. The shell transports the bytes and knows nothing of their
content.

Three requests exist, one per entry point of the module:

* `extractRequest` (`ft_extract_table_names`): the SQL text and the language options. The
  answer lists the table names the statement mentions, without any catalog.
* `analyzeRequest` (`ft_analyze`): the SQL text, the analyzer options and the catalog.
  The answer is the resolved statement.
* `scriptRequest` (`ft_parse_script`): the text of a script and the language options. The
  answer is the syntax tree of the script; no name and no type is resolved in it.

## The catalog

A table `project.dataset.table` is registered so that the two ways of writing its full
name resolve to it, and no other way:

* one quoted identifier `` `project.dataset.table` `` (what Dataform compiles a reference
  to): a table of the root catalog whose name there is the whole text;
* the path `` `project`.`dataset`.`table` `` (what dbt compiles a reference to): the table
  `table` of the catalog `dataset` inside the catalog `project`.

A name relative to a default project or dataset (`dataset.table`, `table`) is **not**
registered: Flowtract knows no default project of a run, so such a reference finds no
table and the analyzer rejects the statement. A table name that is not of the form
`project.dataset.table` (three non-empty parts separated by `.`) cannot be registered and
is refused.

Lookup in the analyzer's catalog ignores letter case, lookup in BigQuery does not. That a
statement wrote a name in another case is noticed by the translation, which compares the
names as written (`ft_extract_table_names`) with the names of the nodes and inputs.

## Column types: three classes

* Types the value semantics covers (`Translate.valueType?`).
* Types the analyzer knows and the value semantics does not (NUMERIC, BYTES,
  GEOGRAPHY, …): they are put into the catalog, so that the analyzer sees the whole
  table; reading such a column is refused later, by the conversion.
* Types that cannot be put into the catalog built here — **unknown to the analyzer**:
  `ColType.other` (a type name the declaration could not classify), a RANGE of an element
  type other than DATE, DATETIME, TIMESTAMP, a TIMESTAMP finer than a microsecond
  (`Column.tooFine`), and a column with a collation (the catalog
  built here states no collation, and analysing a collated column as an uncollated one
  would give comparisons another meaning). A table with such a column cannot be shown
  to the analyzer as it is. So the whole request is refused, naming table, column and
  type (`RequestRefusal`).

**Limitation: an unused column of a type unknown to the analyzer refuses every statement
that reads its table.** The owner's rule (eighth directive §4) is that the mere presence
of a column whose values have no formal semantics does not refuse a target. That holds
for the second class — a statement that selects an INT64 column under a BOOL condition
is translated although its table also has TIMESTAMP, JSON or GEOGRAPHY columns
(`Flowtract.Translate.unread_irrelevant`) — and it does **not** hold for the third class. The reason:
the only way to analyse without such a column is to leave it out of the catalog, and
that is not safe as long as the use of the column cannot be seen. A reference to the
column by name would be rejected by the analyzer (safe); but `SELECT *`, `SELECT * EXCEPT`
and `SELECT * REPLACE`, a comparison of whole rows and a STRUCT built from a row would
be **accepted with one column less** than the real table gives, without any diagnostic:
a wrong output schema. Leaving the column out would be sound only together with a
detection of every expansion of the row of that table, which does not exist. So nothing
is left out; the refusal is narrower than the owner's rule intends and is on the safe
side. The rule decides by type and not by use: a statement that reads no column at all
of the unknown type is refused as well.

What is **not** put into the catalog, with the reason: the type parameters
(`STRING(10)`, `NUMERIC(10, 2)`) — a parameterized type is the same type for a query that
reads the column; the mode `REQUIRED` — the analyzer's column has no nullability, and
treating a column as nullable loses no behaviour of a reading query (`NULLABLE` is the
weaker statement; the mode is a premise of the proof goals, `Verify.InputRow`, and not of
the analysis).
-/

namespace Flowtract.GoogleSql.Analyzer

open Flowtract.Proto (Msg Val)
open Flowtract.Schema (ColType Field Mode Column)

/-- 意味: 要求を作れない理由。解析器に見せるカタログに載せられない型の列がある（テーブル、列、型の
名前つき）、またはテーブル名が `project.dataset.table` の形でも、4 つの部分のメタデータのビューの名前でもない。 -/
inductive RequestRefusal where
  /-- A column of a type unknown to the analyzer. -/
  | unknownType (table column type : String)
  /-- A table name that is neither `project.dataset.table` nor the name of a metadata view of four parts. -/
  | tableName (table : String)
  deriving DecidableEq, Repr

/-- 意味: 要求を作れない理由を述べた文。 -/
def RequestRefusal.describe : RequestRefusal → String
  | .unknownType t c ty =>
    "table " ++ t ++ ", column " ++ c ++ ": the type " ++ ty ++
      " is unknown to the analyzer (it cannot be put into the catalog the analyzer is given); unused columns of types unknown to the analyzer are not yet supported, so no statement that reads this table can be analysed, also one that does not use the column"
  | .tableName t =>
    "table " ++ t ++ ": the name is not of the form project.dataset.table (or project.dataset.INFORMATION_SCHEMA.view)"

/-! ## Types -/

/-- A `googlesql.TypeProto` of a kind without parts. -/
def simpleType (kind : String) : Msg := .mk "googlesql.TypeProto" [("type_kind", [.enum kind])]

/-- The array type of an element type. -/
def arrayType (elem : Msg) : Msg :=
  .mk "googlesql.TypeProto"
    [("type_kind", [.enum "TYPE_ARRAY"]),
     ("array_type", [.msg (.mk "googlesql.ArrayTypeProto" [("element_type", [.msg elem])])])]

mutual
/-- 意味: 宣言の型を、解析器の型（`googlesql.TypeProto`）にしたもの。解析器に見せられない型は
「なし」。

例: `timestamp` は `TYPE_TIMESTAMP`。`other "FOO"` は「なし」。 -/
def typeProto? : ColType → Option Msg
  | .bool => some (simpleType "TYPE_BOOL")
  | .int64 => some (simpleType "TYPE_INT64")
  | .float64 => some (simpleType "TYPE_DOUBLE")
  | .numeric => some (simpleType "TYPE_NUMERIC")
  | .bignumeric => some (simpleType "TYPE_BIGNUMERIC")
  | .string => some (simpleType "TYPE_STRING")
  | .bytes => some (simpleType "TYPE_BYTES")
  | .date => some (simpleType "TYPE_DATE")
  | .time => some (simpleType "TYPE_TIME")
  | .datetime => some (simpleType "TYPE_DATETIME")
  | .timestamp => some (simpleType "TYPE_TIMESTAMP")
  | .interval => some (simpleType "TYPE_INTERVAL")
  | .json => some (simpleType "TYPE_JSON")
  | .geography => some (simpleType "TYPE_GEOGRAPHY")
  | .range .date => some (rangeType (simpleType "TYPE_DATE"))
  | .range .datetime => some (rangeType (simpleType "TYPE_DATETIME"))
  | .range .timestamp => some (rangeType (simpleType "TYPE_TIMESTAMP"))
  | .range _ => none
  | .struct fs =>
    match fieldProtos? fs with
    | some ps =>
      some (.mk "googlesql.TypeProto"
        [("type_kind", [.enum "TYPE_STRUCT"]),
         ("struct_type", [.msg (.mk "googlesql.StructTypeProto"
            (if ps.isEmpty then [] else [("field", ps.map Val.msg)]))])])
    | none => none
  | .other _ => none
/-- The fields of a STRUCT as `googlesql.StructFieldProto`; a REPEATED field is an array. -/
def fieldProtos? : List Field → Option (List Msg)
  | [] => some []
  | .mk n t m :: rest =>
    match typeProto? t, fieldProtos? rest with
    | some p, some ps =>
      some (.mk "googlesql.StructFieldProto"
        [("field_name", [.str n]),
         ("field_type", [.msg (if m = .repeated then arrayType p else p)])] :: ps)
    | _, _ => none
/-- The range type of an element type. -/
def rangeType (elem : Msg) : Msg :=
  .mk "googlesql.TypeProto"
    [("type_kind", [.enum "TYPE_RANGE"]),
     ("range_type", [.msg (.mk "googlesql.RangeTypeProto" [("element_type", [.msg elem])])])]
end

/-- 意味: 宣言された列の、解析器の型。REPEATED の列は配列の型。照合順序つきの列と、マイクロ秒より細かい TIMESTAMP の列と、解析器に
見せられない型の列は「なし」。 -/
def Column.typeProto? (c : Column) : Option Msg :=
  if c.collation.isSome || c.tooFine then none
  else (GoogleSql.Analyzer.typeProto? c.type).map fun p => if c.mode = .repeated then arrayType p else p

/-- The type name a refusal shows for a column: the declared name, with the collation or the
number of digits if that is what cannot be represented. -/
def Column.shownType (c : Column) : String :=
  match c.collation with
  | some k => c.type.name ++ " COLLATE " ++ k
  | none => if c.tooFine then c.type.name ++ "(" ++ ", ".intercalate (c.params.map toString) ++ ")" else c.type.name

/-! ## Catalog -/

/-- 意味: テーブル名 `project.dataset.table` を 3 つの部分に分ける。その形でなければ「なし」。

例: `p.raw.orders` は（`p`、`raw`、`orders`）。`raw.orders` は「なし」。 -/
def nameParts? (table : String) : Option (String × String × String) :=
  match table.splitOn "." with
  | [p, d, t] => if p ≠ "" ∧ d ≠ "" ∧ t ≠ "" then some (p, d, t) else none
  | _ => none

/-- The places of a table below the root of the catalog: the path of catalogs and the last name. BigQuery reads the parts of a name the same
way, however they are quoted, and the analyzer looks a name up quoted part by quoted part: `` `p.raw`.orders `` asks for a catalog named
`p.raw`. The whole name in one pair of quotes stands at the root itself.

意味: カタログの根の下で、テーブルを登録する場所（カタログの並びと、最後の名前）。プロジェクトとデータセット、データセットと `INFORMATION_SCHEMA` は、1 組の
引用符の中にも書けるので、それぞれの書き方に 1 つずつある。名前がその形でなければ「なし」。

例: `p.raw.orders` は、`p`・`raw` の中と、`p.raw` の中の、`orders`。 -/
def placesOf? (table : String) : Option (List (List String × String)) :=
  match nameParts? table with
  | some (p, d, t) => some [([p, d], t), ([p ++ "." ++ d], t)]
  | none =>
    match table.splitOn "." with
    | [p, d, s, t] =>
      if Schema.metadataNameOk table then some [([p, d, s], t), ([p, d ++ "." ++ s], t), ([p ++ "." ++ d, s], t)] else none
    | _ => none

#guard placesOf? "p.raw.orders" == some [(["p", "raw"], "orders"), (["p.raw"], "orders")]
#guard placesOf? "p.raw.INFORMATION_SCHEMA.TABLES" ==
  some [(["p", "raw", "INFORMATION_SCHEMA"], "TABLES"), (["p", "raw.INFORMATION_SCHEMA"], "TABLES"), (["p.raw", "INFORMATION_SCHEMA"], "TABLES")]
#guard placesOf? "p.raw.x.orders" == none

/-- One table as `googlesql.SimpleTableProto`, under the name `nameInCatalog`. `name` and
`full_name` are the full name in both registrations, so that the resolved statement
names the table by its full name whichever way the SQL wrote it. -/
def tableProto (t : Schema.Table) (nameInCatalog : String) : Except RequestRefusal Msg := do
  let cols ← t.columns.mapM fun c =>
    match Column.typeProto? c with
    | some ty =>
      pure (Val.msg (.mk "googlesql.SimpleColumnProto"
        [("name", [.str c.name]), ("type", [.msg ty]), ("is_pseudo_column", [.bool c.pseudo]),
         ("is_writable_column", [.bool !c.pseudo])]))
    | none => .error (.unknownType t.table c.name (Column.shownType c))
  pure (.mk "googlesql.SimpleTableProto"
    ([("name", [.str t.table]), ("is_value_table", [.bool false])] ++
      (if cols.isEmpty then [] else [("column", cols)]) ++
      [("name_in_catalog", [.str nameInCatalog]), ("full_name", [.str t.table])]))

/-- The distinct values of a list, in the order of their first occurrence. -/
def distinct : List String → List String
  | [] => []
  | x :: xs => x :: (distinct xs).filter (· ≠ x)

/-- The language options of the settings, as `googlesql.LanguageOptionsProto`. The keywords BigQuery reserves beyond the
common ones are named: without them the analyzer takes QUALIFY only after WHERE, GROUP BY or HAVING. -/
def languageOptions (s : Settings) : Msg :=
  .mk "googlesql.LanguageOptionsProto"
    ([("product_mode", [.enum s.productMode])] ++
      (if s.features.isEmpty then [] else [("enabled_language_features", s.features.map Val.enum)]) ++
      (if s.statementKinds.isEmpty then [] else
        [("supported_statement_kinds", s.statementKinds.map Val.enum)]) ++
      (if s.reservedKeywords.isEmpty then [] else [("reserved_keywords", s.reservedKeywords.map Val.str)]))

/-- A catalog message with the given name, tables and sub-catalogs. -/
def catalogProto (name : String) (tables catalogs : List Msg)
    (extra : List (String × List Val)) : Msg :=
  .mk "googlesql.SimpleCatalogProto"
    ([("name", [.str name])] ++
      (if tables.isEmpty then [] else [("table", tables.map Val.msg)]) ++
      (if catalogs.isEmpty then [] else [("catalog", catalogs.map Val.msg)]) ++ extra)

/-- 意味: 解析器に渡すカタログ（`googlesql.SimpleCatalogProto`）。宣言されたテーブルを、完全な名前の
2 通りの書き方（1 つの引用された名前、3 つの部分の並び）で引けるように登録し、組み込み関数を、
要求と同じ言語の設定で有効にする。テーブルは渡された順、プロジェクトとデータセットは最初に現れた
順に並べる。

例: `p.raw.orders` は、ルートのテーブル `p.raw.orders` と、カタログ `p` の中のカタログ `raw` の
テーブル `orders` として登録される。 -/
def catalog (s : Settings) (tables : List Schema.Table) : Except RequestRefusal Msg := do
  let parts ← tables.mapM fun t =>
    match nameParts? t.table with
    | some x => pure (t, x)
    | none => .error (.tableName t.table)
  let flat ← tables.mapM fun t => tableProto t t.table
  let projects ← (distinct (parts.map (·.2.1))).mapM fun p => do
    let inP := parts.filter (·.2.1 == p)
    let datasets ← (distinct (inP.map (·.2.2.1))).mapM fun d => do
      let ts ← (inP.filter (·.2.2.1 == d)).mapM fun x => tableProto x.1 x.2.2.2
      pure (catalogProto d ts [] [])
    pure (catalogProto p [] datasets [])
  pure (catalogProto "root" flat projects
    [("builtin_function_options", [.msg (.mk "googlesql.GoogleSQLBuiltinFunctionOptionsProto"
      [("language_options", [.msg (languageOptions s)])])])])

/-! ## Requests -/

/-- 意味: モジュールの入口。解析（`ft_analyze`）、テーブル名の取り出し（`ft_extract_table_names`）、
スクリプトの構文解析（`ft_parse_script`）。 -/
inductive Entry where
  | analyze
  | extractTableNames
  | parseScript
  deriving DecidableEq, Repr

/-- 意味: 入口の、モジュールでの名前。 -/
def Entry.name : Entry → String
  | .analyze => "ft_analyze"
  | .extractTableNames => "ft_extract_table_names"
  | .parseScript => "ft_parse_script"

/-- 意味: 入口ごとの、答えのメッセージの型。 -/
def Entry.responseType : Entry → String
  | .analyze => "googlesql.local_service.AnalyzeResponse"
  | .extractTableNames => "googlesql.local_service.ExtractTableNamesFromStatementResponse"
  | .parseScript => "googlesql.local_service.ParseResponse"

/-- The only system variable the conversion gives a meaning. The analyzer knows none by itself.

意味: 解析器に知らせるシステム変数。`@@time_zone` だけで、型は文字列。 -/
def systemVariables : String × List Val :=
  ("system_variables", [.msg (.mk "googlesql.AnalyzerOptionsProto.SystemVariableProto"
    [("name_path", [.str "time_zone"]), ("type", [.msg (.mk "googlesql.TypeProto" [("type_kind", [.enum "TYPE_STRING"])])])])])

/-- The analyzer options of the settings, as `googlesql.AnalyzerOptionsProto`. -/
def analyzerOptions (s : Settings) : Msg :=
  .mk "googlesql.AnalyzerOptionsProto"
    [("language_options", [.msg (languageOptions s)]),
     ("error_message_mode", [.enum s.errorMessageMode]),
     ("default_timezone", [.str s.defaultTimeZone]),
     ("prune_unused_columns", [.bool s.pruneUnusedColumns]),
     ("preserve_column_aliases", [.bool s.preserveColumnAliases]),
     systemVariables]

/-- 意味: 1 つの文を解析する要求（`googlesql.local_service.AnalyzeRequest`）。設定、カタログ、SQL の
文からなる。カタログに載せられないテーブルがあれば、理由を返す。 -/
def analyzeRequest (s : Settings) (tables : List Schema.Table) (sql : String) :
    Except RequestRefusal Msg := do
  let cat ← catalog s tables
  pure (.mk "googlesql.local_service.AnalyzeRequest"
    [("options", [.msg (analyzerOptions s)]), ("simple_catalog", [.msg cat]),
     ("sql_statement", [.str sql])])

/-- 意味: 1 つの文が書いているテーブル名を取り出す要求
（`googlesql.local_service.ExtractTableNamesFromStatementRequest`）。カタログは使わない。 -/
def extractRequest (s : Settings) (sql : String) : Msg :=
  .mk "googlesql.local_service.ExtractTableNamesFromStatementRequest"
    [("sql_statement", [.str sql]), ("options", [.msg (languageOptions s)])]

/-- 意味: 文の並び（スクリプト）の構文木を求める要求（`googlesql.local_service.ParseRequest`）。
カタログは使わず、名前と型は解決されない。 -/
def scriptRequest (s : Settings) (sql : String) : Msg :=
  .mk "googlesql.local_service.ParseRequest"
    [("sql_statement", [.str sql]), ("options", [.msg (languageOptions s)]),
     ("allow_script", [.bool true])]

/-- 意味: テーブル名を取り出す要求の答えから、テーブル名の一覧（書かれた部分を `.` でつないだもの、
答えの順）。答えの形がこの型でなければ「なし」。

例: `` `p.raw.orders` `` と書かれた参照も `` `p`.`raw`.`orders` `` と書かれた参照も `p.raw.orders`。 -/
def tableNames? (m : Msg) : Option (List String) :=
  if m.type ≠ Entry.extractTableNames.responseType then none
  else if m.fields.any (·.1 ≠ "table_name") then none
  else
    ((m.get? "table_name").getD []).mapM fun v =>
      match v with
      | .msg (.mk _ [("table_name_segment", segs)]) =>
        (segs.mapM fun (s : Val) =>
          match s with
          | Val.str x => some x
          | _ => none).map fun xs => ".".intercalate xs
      | _ => none

end Flowtract.GoogleSql.Analyzer
