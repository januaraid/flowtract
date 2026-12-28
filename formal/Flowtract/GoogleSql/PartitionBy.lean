import Flowtract.GoogleSql.Ground
import Flowtract.Schema

/-!
# Flowtract.GoogleSql.PartitionBy — the partition expressions of BigQuery

The one list of what `PARTITION BY` takes when a table is made. The reader of a script (`Tree.partitionForm`), the reader of a setting of Dataform
(`Adapter.Dataform.partitionBy?`) and the texts of both refusals are computed from it.

The page lists three more forms, for a table partitioned by the time of ingestion: `_PARTITIONDATE`, `DATE(_PARTITIONTIME)` and `TIMESTAMP_TRUNC(_PARTITIONTIME, unit)`. It says
that they cannot be used with `AS query_statement`, and two of them were seen to be refused there. Every table of a model is made from a query, so they are refused, with a reason of their own
(`ingestedForms`).
-/

namespace Flowtract.GoogleSql

/-- 意味: 分割の式で、列の後に続くもの。
* `alone` — 何も続かない。日ごとの分割になる。
* `unit` — 時刻の単位で、並べたもののどれか。
* `range` — `GENERATE_ARRAY(始まり, 終わり[, 幅])`。整数の範囲ごとの分割になる。 -/
inductive PartitionArg where
  | alone
  | unit (us : List Schema.PartitionUnit)
  | range
  deriving DecidableEq, Repr

/-- 意味: 分割の式の形 1 つ。`fn` は列を引数に取る関数の名前（大文字）で、列だけの式では「なし」。`types` は列の型、`arg` は列の後に続くもの。

例: `DATE_TRUNC(d, MONTH)` の形は `⟨some "DATE_TRUNC", ["DATE"], .unit [.month, .year]⟩`。 -/
structure PartitionForm where
  fn : Option String
  types : List String
  arg : PartitionArg
  deriving DecidableEq, Repr

/-- BigQuery also made a table with `PARTITION BY DATE_TRUNC(ts, MONTH)` of a TIMESTAMP column (C6, once), which the page does not list. How that table is partitioned was not looked at, so the
form stays out; `TIMESTAMP_TRUNC(ts, MONTH)` is the documented one.

意味: クエリから作るテーブルの分割の式として、BigQuery の文書が挙げる形のすべてと、その根拠。 -/
def partitionForms : Grounded (List PartitionForm) where
  rule :=
    [⟨none, ["DATE"], .alone⟩,
     ⟨some "DATE", ["TIMESTAMP", "DATETIME"], .alone⟩,
     ⟨some "DATE_TRUNC", ["DATE"], .unit [.month, .year]⟩,
     ⟨some "DATETIME_TRUNC", ["DATETIME"], .unit [.hour, .day, .month, .year]⟩,
     ⟨some "TIMESTAMP_TRUNC", ["TIMESTAMP"], .unit [.hour, .day, .month, .year]⟩,
     ⟨some "RANGE_BUCKET", ["INT64"], .range⟩]
  grounds := [.states "data-definition-language#partition_expression (read on 2026-12-28)",
    .seen "refused: a STRING column and a time zone as a further argument (2026-12-26), DATE_TRUNC(d, DAY) (C3 of bigquery-d20/partition-forms.sql); accepted: small letters with a quoted column, and RANGE_BUCKET without an interval (C4, C5)"]

/-- 意味: 関数 `fn`（大文字と小文字は区別しない。「なし」なら列だけの式）の、分割の式の形。 -/
def partitionForm? (fn : Option String) : Option PartitionForm := partitionForms.rule.find? (·.fn == fn.map String.toUpper)

/-- 意味: 分割の式の形を、理由の文に書くための文字列。例: `DATE_TRUNC(DATE column, MONTH | YEAR)`。 -/
def PartitionForm.text (x : PartitionForm) : String :=
  let column := " or ".intercalate x.types ++ " column"
  let arg := match x.arg with
    | .alone => ""
    | .unit us => ", " ++ " | ".intercalate (us.map (·.name))
    | .range => ", GENERATE_ARRAY(start, end[, interval])"
  match x.fn with
  | none => column ++ arg
  | some f => f ++ "(" ++ column ++ arg ++ ")"

/-- 意味: 分割の式の形のすべてを並べた文字列。 -/
def partitionTexts : String := ", ".intercalate (partitionForms.rule.map (·.text))

/-- `_PARTITIONDATE` is the date of `_PARTITIONTIME`, so a filter on either is one on the partitions of the table; the page asks for "either" where a filter is demanded.

意味: 取り込みの時刻で分割したテーブルの、分割を表す疑似列の名前と、その根拠。どちらも同じ分割を表す。`_PARTITIONDATE` があるのは、日ごとの分割だけである。 -/
def ingestionColumns : Grounded (List String) where
  rule := ["_PARTITIONTIME", "_PARTITIONDATE"]
  grounds := [.states "querying-partitioned-tables#query_an_ingestion-time_partitioned_table", .states "querying-partitioned-tables#require_a_partition_filter_in_queries", .seen "I1 to I6 of bigquery-d20/partition-forms.sql: each name, one in each of two reads, and _PARTITIONTIME for partitions by hour"]

/-- 意味: 名前が、取り込みの時刻の疑似列のものであること。大文字と小文字は区別しない。 -/
def isIngestionColumn (name : String) : Bool := ingestionColumns.rule.contains name.toUpper

/-- 意味: 取り込みの時刻による分割の式を、クエリから作るテーブルについて断る理由と、直し方。その根拠。 -/
def ingestedForms : Grounded String where
  rule := "partitions by the time of ingestion, which BigQuery does not allow for a table made from a query: partition by a column of the query instead"
  grounds := [.states "data-definition-language#partition_expression (the three forms \"cannot be used with the AS query_statement clause\")", .seen "_PARTITIONDATE and TIMESTAMP_TRUNC(_PARTITIONTIME, HOUR) were refused (C1, C2 of bigquery-d20/partition-forms.sql)"]

end Flowtract.GoogleSql
