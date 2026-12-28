import Flowtract.GoogleSql.Tree.Stages
import Flowtract.GoogleSql.Tree.Mentions
import Flowtract.GoogleSql.Tree.Past
import Flowtract.GoogleSql.Tree.Script.Local
import Flowtract.GoogleSql.Tree.Script.Nodes
import Flowtract.GoogleSql.PartitionBy

/-!
# Flowtract.GoogleSql.Tree.Pruned — does every read of a table filter on its partitioning column

A table can demand a partition filter (`require_partition_filter`). BigQuery then refuses a query that reads it, unless its WHERE has a predicate that
references the partitioning column only (docs: querying-partitioned-tables, "Require a partition filter in queries"; joined by AND, not by OR). Whether a
statement has one is written in the statement, so it is decided here and is no premise.

`Scan.pruned` says yes only for a closed list of forms (`Expr.onlyColumn?`), compared with a value that is fixed before the query runs (`Expr.beforehand`). For another form it says no,
which means that it is not known. Each entry of the lists carries its ground. In more detail:

* **The page**, as it was read on 2026-12-28, names the column alone and functions of the column that support partition pruning "if their additional arguments are constant". This says nothing certain about a demanded
  filter: BigQuery refused `EXTRACT(YEAR FROM c AT TIME ZONE …)` and `FORMAT_TIMESTAMP(…, c, zone)` with constant arguments, and accepted both functions without the zone (P27, P28). So a function, the type of
  the column, the units and the number and order of the arguments are taken only as they were tried.
* **Observation** (BigQuery with `require_partition_filter`, a finite number of single statements, no proof; `research/googlesql-full/bigquery-d20`, where the letters and numbers below are explained). Every entry of
  `columnForms`, 37 functions of `settledFns` and the conditions of `Expr.columnAlone?` were accepted. Accepted on 2026-12-26 and 2026-12-27 were also `BETWEEN`, a list with
  `IN`, the constant on the left, and as the value `CAST(NULL AS TIMESTAMP)`, `SAFE_CAST('x' AS DATE)`, `CAST(FORMAT_DATE(…) AS DATE)` and `STRUCT(… AS x).x`.
  Accepted too were six conditions that put these forms into other comparisons, one with a variable as the argument (R4/R5), and the statements of C1 to C14 and U4 to U9 on tables partitioned by hour or by month, 35 in all (R6).
  Refused were, beside P27 and P28: `CAST(c AS DATE)` and `DATETIME_TRUNC(c, …)` of a DATETIME (by hour, day, month and year), `SAFE_CAST(c AS DATE)` and `SAFE.DATE(c)` of a TIMESTAMP, `DATETIME(c, zone)`,
  `FORMAT_TIMESTAMP` with another format, `TIMESTAMP_TRUNC(c, HOUR, zone)` (Q5; by DAY, MONTH and YEAR it was accepted), `FORMAT_DATE`, `FORMAT_DATETIME`, `FORMAT` and `CAST(c AS STRING)`, `EXTRACT(MONTH FROM c)`, `c + INTERVAL …`, `RANGE_BUCKET(c, …)` and `c + 1` of an INT64,
  `c IS NOT DISTINCT FROM …`, and a comparison with `RAND()` or a scalar subquery.
* **Taken together without a statement for each pair**: a form of the column with any of `comparisons`, any value of `Expr.beforehand` in the place of a constant, the conditions on the column alone (`Expr.columnAlone?`) with each type
  a partitioning column can have, the sides of an OR (`Expr.restricts`), and any place where a filter can stand: WHERE, and in a MERGE also ON and the condition of WHEN NOT MATCHED BY SOURCE (the ON of a JOIN does not count). The clauses and the source of a MERGE have a say too (`Dml.filters`), and
  in the condition of WHEN NOT MATCHED BY SOURCE fewer forms count (`Expr.nullTests`).
* **Not tried, so not accepted**: the units that `columnForms` leaves out, and `IS NULL` and the like of a function of the column.

So `CAST(c AS DATE)` and `DATE(c)` differ for a DATETIME, and the resolved tree tells them apart. A function or a cast of the column with `SAFE` does not count. No other argument counts: `DATE` of a DATE or of a number.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 引数の値が実行の前に決まっていれば値も決まっている関数のうち、BigQuery がその値との比較を絞り込みと認めるのを確かめたものの、解析器での名前（`GoogleSQL:` を除いたもの）と、その根拠。 -/
def settledFns : Grounded (List String) where
  rule := ["current_date", "date_sub", "date_trunc", "last_day", "parse_date", "format_date", "if", "coalesce", "greatest", "timestamp_seconds",
    "date_from_unix_date", "div", "current_timestamp", "date", "timestamp", "timestamp_add", "timestamp_sub", "timestamp_trunc", "$interval",
    "$subtract", "current_datetime", "datetime", "date_add", "date_diff", "datetime_add", "datetime_sub", "datetime_trunc", "timestamp_millis",
    "timestamp_micros", "parse_datetime", "parse_timestamp", "format_datetime", "format_timestamp", "$extract", "$extract_date", "$add",
    "$multiply", "$unary_minus", "mod", "concat", "$concat_op", "ifnull", "least", "$equal", "$not_equal", "$less", "$less_or_equal",
    "$greater", "$greater_or_equal", "generate_date_array"]
  grounds := [.states "querying-partitioned-tables#use_a_constant_filter_expression (a constant expression; the page does not list the functions)",
    .seen "each function once or more in a single statement against a table with require_partition_filter (research/googlesql-full/bigquery-d20, V1 to V37 and C14; the others on 2026-12-26 and 2026-12-27)"]

/-- BigQuery was seen to refuse a filter that compares with `RAND()` or with a scalar subquery, and to accept constants, variables and the functions of `settledFns`.
Another function than these leaves the premise, so a missing name costs one line of a report.

意味: 引数の値が実行の前に決まっていれば、値も決まっている関数のうち、絞り込みの値に使えると確かめたもの（`settledFns`）の、解析器での名前。現在の日付と時刻は、1 つの問い合わせの中で変わらないので入る。 -/
def beforehandFns : List String := settledFns.rule.map ("GoogleSQL:" ++ ·)

mutual
/-- 意味: 値が、問い合わせを実行する前に決まっている式。定数、スクリプトの変数、それらから `beforehandFns` の関数と、型の変換と、STRUCT の組み立てと取り出しで計算したもの。変数の読み取りは、変数のテーブルを読むサブクエリか、
条件が 2 つ以上を読むときに入力の行に足した列（`addVariables`、列のテーブルの名前が変数のもの）の形をしている。 -/
def Expr.beforehand : Expr → Bool
  | .lit .. => true
  | .col c false => Core.isVariable c.table
  | .call f _ as => beforehandFns.contains f.name && Expr.allBeforehand as
  | .cast _ a _ => a.beforehand
  | .makeStruct _ as => Expr.allBeforehand as
  | .getField _ a _ => a.beforehand
  | .subquery _ "SCALAR" [] none (.table _ n _ _) => Core.isVariable n
  | _ => false
def Expr.allBeforehand : List Expr → Bool
  | [] => true
  | a :: as => a.beforehand && Expr.allBeforehand as
end

/-- 意味: 分割の列を変える関数の、引数 1 つの形。
* `column` — 分割の列そのもの。
* `settled` — 値が実行の前に決まっている式（`Expr.beforehand`）。
* `unit` — 日付と時刻の単位で、並べたもののどれか。
* `text` — 文字列の定数で、並べたもののどれか。 -/
inductive Slot where
  | column
  | settled
  | unit (ps : List Core.TimePart)
  | text (ss : List String)

/-- 意味: 分割の列 1 つを引数とする関数の形。`fn` は解析器での名前（`GoogleSQL:` を除いたもの）、`type` は列の型、`args` は引数の形。

例: `TIMESTAMP_TRUNC(c, DAY)` の形は `⟨"timestamp_trunc", "TIMESTAMP", [.column, .unit [.day]]⟩`。 -/
structure ColumnForm where
  fn : String
  type : String
  args : List Slot

/-- 意味: 日付についての関数が取る単位。1 日より短くないもののすべて。 -/
def dateUnits : List Core.TimePart := Core.TimePart.all.filter (·.isDate)

/-- 意味: `TIMESTAMP_TRUNC` が取る単位のすべて。 -/
def timeUnits : List Core.TimePart := Core.TimePart.all.filter fun p => p.isTime || p.isDate

/-- 意味: 分割の列の絞り込みと BigQuery が認める、列の関数の形の一覧と、それぞれの根拠。関数、列の型、引数の数と順、単位、書式は、試したものだけである。`settled` の引数には、試した値に限らず、値が実行の前に決まっているどの式も入る。
どの比較に使うかと、テーブルの分割の単位は、ここでは限らない（いくつかを試した。bigquery-d20 の C と R4 から R6）。 -/
def columnForms : List (Grounded ColumnForm) :=
  [{ rule := ⟨"date", "TIMESTAMP", [.column]⟩, grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "DATE(c) = a date and IN UNNEST of a computed array (C14)"] },
   { rule := ⟨"date", "DATETIME", [.column]⟩, grounds := [.seen "DATE(c) of a DATETIME; CAST(c AS DATE) and DATETIME_TRUNC of one were refused, and the page names none of the three"] },
   { rule := ⟨"date", "TIMESTAMP", [.column, .settled]⟩, grounds := [.seen "DATE(c, zone); the page names DATE only without a zone"] },
   { rule := ⟨"date_trunc", "DATE", [.column, .unit dateUnits]⟩, grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "each of these units (DAY, WEEK(MONDAY) and ISOYEAR: U1 to U3; WEEK with the other days: P1 to P5)"] },
   { rule := ⟨"date_trunc", "TIMESTAMP", [.column, .unit [.hour, .day, .month]]⟩, grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "each of these units (O12, Q7, Q8); the page names the function without the type"] },
   { rule := ⟨"timestamp_trunc", "TIMESTAMP", [.column, .unit timeUnits]⟩, grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "each of these units (from MINUTE on: U4 to U9, and HOUR, WEEK, MONTH and YEAR before; WEEK with the other days and the short ones: P6 to P9, Q1 to Q4)"] },
   { rule := ⟨"timestamp_trunc", "TIMESTAMP", [.column, .unit [.day, .month, .year], .settled]⟩, grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "each of these units with a zone (P10, one more, Q6); by HOUR it was refused (Q5)"] },
   { rule := ⟨"date_add", "DATE", [.column, .settled, .unit [.day, .week .sunday, .month, .quarter, .year]]⟩, grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "each of these units (C1, P11 to P14), and R4/R5 with a variable for the number"] },
   { rule := ⟨"date_diff", "DATE", [.column, .settled, .unit [.day, .week .sunday, .week .monday, .isoweek, .month, .quarter, .year, .isoyear]]⟩, grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "each of these units (C2, P16 to P18, Q12 to Q15), and R4/R5 with CURRENT_DATE()"] },
   { rule := ⟨"date_diff", "DATE", [.settled, .column, .unit [.day, .month]]⟩, grounds := [.seen "each of these units (O10, Q27), and with CURRENT_DATE(); the page does not speak of this order"] },
   { rule := ⟨"date_sub", "DATE", [.column, .settled, .unit [.day, .week .sunday, .month, .quarter, .year]]⟩, grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "each of these units (C3, P15, Q9 to Q11)"] },
   { rule := ⟨"$extract", "DATE", [.column, .unit [.year]]⟩, grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "C4; the page names no other part"] },
   { rule := ⟨"$extract", "DATETIME", [.column, .unit [.year]]⟩, grounds := [.seen "EXTRACT(YEAR FROM c) = a number; the page does not name it for a DATETIME"] },
   { rule := ⟨"datetime_diff", "DATETIME", [.column, .settled, .unit [.second, .minute, .hour, .day, .week .sunday, .month, .year]]⟩, grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "each of these units (C5, P19, P20, Q16 to Q19)"] },
   { rule := ⟨"datetime_diff", "DATETIME", [.settled, .column, .unit [.day]]⟩, grounds := [.seen "Q29, by DAY; the page does not speak of this order"] },
   { rule := ⟨"timestamp_add", "TIMESTAMP", [.column, .settled, .unit [.microsecond, .second, .minute, .hour, .day]]⟩, grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "each of these units (C6, P21, P22, Q20, Q21)"] },
   { rule := ⟨"timestamp_diff", "TIMESTAMP", [.column, .settled, .unit [.microsecond, .millisecond, .second, .minute, .hour, .day]]⟩, grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "each of these units (C7, P24, P25, Q24 to Q26)"] },
   { rule := ⟨"timestamp_diff", "TIMESTAMP", [.settled, .column, .unit [.hour, .day]]⟩, grounds := [.seen "each of these units (O11, Q28); the page does not speak of this order"] },
   { rule := ⟨"timestamp_sub", "TIMESTAMP", [.column, .settled, .unit [.second, .minute, .hour, .day]]⟩, grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "each of these units (C8, P23, Q22, Q23)"] },
   { rule := ⟨"$extract_date", "TIMESTAMP", [.column]⟩, grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "C9"] },
   { rule := ⟨"$extract_date", "TIMESTAMP", [.column, .settled]⟩, grounds := [.seen "P26, with two zones"] },
   { rule := ⟨"$extract", "TIMESTAMP", [.column, .unit [.year]]⟩, grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "C10; the page names no other part but DATE. With a zone it was refused (P27)"] },
   { rule := ⟨"format_timestamp", "TIMESTAMP", [.text ["%F", "%Y-%m-%d", "%Y%m%d"], .column]⟩, grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "C11 to C13; the page names no other format, and two others were refused, and so was a zone (P28)"] }]

/-- 意味: 分割の列の型変換のうち、BigQuery が絞り込みと認めるもの（変換の前と後の型）と、その根拠。 -/
def columnCast : Grounded (String × String) where
  rule := ("TIMESTAMP", "DATE")
  grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "CAST(c AS DATE) of a TIMESTAMP; of a DATETIME it was refused, and so was SAFE_CAST"]

/-- 意味: 式が、型 `t` の列についての、引数の形に当たること。 -/
def Slot.fits (t : String) : Slot → Expr → Bool
  | .column, .col c false => c.type == .simple t
  | .settled, e => e.beforehand
  | .unit ps, .lit _ (.enum n) .. => ps.any fun p => n == p.num
  | .text ss, .lit _ (.string x) .. => ss.contains x
  | _, _ => false

/-- 意味: 関数 `f` を引数 `as` で呼ぶ式が、形 `x` に当たれば、その列の識別番号。`SAFE.` の付いた関数は、BigQuery が絞り込みと認めないので、当たらない。 -/
def ColumnForm.column? (x : ColumnForm) (f : Fn) (as : List Expr) : Option ColId :=
  let ps := x.args.zip as
  if !f.safe && f.name == "GoogleSQL:" ++ x.fn && x.args.length == as.length && ps.all (fun p => p.1.fits x.type p.2) then
    ps.findSome? fun
      | (.column, .col c _) => some c.id
      | _ => none
  else none

/-- 意味: 列だけの式か、列を `columnForms` の関数か `columnCast` の型変換で変えるだけの式なら、その列の識別番号。
DATETIME の列の `CAST` と、`SAFE_CAST` は、BigQuery が絞り込みと認めないので、入らない。 -/
def Expr.onlyColumn? : Expr → Option ColId
  | .col c false => some c.id
  | .cast t (.col c false) false => if c.type == .simple columnCast.rule.1 && t == .simple columnCast.rule.2 then some c.id else none
  | .call f _ as => columnForms.findSome? (·.rule.column? f as)
  | _ => none

/-- 意味: 列と値の比べ方のうち、BigQuery が絞り込みと認めるものの、解析器での名前（`GoogleSQL:` を除いたもの）と、その根拠。 -/
def comparisons : Grounded (List String) where
  rule := ["$equal", "$less", "$less_or_equal", "$greater", "$greater_or_equal", "$between", "$in"]
  grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "BETWEEN, a list with IN, and the constant on the left"]

/-- 意味: 列の値が、配列の要素のどれかであることを調べる `IN UNNEST(配列)` の、解析器での名前（`GoogleSQL:` を除いたもの）と、BigQuery がそれを絞り込みと認めることの根拠。 -/
def membership : Grounded String where
  rule := "$in_array"
  grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "DATE(c) IN UNNEST(GENERATE_DATE_ARRAY(…)) (C14); TIMESTAMP_TRUNC(c, HOUR) and DATE_TRUNC(c, MONTH) IN UNNEST([…]) in a MERGE"]

/-- 意味: 文書が述べず、観察だけによって絞り込みと認める、列そのものについての条件の、解析器での名前（`GoogleSQL:` を除いたもの）と、その根拠。形は `Expr.columnAlone?` が述べる。 -/
def columnAlone : Grounded (List String) where
  rule := ["$is_null", "$not", "$not_equal"]
  grounds := [.seen "one statement each; the page does not say that they meet the demand. IS NULL of a column of each type and of both pseudo columns (O1, O2, Q30, Q34, Q38, Q43), IS NOT NULL (O3, Q31, Q35, Q39, Q42, Q52), != a value for each type (O7, Q32, Q36, Q40, Q53), NOT IN with one and with two values (O9, Q44)"]

/-- 意味: 関数 `f` を引数 `as` で呼ぶ条件が、列そのものについての次の条件のどれかなら、その列の識別番号。値は、実行の前に決まっているものに限る。
* `c IS NULL` と `c IS NOT NULL`
* `c != 値`（左右は逆でもよい）
* `c NOT IN (値, …)` -/
def Expr.columnAlone? (f : Fn) (as : List Expr) : Option ColId :=
  if !columnAlone.rule.any (fun n => f.name == "GoogleSQL:" ++ n) then none else
    match as with
    | [.col c false] => if f.name = "GoogleSQL:$is_null" then some c.id else none
    | [.call g _ (.col c false :: vs)] =>
      if f.name = "GoogleSQL:$not" ∧ (g.name = "GoogleSQL:$is_null" ∧ vs.isEmpty ∨ g.name = "GoogleSQL:$in" ∧ !vs.isEmpty ∧ vs.all (·.beforehand)) then some c.id else none
    | [a, b] =>
      if f.name = "GoogleSQL:$not_equal" then match a, b with
        | .col c false, v => if v.beforehand then some c.id else none
        | v, .col c false => if v.beforehand then some c.id else none
        | _, _ => none
      else none
    | _ => none

/-- 意味: 関数 `f` を引数 `as` で呼ぶ、`AND` でも `OR` でもない条件が、1 つの列だけを、実行の前に決まっている値（`Expr.beforehand`）と比べるものか、`Expr.columnAlone?` に当たるものなら、その列の識別番号。 -/
def Expr.compared? (f : Fn) (as : List Expr) : Option ColId :=
  if f.name = "GoogleSQL:" ++ membership.rule then
    match as with
    | [a, b] => if b.beforehand then a.onlyColumn? else none
    | _ => none
  else if comparisons.rule.any (fun n => f.name == "GoogleSQL:" ++ n) then
    match as with
    | [a, b] => if b.beforehand then a.onlyColumn? else if a.beforehand then b.onlyColumn? else none
    | a :: bs => if bs.all (·.beforehand) then a.onlyColumn? else none
    | [] => none
  else Expr.columnAlone? f as

/-- What was tried with OR (one SELECT each, 2026-12-28; the page does not say that such a condition meets the demand): `c IS NULL OR c IS NOT NULL` for every type (O4, Q31, Q35, Q39), two and three
equalities (O5, Q33, Q37, Q41, Q45), an equality or IS NULL (O6), two ranges (Q46), a range or IS NULL (Q47), two ranges of two comparisons joined by AND (Q48), and two functions of the column (Q49). Not
every pair of conditions was tried. With a condition on another column on one side BigQuery refused it (Q50).

意味: 条件が、どの部分でも絞る列の識別番号。`AND` か `OR` でつないだ条件では、そのどれもが絞る列である。 -/
def Expr.restricts : Expr → List ColId
  | .call f _ as => if f.name = "GoogleSQL:$and" ∨ f.name = "GoogleSQL:$or" then every as else (Expr.compared? f as).toList
  | _ => []
where
  every : List Expr → List ColId
    | [] => []
    | a :: as => if as.isEmpty then a.restricts else a.restricts.filter (every as).contains

/-- In the condition of `WHEN NOT MATCHED BY SOURCE` BigQuery refused `c IS NULL`, `c IS NOT NULL` and the two joined by OR, and accepted `c >= …`, `c = …`, `c != …`, an OR of two equalities and
`DATE_TRUNC(c, MONTH) = …` (2026-12-28, once each). `NOT IN` was not tried there, nor any of these joined by AND with another filter, so all of them leave the premise.

意味: 条件を `AND` と `OR` で分けたどれかの部分が、列そのものについての `IS NULL`、`IS NOT NULL`、`NOT IN` であるときの、その列の識別番号。 -/
def Expr.nullTests : Expr → List ColId
  | .call f _ as => if f.name = "GoogleSQL:$and" ∨ f.name = "GoogleSQL:$or" then every as else if f.name = "GoogleSQL:$not_equal" then [] else (Expr.columnAlone? f as).toList
  | _ => []
where
  every : List Expr → List ColId
    | [] => []
    | a :: as => a.nullTests ++ every as

/-- 意味: 条件が絞る列の識別番号。`AND` でつないだ条件では、そのどれか 1 つが絞る列、`OR` でつないだ条件では、どの側もがその列だけについてのものである列（`Expr.restricts`）。 -/
def Expr.prunes : Expr → List ColId
  | .call f ty as => if f.name = "GoogleSQL:$and" then every as else (Expr.call f ty as).restricts
  | _ => []
where
  every : List Expr → List ColId
    | [] => []
    | a :: as => a.prunes ++ every as

/-- 意味: `AND` でつないだ条件のうち、列と列が等しいという条件の、2 つの列の識別番号の組。どちらの列にも、計算や型の変換が無いものに限る。 -/
def Expr.joined : Expr → List (ColId × ColId)
  | .call f _ as =>
    if f.name = "GoogleSQL:$and" then every as
    else match as with
      | [.col a false, .col b false] => if f.name = "GoogleSQL:$equal" then [(a.id, b.id)] else []
      | _ => []
  | _ => []
where
  every : List Expr → List (ColId × ColId)
    | [] => []
    | a :: as => a.joined ++ every as

/-- 意味: NULL でない定数であること。 -/
def Expr.fixed : Expr → Bool
  | .lit _ .null .. => false
  | .lit .. => true
  | _ => false

/-- BigQuery accepted a statement whose condition is the constant FALSE, and refused conditions that are true for every row, such as `1 = 1`, and those made of variables, also where they were accepted
with the value FALSE (2026-12-28, once each). So only the constant itself counts, and no expression that comes to it.

意味: 条件が、定数 FALSE であるか、`AND` でつないだどれかがそうであること。どの行についても TRUE にならない。 -/
def Expr.isNever : Expr → Bool
  | .lit _ (.bool b) .. => !b
  | .call f _ as => f.name == "GoogleSQL:$and" && some as
  | _ => false
where
  some : List Expr → Bool
    | [] => false
    | a :: as => a.isNever || some as

/-- What a constant makes unreachable, and nothing else, is left out: BigQuery refused a read in the condition of IF, in the first WHEN and in the first argument of IFNULL and COALESCE, whatever the
other arguments were, and accepted one beside FALSE in AND, beside TRUE in OR, and in the branch that `IF(TRUE, …)` does not take (2026-12-28, once each). What stands in CASE,
COALESCE and IFNULL behind a constant was not tried, so it counts.

意味: 関数 `f` の引数 `as` のそれぞれを、計算しうるかどうか。並びが足りない分は、計算しうる。 -/
def Expr.reached (f : Fn) (as : List Expr) : List Bool :=
  if f.name == "GoogleSQL:$and" then if as.any (·.isNever) then as.map fun _ => false else []
  else if f.name == "GoogleSQL:$or" then if as.any (·.isTrue) then as.map fun _ => false else []
  else if f.name == "GoogleSQL:if" then match as with
    | c :: _ => if c.isTrue then [true, true, false] else if c.isNever then [true, false, true] else []
    | [] => []
  else []

/-- 意味: 行数の指定が、0 であること。 -/
def isZeroCount : Option Expr → Bool
  | some (.lit _ (.int i) ..) => i == 0
  | _ => false

/-- 意味: 走査が、テーブルの行を、選ぶ、列を計算する、結合することだけで作り、どの式にも副問い合わせが無いこと。上の条件が FALSE なら、何も読まない。 -/
def Scan.direct : Scan → Bool
  | .singleRow _ | .table .. => true
  | .filter _ i a => i.direct && !a.queries
  | .project _ cs i => i.direct && cs.all fun c => !c.2.queries
  | .join _ _ l r a _ => l.direct && r.direct && a.all fun a => !a.queries
  | _ => false

section

variable (t : String) (key : Option String)

mutual
/-- 意味: 式の中の副問い合わせが読む走査のうち、テーブル `t` のものが、どれも `Scan.pruned` であること。 -/
def Expr.pruned : Expr → Bool
  | .lit .. | .col .. => true
  | .call f _ as => Expr.reachedPruned (Expr.reached f as) as
  | .makeStruct _ as => Expr.allPruned as
  | .cast _ a _ | .getField _ a _ => a.pruned
  | .withExpr _ vs a b => Expr.columnsPruned vs && a.pruned && b.pruned
  | .subquery _ _ _ none s => s.pruned []
  | .subquery _ _ _ (some a) s => a.pruned && s.pruned []
/-- 意味: 式の並び `as` のうち、`ms` が計算しうるとするものについて、`Expr.pruned` が成り立つこと。 -/
def Expr.reachedPruned : List Bool → List Expr → Bool
  | _, [] => true
  | ms, a :: as => (!ms.headD true || a.pruned) && Expr.reachedPruned ms.tail as
def Expr.allPruned : List Expr → Bool
  | [] => true
  | a :: as => a.pruned && Expr.allPruned as
def Agg.pruned : Agg → Bool
  | .mk _ _ as _ _ _ _ _ => Expr.allPruned as
def Agg.allPruned : List Agg → Bool
  | [] => true
  | a :: as => a.pruned && Agg.allPruned as
def Win.pruned : Win → Bool
  | .mk _ _ as _ _ _ => Expr.allPruned as
def WinGroup.pruned : WinGroup → Bool
  | .mk _ _ fs => WinGroup.winsPruned fs
def WinGroup.winsPruned : List (Col × Win) → Bool
  | [] => true
  | (_, w) :: ws => w.pruned && WinGroup.winsPruned ws
def WinGroup.allPruned : List WinGroup → Bool
  | [] => true
  | g :: gs => g.pruned && WinGroup.allPruned gs
def TvfArg.allPruned : List TvfArg → Bool
  | [] => true
  | .scalar e :: as => e.pruned && TvfArg.allPruned as
  | .relation s _ :: as => s.pruned [] && TvfArg.allPruned as
  | .model .. :: as => TvfArg.allPruned as
/-- 意味: 走査の中で、テーブル `t` を読むところが、どれも、`t` の列 `key` を絞る条件の下にあること。`cs` は、外側の `WHERE` の条件が絞っている列の
識別番号。条件は、列を選ぶだけの射影（`(SELECT * FROM t) WHERE d = …` を BigQuery が受け付けることを、2026-12-26 に 1 度観察した）と、変数の値を足すだけの射影と、内部結合と、外部結合の行を残すほうの側と、`UNNEST` との結合を通り抜けるが、副問い合わせ、集約などは通り抜けない。条件が FALSE の `WHERE`（`Expr.isNever`）の下と、0 行の `LIMIT` の下は、読まない。 -/
def Scan.pruned : List ColId → Scan → Bool
  | _, .singleRow _ | _, .withRef .. | _, .recursiveRef _ => true
  | _, .recursive _ b st => Scan.sidesPruned b && Scan.sidesPruned st
  | cs, .table h n _ _ => n != t || h.all.any fun c => c.id ∈ cs && some c.name.toLower == key.map (·.toLower)
  | cs, .filter _ i a => a.isNever && i.direct || i.pruned (a.prunes ++ cs) && a.pruned
  | cs, .project _ es i => Expr.columnsPruned es && i.pruned (if es.all fun e => Core.isVariable e.1.table then cs else [])
  | cs, .join _ k l r none _ => l.pruned (if k = "INNER" ∨ k = "LEFT" then cs else []) && r.pruned (if k = "INNER" ∨ k = "RIGHT" then cs else [])
  | cs, .join _ k l r (some a) _ => l.pruned (if k = "INNER" ∨ k = "LEFT" then cs else []) && r.pruned (if k = "INNER" ∨ k = "RIGHT" then cs else []) && a.pruned
  | _, .aggregate _ i ks as => i.pruned [] && Expr.columnsPruned ks && Agg.columnsPruned as
  | _, .grouping _ i ks as _ _ b => i.pruned [] && Expr.columnsPruned ks && Agg.columnsPruned as && b.pruned []
  | cs, .keyed _ s b => s.pruned cs && b.pruned cs
  | _, .analytic _ i gs => i.pruned [] && WinGroup.allPruned gs
  | _, .setOp _ _ is => Scan.sidesPruned is
  | _, .array _ none as _ _ none _ => Expr.allPruned as
  | _, .array _ none as _ _ (some a) _ => Expr.allPruned as && a.pruned
  | cs, .array _ (some i) as _ _ none _ => i.pruned cs && Expr.allPruned as
  | cs, .array _ (some i) as _ _ (some a) _ => i.pruned cs && Expr.allPruned as && a.pruned
  | _, .withs _ es q => Scan.entriesPruned es && q.pruned []
  | _, .tvf _ _ _ _ _ as _ _ => TvfArg.allPruned as
  | _, .orderBy _ i _ => i.pruned []
  | _, .limit _ i n _ => isZeroCount n || i.pruned []
  | _, .pivot _ i ks as t vs _ => i.pruned [] && Expr.columnsPruned ks && Agg.allPruned as && t.pruned && Expr.allPruned vs
  | _, .unpivot _ i _ _ ls _ ps _ => i.pruned [] && Expr.allPruned ls && Expr.columnsPruned ps
  | _, .sample _ i _ z _ => i.pruned [] && z.pruned
def Expr.columnsPruned : List (Col × Expr) → Bool
  | [] => true
  | (_, e) :: cs => e.pruned && Expr.columnsPruned cs
def Agg.columnsPruned : List (Col × Agg) → Bool
  | [] => true
  | (_, a) :: cs => a.pruned && Agg.columnsPruned cs
def Scan.sidesPruned : List (Scan × List Col) → Bool
  | [] => true
  | (s, _) :: is => s.pruned [] && Scan.sidesPruned is
def Scan.entriesPruned : List (String × Scan) → Bool
  | [] => true
  | (_, s) :: es => s.pruned [] && Scan.entriesPruned es
end

/-- 意味: 走査が、`COPY` か `CLONE` の文の、元の読み取りであること（`copyAlias`）。`CREATE TABLE … AS FROM t` の、テーブルの読み取りだけの問い合わせは、これに当たらない。 -/
def Scan.isCopy : Scan → Bool
  | .table _ _ a _ => a == copyAlias
  | _ => false

/-- 意味: 問い合わせの出力が、名前が `keyColumn` の列 1 つであること。宣言されたキーを確かめるために Flowtract が加えたものは、どれもそうである。作者の問い合わせにも、そのようなものがありうる。 -/
def Stmt.checksKey (s : Stmt) : Bool := s.output.map (·.1) == [keyColumn]

/-- BigQuery never gets this query, so no setting of a table can make it fail. The node is told by the check that stands beside it (`Node.asksIn`), so a query of an author with the same column is not taken for one (`steps_keyed`).

意味: 文の並び `xs` の中で、`x` が、宣言されたキーを破る行が無いことを求める、Flowtract が加えた問い合わせであること。 -/
def Node.keyedIn (xs : List Node) (x : Node) : Bool := x.stmt.checksKey && xs.any (·.name == x.name ++ keyMark)

/-- 意味: ノードの処理の、どの場合に実行するどの文の走査についても、`p` が成り立つこと。Flowtract が宣言されたキーを確かめるために加えた問い合わせ（`Node.keyedIn`）は、BigQuery に送られないので、除く。 -/
def Stage.allScans (p : Scan → Bool) : Stage → Bool
  | .single _ s | .cached s => p s.scan
  | .script s _ => s.all fun x => x.keyedIn s || p x.stmt.scan
  | .update c u r => [c, u, r.getD []].all fun s => s.all fun x => x.keyedIn s || p x.stmt.scan

/-- 意味: ノードの処理の、どの文でも、テーブル `t` を読むところが、列 `key` を絞っていること。 -/
def Stage.pruned (s : Stage) : Bool := s.allScans (·.pruned t key [])

/-- BigQuery accepts COPY and CLONE of a table that demands a filter (observed 2026-12-26).

意味: ノードの処理がテーブル `t` を読むところが、どれも、`COPY` か `CLONE` の元の読み取りであること。`t` を読まなければ成り立つ。 -/
def Stage.onlyCopies (s : Stage) : Bool := s.allScans fun x => x.isCopy || !x.mentions.contains t

end

/-! ## Reads without a filter

What `Scan.pruned` does not recognise is of two kinds. Where no condition above the read is a filter on the partitioning column that Flowtract recognises (`Expr.prunes`), the read is listed here and the
statement is refused. Where there is one, but at a place of which no trial was made (above WITH, GROUP BY, a set operation or a window function, or in the ON of a join), the premise stays and names the statement
(`Translate.unsettledText`).
What BigQuery was seen to do (2026-12-26 and 2026-12-28, single statements): it refuses a read under no condition, under a condition that is true for every row or that is made of variables, and under one on
another column only, wherever the read stands: in a subquery of any kind, below COUNT(*) that uses no column, on one side of a CROSS JOIN, and in an entry of WITH that also has a read with a filter. It accepts one
under `WHERE FALSE` and under `LIMIT 0`. The traversal goes into every expression and every scan.
A condition on something that is computed from the partitioning column is no filter: refused were QUALIFY on ROW_NUMBER ordered by it, HAVING on COUNT(DISTINCT d), a comparison of IF(d IS NULL, 1, 0) and of EXTRACT(DAY FROM d)
under another name, and IS NULL of the column of the outer side of a LEFT JOIN. So only a column passed on as it is, or changed by a form of `columnForms`, is followed (`Expr.onlyColumn?`), and none through the side of
an outer join that can be missing, GROUPING SETS, a table function, a LIMIT or a recursive query (refused were `d = constant` above `LIMIT 10` and above a recursive WITH). A view is looked into like a subquery (`Translate.viewReads`): a read of it without a filter was refused, one with a filter on its column accepted. -/

/-- 意味: 絞り込みと認める条件が上に無い、テーブルの読み取り 1 つ。`carried` は、分割の列をそのままか、絞り込みと認める関数で変えただけで持つ、いまの段の列の識別番号。空なら、上のどの条件も、これを絞らない。 -/
structure OpenRead where
  carried : List ColId
  deriving DecidableEq, Repr

/-- 意味: 分割の列がどの列にも残らない段の後の、読み取り。 -/
def OpenRead.lost (_ : OpenRead) : OpenRead := ⟨[]⟩

/-- 意味: 条件が、列 `cs` のどれかを、絞り込みと認める形（`Expr.prunes`）で絞っていること。 -/
def Expr.filtering (cs : List ColId) (e : Expr) : Bool := e.prunes.any cs.contains

/-- 意味: 列 `cs` を計算する段の後の、読み取り。`h` は、段の後の列。分割の列は、そのままか、絞り込みと認める関数で変えただけの列（`Expr.onlyColumn?`）にだけ残る。 -/
def OpenRead.through (h : Head) (cs : List (Col × Expr)) (r : OpenRead) : OpenRead :=
  { r with carried := (h.all.map (·.id)).filter fun i => r.carried.contains i || cs.any fun c => c.1.id == i && c.2.onlyColumn?.any r.carried.contains }

/-- 意味: 条件 `a` の下の読み取り `rs` のうち、条件が分割の列を絞らないもの。 -/
def OpenRead.under (a : Expr) (rs : List OpenRead) : List OpenRead := rs.filter fun r => !a.filtering r.carried

/-- 意味: 種類が `kind` の結合の、片方の側の読み取り `rs`。`side` は、その側の行をすべて残す外部結合の種類（`LEFT` か `RIGHT`）。`on` は、結合の条件。
条件は、行をすべて残す側を絞らない。行が無いことがある側では、分割の列は、後のどの列にも残らないとする。 -/
def OpenRead.joined (kind side : String) (on : Option Expr) (rs : List OpenRead) : List OpenRead :=
  let rs := if kind = "INNER" ∨ kind ≠ side ∧ kind ≠ "FULL" then on.elim rs (OpenRead.under · rs) else rs
  if kind = "INNER" ∨ kind = side then rs else rs.map (·.lost)

/-- 意味: 列の並び `from` を、同じ位置の `to` に置き換えた、読み取り。 -/
def OpenRead.renamed (from_ to : List Col) (r : OpenRead) : OpenRead :=
  { r with carried := ((from_.zip to).filter (r.carried.contains ·.1.id)).map (·.2.id) }

/-- 意味: 式の中の副問い合わせの読み取り `rs` を、式を計算する段の読み取りにしたもの。上のどの条件も、これを絞らない。 -/
def nestedIn (rs : List OpenRead) : List OpenRead := if rs.isEmpty then [] else [⟨[]⟩]

mutual
/-- **A computed column that BigQuery may take for a constant is no column of a table.** BigQuery works out constants before it looks for the filter: with the key `IF(FALSE, u.k, 1)` it was
seen to refuse the MERGE, with `COALESCE(u.k, 0)`, `COALESCE(1, u.k)`, `u.k + 1`, `u.k * 0` and `CAST(CAST(u.k AS STRING) AS INT64)` to accept it (2026-12-26, once each). The documentation
does not say what is worked out, so this is a closed list of these forms; any other leaves the premise.

意味: 列 `is` のどれかの値か、それを `COALESCE`、`+`、`*`、型の変換で、NULL でない定数と合わせたものであること。 -/
def Expr.varies (is : List ColId) : Expr → Bool
  | .col c false => is.contains c.id
  | .cast _ a _ => a.varies is
  | .call f _ as => ["GoogleSQL:coalesce", "GoogleSQL:$add", "GoogleSQL:$multiply"].contains f.name && Expr.anyVaries is as
  | _ => false
/-- 意味: 式の並びの、少なくとも 1 つが `Expr.varies` で、残りが NULL でない定数か `Expr.varies` であること。 -/
def Expr.anyVaries (is : List ColId) : List Expr → Bool
  | [] => false
  | [a] => a.varies is
  | a :: as => if a.varies is then as.all (·.fixed) || Expr.anyVaries is as else a.fixed && Expr.anyVaries is as
end

/-- 意味: 集約のうち、MAX で、引数が `Expr.varies` であること。集約の列で確かめた形は、これだけである。 -/
def Agg.varies (is : List ColId) : Agg → Bool
  | .mk f _ as _ _ _ _ _ => f.name == "GoogleSQL:max" && Expr.anyVaries is as

mutual
/-- BigQuery was seen (2026-12-26, single statements) to accept a MERGE that inserts, with the filter in ON, where the source is a table, `(SELECT MAX(k) AS k FROM u)`, a
SELECT DISTINCT, a LEFT JOIN of tables, a UNION ALL of two reads, or a table reduced by ROW_NUMBER (with WHERE or QUALIFY), and to refuse it where the source is a row of constants, also with a subquery on a table as a value or joined with a table. So this is a closed list: tables, their joins, and what WHERE, a
projection, GROUP BY, a window function, UNION ALL, ORDER BY, LIMIT and WITH make of them. A view was seen to be looked into: one that selects a constant is refused, one over a table is accepted.

意味: 走査のどの行も、テーブル（スクリプトの変数のものではない）の行から作られるときの、テーブルの列をそのまま渡すか、定数にならないと確かめた形（`Expr.varies`、`Agg.varies`）で計算した列の識別番号。定数や `UNNEST` が行を作るところがあるか、一覧に無い処理があれば「なし」。`vs` は、パイプラインのビューの
名前と、テーブルの列から計算した列の名前（小文字）。`INFORMATION_SCHEMA` のビューは、中の問い合わせが分からないので「なし」。`ws` は、`WITH` の名前と、その列ごとに、テーブルの列から計算したものかどうか。 -/
def Scan.tableColumns (vs : List (String × Option (List String))) (ws : List (String × Option (List Bool))) : Scan → Option (List ColId)
  | .table h n _ _ =>
    if Core.isVariable n || (n.splitOn ".").contains "INFORMATION_SCHEMA" then none else match vs.lookup (current n) with
    | none => some (h.all.map (·.id))
    | some cs => cs.map fun cs => (h.all.filter fun c => cs.contains c.name.toLower).map (·.id)
  | .withRef h n => (ws.lookup n).join.map fun bs => ((h.all.zip bs).filter (·.2)).map (·.1.id)
  | .withs _ es q => q.tableColumns vs (Scan.entryColumns vs ws es)
  | .join _ _ l r _ _ => match l.tableColumns vs ws, r.tableColumns vs ws with
    | some a, some b => some (a ++ b)
    | _, _ => none
  | .project _ cs i => (i.tableColumns vs ws).map fun is => is ++ (cs.filter (·.2.varies is)).map (·.1.id)
  | .aggregate _ i ks as => (i.tableColumns vs ws).map fun is => (ks.filter (·.2.varies is)).map (·.1.id) ++ (as.filter (·.2.varies is)).map (·.1.id)
  | .filter _ i _ | .orderBy _ i _ | .limit _ i _ _ | .keyed _ i _ | .analytic _ i _ => i.tableColumns vs ws
  | .setOp h "UNION_ALL" is => (Scan.sideColumns vs ws h.all.length is).map fun bs => ((h.all.zip bs).filter (·.2)).map (·.1.id)
  | _ => none
/-- 意味: `UNION ALL` の `n` 個の列のそれぞれが、どの側でも、テーブルの列から計算したものかどうか。テーブルの行でない行を持つ側があれば「なし」。 -/
def Scan.sideColumns (vs : List (String × Option (List String))) (ws : List (String × Option (List Bool))) (n : Nat) : List (Scan × List Col) → Option (List Bool)
  | [] => some (List.replicate n true)
  | (s, cs) :: is => match s.tableColumns vs ws, Scan.sideColumns vs ws n is with
    | some a, some bs => if cs.length = n then some ((cs.zip bs).map fun x => a.contains x.1.id && x.2) else none
    | _, _ => none
def Scan.entryColumns (vs : List (String × Option (List String))) (ws : List (String × Option (List Bool))) : List (String × Scan) → List (String × Option (List Bool))
  | [] => ws
  | (n, s) :: es => Scan.entryColumns vs ((n, (s.tableColumns vs ws).map fun is => s.head.all.map (is.contains ·.id)) :: ws) es
end

/-- 意味: 問い合わせ文の出力する列のうち、テーブルの列から計算したものの名前（小文字）。行がテーブルの行から作られると分からなければ「なし」（`Scan.tableColumns`）。 -/
def Stmt.tableOutput (vs : List (String × Option (List String))) (s : Stmt) : Option (List String) :=
  (s.scan.tableColumns vs []).map fun is => (s.output.filter (is.contains ·.2.id)).map (·.1.toLower)

section

variable (t : String) (keys : Option (List String))

mutual
/-- 意味: 式の中の副問い合わせの、絞り込みと認める条件が上に無い読み取り。どの種類の副問い合わせも、式のどの位置のものも見る。定数のために計算しない引数（`Expr.reached`）だけは、見ない。
`ws` は、`WITH` の名前と、その列と、中の読み取り。 -/
def Expr.openReads (ws : List (String × List Col × List OpenRead)) : Expr → List OpenRead
  | .lit .. | .col .. => []
  | .call f _ as => Expr.reachedOpen ws (Expr.reached f as) as
  | .cast _ a _ | .getField _ a _ => a.openReads ws
  | .makeStruct _ as => Expr.allOpen ws as
  | .withExpr _ vs a _ => Expr.columnsOpen ws vs ++ a.openReads ws
  | .subquery _ _ _ none s => s.openReads ws
  | .subquery _ _ _ (some a) s => a.openReads ws ++ s.openReads ws
/-- 意味: 式の並び `as` のうち、`ms` が計算しうるとするものの中の読み取り。 -/
def Expr.reachedOpen (ws : List (String × List Col × List OpenRead)) : List Bool → List Expr → List OpenRead
  | _, [] => []
  | ms, a :: as => (if ms.headD true then a.openReads ws else []) ++ Expr.reachedOpen ws ms.tail as
def Expr.allOpen (ws : List (String × List Col × List OpenRead)) : List Expr → List OpenRead
  | [] => []
  | a :: as => a.openReads ws ++ Expr.allOpen ws as
def Expr.columnsOpen (ws : List (String × List Col × List OpenRead)) : List (Col × Expr) → List OpenRead
  | [] => []
  | (_, e) :: cs => e.openReads ws ++ Expr.columnsOpen ws cs
def Agg.openReads (ws : List (String × List Col × List OpenRead)) : Agg → List OpenRead
  | .mk _ _ as _ _ _ _ _ => Expr.allOpen ws as
def Agg.allOpen (ws : List (String × List Col × List OpenRead)) : List Agg → List OpenRead
  | [] => []
  | a :: as => a.openReads ws ++ Agg.allOpen ws as
def Agg.columnsOpen (ws : List (String × List Col × List OpenRead)) : List (Col × Agg) → List OpenRead
  | [] => []
  | (_, a) :: cs => a.openReads ws ++ Agg.columnsOpen ws cs
def Win.openReads (ws : List (String × List Col × List OpenRead)) : Win → List OpenRead
  | .mk _ _ as _ _ _ => Expr.allOpen ws as
def WinGroup.winsOpen (ws : List (String × List Col × List OpenRead)) : List (Col × Win) → List OpenRead
  | [] => []
  | (_, w) :: cs => w.openReads ws ++ WinGroup.winsOpen ws cs
def WinGroup.allOpen (ws : List (String × List Col × List OpenRead)) : List WinGroup → List OpenRead
  | [] => []
  | .mk _ _ fs :: gs => WinGroup.winsOpen ws fs ++ WinGroup.allOpen ws gs
def TvfArg.allOpen (ws : List (String × List Col × List OpenRead)) : List TvfArg → List OpenRead
  | [] => []
  | .scalar e :: as => nestedIn (e.openReads ws) ++ TvfArg.allOpen ws as
  | .relation s _ :: as => s.openReads ws ++ TvfArg.allOpen ws as
  | .model .. :: as => TvfArg.allOpen ws as
/-- 意味: 走査の中でテーブルかビュー `t` を読むところのうち、上のどの条件（WHERE、HAVING、ON、QUALIFY）も、名前（小文字）が `keys` の列を、絞り込みと認める形で絞っていないもの。行の列が使われるかどうかは、問わない。
FALSE の `WHERE` の下と、0 行の `LIMIT` の下は見ない。`keys` が「なし」か、`t` にそれらの列が無ければ、どの列が分割の列かもしれないとする。空の並びなら、どの条件も絞らない。 -/
def Scan.openReads (ws : List (String × List Col × List OpenRead)) : Scan → List OpenRead
  | .singleRow _ | .recursiveRef _ => []
  | .table h n _ _ => if n != t then [] else
      let ks := (h.all.filter fun c => keys.any (·.contains c.name.toLower)).map (·.id)
      [⟨if ks.isEmpty && keys != some [] then h.all.map (·.id) else ks⟩]
  | .withRef h n => match ws.lookup n with
    | some (cs, rs) => rs.map (·.renamed cs h.all)
    | none => []
  | .recursive h b st => (Scan.sidesOpen ws h.all b ++ Scan.sidesOpen ws h.all st).map (·.lost)
  | .filter _ i a => if a.isNever && i.direct then [] else OpenRead.under a (i.openReads ws) ++ nestedIn (a.openReads ws)
  | .project h cs i => (i.openReads ws).map (·.through h cs) ++ nestedIn (Expr.columnsOpen ws cs)
  | .aggregate h i ks as => (i.openReads ws).map (·.through h ks) ++
      nestedIn (Expr.columnsOpen ws ks ++ Agg.columnsOpen ws as)
  | .grouping _ i ks as _ _ _ => (i.openReads ws).map (·.lost) ++ nestedIn (Expr.columnsOpen ws ks ++ Agg.columnsOpen ws as)
  | .keyed _ s _ => s.openReads ws
  | .analytic h i gs => (i.openReads ws).map (·.through h []) ++ nestedIn (WinGroup.allOpen ws gs)
  | .orderBy _ i _ => i.openReads ws
  | .limit _ i n _ => if isZeroCount n then [] else (i.openReads ws).map (·.lost)
  | .setOp h _ is => Scan.sidesOpen ws h.all is
  | .join _ k l r none _ => OpenRead.joined k "LEFT" none (l.openReads ws) ++ OpenRead.joined k "RIGHT" none (r.openReads ws)
  | .join _ k l r (some a) _ => OpenRead.joined k "LEFT" (some a) (l.openReads ws) ++ OpenRead.joined k "RIGHT" (some a) (r.openReads ws) ++ nestedIn (a.openReads ws)
  | .array _ none as _ _ none _ => nestedIn (Expr.allOpen ws as)
  | .array _ none as _ _ (some a) _ => nestedIn (Expr.allOpen ws as ++ a.openReads ws)
  | .array h (some i) as _ _ none _ => (i.openReads ws).map (·.through h []) ++ nestedIn (Expr.allOpen ws as)
  | .array h (some i) as _ _ (some a) outer =>
    (if outer then i.openReads ws else OpenRead.under a (i.openReads ws)).map (·.through h []) ++ nestedIn (Expr.allOpen ws as ++ a.openReads ws)
  | .withs _ es q => q.openReads (Scan.entriesOpen ws es)
  | .tvf _ _ _ _ _ as _ _ => (TvfArg.allOpen ws as).map (·.lost)
  | .pivot h i ks as e vs _ => (i.openReads ws).map (·.through h ks) ++ nestedIn (Expr.columnsOpen ws ks ++ Agg.allOpen ws as ++ e.openReads ws ++ Expr.allOpen ws vs)
  | .unpivot h i _ _ ls _ ps _ => (i.openReads ws).map (·.through h ps) ++ nestedIn (Expr.allOpen ws ls ++ Expr.columnsOpen ws ps)
  | .sample h i _ e _ => (i.openReads ws).map (·.through h []) ++ nestedIn (e.openReads ws)
def Scan.sidesOpen (ws : List (String × List Col × List OpenRead)) (to : List Col) : List (Scan × List Col) → List OpenRead
  | [] => []
  | (s, cs) :: is => (s.openReads ws).map (·.renamed cs to) ++ Scan.sidesOpen ws to is
/-- 意味: `WITH` の名前の一覧 `ws` に、`es` の名前と、その中の読み取りのすべてを加えたもの。後に書かれた名前が先に並ぶ。同じ読み取りは、1 度だけ載せる。 -/
def Scan.entriesOpen (ws : List (String × List Col × List OpenRead)) : List (String × Scan) → List (String × List Col × List OpenRead)
  | [] => ws
  | (n, s) :: es => Scan.entriesOpen ((n, s.head.all, (s.openReads ws).eraseDups) :: ws) es
end

/-- 意味: 問い合わせがテーブルかビュー `t` を読むところのうち、絞り込みと認める条件が上に無いもの（`Scan.openReads`）ごとの、分割の列を持つ、出力の列の名前（小文字）。 -/
def Stmt.openColumns (s : Stmt) : List (List String) := (s.scan.openReads t keys []).map fun r => (s.output.filter (r.carried.contains ·.2.id)).map (·.1.toLower)

end

/-- 題名: `WHERE` の直下でテーブルを読む走査が、絞り込みの無いものに挙がらないなら、条件は、FALSE か、分割の列を絞っている

述べていないこと: BigQuery が、その条件を絞り込みと認めること。走査のほかの形。

変数:
* `t` — テーブルの名前
* `p` — 分割の列の名前。例: `d`
* `h` — 条件の後の列
* `g` — テーブルの列
* `a` — 別名
* `is` — 列の位置
* `e` — 条件
* `c` — 分割の列 -/
theorem Scan.openReads_filter {t p : String} {h g : Head} {a : String} {is : List Nat} {e : Expr} (hr : (Scan.filter h (.table g t a is) e).openReads t (some [p.toLower]) [] = [])
    {c : Col} (hc : c ∈ g.all) (hn : c.name.toLower = p.toLower) : e.isNever = true ∨ ∃ v ∈ g.all, v.id ∈ e.prunes ∧ v.name.toLower = p.toLower := by
  have hk : ((g.all.filter fun c => (some [p.toLower]).any (·.contains c.name.toLower)).map (·.id)).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    exact List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_filter.2 ⟨hc, by simp [hn]⟩))
  simp only [Scan.openReads, Scan.direct, Bool.and_true, bne_self_eq_false, Bool.false_eq_true, ite_false, hk, Bool.false_and] at hr
  split at hr
  · exact .inl ‹_›
  · have h1 := (List.append_eq_nil_iff.1 hr).1
    simp only [OpenRead.under, List.filter_cons, List.filter_nil, ite_eq_right_iff, List.cons_ne_nil, imp_false, Bool.not_eq_true', Bool.not_eq_false, Expr.filtering, List.any_eq_true,
      List.contains_iff_mem] at h1
    obtain ⟨k, hk, hm⟩ := h1
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm
    exact .inr ⟨v, (List.mem_filter.1 hv).1, hk, by simpa using (List.mem_filter.1 hv).2⟩

/-- **A read of the table that counts as filtered has the condition above it.**

意味: `WHERE` の直下でテーブル `t` を読む走査が、絞っているとされるなら、その条件が、FALSE か、分割の列を絞っている。 -/
theorem Scan.pruned_filter {t p : String} {h g : Head} {a : String} {is : List Nat} {e : Expr}
    (x : (Scan.filter h (.table g t a is) e).pruned t (some p) [] = true) : e.isNever = true ∨ ∃ c ∈ g.all, c.id ∈ e.prunes ∧ c.name.toLower = p.toLower := by
  simp only [Scan.pruned, Bool.or_eq_true, Bool.and_eq_true] at x
  exact x.imp (·.1) fun x => by simpa using x.1

/-- 意味: `WHERE` の無い走査がテーブル `t` を読むなら、絞っているとはされない。 -/
theorem Scan.pruned_table (t a : String) (key : Option String) (h : Head) (is : List Nat) : (Scan.table h t a is).pruned t key [] = false := by
  simp [Scan.pruned]

/-- 意味: 型の変換が、列だけの式に数えられるのは、TIMESTAMP の列を、`SAFE_CAST` でなく `CAST` で、DATE に変えるときだけである。 -/
theorem Expr.onlyColumn?_cast {ty : Ty} {c : Col} {s : Bool} {i : ColId} (h : (Expr.cast ty (.col c false) s).onlyColumn? = some i) :
    ty = .simple "DATE" ∧ c.type = .simple "TIMESTAMP" ∧ s = false := by
  unfold Expr.onlyColumn? at h
  split at h <;> simp_all [columnCast]

theorem Expr.restricts_every {i : ColId} : ∀ {as : List Expr}, i ∈ Expr.restricts.every as → ∀ a ∈ as, i ∈ a.restricts
  | [], h, _, _ => by simp [Expr.restricts.every] at h
  | [a], h, b, hb => by
    simp only [Expr.restricts.every, List.isEmpty_nil, ite_true] at h
    rw [List.mem_singleton.1 hb]; exact h
  | a :: c :: as, h, b, hb => by
    rw [Expr.restricts.every] at h
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.mem_filter, List.contains_iff_mem] at h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h.1
    · exact Expr.restricts_every h.2 b hb

/-- 意味: `OR` でつないだ条件が、列 `i` を絞るとされるなら、そのどの側も、どの部分でも列 `i` を絞る条件である（`Expr.restricts`）。1 つの側でもほかの列についての条件を含めば、絞るとはされない。 -/
theorem Expr.prunes_or {f : Fn} {ty : Ty} {as : List Expr} {i : ColId} (h : f.name = "GoogleSQL:$or") (hi : i ∈ (Expr.call f ty as).prunes) :
    ∀ a ∈ as, i ∈ a.restricts := by
  simp only [Expr.prunes, Expr.restricts, h] at hi
  exact Expr.restricts_every (by simpa using hi)

-- What was seen to be accepted, and beside each what was refused or not tried.
#guard
  let c (t : String) : Expr := .col ⟨1, "t", "c", .simple t⟩ false
  let call (n : String) (as : List Expr) : Expr := .call ⟨"GoogleSQL:" ++ n, ⟨[], ⟨"", none, 0, none⟩, 0, none⟩, false⟩ (.simple "BOOL") as
  let now := call "current_date" []
  let null := call "$is_null" [c "DATE"]
  let same := call "$equal" [c "DATE", now]
  let less := call "$less" [c "DATE", now]
  let other := call "$equal" [.col ⟨2, "t", "v", .simple "INT64"⟩ false, now]
  [null, call "$not" [null], call "$or" [null, call "$not" [null]], call "$or" [same, same, same], call "$not_equal" [now, c "DATE"], call "$not" [call "$in" [c "DATE", now, now]],
     call "$and" [call "$or" [less, null], other], call "$or" [call "$and" [less, less], same]].all (·.prunes.contains 1) &&
    [call "$or" [same, other], call "$or" [same, call "$and" [less, other]], call "$or" [], call "$not" [same], call "$is_null" [call "date" [c "TIMESTAMP"]],
     call "$is_not_distinct_from" [c "DATE", now]].all (·.prunes == []) &&
    [null, call "$not" [null], call "$or" [null, call "$not" [null]], call "$and" [less, null]].all (·.nullTests.contains 1) &&
    [less, call "$or" [same, same], call "$not_equal" [now, c "DATE"]].all (·.nullTests == [])

end Flowtract.GoogleSql.Tree
