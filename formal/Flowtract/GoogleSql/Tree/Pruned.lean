import Flowtract.GoogleSql.Tree.Stages
import Flowtract.GoogleSql.Tree.Mentions
import Flowtract.GoogleSql.Tree.Past
import Flowtract.GoogleSql.Tree.Script.Local

/-!
# Flowtract.GoogleSql.Tree.Pruned — does every read of a table filter on its partitioning column

A table can demand a partition filter (`require_partition_filter`). BigQuery then refuses a query that reads it, unless its WHERE has a predicate that
references the partitioning column only (docs: querying-partitioned-tables, "Require a partition filter in queries"; joined by AND, not by OR). Whether a
statement has one is written in the statement, so it is decided here and is no premise.

`Scan.pruned` says yes only for a closed list of forms (`Expr.onlyColumn?`), compared with a value that is fixed before the query runs (`Expr.beforehand`). For another form it says no,
which means that it is not known: the premise stays. Each entry of the lists carries its ground. In more detail:

* **The page**, as it was read on 2026-12-28: the column alone, `DATE_TRUNC` of a DATE and `TIMESTAMP_TRUNC` of a TIMESTAMP, `DATE` and `CAST(c AS DATE)` of a TIMESTAMP. The page names
  more functions of the column than are accepted here (`DATE_ADD`, `DATE_SUB`, `DATE_DIFF`, `DATETIME_DIFF`, `TIMESTAMP_ADD`, `TIMESTAMP_SUB`, `TIMESTAMP_DIFF`, `EXTRACT` of DATE and YEAR, and
  `FORMAT_TIMESTAMP` with three formats). It names them for pruning; that they satisfy a demanded filter was not tried, so for them the premise stays.
* **Observation only** (BigQuery with `require_partition_filter`, 2026-12-26 and 2026-12-27, single statements, no proof): accepted were `DATE(c)` of a DATETIME, `DATE(c, zone)` and
  `CAST(c AS DATE)` of a TIMESTAMP, and as the value `CAST(NULL AS TIMESTAMP)` and `SAFE_CAST('x' AS DATE)`; `TIMESTAMP_TRUNC(c, HOUR)` and
  `DATE_TRUNC(c, MONTH)` with `IN UNNEST([…])` as the condition of `WHEN NOT MATCHED BY SOURCE`;
  `BETWEEN`, a list with `IN` and the constant on the left; `DATE_TRUNC` by WEEK, ISOWEEK, QUARTER and YEAR, `TIMESTAMP_TRUNC` by WEEK, MONTH and YEAR; as the value `DATE_SUB` and `DATE_TRUNC`
  of `CURRENT_DATE()`, `LAST_DAY`, `PARSE_DATE`, `CAST(FORMAT_DATE(…) AS DATE)`, `IF`, `COALESCE`, `GREATEST`, `TIMESTAMP_SECONDS`, `DATE_FROM_UNIX_DATE(DIV(…))` and `STRUCT(… AS x).x`.
  Refused were `CAST(c AS DATE)` and `DATETIME_TRUNC(c, …)` of a DATETIME (by hour, day, month and year), `SAFE_CAST(c AS DATE)` and `SAFE.DATE(c)` of a TIMESTAMP, `RANGE_BUCKET(c, …)` of an INT64, and a
  comparison with `RAND()` or a scalar subquery.
* **Neither**: the other functions that could compute the value (`untriedFns`, `CURRENT_TIMESTAMP` and `INTERVAL` among them) were not tried, so the premise stays for them. Of the two truncations the page
  names the function and no unit; not tried, and accepted on the page alone, are `DATE_TRUNC` by DAY, WEEK with a day and ISOYEAR, and `TIMESTAMP_TRUNC` by MINUTE, DAY, WEEK with a day, ISOWEEK, QUARTER and ISOYEAR.

So `CAST(c AS DATE)` and `DATE(c)` differ for a DATETIME, and the resolved tree tells them apart. A function or a cast of the column with `SAFE` does not count. No other argument counts: a truncation with a time zone, `DATE` of a DATE or of a number.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 引数の値が実行の前に決まっていれば値も決まっている関数のうち、BigQuery がその値との比較を絞り込みと認めるのを確かめたものの、解析器での名前（`GoogleSQL:` を除いたもの）と、その根拠。 -/
def settledFns : Grounded (List String) where
  rule := ["current_date", "date_sub", "date_trunc", "last_day", "parse_date", "format_date", "if", "coalesce", "greatest", "timestamp_seconds", "date_from_unix_date", "div"]
  grounds := [.states "querying-partitioned-tables#use_a_constant_filter_expression", .seen "single statements against a table with require_partition_filter"]

/-- **Not used by any decision.** A value computed by one of these leaves the premise. The statements to try them, one per function, are part V of
`research/googlesql-full/bigquery-d20/partition-filter.sql`; a function moves to `settledFns` with its answer.

意味: 引数の値が実行の前に決まっていれば値も決まっているが、BigQuery がその値との比較を絞り込みと認めるかどうかを確かめていない関数の、解析器での名前と、認めない理由。 -/
def untriedFns : List (Grounded (List String)) :=
  [{ rule := ["current_timestamp", "date", "timestamp", "timestamp_add", "timestamp_sub", "timestamp_trunc", "$interval", "$subtract"]
     grounds := [.conservative "the page shows them in a filter, about pruning; that such a filter satisfies require_partition_filter was not tried"] },
   { rule := ["current_datetime", "datetime", "date_add", "date_diff", "datetime_add", "datetime_sub", "datetime_trunc", "timestamp_millis",
       "timestamp_micros", "parse_datetime", "parse_timestamp", "format_datetime", "format_timestamp", "$extract", "$extract_date",
       "$add", "$multiply", "$unary_minus", "mod", "concat", "$concat_op", "ifnull", "least", "$equal", "$not_equal", "$less",
       "$less_or_equal", "$greater", "$greater_or_equal"]
     grounds := [.conservative "not tried; the page asks for a constant expression and does not list the functions that keep one, and a comparison with RAND() was refused"] }]

/-- BigQuery was seen to refuse a filter that compares with `RAND()` or with a scalar subquery, and to accept constants, variables and the functions of `settledFns`.
Another function than these leaves the premise, so a missing name costs one line of a report.

意味: 引数の値が実行の前に決まっていれば、値も決まっている関数のうち、絞り込みの値に使えると確かめたもの（`settledFns`）の、解析器での名前。現在の日付は、1 つの問い合わせの中で変わらないので入る。 -/
def beforehandFns : List String := settledFns.rule.map ("GoogleSQL:" ++ ·)

#guard untriedFns.all fun x => x.rule.all fun n => !settledFns.rule.contains n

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

/-- 意味: 分割の列 1 つを引数とする関数の形。`fn` は解析器での名前（`GoogleSQL:` を除いたもの）、`type` は列の型、`more` は、列のほかに引数がもう 1 つあること。

例: `TIMESTAMP_TRUNC(c, DAY)` は `⟨"timestamp_trunc", "TIMESTAMP", true⟩`。 -/
structure ColumnForm where
  fn : String
  type : String
  more : Bool
  deriving DecidableEq, Repr

/-- 意味: 分割の列の絞り込みと BigQuery が認める、列の関数の形の一覧と、それぞれの根拠。 -/
def columnForms : List (Grounded ColumnForm) :=
  [{ rule := ⟨"date", "TIMESTAMP", false⟩, grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions"] },
   { rule := ⟨"date", "DATETIME", false⟩, grounds := [.seen "DATE(c) of a DATETIME; CAST(c AS DATE) and DATETIME_TRUNC of one were refused, and the page names none of the three"] },
   { rule := ⟨"date", "TIMESTAMP", true⟩, grounds := [.seen "DATE(c, zone); the page names DATE only without a zone"] },
   { rule := ⟨"date_trunc", "DATE", true⟩
     grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "WEEK, ISOWEEK, MONTH, QUARTER and YEAR; DAY, WEEK with a day and ISOYEAR were not tried"] },
   { rule := ⟨"timestamp_trunc", "TIMESTAMP", true⟩
     grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "HOUR, WEEK, MONTH and YEAR; MINUTE, DAY, WEEK with a day, ISOWEEK, QUARTER and ISOYEAR were not tried"] }]

/-- 意味: 分割の列の型変換のうち、BigQuery が絞り込みと認めるもの（変換の前と後の型）と、その根拠。 -/
def columnCast : Grounded (String × String) where
  rule := ("TIMESTAMP", "DATE")
  grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "CAST(c AS DATE) of a TIMESTAMP; of a DATETIME it was refused, and so was SAFE_CAST"]

/-- 意味: 列 `c` を引数とする関数 `f` が、`columnForms` のどれかの形であること。`SAFE.` の付いた関数は、BigQuery が絞り込みと認めないので、当たらない。 -/
def isColumnForm (f : Fn) (c : Col) (more : Bool) : Bool :=
  !f.safe && columnForms.any fun x => f.name == "GoogleSQL:" ++ x.rule.fn && c.type == .simple x.rule.type && x.rule.more == more

/-- 意味: 列だけの式か、列を `columnForms` の関数か `columnCast` の型変換で変えるだけの式なら、その列の識別番号。関数のもう 1 つの引数は、値が実行の前に決まっているものに限る。
DATETIME の列の `CAST` と、`SAFE_CAST` は、BigQuery が絞り込みと認めないので、入らない。 -/
def Expr.onlyColumn? : Expr → Option ColId
  | .col c false => some c.id
  | .cast t (.col c false) false => if c.type == .simple columnCast.rule.1 && t == .simple columnCast.rule.2 then some c.id else none
  | .call f _ [.col c false] => if isColumnForm f c false then some c.id else none
  | .call f _ [.col c false, a] => if isColumnForm f c true && a.beforehand then some c.id else none
  | _ => none

/-- 意味: 列と値の比べ方のうち、BigQuery が絞り込みと認めるものの、解析器での名前（`GoogleSQL:` を除いたもの）と、その根拠。 -/
def comparisons : Grounded (List String) where
  rule := ["$equal", "$less", "$less_or_equal", "$greater", "$greater_or_equal", "$between", "$in"]
  grounds := [.states "querying-partitioned-tables#isolate_the_partitioning_column_or_use_supported_functions", .seen "BETWEEN, a list with IN, and the constant on the left"]

/-- 意味: 条件が絞る列の識別番号。`AND` でつないだ条件のうち、1 つの列だけを、実行の前に決まっている値（`Expr.beforehand`）と比べるものの、その列。 -/
def Expr.prunes : Expr → List ColId
  | .call f _ as =>
    if f.name = "GoogleSQL:$and" then every as
    else if comparisons.rule.any (fun n => f.name == "GoogleSQL:" ++ n) then
      match as with
      | [a, b] => if b.beforehand then a.onlyColumn?.toList else if a.beforehand then b.onlyColumn?.toList else []
      | a :: bs => if bs.all (·.beforehand) then a.onlyColumn?.toList else []
      | [] => []
    else []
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

section

variable (t : String) (key : Option String)

mutual
/-- 意味: 式の中の副問い合わせが読む走査のうち、テーブル `t` のものが、どれも `Scan.pruned` であること。 -/
def Expr.pruned : Expr → Bool
  | .lit .. | .col .. => true
  | .call _ _ as | .makeStruct _ as => Expr.allPruned as
  | .cast _ a _ | .getField _ a _ => a.pruned
  | .withExpr _ vs a b => Expr.columnsPruned vs && a.pruned && b.pruned
  | .subquery _ _ _ none s => s.pruned []
  | .subquery _ _ _ (some a) s => a.pruned && s.pruned []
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
識別番号。条件は、列を選ぶだけの射影（`(SELECT * FROM t) WHERE d = …` を BigQuery が受け付けることを、2026-12-26 に 1 度観察した）と、変数の値を足すだけの射影と、内部結合と、外部結合の行を残すほうの側と、`UNNEST` との結合を通り抜けるが、副問い合わせ、集約などは通り抜けない。 -/
def Scan.pruned : List ColId → Scan → Bool
  | _, .singleRow _ | _, .withRef .. | _, .recursiveRef _ => true
  | _, .recursive _ b st => Scan.sidesPruned b && Scan.sidesPruned st
  | cs, .table h n _ _ => n != t || h.all.any fun c => c.id ∈ cs && some c.name.toLower == key.map (·.toLower)
  | cs, .filter _ i a => i.pruned (a.prunes ++ cs) && a.pruned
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
  | _, .orderBy _ i _ | _, .limit _ i _ _ => i.pruned []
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

/-- 意味: ノードの処理の、どの場合に実行するどの文の走査についても、`p` が成り立つこと。 -/
def Stage.allScans (p : Scan → Bool) : Stage → Bool
  | .single _ s | .cached s => p s.scan
  | .script s _ => s.all (p ·.stmt.scan)
  | .update c u r => (everyCase c u r).all (p ·.stmt.scan)

/-- 意味: ノードの処理の、どの文でも、テーブル `t` を読むところが、列 `key` を絞っていること。 -/
def Stage.pruned (s : Stage) : Bool := s.allScans (·.pruned t key [])

/-- BigQuery accepts COPY and CLONE of a table that demands a filter (observed 2026-12-26).

意味: ノードの処理がテーブル `t` を読むところが、どれも、`COPY` か `CLONE` の元の読み取りであること。`t` を読まなければ成り立つ。 -/
def Stage.onlyCopies (s : Stage) : Bool := s.allScans fun x => x.isCopy || !x.mentions.contains t

end

/-! ## Reads that certainly have no filter

Between the two lies what is not known: `Scan.pruned` says that a read has the filter, `Scan.openReads` that BigQuery refuses the read. What BigQuery was seen to do
(2026-12-26, a finite number of statements): it refuses a read under no condition, under `TRUE`, or under a condition on another column only, also inside a scalar
subquery; it accepts a read whose rows nothing uses, one under `LIMIT 0`, and one under a condition anywhere above that concerns the partitioning column in some way. So a
read counts here only where something of it is used, and where no condition above it mentions a column that is computed from the partitioning column. -/

/-- 意味: 絞り込みの無い、テーブルの読み取り 1 つ。`nested` は、式の中の副問い合わせの読み取りであること。`whole` は、間に列を選ぶ段も集約も結合も無いので、上の段が列を使わなくても、行を
使うこと。`shown` は、その読み取りを使う列。`carried` は、分割の列から計算した列。どちらも、いまの段の列の識別番号である。 -/
structure OpenRead where
  nested : Bool
  whole : Bool
  shown : List ColId
  carried : List ColId
  deriving DecidableEq, Repr

/-- 意味: TRUE か FALSE か NULL の定数であること。 -/
def Expr.isTruthLit : Expr → Bool
  | .lit _ (.bool _) .. | .lit _ .null .. => true
  | _ => false

/-- 意味: 行数の指定が、0 であること。 -/
def isZeroCount : Option Expr → Bool
  | some (.lit _ (.int i) ..) => i == 0
  | _ => false

/-- 意味: 条件が、列 `cs` のどれにも関わらず、定数だけでも決まらないこと。`AND` でつないだ条件では、そのどれもがそうであること。TRUE もそうである。FALSE や `1 = 0` では、BigQuery が
テーブルを読まないかもしれないので、そうでないとする。 -/
def Expr.idle (cs : List ColId) : Expr → Bool
  | .lit _ (.bool b) .. => b
  | .call f ty as => if f.name = "GoogleSQL:$and" then every as else
      !as.any (·.isTruthLit) && !(Expr.call f ty as).reads.isEmpty && (Expr.call f ty as).reads.all (!cs.contains ·)
  | e => !e.reads.isEmpty && e.reads.all (!cs.contains ·)
where
  every : List Expr → Bool
    | [] => true
    | a :: as => a.idle cs && every as

/-- 意味: 列を計算する段の後の、読み取り。`fs` は、計算する列と、そのもとになる列の組。`h` は、段の後の列。どの列も使わない読み取りは、除く。 -/
def OpenRead.through (h : Head) (fs : List (ColId × List ColId)) (r : OpenRead) : Option OpenRead :=
  let ids := h.all.map (·.id)
  let follow (cs : List ColId) := ids.filter fun i => cs.contains i || fs.any fun f => f.1 == i && f.2.any cs.contains
  let shown := if r.whole then ids else follow r.shown
  if shown.isEmpty then none else some { r with whole := false, shown, carried := follow r.carried }

/-- 意味: 条件 `a` の後の、読み取り。条件が分割の列に関わりうるなら、除く。条件が使う読み取りは、残る行のどの列にも使われる。 -/
def OpenRead.under (h : Head) (a : Expr) (r : OpenRead) : Option OpenRead :=
  if !r.nested && !a.idle r.carried then none else
    some (if a.reads.any r.shown.contains then { r with shown := h.all.map (·.id) } else r)

/-- 意味: 列の並び `from` を、同じ位置の `to` に置き換えた、読み取り。どの列も使わないか、数が違えば「なし」。 -/
def OpenRead.renamed (from_ to : List Col) (r : OpenRead) : Option OpenRead :=
  let move (cs : List ColId) := ((from_.zip to).filter (cs.contains ·.1.id)).map (·.2.id)
  if from_.length != to.length || (move r.shown).isEmpty then none else some { r with whole := false, shown := move r.shown, carried := move r.carried }

/-- 意味: 式の中の副問い合わせの読み取り `rs` を、列 `is` が使う読み取りにしたもの。 -/
def nestedIn (is : List ColId) (rs : List OpenRead) : List OpenRead := if rs.isEmpty then [] else [⟨true, false, is, []⟩]

/-- 意味: 窓関数の組が計算する列と、そのもとになる列。 -/
def WinGroup.sources : WinGroup → List (ColId × List ColId)
  | .mk ps os fs => fs.map fun f => (f.1.id, (ps.getD []).map (·.1.id) ++ (os.getD []).map (·.col.id) ++ match f.2 with | .mk _ _ as _ _ _ => Expr.readsAll as)

/-- 意味: 集約が使う列。 -/
def Agg.reads : Agg → List ColId
  | .mk _ _ as _ _ _ os _ => Expr.readsAll as ++ os.map (·.col.id)

/-- 意味: NULL でない定数であること。 -/
def Expr.fixed : Expr → Bool
  | .lit _ .null .. => false
  | .lit .. => true
  | _ => false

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

variable (t : String) (key : Option String)

mutual
/-- 意味: 式の中の、外側の列を使わない副問い合わせ（値を 1 つ返すもの）の、絞り込みの無い読み取り。計算しないかもしれない、定数の条件を持つ関数の中は見ない。`ws` は、`WITH` の名前と、その列と、中の読み取り。 -/
def Expr.openReads (ws : List (String × List Col × List OpenRead)) : Expr → List OpenRead
  | .call _ _ as => if as.any (·.isTruthLit) then [] else Expr.allOpen ws as
  | .cast _ a _ => a.openReads ws
  | .subquery _ kind [] none s => if kind == "SCALAR" then s.openReads ws else []
  | _ => []
def Expr.allOpen (ws : List (String × List Col × List OpenRead)) : List Expr → List OpenRead
  | [] => []
  | a :: as => a.openReads ws ++ Expr.allOpen ws as
def Expr.columnsOpen (ws : List (String × List Col × List OpenRead)) : List (Col × Expr) → List OpenRead
  | [] => []
  | (c, e) :: cs => nestedIn [c.id] (e.openReads ws) ++ Expr.columnsOpen ws cs
/-- 意味: 走査の中でテーブル `t` を読むところのうち、その行か、そこから計算した列が使われ、上のどの条件（WHERE、HAVING、ON、QUALIFY）も、`t` の列 `key` に関わらないもの。文書も観察も扱いを述べない
処理の中と、0 行の LIMIT の下は見ない。`WITH` の中の読み取りは、種類ごとに 1 つだけを伝える。 -/
def Scan.openReads (ws : List (String × List Col × List OpenRead)) : Scan → List OpenRead
  | .table h n _ _ => if n != t then [] else
      let ks := (h.all.filter fun c => some c.name.toLower == key.map (·.toLower)).map (·.id)
      [⟨false, true, h.all.map (·.id), if ks.isEmpty then h.all.map (·.id) else ks⟩]
  | .withRef h n => match ws.lookup n with
    | some (cs, rs) => rs.filterMap (·.renamed cs h.all)
    | none => []
  | .filter h i a => (i.openReads ws).filterMap (·.under h a) ++ nestedIn (h.all.map (·.id)) (a.openReads ws)
  | .project h cs i => (i.openReads ws ++ Expr.columnsOpen ws cs).filterMap (·.through h (cs.map fun c => (c.1.id, c.2.reads)))
  | .aggregate h i ks as => ((i.openReads ws).filterMap (·.through h (ks.map (fun c => (c.1.id, c.2.reads)) ++ as.map fun c => (c.1.id, c.2.reads))))
  | .analytic h i gs => (i.openReads ws).map fun r =>
      let fs := gs.flatMap (·.sources)
      let more (cs : List ColId) := cs ++ (fs.filter (·.2.any cs.contains)).map (·.1)
      { r with shown := if r.whole then h.all.map (·.id) else more r.shown, carried := more r.carried }
  | .orderBy _ i _ => i.openReads ws
  | .limit _ i n _ => if isZeroCount n then [] else i.openReads ws
  | .setOp h _ is => Scan.sidesOpen ws h.all is
  | .join h k l r on _ =>
    let rs := (l.openReads ws ++ r.openReads ws).map ({ · with whole := false })
    match on with
    | none => rs
    | some a => if k == "INNER" then rs.filterMap (·.under h a) else rs.filter fun x => x.nested || a.idle x.carried
  | .array _ (some i) as es _ on _ =>
    let rs := (i.openReads ws).map fun r =>
      let more (cs : List ColId) := if (Expr.readsAll as).any cs.contains then cs ++ es.map (·.id) else cs
      { r with whole := false, shown := more r.shown, carried := more r.carried }
    match on with
    | none => rs
    | some a => rs.filter fun x => x.nested || a.idle x.carried
  | .withs _ es q => q.openReads (Scan.entriesOpen ws es)
  | _ => []
def Scan.sidesOpen (ws : List (String × List Col × List OpenRead)) (to : List Col) : List (Scan × List Col) → List OpenRead
  | [] => []
  | (s, cs) :: is => (s.openReads ws).filterMap (·.renamed cs to) ++ Scan.sidesOpen ws to is
/-- 意味: `WITH` の名前の一覧 `ws` に、`es` の名前と、その中の読み取りを加えたもの。後に書かれた名前が先に並ぶ。 -/
def Scan.entriesOpen (ws : List (String × List Col × List OpenRead)) : List (String × Scan) → List (String × List Col × List OpenRead)
  | [] => ws
  | (n, s) :: es =>
    let rs := s.openReads ws
    Scan.entriesOpen ((n, s.head.all, (rs.find? (·.nested)).toList ++ (rs.find? (!·.nested)).toList) :: ws) es
end

/-- 意味: ノードの処理の、条件なしでどの実行でも送られる文のうち、名前 `t` のテーブルを、列 `key` で絞らずに読むと分かるものがあること。`own` なら、テーブルはノード自身のもので、式の中の副問い合わせだけを見る。
更新の文を問い合わせに変えたものは、自分のテーブルを、文に書かれていないところでも読むからである。ビューは、絞り込みを読み手に任せられるので、見ない。`COPY` と `CLONE` の元の読み取りも、
BigQuery が絞り込みなしで受け付けるので（2026-12-26 に観察した）、見ない。 -/
def Stage.readsOpen (own : Bool) (x : Stage) : Bool :=
  let statement (n : Node) := !n.isView && n.gate.isNone && !n.stmt.scan.isCopy && (n.stmt.scan.openReads t key []).any fun r => r.nested || !own
  match x with
  | .single true _ | .cached _ => false
  | .single false s => statement ⟨"", false, s, none⟩
  | .script s _ => s.any statement
  | .update c u r => (everyCase c u r).any statement

end

theorem OpenRead.under_idle {h : Head} {a : Expr} {r x : OpenRead} (hu : r.under h a = some x) (hn : r.nested = false) : a.idle r.carried = true := by
  unfold OpenRead.under at hu
  cases hi : a.idle r.carried with
  | true => rfl
  | false => simp [hn, hi] at hu

/-- 意味: `WHERE` の直下でテーブルを読む走査に、絞り込みが無いとされるなら、条件は、テーブルのどの分割の列にも関わらない。 -/
theorem Scan.openReads_filter {t p : String} {h g : Head} {a : String} {is : List Nat} {e : Expr} {r : OpenRead}
    (hr : r ∈ (Scan.filter h (.table g t a is) e).openReads t (some p) []) (hn : r.nested = false) :
    ∃ cs : List ColId, e.idle cs = true ∧ ∀ c ∈ g.all, c.name.toLower = p.toLower → c.id ∈ cs := by
  simp only [Scan.openReads, bne_self_eq_false, Bool.false_eq_true, ite_false, List.filterMap_cons, List.filterMap_nil, List.mem_append] at hr
  rcases hr with hr | hr
  · refine ⟨if ((g.all.filter fun c => some c.name.toLower == (some p).map (·.toLower)).map (·.id)).isEmpty then g.all.map (·.id)
      else (g.all.filter fun c => some c.name.toLower == (some p).map (·.toLower)).map (·.id), ?_, ?_⟩
    rotate_left
    · intro c hc he
      have : c.id ∈ (g.all.filter fun c => some c.name.toLower == (some p).map (·.toLower)).map (·.id) :=
        List.mem_map_of_mem (List.mem_filter.2 ⟨hc, by simp [he]⟩)
      split
      · rename_i hk; rw [List.isEmpty_iff.1 hk] at this; cases this
      · exact this
    · split at hr
      · cases hr
      · rename_i hu; exact OpenRead.under_idle hu rfl
  · unfold nestedIn at hr
    split at hr
    · cases hr
    · rw [List.mem_singleton.1 hr] at hn; cases hn

/-- **A read of the table that counts as filtered has the condition above it.**

意味: `WHERE` の直下でテーブル `t` を読む走査が、絞っているとされるなら、その条件が、分割の列を絞っている。 -/
theorem Scan.pruned_filter {t p : String} {h g : Head} {a : String} {is : List Nat} {e : Expr}
    (x : (Scan.filter h (.table g t a is) e).pruned t (some p) [] = true) : ∃ c ∈ g.all, c.id ∈ e.prunes ∧ c.name.toLower = p.toLower := by
  simp only [Scan.pruned, Bool.and_eq_true] at x
  simpa using x.1

/-- 意味: `WHERE` の無い走査がテーブル `t` を読むなら、絞っているとはされない。 -/
theorem Scan.pruned_table (t a : String) (key : Option String) (h : Head) (is : List Nat) : (Scan.table h t a is).pruned t key [] = false := by
  simp [Scan.pruned]

/-- 意味: 型の変換が、列だけの式に数えられるのは、TIMESTAMP の列を、`SAFE_CAST` でなく `CAST` で、DATE に変えるときだけである。 -/
theorem Expr.onlyColumn?_cast {ty : Ty} {c : Col} {s : Bool} {i : ColId} (h : (Expr.cast ty (.col c false) s).onlyColumn? = some i) :
    ty = .simple "DATE" ∧ c.type = .simple "TIMESTAMP" ∧ s = false := by
  unfold Expr.onlyColumn? at h
  split at h <;> simp_all [columnCast]

/-- 意味: `OR` でつないだ条件は、どの列も絞らない。 -/
theorem Expr.prunes_or (f : Fn) (ty : Ty) (as : List Expr) (h : f.name = "GoogleSQL:$or") : (Expr.call f ty as).prunes = [] := by
  simp [Expr.prunes, comparisons, h]

end Flowtract.GoogleSql.Tree
