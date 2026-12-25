import Flowtract.GoogleSql.Tree.Plain
import Flowtract.GoogleSql.Tree.Support
import Flowtract.GoogleSql.Tree.Constant
import Flowtract.GoogleSql.Tree.WithExpr

/-!
# Flowtract.GoogleSql.Tree.Forms — which forms of a part of a query are converted

Some parts of a query are read in one form and refused in another (ORDER BY, but not NULLS LAST). A list of the refused forms kept by
hand would not follow the conversion. Here every form is a small tree as the analyzer writes it, and whether it is supported is
**computed by running the conversion on it** (`Form.supported`). What is written by hand is the choice of the forms and their
names: a form that is missing here is said nowhere, and the refusal of the conversion decides.
-/

namespace Flowtract.GoogleSql.Tree

namespace Forms

open Core (SqlType)

def int : Ty := .simple "INT64"
/-- The table `t` with the columns `x`, `y` and `xs`. -/
def x : Col := ⟨1, "t", "x", int⟩
def y : Col := ⟨2, "t", "y", int⟩
def xs : Col := ⟨3, "t", "xs", .array int⟩
def u : Col := ⟨4, "u", "u", int⟩
def new (i : Nat) (t : Ty := int) : Col := ⟨i, "", "c", t⟩
def hd (cs : List Col) (ordered : Bool := false) : Head := ⟨cs, ordered, []⟩
def t : Scan := .table (hd [x, y, xs]) "t" "" [0, 1, 2]
/-- A second table with one column. -/
def other : Scan := .table (hd [u]) "u" "" [0]
def num (k : Int) : Expr := .lit int (.int k) false 0
def yes : Expr := .lit (.simple "BOOL") (.bool true) false 0
def fn (n : String) : Fn := namedFn ("GoogleSQL:" ++ n)

def decls : Decls := ⟨fun
  | "t" => some ⟨["x", "y", "xs"], [.int64, .int64, .array .int64], [some 0, some 1, some 2]⟩
  | "u" => some ⟨["u"], [.int64], [some 0]⟩
  | _ => none, [], [], [], false⟩

/-- `SELECT e FROM t` -/
def select (es : List Expr) : Scan :=
  let cs := es.zipIdx.map fun e => (new (100 + e.2) e.1.type, e.1)
  .project (hd (cs.map (·.1))) cs t

def sorted (is : List OrderItem) : Scan := .orderBy (hd [x, y, xs] true) t is
def by_ (c : Col) (desc : Bool := false) (nulls : String := "ORDER_UNSPECIFIED") : OrderItem := ⟨c, false, desc, nulls⟩
def join (kind : String) (on : Option Expr) : Scan := .join (hd [x, u]) kind t other on false
def setOp (kind : String) : Scan :=
  .setOp (hd [new 9]) kind [(t, [x]), (other, [u])]
/-- `SELECT f(x …) FROM t` -/
def agg (n : String) (a : Col) (r : Ty) (distinct : Bool := false) (nulls : String := "") (order : List OrderItem := [])
    (limit : Option Expr := none) (having : Option String := none) : Scan :=
  .aggregate (hd [new 9 r]) t [] [(new 9 r, .mk (fn n) r (Agg.join [.col a false] (having.map fun k => (k, .col y false)) order) distinct nulls having order limit)]
/-- `SELECT a, GROUPING(a), SUM(b) FROM t GROUP BY …` with the grouping sets `sets` of the keys `a` and `b`. -/
def grouping (sets : List GroupingSet) : Scan :=
  let h := hd [new 9, new 10, new 11, new 12]
  let keys := [(new 9, .col x false), (new 10, .col y false)]
  let sum : List (Col × Agg) := [(new 11, .mk (fn "sum") int [.col x false] false "" none [] none)]
  let calls := [(new 9, new 12)]
  .grouping h t keys sum sets calls (groupingBody h t keys sum sets calls)
/-- `SELECT f(x) OVER (PARTITION BY y ORDER BY x frame) FROM t` -/
def win (n : String) (r : Ty) (frame : Option (String × Bound × Bound)) (distinct : Bool := false) (nulls : String := "") : Scan :=
  .analytic (hd [new 9 r]) t [.mk (some [(y, false)]) (some [by_ x]) [(new 9 r, .mk (fn n) r [.col x false] distinct nulls frame)]]
def double : Ty := .simple "DOUBLE"
/-- `SELECT e, SUM(x) FROM t GROUP BY e` -/
def groupBy (e : Expr) : Scan :=
  readAggregate (hd [new 9 e.type, new 10]) t [(new 9 e.type, e)] [(new 10, .mk (fn "sum") int [.col x false] false "" none [] none)]
/-- A set operation of two inputs of `e` from `t`. -/
def setOf (kind : String) (e : Expr) : Scan :=
  let one (i : Nat) : Scan × List Col := (.project (hd [new i e.type]) [(new i e.type, e)] t, [new i e.type])
  readSetOp (hd [new 9 e.type]) kind [one 20, one 21]
/-- `SELECT * FROM (SELECT e, x, y FROM t) PIVOT(SUM(x) FOR y IN (1))` -/
def pivotBy (e : Expr) : Scan :=
  readPivot (hd [new 9 e.type, new 10]) t [(new 9 e.type, e)] [.mk (fn "sum") int [.col x false] false "" none [] none] (.col y false) [num 1] [(new 10, 0, 0)]
/-- `ROW_NUMBER() OVER (PARTITION BY e ORDER BY x)` -/
def partitionBy (e : Expr) : Scan :=
  readAnalytic (hd [new 9]) (.project (hd [x, new 8 e.type]) [(new 8 e.type, e)] t)
    [.mk (some [(new 8 e.type, false)]) (some [by_ x]) [(new 9, .mk (fn "row_number") int [] false "" none)]]
def bounds (s e : String) (k : Option Expr := none) : Bound × Bound := (.mk s k, .mk e none)
def sub (kind : String) (r : Ty) (i : Option Expr := none) (s : Scan := other) : Expr := .subquery r kind [] i s
def unnest (outer : Bool) (offset : Bool := false) (on : Option Expr := none) : Scan :=
  readArray (hd [x, new 9]) (some t) [.col xs false] [new 9] (if offset then some (new 10) else none) on outer
def record : Ty := .struct [("a", int)]
def string : Ty := .simple "STRING"
def bool : Ty := .simple "BOOL"
def text : Expr := .lit string (.string "a") false 0
/-- A function whose meaning depends on the types of its arguments. -/
def typedFn (n : String) (ts : List Ty) (r : Ty) : Fn := ⟨"GoogleSQL:" ++ n, ⟨ts.map fun t => ⟨"ARG_KIND_EXPR_FIXED", some t, 1, none⟩, ⟨"ARG_KIND_EXPR_FIXED", some r, 1, none⟩, 0, none⟩, false⟩

end Forms

/-- 意味: 問い合わせの部分の、1 つの書き方。`words` は SQL での書き方、`tree` は、その書き方の、解析器の答えの形の小さな例。 -/
structure Form where
  words : String
  tree : Scan

/-- 意味: 変換がこの書き方の例を受け付けること。変換そのものを実行して決める。 -/
def Form.supported (f : Form) : Bool := match (f.tree.plain []).conv Forms.decls [] {} with
  | .ok _ => true
  | .error _ => false

/-- 意味: 書き方の例が、解析器の答えとして整っていること。断られるなら、どの理由も「対応範囲の外」である。 -/
def Form.sound (f : Form) : Bool := (V.reasons ((f.tree.plain []).conv Forms.decls [] {})).all (·.kind = .unsupported)

open Forms in
/-- 意味: 部分のうち、書き方によって受け付けたり断ったりするものの、書き方の一覧。 -/
def forms : List Form :=
  [⟨"UNION ALL", setOp "UNION_ALL"⟩, ⟨"UNION DISTINCT", setOp "UNION_DISTINCT"⟩,
   ⟨"INTERSECT DISTINCT", setOp "INTERSECT_DISTINCT"⟩, ⟨"EXCEPT DISTINCT", setOp "EXCEPT_DISTINCT"⟩,
   ⟨"INNER JOIN", join "INNER" (some yes)⟩, ⟨"CROSS JOIN", join "INNER" none⟩, ⟨"LEFT JOIN", join "LEFT" (some yes)⟩,
   ⟨"RIGHT JOIN", join "RIGHT" (some yes)⟩, ⟨"FULL JOIN", join "FULL" (some yes)⟩,
   ⟨"a subquery in the ON of an INNER JOIN", join "INNER" (some (sub "EXISTS" (.simple "BOOL")))⟩,
   ⟨"a subquery in the ON of an outer JOIN", join "LEFT" (some (sub "EXISTS" (.simple "BOOL")))⟩,
   ⟨"ORDER BY", sorted [by_ x]⟩, ⟨"ORDER BY … DESC", sorted [by_ x true]⟩,
   ⟨"ORDER BY … NULLS LAST, or ORDER BY … DESC NULLS FIRST", sorted [by_ x false "NULLS_LAST"]⟩,
   ⟨"LIMIT", .limit (hd [x]) t (some (num 5)) none⟩,
   ⟨"ORDER BY … LIMIT", .limit (hd [x]) (sorted [by_ x]) (some (num 5)) none⟩,
   ⟨"LIMIT … OFFSET", .limit (hd [x]) t (some (num 5)) (some (num 2))⟩,
   ⟨"a scalar subquery", select [sub "SCALAR" int]⟩, ⟨"EXISTS (SELECT …)", select [sub "EXISTS" (.simple "BOOL")]⟩,
   ⟨"WITH(variable AS …, …)", select [.withExpr int [(new 8, num 1)] (.col (new 8) false) (withBody int [(new 8, num 1)] (.col (new 8) false))]⟩,
   ⟨"= ANY (SELECT …)", select [sub "EQ_ANY" (.simple "BOOL") (some (.col x false))]⟩, ⟨"IN (SELECT …)", select [sub "IN" (.simple "BOOL") (some (.col x false))]⟩,
   ⟨"ARRAY(SELECT …)", select [sub "ARRAY" (.array int)]⟩,
   ⟨"ARRAY(SELECT … ORDER BY …)", select [sub "ARRAY" (.array int) none (.orderBy (hd [u] true) other [by_ u])]⟩,
   ⟨"two subqueries in one SELECT list or condition", select [sub "SCALAR" int, sub "SCALAR" int]⟩,
   ⟨"UNNEST of a column", unnest false⟩, ⟨"UNNEST … WITH OFFSET", unnest false true⟩, ⟨"LEFT JOIN UNNEST", unnest true⟩,
   ⟨"LEFT JOIN UNNEST … ON a condition", unnest true false (some (.call (fn "$is_null") (.simple "BOOL") [.col (new 9) false]))⟩,
   ⟨"UNNEST of several arrays at once", .array (hd [new 9, new 10]) (some t) [.col xs false, .col xs false] [new 9, new 10] none none false⟩,
   ⟨"STRUCT(…) of constants, for example STRUCT(1 AS a)", select [.lit record (.struct [.int 1]) false 0]⟩,
   ⟨"STRUCT(…) of a column", select [.makeStruct record [.col x false]]⟩,
   ⟨"CAST of INT64 to FLOAT64", select [.cast (.simple "DOUBLE") (.col x false) false]⟩,
   ⟨"CAST of a column between other types, for example INT64 to STRING", select [.cast (.simple "STRING") (.col x false) false]⟩,
   ⟨"SAFE_CAST of INT64 to FLOAT64", select [.cast (.simple "DOUBLE") (.col x false) true]⟩,
   ⟨"SAFE_CAST of a column between other types, for example INT64 to STRING", select [.cast (.simple "STRING") (.col x false) true]⟩,
   ⟨"an aggregate with DISTINCT: COUNT", agg "count" x int true⟩,
   ⟨"an aggregate with DISTINCT: SUM", agg "sum" x int true⟩,
   ⟨"ARRAY_AGG", agg "array_agg" x (.array int)⟩, ⟨"ARRAY_AGG(… IGNORE NULLS)", agg "array_agg" x (.array int) false "IGNORE_NULLS"⟩,
   ⟨"ARRAY_AGG(… ORDER BY …)", agg "array_agg" x (.array int) false "" [by_ y]⟩,
   ⟨"ARRAY_AGG(… LIMIT …)", agg "array_agg" x (.array int) false "" [] (some (num 1))⟩,
   ⟨"ANY_VALUE(… HAVING MAX …)", agg "any_value" x int false "" [] none (some "MAX")⟩,
   ⟨"MAX_BY and MIN_BY, which are ANY_VALUE(… HAVING MAX …) and ANY_VALUE(… HAVING MIN …)", agg "any_value" x int false "" [] none (some "MIN")⟩,
   ⟨"CONTAINS_SUBSTR of a value, also of an ARRAY or a STRUCT, without json_scope", select [.call (typedFn "contains_substr" [.array int, string] bool) bool [.col xs false, text]]⟩,
   ⟨"REGEXP_EXTRACT_GROUPS", select [.call (typedFn "regexp_extract_groups" [string, string] (.struct [("", string)])) (.struct [("", string)]) [text, text]]⟩,
   ⟨"an aggregate of FLOAT64 with DISTINCT", .aggregate (hd [new 9 (.simple "DOUBLE")]) t [] [(new 9 (.simple "DOUBLE"),
     .mk (fn "sum") (.simple "DOUBLE") [.cast (.simple "DOUBLE") (.col x false) false] true "" none [] none)]⟩,
   ⟨"GROUP BY or SELECT DISTINCT of FLOAT64", groupBy (.cast double (.col x false) false)⟩,
   ⟨"GROUP BY or SELECT DISTINCT of INTERVAL", groupBy (.lit (.simple "INTERVAL") .null false 0)⟩,
   ⟨"GROUP BY or SELECT DISTINCT of an ARRAY", groupBy (.col xs false)⟩,
   ⟨"GROUP BY or SELECT DISTINCT of an ARRAY of FLOAT64", groupBy (.lit (.array double) .null false 0)⟩,
   ⟨"GROUP BY or SELECT DISTINCT of a STRUCT", groupBy (.makeStruct record [.col x false])⟩,
   ⟨"GROUP BY or SELECT DISTINCT of a STRUCT with a FLOAT64 field", groupBy (.lit (.struct [("a", double)]) .null false 0)⟩,
   ⟨"GROUP BY or SELECT DISTINCT of JSON", groupBy (.lit (.simple "JSON") .null false 0)⟩,
   ⟨"UNION DISTINCT of FLOAT64", setOf "UNION_DISTINCT" (.cast double (.col x false) false)⟩,
   ⟨"INTERSECT DISTINCT of FLOAT64", setOf "INTERSECT_DISTINCT" (.cast double (.col x false) false)⟩,
   ⟨"EXCEPT DISTINCT of FLOAT64", setOf "EXCEPT_DISTINCT" (.cast double (.col x false) false)⟩,
   ⟨"PIVOT with a FLOAT64 column among the grouping columns", pivotBy (.cast double (.col x false) false)⟩,
   ⟨"PARTITION BY of INTERVAL", partitionBy (.lit (.simple "INTERVAL") .null false 0)⟩,
   ⟨"GROUP BY GROUPING SETS (…), with GROUPING(…)", grouping [.set [new 9], .set [new 9, new 10]]⟩,
   ⟨"GROUP BY ROLLUP(…)", grouping [.rollup [[new 9], [new 10]]]⟩, ⟨"GROUP BY CUBE(…)", grouping [.cube [[new 9], [new 10]]]⟩,
   ⟨"LAG and LEAD", win "lag" int none⟩,
   ⟨"an aggregate over the whole partition: SUM(…) OVER (PARTITION BY …)", win "sum" int (some ("ROWS", bounds "UNBOUNDED_PRECEDING" "UNBOUNDED_FOLLOWING"))⟩,
   ⟨"SUM(…) OVER (… ORDER BY … ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW)", win "sum" int (some ("ROWS", bounds "UNBOUNDED_PRECEDING" "CURRENT_ROW"))⟩,
   ⟨"SUM(…) OVER (… ORDER BY …) without a frame, which means RANGE up to the current row", win "sum" int (some ("RANGE", bounds "UNBOUNDED_PRECEDING" "CURRENT_ROW"))⟩,
   ⟨"another aggregate up to the current row, for example COUNT", win "count" int (some ("ROWS", bounds "UNBOUNDED_PRECEDING" "CURRENT_ROW"))⟩,
   ⟨"a frame with an offset (ROWS BETWEEN 1 PRECEDING AND …)", win "sum" int (some ("ROWS", bounds "OFFSET_PRECEDING" "CURRENT_ROW" (some (num 1))))⟩,
   ⟨"a frame with an offset on the value of the ORDER BY (RANGE BETWEEN 1 PRECEDING AND …), for a key of INT64, NUMERIC, BIGNUMERIC or FLOAT64", win "sum" int (some ("RANGE", bounds "OFFSET_PRECEDING" "CURRENT_ROW" (some (num 1))))⟩,
   ⟨"FIRST_VALUE(… IGNORE NULLS) OVER (…)", win "first_value" int (some ("ROWS", bounds "UNBOUNDED_PRECEDING" "CURRENT_ROW")) false "IGNORE_NULLS"⟩]

-- Every example is one the analyzer can write: none is refused because it contradicts itself.
#guard forms.all Form.sound
#guard (forms.map (·.words)).Nodup

/-- 意味: 定数の書き方の例。 -/
def constantForms : List String :=
  ["1", "1.5", "'a'", "TRUE", "NULL", "DATE '2024-01-31'", "CAST('2024-01-31' AS DATE)", "[1, 2]", "TIMESTAMP '2024-01-31 00:00:00+00'",
   "DATETIME '2024-01-31 00:00:00'", "NUMERIC '1.5'", "JSON '{}'", "b'a'", "INTERVAL 1 DAY"]

/-- 意味: 変換の対応する（`yes` が真）または断る（偽）書き方の、SQL での呼び方。 -/
def formWords (yes : Bool) : List String := (forms.filter (·.supported == yes)).map (·.words)

/-- 意味: 定数の書き方の例のうち、文に書く書き方として（`isWritten`）受け付ける（`yes` が真）または断る（偽）もの。 -/
def constantWords (yes : Bool) : List String := constantForms.filter (isWritten false · == yes)

end Flowtract.GoogleSql.Tree
