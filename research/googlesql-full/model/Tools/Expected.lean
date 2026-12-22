import GModel.Laws

/-!
Queries for a comparison with BigQuery, and the outcomes the model permits for them.

    expected <out dir>     writes NN_name.sql and expected.json

The inline data of a statement is printed from the same Lean value that the model reads, so
the two cannot differ. That the SQL text of a query and its `Rel` say the same is written by
hand. The permitted results are collected over all permutations of the input of an
order-dependent operator (`oracle`); every query has at most one such operator.
-/

open GModel

namespace Expected

/-- The `k`-th permutation. -/
def nth : Nat → List Row → List Row
  | _, [] => []
  | k, x :: xs =>
    let ys := nth (k / (xs.length + 1)) xs
    let i := k % (xs.length + 1)
    ys.take i ++ x :: ys.drop i

theorem nth_perm : ∀ k l, (nth k l).Perm l
  | _, [] => .refl _
  | k, x :: xs => by
    refine (List.perm_middle).trans (.cons x ?_)
    rw [List.take_append_drop]
    exact nth_perm _ xs

def oracle (k : Nat) : Choice where
  order := fun _ l => nth k l
  perm := fun _ l => nth_perm k l
  -- even numbers: the same values at every place; odd: a value per place
  fresh := fun p n => .int (if k % 2 = 0 then n else n + 100 * p.foldl (fun a b => 7 * a + b + 1) 0 : Nat)
  -- the dropped rows that are aggregated: all of them, none, or the first ones
  late := fun _ l => l.take (l.length - k / 24)
  late_sub := fun _ _ => List.take_sublist _ _

structure Tab where
  name : String
  cols : List (String × Ty)
  rows : List Row

structure Case where
  name : String
  tabs : List Tab
  sql : String
  /-- `none`: the model does not cover the query; the answer is only recorded. -/
  rel : Option Rel
  note : String := ""

partial def tyText : Ty → String
  | .bool => "BOOL" | .int64 => "INT64" | .string => "STRING" | .date => "DATE"
  | .array t => s!"ARRAY<{tyText t}>"
  | .struct fs => "STRUCT<" ++ ", ".intercalate (fs.map fun (n, t) => s!"{n} {tyText t}") ++ ">"

def pad (n : Nat) (s : String) : String := String.ofList (List.replicate (n - s.length) '0') ++ s

def dateText (d : Int) : String :=
  let (y, m, d) := civil d
  pad 4 (toString y) ++ "-" ++ pad 2 (toString m) ++ "-" ++ pad 2 (toString d)

partial def valText : Val → String
  | .null => "NULL" | .bool b => if b then "TRUE" else "FALSE" | .int i => toString i
  | .str s => "'" ++ s ++ "'" | .date d => s!"DATE '{dateText d}'"
  | .arr xs | .struct xs => "[" ++ ", ".intercalate (xs.map valText) ++ "]"

partial def valJson : Val → String
  | .null => "null" | .bool b => toString b | .int i => s!"\"{i}\"" | .str s => s!"\"{s}\""
  | .date d => s!"\"{dateText d}\"" | .arr xs | .struct xs => "[" ++ ", ".intercalate (xs.map valJson) ++ "]"

def tabText (t : Tab) : String :=
  let ty := tyText (.struct t.cols)
  let rows := t.rows.map fun r => s!"{ty}(" ++ ", ".intercalate (r.map valText) ++ ")"
  s!"{t.name} AS (SELECT * FROM UNNEST(ARRAY<{ty}>[" ++ ",\n    ".intercalate rows ++ "]))"

def Case.text (c : Case) : String :=
  (if c.tabs.isEmpty then "" else "WITH " ++ ",\n  ".intercalate (c.tabs.map tabText) ++ "\n") ++ c.sql ++ "\n"

def Case.db (c : Case) : Database := fun n => (c.tabs.find? (·.name == n)).map (·.rows)

def world : World := ⟨20000, fun _ _ => .error .raised⟩

/-- One representative per multiset. -/
def canon (t : Table) : Table := sortBy (fun a b => keysLe (a.map fun _ => ⟨false⟩) (a.map skey) (b.map skey)) t
where skey (v : Val) : Val := match v with
  | .arr xs => .str (toString (xs.map valJson))
  | v => v

def Case.json (c : Case) : String :=
  let head := s!"  \{\"name\": \"{c.name}\", "
  match c.rel with
  | none => head ++ s!"\"modelled\": false, \"note\": \"{c.note}\"}"
  | some q =>
    let ds := (List.range 96).map fun k => q.run world (oracle k) c.db
    let oks := ((ds.filter (·.ok)).map fun d => canon d.rows).eraseDups
    let err := ds.any fun d => !d.errs.isEmpty
    let kinds := (ds.flatMap (·.errs)).eraseDups.map fun e => s!"\"{((repr e).pretty.splitOn ".").getLastD ""}\""
    let tab := fun t : Table => "[" ++ ", ".intercalate (t.map fun r => "[" ++ ", ".intercalate (r.map valJson) ++ "]") ++ "]"
    head ++ s!"\"modelled\": true, \"error\": {err}, \"errorKinds\": [{", ".intercalate kinds}], \"results\": [" ++
      ", ".intercalate (oks.map tab) ++ s!"], \"note\": \"{c.note}\"}"

/-! ## The cases -/

abbrev E := Expr
def c (i : Nat) : E := .col i
def n (i : Int) : E := .lit (.int i)
def f1 (f : Fn) (a : E) : E := .call f [a]
def f2 (f : Fn) (a b : E) : E := .call f [a, b]
def ne (a b : E) : E := f1 .not (f2 .eq a b)
def asc : Dir := ⟨false⟩
def desc : Dir := ⟨true⟩
def i (x : Int) : Val := .int x
def s (x : String) : Val := .str x

def tKV (rows : List Row) : Tab := ⟨"t", [("k", .int64), ("v", .int64)], rows⟩
def tX (rows : List Row) : Tab := ⟨"t", [("x", .int64)], rows⟩
def left : Tab := ⟨"a", [("k", .int64), ("p", .int64)], [[i 1, i 10], [i 1, i 11], [i 2, i 20], [.null, i 30]]⟩
def right : Tab := ⟨"b", [("k", .int64), ("q", .int64)], [[i 1, i 100], [i 1, i 100], [i 3, i 300], [.null, i 400]]⟩
def groups : Tab := tKV [[i 1, i 5], [.null, i 7], [i 1, .null], [.null, i 8], [i 2, .null]]
def zero : Tab := ⟨"t", [("a", .int64), ("b", .int64)], [[i 10, i 2], [i 10, i 0], [i 7, .null]]⟩
def tags : Tab := ⟨"t", [("id", .int64), ("tags", .array .string)],
  [[i 1, .arr [s "a", s "b", s "a"]], [i 2, .arr []], [i 3, .null]]⟩
def div := f2 .div

def yes : E := .lit (.bool true)
def on : E := f2 .eq (c 0) (c 2)

def pPos : E := f2 .lt (n 0) (c 1)
/-- The second branch of `IF(q, _, subquery)`. -/
def notChosen (q : E) : E := .ite q (.lit (.bool false)) yes
def manyB : Rel := .project [c 3] (.filter (f2 .eq (c 2) (c 0)) (.table "b"))
/-- `SELECT u FROM a` with `a` a WITH entry, inlined at each reference. The columns of the
enclosing row come first, so the column of the entry is the last one. -/
def uuid : Rel := .volatile (.values [[]])

def cases : List Case := [
  -- joins
  ⟨"inner_join", [left, right], "SELECT a.k, a.p, b.k AS bk, b.q FROM a JOIN b ON a.k = b.k",
    some (.join .inner 2 2 on (.table "a") (.table "b")), "duplicate keys multiply, NULL keys match nothing"⟩,
  ⟨"left_join", [left, right], "SELECT a.k, a.p, b.k AS bk, b.q FROM a LEFT JOIN b ON a.k = b.k",
    some (.join .left 2 2 on (.table "a") (.table "b")), ""⟩,
  ⟨"full_join", [left, right], "SELECT a.k, a.p, b.k AS bk, b.q FROM a FULL JOIN b ON a.k = b.k",
    some (.join .full 2 2 on (.table "a") (.table "b")), ""⟩,
  ⟨"left_join_on_filter", [left, right], "SELECT a.k, a.p, b.q FROM a LEFT JOIN b ON a.k = b.k AND a.p < 11",
    some (.project [c 0, c 1, c 3] (.join .left 2 2 (.and on (f2 .lt (c 1) (n 11))) (.table "a") (.table "b"))),
    "a condition on the left table in ON keeps the left rows"⟩,
  ⟨"left_join_where", [left, right], "SELECT a.k, a.p, b.q FROM a LEFT JOIN b ON a.k = b.k WHERE b.q IS NULL",
    some (.project [c 0, c 1, c 3] (.filter (f1 .isNull (c 3)) (.join .left 2 2 on (.table "a") (.table "b")))), "anti join"⟩,
  ⟨"join_on_error_elsewhere", [⟨"a", [("k", .int64)], [[i 1]]⟩, ⟨"b", [("k", .int64), ("v", .int64)], [[i 1, i 2], [i 2, i 0]]⟩],
    "SELECT a.k, b.v FROM a JOIN b ON a.k = b.k AND DIV(10, b.v) > 1",
    some (.project [c 0, c 2] (.join .inner 1 2 (.and (f2 .eq (c 0) (c 1)) (f2 .lt (n 1) (div (n 10) (c 2)))) (.table "a") (.table "b"))),
    "the division fails on a pair that the key comparison excludes"⟩,
  -- aggregation
  ⟨"group_by_null_key", [groups], "SELECT k, SUM(v) AS s, COUNT(*) AS n, COUNT(v) AS m FROM t GROUP BY k",
    some (.agg [c 0] [.sum (c 1), .countStar, .count (c 1)] (.table "t")), "NULL is one group; SUM without values is NULL"⟩,
  ⟨"min_max_null", [groups], "SELECT k, MIN(v) AS a, MAX(v) AS b FROM t GROUP BY k",
    some (.agg [c 0] [.min (c 1), .max (c 1)] (.table "t")), ""⟩,
  ⟨"aggregate_empty", [tKV []], "SELECT SUM(v) AS s, COUNT(*) AS n, MIN(v) AS a, ARRAY_LENGTH(ARRAY_AGG(v)) AS l FROM t",
    some (.project [c 0, c 1, c 2, f1 .arrayLength (c 3)] (.agg [] [.sum (c 1), .countStar, .min (c 1), .arrayAgg (c 1)] (.table "t"))), "one row"⟩,
  ⟨"group_by_empty", [tKV []], "SELECT k, COUNT(*) AS n FROM t GROUP BY k", some (.agg [c 0] [.countStar] (.table "t")), "no row"⟩,
  ⟨"sum_overflow_between", [tX [[i int64Max], [i 1], [i (-1)]]], "SELECT SUM(x) AS s FROM t",
    some (.agg [] [.sum (c 0)] (.table "t")), "the total fits, a partial sum does not"⟩,
  ⟨"sum_overflow_total", [tX [[i int64Max], [i 1]]], "SELECT SUM(x) AS s FROM t", some (.agg [] [.sum (c 0)] (.table "t")), ""⟩,
  ⟨"having_error_group", [groups], "SELECT k, COUNT(v) AS n FROM t GROUP BY k HAVING COUNT(v) != 0 AND DIV(4, COUNT(v)) > 1",
    some (.filter (.and (ne (c 1) (n 0)) (f2 .lt (n 1) (div (n 4) (c 1)))) (.agg [c 0] [.count (c 1)] (.table "t"))), ""⟩,
  ⟨"any_value", [tKV [[i 1, i 5], [i 1, i 6], [i 1, .null]]], "SELECT k, ANY_VALUE(v) AS v FROM t GROUP BY k",
    some (.agg [c 0] [.anyValue (c 1)] (.table "t")), ""⟩,
  ⟨"array_agg_order", [tKV [[i 1, i 5], [i 1, i 6], [i 1, i 7]]], "SELECT k, ARRAY_AGG(v) AS vs FROM t GROUP BY k",
    some (.agg [c 0] [.arrayAgg (c 1)] (.table "t")), "every order is permitted"⟩,
  ⟨"array_agg_keeps_null", [tKV [[i 1, i 5], [i 1, .null]]], "SELECT k, ARRAY_LENGTH(ARRAY_AGG(v)) AS l FROM t GROUP BY k",
    some (.project [c 0, f1 .arrayLength (c 1)] (.agg [c 0] [.arrayAgg (c 1)] (.table "t"))), ""⟩,
  ⟨"array_agg_null_output", [tKV [[i 1, i 5], [i 1, .null]]], "SELECT k, ARRAY_AGG(v) AS vs FROM t GROUP BY k",
    none, "a NULL element in an array of the result; the model has no rule for the output of a statement"⟩,
  -- conditional expressions and errors
  ⟨"if_unselected_error", [zero], "SELECT a, IF(b = 0, 0, DIV(a, b)) AS r FROM t",
    some (.project [c 0, .ite (f2 .eq (c 1) (n 0)) (n 0) (div (c 0) (c 1))] (.table "t")), "no error permitted"⟩,
  ⟨"case_unselected_error", [zero], "SELECT a, CASE WHEN b IS NULL THEN -1 WHEN b = 0 THEN 0 ELSE DIV(a, b) END AS r FROM t",
    some (.project [c 0, .ite (f1 .isNull (c 1)) (n (-1)) (.ite (f2 .eq (c 1) (n 0)) (n 0) (div (c 0) (c 1)))] (.table "t")), "no error permitted"⟩,
  ⟨"coalesce_unselected_error", [zero], "SELECT COALESCE(a, DIV(1, b)) AS r FROM t",
    some (.project [.ifNull (c 0) (div (n 1) (c 1))] (.table "t")), "no error permitted"⟩,
  ⟨"if_selected_error", [zero], "SELECT a, IF(b = 0, DIV(a, b), 0) AS r FROM t",
    some (.project [c 0, .ite (f2 .eq (c 1) (n 0)) (div (c 0) (c 1)) (n 0)] (.table "t")), ""⟩,
  ⟨"where_and_guard", [zero], "SELECT a, b FROM t WHERE b != 0 AND DIV(a, b) > 1",
    some (.filter (.and (ne (c 1) (n 0)) (f2 .lt (n 1) (div (c 0) (c 1)))) (.table "t")), "the documentation does not rule the error out"⟩,
  ⟨"where_and_guard_reversed", [zero], "SELECT a, b FROM t WHERE DIV(a, b) > 1 AND b != 0",
    some (.filter (.and (f2 .lt (n 1) (div (c 0) (c 1))) (ne (c 1) (n 0))) (.table "t")), ""⟩,
  ⟨"where_or_guard", [zero], "SELECT a, b FROM t WHERE b = 0 OR DIV(a, b) > 1",
    some (.filter (.or (f2 .eq (c 1) (n 0)) (f2 .lt (n 1) (div (c 0) (c 1)))) (.table "t")), ""⟩,
  ⟨"filtered_row_error", [zero], "SELECT DIV(a, b) AS r FROM t WHERE b != 0",
    some (.project [div (c 0) (c 1)] (.filter (ne (c 1) (n 0)) (.table "t"))), "kept conservative: the error is permitted"⟩,
  ⟨"filtered_row_error_subquery", [zero], "SELECT DIV(a, b) AS r FROM (SELECT a, b FROM t WHERE b != 0)",
    some (.project [div (c 0) (c 1)] (.filter (ne (c 1) (n 0)) (.table "t"))), ""⟩,
  ⟨"aggregate_filtered_error", [zero], "SELECT SUM(DIV(a, b)) AS r FROM t WHERE b != 0",
    some (.agg [] [.sum (div (c 0) (c 1))] (.filter (ne (c 1) (n 0)) (.table "t"))), ""⟩,
  ⟨"safe_div", [zero], "SELECT a, SAFE.DIV(a, b) AS r FROM t", some (.project [c 0, .safe .div [c 0, c 1]] (.table "t")), ""⟩,
  ⟨"safe_argument_error", [zero], "SELECT SAFE.ABS(DIV(a, b)) AS r FROM t",
    some (.project [.safe .abs [div (c 0) (c 1)]] (.table "t")), "SAFE does not cover the argument"⟩,
  ⟨"safe_abs_min", [tX [[i int64Min], [i (-3)]]], "SELECT SAFE.ABS(x) AS r FROM t", some (.project [.safe .abs [c 0]] (.table "t")), ""⟩,
  ⟨"div_truncates", [⟨"t", [("a", .int64), ("b", .int64)], [[i (-7), i 2], [i 7, i (-2)], [i (-7), i (-2)]]⟩],
    "SELECT a, b, DIV(a, b) AS r FROM t", some (.project [c 0, c 1, div (c 0) (c 1)] (.table "t")), ""⟩,
  ⟨"div_min_by_minus_one", [⟨"t", [("a", .int64), ("b", .int64)], [[i int64Min, i (-1)]]⟩],
    "SELECT DIV(a, b) AS r FROM t", some (.project [div (c 0) (c 1)] (.table "t")), ""⟩,
  -- windows and order
  ⟨"row_number_ties", [⟨"t", [("k", .int64), ("d", .int64), ("v", .string)], [[i 1, i 5, s "a"], [i 1, i 5, s "b"], [i 1, i 4, s "c"]]⟩],
    "SELECT k, v FROM t WHERE TRUE QUALIFY ROW_NUMBER() OVER (PARTITION BY k ORDER BY d DESC) = 1",
    some (.project [c 0, c 2] (.filter (f2 .eq (c 3) (n 1)) (.window [c 0] [(c 1, desc)] .rowNumber (.table "t")))), "two results are permitted"⟩,
  ⟨"row_number_nulls_asc", [tX [[i 2], [.null], [i 1]]], "SELECT x, ROW_NUMBER() OVER (ORDER BY x) AS n FROM t",
    some (.window [] [(c 0, asc)] .rowNumber (.table "t")), "NULL first"⟩,
  ⟨"row_number_nulls_desc", [tX [[i 2], [.null], [i 1]]], "SELECT x, ROW_NUMBER() OVER (ORDER BY x DESC) AS n FROM t",
    some (.window [] [(c 0, desc)] .rowNumber (.table "t")), "NULL last"⟩,
  ⟨"lag", [tKV [[i 1, i 5], [i 2, .null], [i 3, i 7]]], "SELECT k, LAG(v) OVER (ORDER BY k) AS p FROM t",
    some (.project [c 0, c 2] (.window [] [(c 0, asc)] (.lag (c 1)) (.table "t"))), ""⟩,
  ⟨"running_sum", [tKV [[i 1, i 5], [i 2, .null], [i 3, i 7]]],
    "SELECT k, SUM(v) OVER (ORDER BY k ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW) AS s FROM t",
    some (.project [c 0, c 2] (.window [] [(c 0, asc)] (.sumRows (c 1)) (.table "t"))), ""⟩,
  ⟨"running_sum_range_ties", [tKV [[i 1, i 5], [i 1, i 6], [i 2, i 7]]], "SELECT k, v, SUM(v) OVER (ORDER BY k) AS s FROM t",
    none, "the default frame is RANGE: rows that tie share the sum; only ROWS is modelled"⟩,
  ⟨"limit_unordered", [tX [[i 1], [i 2], [i 3]]], "SELECT x FROM t LIMIT 2", some (.limit [] 2 (.table "t")), "any two rows"⟩,
  ⟨"limit_ties", [tKV [[i 1, i 5], [i 1, i 6], [i 0, i 7]]], "SELECT k, v FROM t ORDER BY k LIMIT 2",
    some (.limit [(c 0, asc)] 2 (.table "t")), ""⟩,
  -- arrays
  ⟨"unnest_comma", [tags], "SELECT id, g FROM t, UNNEST(tags) AS g",
    some (.project [c 0, c 2] (.unnest (c 1) false (.table "t"))), "rows with an empty or NULL array vanish"⟩,
  ⟨"unnest_left", [tags], "SELECT id, g FROM t LEFT JOIN UNNEST(tags) AS g",
    some (.project [c 0, c 2] (.unnest (c 1) true (.table "t"))), ""⟩,
  ⟨"array_length", [tags], "SELECT id, ARRAY_LENGTH(tags) AS l FROM t", some (.project [c 0, f1 .arrayLength (c 1)] (.table "t")), ""⟩,
  -- sets and subqueries
  ⟨"distinct_null", [tX [[i 1], [.null], [i 1], [.null]]], "SELECT DISTINCT x FROM t", some (.distinct (.table "t")), ""⟩,
  ⟨"union_all", [left, right], "SELECT k FROM a UNION ALL SELECT k FROM b",
    some (.union (.project [c 0] (.table "a")) (.project [c 0] (.table "b"))), ""⟩,
  ⟨"exists_correlated", [left, right], "SELECT k, p FROM a WHERE EXISTS (SELECT 1 FROM b WHERE b.k = a.k)",
    some (.project [c 0, c 1] (.filter (c 2) (.apply .exists yes (.filter (f2 .eq (c 2) (c 0)) (.table "b")) (.table "a")))), ""⟩,
  ⟨"scalar_subquery_none", [left, right], "SELECT p, (SELECT b.q FROM b WHERE b.k = a.p) AS q FROM a",
    some (.project [c 1, c 2] (.apply .scalar yes (.project [c 3] (.filter (f2 .eq (c 2) (c 1)) (.table "b"))) (.table "a"))), "NULL without a row"⟩,
  ⟨"scalar_subquery_many", [left, right], "SELECT p, (SELECT b.q FROM b WHERE b.k = a.k) AS q FROM a",
    some (.project [c 1, c 2] (.apply .scalar yes (.project [c 3] (.filter (f2 .eq (c 2) (c 0)) (.table "b"))) (.table "a"))), "two rows for k = 1"⟩,
  ⟨"subquery_unselected_branch", [left, right], "SELECT p, IF(p > 0, 0, (SELECT b.q FROM b WHERE b.k = a.k)) AS q FROM a",
    some (.project [c 1, .ite pPos (n 0) (c 2)] (.apply .scalar (notChosen pPos) manyB (.table "a"))),
    "documented: ignored; the first observed run failed; both are permitted (the operator was changed after that run)"⟩,
  -- strings and dates
  ⟨"string_order", [⟨"t", [("a", .string), ("b", .string)],
      [[s "a", s "B"], [s "", s "a"], [s "é", s "z"], [s "～", s "😀"], [s "ab", s "abc"], [.null, s "a"]]⟩],
    "SELECT a, b, a < b AS lt, a = b AS eq FROM t", some (.project [c 0, c 1, f2 .lt (c 0) (c 1), f2 .eq (c 0) (c 1)] (.table "t")),
    "by code point; the fourth pair differs between UTF-8 and UTF-16 order"⟩,
  ⟨"string_functions", [⟨"t", [("a", .string)], [[s "abc"], [s ""], [s "日本"], [s "😀"], [.null]]⟩],
    "SELECT a, LENGTH(a) AS l, UPPER(a) AS u, a || 'x' AS x FROM t",
    some (.project [c 0, f1 .length (c 0), f1 .upper (c 0), f2 .concat (c 0) (.lit (s "x"))] (.table "t")), ""⟩,
  ⟨"empty_string_key", [⟨"t", [("a", .string)], [[s ""], [.null], [s ""]]⟩], "SELECT a, COUNT(*) AS n FROM t GROUP BY a",
    some (.agg [c 0] [.countStar] (.table "t")), ""⟩,
  ⟨"date_trunc_month", [⟨"t", [("d", .date)], [-719162, -719132, -25509, -25508, -1, 0, 11016, 11017, 2932896].map fun d => [.date d]⟩],
    "SELECT d, DATE_TRUNC(d, MONTH) AS m FROM t", some (.project [c 0, f1 .monthOf (c 0)] (.table "t")), ""⟩,
  ⟨"date_add_limit", [⟨"t", [("d", .date)], [[.date 2932895], [.date 0]]⟩], "SELECT DATE_ADD(d, INTERVAL 1 DAY) AS e FROM t",
    some (.project [f2 .dateAdd (c 0) (n 1)] (.table "t")), ""⟩,
  ⟨"date_add_overflow", [⟨"t", [("d", .date)], [[.date 2932896]]⟩], "SELECT DATE_ADD(d, INTERVAL 1 DAY) AS e FROM t",
    some (.project [f2 .dateAdd (c 0) (n 1)] (.table "t")), ""⟩,
  -- context and volatile functions
  ⟨"current_date_once", [], "SELECT CURRENT_DATE() = CURRENT_DATE() AS same",
    some (.project [f2 .eq (.call .currentDate []) (.call .currentDate [])] (.values [[]])), ""⟩,
  ⟨"uuid_column_twice", [], "SELECT u = v AS same FROM (SELECT u, u AS v FROM (SELECT GENERATE_UUID() AS u))",
    some (.project [f2 .eq (c 0) (c 0)] (.volatile (.values [[]]))), "one evaluation, used twice"⟩,
  ⟨"uuid_with_twice", [], "WITH a AS (SELECT GENERATE_UUID() AS u) SELECT (SELECT u FROM a) = (SELECT u FROM a) AS same",
    some (.project [f2 .eq (c 0) (c 1)] (.apply .scalar yes uuid (.apply .scalar yes uuid (.values [[]])))),
    "documented: a CTE is executed once per reference; the model does not assume that the values differ"⟩,
  -- second set
  ⟨"subquery_unselected_case", [left, right], "SELECT p, CASE WHEN p > 0 THEN 0 ELSE (SELECT b.q FROM b WHERE b.k = a.k) END AS q FROM a",
    some (.project [c 1, .ite pPos (n 0) (c 2)] (.apply .scalar (notChosen pPos) manyB (.table "a"))), ""⟩,
  ⟨"subquery_unselected_coalesce", [left, right], "SELECT p, COALESCE(p, (SELECT b.q FROM b WHERE b.k = a.k)) AS q FROM a",
    some (.project [c 1, .ifNull (c 1) (c 2)] (.apply .scalar (f1 .isNull (c 1)) manyB (.table "a"))), ""⟩,
  ⟨"subquery_unselected_uncorrelated", [left, right], "SELECT p, IF(p > 0, 0, (SELECT b.q FROM b)) AS q FROM a",
    some (.project [c 1, .ite pPos (n 0) (c 2)] (.apply .scalar (notChosen pPos) (.project [c 3] (.table "b")) (.table "a"))), ""⟩,
  ⟨"subquery_unselected_division", [left, right], "SELECT p, IF(p > 0, 0, (SELECT MAX(DIV(1, b.q - b.q)) FROM b)) AS q FROM a",
    some (.project [c 1, .ite pPos (n 0) (c 2)] (.apply .scalar (notChosen pPos)
      (.agg [] [.max (div (n 1) (f2 .sub (c 3) (c 3)))] (.table "b")) (.table "a"))), "an expression that fails inside the subquery"⟩,
  ⟨"subquery_selected_many", [left, right], "SELECT p, IF(p > 0, (SELECT b.q FROM b WHERE b.k = a.k), 0) AS q FROM a",
    some (.project [c 1, .ite pPos (c 2) (n 0)] (.apply .scalar (.ite pPos yes (.lit (.bool false))) manyB (.table "a"))), "no success permitted"⟩,
  ⟨"sum_overflow_order", [tX [[i (-1)], [i int64Max], [i 1]]], "SELECT SUM(x) AS s FROM t",
    some (.agg [] [.sum (c 0)] (.table "t")), "as 11, in an order in which no partial sum overflows"⟩,
  ⟨"running_sum_overflow", [tKV [[i 1, i int64Max], [i 2, i 1], [i 3, i (-1)]]],
    "SELECT k, SUM(v) OVER (ORDER BY k ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW) AS s FROM t",
    some (.project [c 0, c 2] (.window [] [(c 0, asc)] (.sumRows (c 1)) (.table "t"))), "the second sum does not fit"⟩,
  ⟨"any_value_null_first", [tKV [[i 1, .null], [i 1, i 5]]], "SELECT k, ANY_VALUE(v) AS v FROM t GROUP BY k",
    some (.agg [c 0] [.anyValue (c 1)] (.table "t")), "documented: NULL is passed over"⟩,
  ⟨"any_value_all_null", [tKV [[i 1, .null], [i 1, .null]]], "SELECT k, ANY_VALUE(v) AS v FROM t GROUP BY k",
    some (.agg [c 0] [.anyValue (c 1)] (.table "t")), ""⟩,
  ⟨"join_filter_select_error", [left, right], "SELECT a.p, DIV(100, b.q - 300) AS r FROM a LEFT JOIN b ON a.k = b.k",
    some (.project [c 1, div (n 100) (f2 .sub (c 3) (n 300))] (.join .left 2 2 on (.table "a") (.table "b"))),
    "the failing right row matches no left row"⟩,
  ⟨"row_number_dropped_error", [tX [[i 5], [i 0]]], "SELECT DIV(10, x) AS r FROM t WHERE TRUE QUALIFY ROW_NUMBER() OVER (ORDER BY x DESC) = 1",
    some (.project [div (n 10) (c 0)] (.filter (f2 .eq (c 1) (n 1)) (.window [] [(c 0, desc)] .rowNumber (.table "t")))),
    "the row with 0 is dropped by QUALIFY"⟩,
  -- written after the answer was known
  ⟨"aggregate_unselected_branch", [], "SELECT IF(COUNT(*) > 0, 0, SUM(DIV(1, d))) AS a FROM UNNEST([0]) AS d",
    some (.project [.ite (f2 .lt (n 0) (c 0)) (n 0) (c 1)]
      (.agg [] [.countStar, .onlyIf (notChosen (f2 .lt (n 0) (c 0))) (.sum (div (n 1) (c 0)))] (.values [[i 0]]))),
    "an aggregate in a branch that is not chosen; written after the answer"⟩,
  ⟨"ties_of_two_windows", [], "SELECT COUNTIF(a != b) AS differing FROM (SELECT ROW_NUMBER() OVER (ORDER BY k) AS a, ROW_NUMBER() OVER (ORDER BY k, 1) AS b FROM (SELECT MOD(x, 7) AS k FROM UNNEST(GENERATE_ARRAY(1, 10000)) AS x))",
    none, "too large to enumerate; a nonzero answer shows that two windows order ties differently"⟩ ]

end Expected

open Expected in
def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: expected <out dir>"; return 2
  IO.FS.createDirAll out
  let mut lines := []
  for (cs, k) in cases.zipIdx do
    let cs := { cs with name := pad 2 (toString (k + 1)) ++ "_" ++ cs.name }
    IO.FS.writeFile (System.FilePath.mk out / (cs.name ++ ".sql")) cs.text
    lines := lines ++ [cs.json]
  IO.FS.writeFile (System.FilePath.mk out / "expected.json") ("[\n" ++ ",\n".intercalate lines ++ "\n]\n")
  IO.println s!"{cases.length} queries"
  return 0
