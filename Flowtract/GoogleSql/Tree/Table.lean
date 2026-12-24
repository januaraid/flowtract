import Flowtract.GoogleSql.Tree.Syntax
import Flowtract.GoogleSql.Core.Expr

/-!
# Flowtract.GoogleSql.Tree.Table — which function of GoogleSQL is meant by which name

The analyzer names every function. This file says, for the names Flowtract has a meaning for, what
the function computes from the values of its arguments (`Op.value`), stated as the documentation
states it. The names are the only place where a function of the analyzer is recognised: the reader
(`Decls.callReasons`), the meaning of the tree and the conversion all use `opOf` and `aggOf`.

The functions whose arguments are not all evaluated (AND, OR, IF, COALESCE, IFNULL, CASE) are not
here: they have rules of their own (`Flowtract.GoogleSql.Tree.Sem`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Datum Err SqlType)

/-- 意味: 行ごとの関数。`fn f` は、中核の関数表の関数そのもの。`safe f` は、その関数のエラーを NULL にする形
（`SAFE.` の付いた呼び出しと、SAFE_DIVIDE など）。ほかは、それらを組み合わせた意味を持つ関数。 -/
inductive Op where
  | fn (f : Core.Fn)
  | safe (f : Core.Fn)
  /-- `a > b` (`strict`), `a >= b`. -/
  | greater (strict : Bool)
  | notEqual
  | between
  | inList
  | nullIf
  | concat
  | dateSub
  deriving DecidableEq, Repr

/-- Numbers of `googlesql.functions.DateTimestampPart`. -/
def yearPart : Int := 1
def monthPart : Int := 2
def dayPart : Int := 3

/-- 意味: 解析器での関数名と、引数のうち日付の部分（DAY など）の番号から、関数を決める。定めていないものは
「なし」。 -/
def opOf (name : String) (parts : List Int) : Option Op :=
  if parts = [] then plain.lookup name
  else if parts = [dayPart] then day.lookup name
  else if parts = [monthPart] then month.lookup name
  else if parts = [yearPart] then year.lookup name
  else none
where
  plain : List (String × Op) :=
    [("GoogleSQL:$add", .fn .add), ("GoogleSQL:$subtract", .fn .sub), ("GoogleSQL:$multiply", .fn .mul),
     ("GoogleSQL:$divide", .fn .fdiv), ("GoogleSQL:div", .fn .div), ("GoogleSQL:mod", .fn .mod),
     ("GoogleSQL:$unary_minus", .fn .neg), ("GoogleSQL:abs", .fn .abs),
     ("GoogleSQL:safe_add", .safe .add), ("GoogleSQL:safe_subtract", .safe .sub),
     ("GoogleSQL:safe_multiply", .safe .mul), ("GoogleSQL:safe_divide", .safe .fdiv),
     ("GoogleSQL:safe_negate", .safe .neg),
     ("GoogleSQL:$equal", .fn .eq), ("GoogleSQL:$less", .fn .lt), ("GoogleSQL:$less_or_equal", .fn .le),
     ("GoogleSQL:$greater", .greater true), ("GoogleSQL:$greater_or_equal", .greater false),
     ("GoogleSQL:$not_equal", .notEqual), ("GoogleSQL:$between", .between), ("GoogleSQL:$in", .inList),
     ("GoogleSQL:$not", .fn .not), ("GoogleSQL:$is_null", .fn .isNull),
     ("GoogleSQL:$is_true", .fn (.is true)), ("GoogleSQL:$is_false", .fn (.is false)),
     ("GoogleSQL:nullif", .nullIf), ("GoogleSQL:concat", .concat), ("GoogleSQL:length", .fn .length),
     ("GoogleSQL:current_date", .fn .currentDate), ("GoogleSQL:array_length", .fn .arrayLength),
     ("GoogleSQL:$array_at_offset", .fn .offset), ("GoogleSQL:$safe_array_at_offset", .safe .offset)]
  day : List (String × Op) :=
    [("GoogleSQL:date_add", .fn .dateAdd), ("GoogleSQL:date_sub", .dateSub), ("GoogleSQL:date_diff", .fn .dateDiff),
     ("GoogleSQL:$extract", .fn (.extract .day))]
  month : List (String × Op) :=
    [("GoogleSQL:date_trunc", .fn .dateTruncMonth), ("GoogleSQL:$extract", .fn (.extract .month))]
  year : List (String × Op) := [("GoogleSQL:$extract", .fn (.extract .year))]

/-- `SAFE.` in front of a function: only for a function whose own errors are those of the table. -/
def Op.withSafe : Bool → Op → Option Op
  | false, o => some o
  | true, .fn f => some (.safe f)
  | true, _ => none

/-- 意味: `a = b` の値。比べる型でない組はエラー。 -/
def eqValue (a b : Value) : Except Err Value := Core.cmp Core.eqD [a, b]

/-- TRUE if one is TRUE, else NULL if one is NULL, else FALSE. -/
def anyTrue (vs : List Value) : Value :=
  if some (.bool true) ∈ vs then some (.bool true) else if none ∈ vs then none else some (.bool false)
/-- FALSE if one is FALSE, else NULL if one is NULL, else TRUE. -/
def allTrue (vs : List Value) : Value :=
  if some (.bool false) ∈ vs then some (.bool false) else if none ∈ vs then none else some (.bool true)

/-- All results, or the first error. -/
def allOk : List (Except Err Value) → Except Err (List Value)
  | [] => .ok []
  | r :: rs => do .ok ((← r) :: (← allOk rs))

/-- 意味: 関数の値。引数の値の並びから、値かエラーが 1 つ決まる。

* `x BETWEEN a AND b` は `a <= x AND x <= b`、`x IN (a, b)` は `x = a OR x = b` と同じ。
* `NULLIF(a, b)` は、`a = b` が TRUE のとき NULL、そうでなければ `a`。
* `CONCAT` は、引数の 1 つでも NULL なら NULL。 -/
def Op.value (env : Core.Env) : Op → List Value → Except Err Value
  | .fn f, vs => f.app env vs
  | .safe f, vs => match f.app env vs with
    -- a length beyond INT64 is a matter of the environment, not an error of the function
    | .error (.size k) => .error (.size k)
    | .error _ => .ok none
    | .ok v => .ok v
  | .greater true, [a, b] => Core.cmp Core.ltD [b, a]
  | .greater false, [a, b] => Core.cmp Core.leD [b, a]
  | .notEqual, [a, b] => do Core.Fn.app env .not [← eqValue a b]
  | .between, [x, a, b] => do
    let vs ← allOk [Core.cmp Core.leD [a, x], Core.cmp Core.leD [x, b]]
    .ok (allTrue vs)
  | .inList, x :: vs => do .ok (anyTrue (← allOk (vs.map (eqValue x))))
  | .nullIf, [a, b] => do if (← eqValue a b) = some (.bool true) then .ok none else .ok a
  | .concat, v :: vs => vs.foldlM (fun a b => Core.Fn.app env .concat [a, b]) v
  | .dateSub, [d, n] => match d, n with
    | some (.date d), some (.int n) => Core.date? (d - n)
    | none, _ | _, none => .ok none
    | _, _ => .error .typeMismatch
  | _, _ => .error .typeMismatch

/-- 意味: 集約関数。`countIf` は、TRUE の行の数。`any` と `all` は LOGICAL_OR と LOGICAL_AND。 -/
inductive AggOp where
  | countStar | count | countIf | sum | min | max | any | all | anyValue | arrayAgg
  deriving DecidableEq, Repr

def aggNames : List (String × AggOp) :=
    [("GoogleSQL:$count_star", .countStar), ("GoogleSQL:count", .count), ("GoogleSQL:countif", .countIf),
     ("GoogleSQL:sum", .sum), ("GoogleSQL:min", .min), ("GoogleSQL:max", .max),
     ("GoogleSQL:logical_or", .any), ("GoogleSQL:logical_and", .all),
     ("GoogleSQL:any_value", .anyValue), ("GoogleSQL:array_agg", .arrayAgg)]

def aggOf (name : String) : Option AggOp := aggNames.lookup name

/-- 意味: 番号付けや前後の行の窓関数。 -/
inductive WinOp where
  | rowNumber | lag | lead
  deriving DecidableEq, Repr

def winNames : List (String × WinOp) :=
  [("GoogleSQL:row_number", .rowNumber), ("GoogleSQL:lag", .lag), ("GoogleSQL:lead", .lead)]

def winOf (name : String) : Option WinOp := winNames.lookup name

/-- 意味: 意味を持つ関数の、解析器での名前のすべて。行ごと（日付の部分を取るものを含む）、集約、窓の順。引数をすべては評価しない
関数（`lazyNames`）は含まない。 -/
def tableNames : List String :=
  ((opOf.plain ++ opOf.day ++ opOf.month ++ opOf.year).map (·.1) ++ aggNames.map (·.1) ++ winNames.map (·.1)).eraseDups

end Flowtract.GoogleSql.Tree
