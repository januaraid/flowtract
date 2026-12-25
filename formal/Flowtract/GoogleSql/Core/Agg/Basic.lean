import Flowtract.GoogleSql.Core.Expr
import Flowtract.GoogleSql.Core.Sort

/-!
# Flowtract.GoogleSql.Core.Agg.Basic — values of a group

What the aggregate functions are built from: the first column of the argument rows, sums, sizes, extremes, texts.
-/

namespace Flowtract.GoogleSql.Core

/-- Types whose values GROUP BY, SELECT DISTINCT, PARTITION BY, MIN and MAX compare, and in which equal values are the same.
FLOAT64 is left out: `0` and `-0` are equal there and NaN is equal to itself. So is INTERVAL: 1 month equals 30 days. DISTINCT
inside an aggregate function has these two too (`distinctRows`). GROUP BY and SELECT DISTINCT of them go by the text of the group
(`SqlType.canGroup`, `Tree.readAggregate`). -/
def SqlType.groupable : SqlType → Bool
  | .bool | .int64 | .string | .date | .timestamp | .numeric | .bignumeric | .bytes | .time | .datetime | .range _ => true
  | _ => false

mutual
/-- 意味: `GROUP BY` と `DISTINCT` で、値そのもので組に分けられる型。上の型と、それらの ARRAY と STRUCT。同じ組に入るのは、NULL どうしと、要素や欄がどれも
同じ組に入るものどうしである。 -/
def SqlType.keyed : SqlType → Bool
  | .array t => t.keyed
  | .struct fs => SqlType.keyedAll fs
  | t => t.groupable
def SqlType.keyedField : String × SqlType → Bool
  | (_, t) => t.keyed
def SqlType.keyedAll : List (String × SqlType) → Bool
  | [] => true
  | f :: fs => SqlType.keyedField f && SqlType.keyedAll fs
end

def SqlType.isArray : SqlType → Bool
  | .array _ => true
  | _ => false

/-- The first column. -/
def firstCol (rows : List Row) : List Value := rows.map (·.headD none)

def nonNull (vs : List Value) : List Value := vs.filter (·.isSome)

def intOf : Value → Int
  | some (.int i) => i
  | _ => 0

def Value.isInt : Value → Bool
  | some (.int _) => true
  | _ => false

def sumInt (vs : List Value) : Int := (vs.map intOf).sum

/-- The sums of the positive and of the negative values: every sum the engine may form on the
way, in whatever order and grouping, lies between them. -/
def posSum (vs : List Value) : Int := (vs.map fun v => max (intOf v) 0).sum
def negSum (vs : List Value) : Int := (vs.map fun v => min (intOf v) 0).sum

/-- SUM of INT64: NULL without a non-NULL value. The documentation says that SUM fails on
overflow; it does not say whether an intermediate sum may overflow where the result does not.
So the error is permitted whenever some order of adding could overflow.

意味: INT64 の合計。NULL でない値が無ければ NULL。足す順序によって途中で桁あふれしうるなら、エラーが起こりうる。 -/
def sumDen (vs : List Value) : EDen :=
  let xs := nonNull vs
  if xs.any (!·.isInt) then ⟨none, false, [.typeMismatch]⟩
  else if xs.isEmpty then .pure none
  else
    ⟨if InInt64 (sumInt xs) then some (.int (sumInt xs)) else none, decide (InInt64 (sumInt xs)),
      if InInt64 (posSum xs) ∧ InInt64 (negSum xs) then [] else [.overflow]⟩

/-- A number of rows as an INT64. -/
def sizeDen (k : SizeKind) (n : Nat) : EDen :=
  if InInt64 n then .pure (some (.int n)) else ⟨none, false, [.size k]⟩

def extreme (le : Value → Value → Bool) (vs : List Value) : Value := (sortBy le (nonNull vs)).headD none

/-- The values of the first column in the order of the other columns, at most `limit`. -/
def orderedCol (dirs : List Dir) (limit : Option Nat) (rows : List Row) : List Value :=
  let vs := firstCol (sortBy (fun a b => keysLe dirs a.tail b.tail) rows)
  match limit with
  | some n => vs.take n
  | none => vs

/-- The texts with the separator between them; NULL if there is none. -/
def joinText (sep : String) (vs : List Value) : Value :=
  match vs.filterMap fun v => match v with
    | some (.str t) => some t
    | _ => none with
  | [] => none
  | t :: ts => some (.str (ts.foldl (fun a b => a ++ sep ++ b) t))

end Flowtract.GoogleSql.Core
