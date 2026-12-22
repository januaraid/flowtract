import GModel.Value

/-!
# Scalar functions of the research model

`Fn.app` gives a function on argument values: a value or an error. NULL handling is part of
each function. How errors of arguments, conditional forms and `SAFE.` work is not decided
here but once, in `GModel.Expr`.

`udf` is an uninterpreted function: its meaning is a parameter of the execution (`World`),
and what is known about it is a premise of a requirement, never of this file. One thing is
assumed here already: **equal arguments give equal results** (`World.udf` is a function). A
function for which this does not hold is not a `udf`; its value belongs to the choices, as
`Rel.volatile`. `SAFE.` does not exist for user-defined functions; `Expr.safe (.udf _)` can be
written and has to be refused by the conversion.
-/

namespace GModel

inductive Fn where
  | add | sub | mul | div | abs | eq | lt | le | not | isNull
  | concat | length | upper
  | dateAdd | monthOf | currentDate
  | field (i : Nat) | arrayLength
  | udf (name : String)
  deriving DecidableEq, Repr

/-- What the environment of a run fixes besides the tables. -/
structure World where
  /-- CURRENT_DATE: one value for the whole statement. -/
  today : Int
  udf : String → List Val → Except Err Val

/-! ## DATE: proleptic Gregorian calendar, by counting days (algorithm of H. Hinnant) -/

/-- Year, month and day of a day number. -/
def civil (z : Int) : Int × Int × Int :=
  let z := z + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (yoe + era * 400 + (if m ≤ 2 then 1 else 0), m, d)

/-- DATE_TRUNC(d, MONTH): the first day of the month of `d`. -/
def truncMonth (d : Int) : Int := d - ((civil d).2.2 - 1)

/-- The first day of a month is not after the day, for every day. -/
theorem truncMonth_le (d : Int) : truncMonth d ≤ d := by
  simp only [truncMonth, civil]
  omega

/-- DATE_TRUNC(d, MONTH) goes back at most 30 days. -/
theorem lt_truncMonth (d : Int) : d - 31 < truncMonth d := by
  simp only [truncMonth, civil]
  omega

def int64? (x : Int) : Except Err Val :=
  if InInt64 x then .ok (.int x) else .error .overflow

def date? (x : Int) : Except Err Val :=
  if dateMin ≤ x ∧ x ≤ dateMax then .ok (.date x) else .error .overflow

/-- Order of two non-NULL values of one scalar type; `none` for other pairs. -/
def ltV : Val → Val → Option Bool
  | .int a, .int b => some (decide (a < b))
  | .bool a, .bool b => some (!a && b)
  | .str a, .str b => some (decide (a < b))
  | .date a, .date b => some (decide (a < b))
  | _, _ => none

/-- Equality of two non-NULL values of one scalar type; `none` for other pairs. Comparing
arrays or structs has rules of its own (NULL inside) and is not modelled here. -/
def eqV : Val → Val → Option Bool
  | .int a, .int b => some (decide (a = b))
  | .bool a, .bool b => some (a == b)
  | .str a, .str b => some (decide (a = b))
  | .date a, .date b => some (decide (a = b))
  | _, _ => none

def strict2 (f : Val → Val → Except Err Val) : List Val → Except Err Val
  | [.null, _] => .ok .null
  | [_, .null] => .ok .null
  | [a, b] => f a b
  | _ => .error .typeMismatch

def strict1 (f : Val → Except Err Val) : List Val → Except Err Val
  | [.null] => .ok .null
  | [a] => f a
  | _ => .error .typeMismatch

def arith (f : Int → Int → Int) : List Val → Except Err Val :=
  strict2 fun
    | .int a, .int b => int64? (f a b)
    | _, _ => .error .typeMismatch

def cmp (f : Val → Val → Option Bool) : List Val → Except Err Val :=
  strict2 fun a b =>
    match f a b with
    | some b => .ok (.bool b)
    | none => .error .typeMismatch

def Fn.app (w : World) : Fn → List Val → Except Err Val
  | .add => arith (· + ·)
  | .sub => arith (· - ·)
  | .mul => arith (· * ·)
  | .div => strict2 fun
    | .int a, .int b => if b = 0 then .error .divByZero else int64? (a.tdiv b)
    | _, _ => .error .typeMismatch
  | .abs => strict1 fun
    | .int a => int64? a.natAbs
    | _ => .error .typeMismatch
  | .eq => cmp eqV
  | .lt => cmp ltV
  | .le => cmp fun a b => (ltV b a).map (!·)
  | .not => strict1 fun
    | .bool b => .ok (.bool !b)
    | _ => .error .typeMismatch
  | .isNull => fun
    | [v] => .ok (.bool (decide (v = .null)))
    | _ => .error .typeMismatch
  | .concat => strict2 fun
    | .str a, .str b => .ok (.str (a ++ b))
    | _, _ => .error .typeMismatch
  | .length => strict1 fun
    | .str a => .ok (.int a.length)
    | _ => .error .typeMismatch
  | .upper => strict1 fun
    -- ASCII only: Unicode case mapping is a data table. Written with lists of characters,
    -- because the kernel does not compute `String.toUpper` (Candidates/StringKernel.lean).
    | .str a => .ok (.str (String.ofList (a.toList.map Char.toUpper)))
    | _ => .error .typeMismatch
  | .dateAdd => strict2 fun
    | .date d, .int n => date? (d + n)
    | _, _ => .error .typeMismatch
  | .monthOf => strict1 fun
    | .date d => date? (truncMonth d)
    | _ => .error .typeMismatch
  | .currentDate => fun
    | [] => .ok (.date w.today)
    | _ => .error .typeMismatch
  | .field i => strict1 fun
    | .struct xs => .ok (xs.getD i .null)
    | _ => .error .typeMismatch
  | .arrayLength => strict1 fun
    | .arr xs => .ok (.int xs.length)
    | _ => .error .typeMismatch
  | .udf name => w.udf name

end GModel
