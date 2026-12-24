import Flowtract.GoogleSql.Core.Value

/-!
# Flowtract.GoogleSql.Core.Fn — scalar functions with a rigorous meaning

`Fn.app` gives a function on argument values: a value or an error. NULL handling is part of
each function. How errors of arguments, conditional forms and `SAFE.` behave is decided once,
in `Core.Expr`. `Fn.sig` gives the type of the result for the types of the arguments;
`Fn.app_typed` proves that the value has it. `Fn.total` names the functions that cannot fail
on arguments of a signature; `Fn.app_total` proves it.

A function without an entry here has no meaning in Flowtract. It is used only through a
contract the project declares (`Core.Contract`) or is refused. `UPPER` and `LOWER` are left out
on purpose: beyond ASCII they need the Unicode tables, and a meaning that is right for some
texts only must not be offered.
-/

namespace Flowtract.GoogleSql.Core

inductive DatePart where
  | year | month | day
  deriving DecidableEq, Repr

/-- 意味: 厳密な意味を定めた関数。四則演算と比較は引数の型（INT64 か FLOAT64 か）で決まる。

例: `add` は `+`、`div` は `DIV`（整数の商）、`fdiv` は `/`（FLOAT64 の商）、`dateTruncMonth` は
`DATE_TRUNC(d, MONTH)`、`offset` は `a[OFFSET(i)]`。 -/
inductive Fn where
  | add | sub | mul | div | mod | fdiv | neg | abs
  | eq | lt | le
  | not | isNull
  /-- `x IS TRUE`, `x IS FALSE`: never NULL. -/
  | is (b : Bool)
  | concat | length
  /-- DATE_ADD(d, INTERVAL n DAY). -/
  | dateAdd
  /-- DATE_DIFF(a, b, DAY). -/
  | dateDiff
  | dateTruncMonth
  | extract (p : DatePart)
  /-- CURRENT_DATE: one value for the whole run. -/
  | currentDate
  /-- CAST of INT64 to FLOAT64. -/
  | toFloat
  /-- Access of the field at a position of a struct. -/
  | field (i : Nat)
  | arrayLength
  | offset
  deriving DecidableEq, Repr

/-- What the environment of a run fixes for the functions above. -/
structure Env where
  today : Int
  today_ok : dateMin ≤ today ∧ today ≤ dateMax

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

/-- The day of a year, a month and a day of the proleptic Gregorian calendar: `civil` the other way round. A month or a day
that does not exist gives a day of another date.

意味: 西暦の年、月、日が、1970-01-01 から何日目か。`civil` の逆。 -/
def daysFromCivil (y m d : Int) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := y - era * 400
  let doy := (153 * ((m + 9) % 12) + 2) / 5 + d - 1
  era * 146097 + (yoe * 365 + yoe / 4 - yoe / 100 + doy) - 719468

/-- The first day of the month of `d`. -/
def truncMonth (d : Int) : Int := d - ((civil d).2.2 - 1)

theorem truncMonth_le (d : Int) : truncMonth d ≤ d := by
  simp only [truncMonth, civil]; omega

theorem lt_truncMonth (d : Int) : d - 31 < truncMonth d := by
  simp only [truncMonth, civil]; omega

/-- Truncation stays in the range of DATE: its first day is the first of a month. -/
theorem dateMin_le_truncMonth {d : Int} (h : dateMin ≤ d) : dateMin ≤ truncMonth d := by
  by_cases h' : dateMin + 31 ≤ d
  · have := lt_truncMonth d; omega
  · have all : ∀ k : Fin 31, dateMin ≤ truncMonth (dateMin + (k.val : Int)) := by decide
    have := all ⟨(d - dateMin).toNat, by omega⟩
    rwa [show dateMin + (((d - dateMin).toNat : Nat) : Int) = d by omega] at this

theorem civil_range {d : Int} (h : dateMin ≤ d ∧ d ≤ dateMax) :
    (-10000 ≤ (civil d).1 ∧ (civil d).1 ≤ 20000) ∧ (-100 ≤ (civil d).2.1 ∧ (civil d).2.1 ≤ 100) ∧
      (-100 ≤ (civil d).2.2 ∧ (civil d).2.2 ≤ 1000) := by
  simp only [civil, dateMin, dateMax] at *
  refine ⟨?_, ?_, ?_⟩ <;> (try split) <;> (try split) <;> omega

example : civil 0 = (1970, 1, 1) ∧ civil 20809 = (2026, 12, 22) ∧ truncMonth 20809 = 20788 ∧
    civil dateMin = (1, 1, 1) ∧ civil dateMax = (9999, 12, 31) := by decide

/-! ## Helpers -/

def int64? (x : Int) : Except Err Value := if InInt64 x then .ok (some (.int x)) else .error .overflow

def date? (x : Int) : Except Err Value :=
  if dateMin ≤ x ∧ x ≤ dateMax then .ok (some (.date x)) else .error .overflow

def size? (k : SizeKind) (n : Nat) : Except Err Value :=
  if InInt64 n then .ok (some (.int n)) else .error (.size k)

/-- A result of FLOAT64 arithmetic: infinity from finite operands is an overflow error. -/
def float? (a b r : Float.Model) : Except Err Value :=
  if r.isInf && !a.isInf && !b.isInf then .error .overflow else .ok (some (.float r))

/-- An INTERVAL in microseconds, a month taken as 30 days and a day as 24 hours: how two of them are compared. -/
def intervalMicros (months days us : Int) : Int := (months * 30 + days) * dayMicros + us

/-- `a` comes before `b`; the beginning of a range without one is before everything. -/
def startLt : Option Int → Option Int → Bool
  | none, none => false
  | none, some _ => true
  | some _, none => false
  | some a, some b => decide (a < b)
/-- The same for the end; the end of a range without one is after everything. -/
def stopLt : Option Int → Option Int → Bool
  | none, _ => false
  | some _, none => true
  | some a, some b => decide (a < b)

/-- 意味: RANGE の順序。始まりで比べ、同じなら終わりで比べる。 -/
def rangeLt (a b a' b' : Option Int) : Bool := startLt a a' || (decide (a = a') && stopLt b b')

/-- Bytes are compared one by one, as numbers. -/
def bytesLt : List UInt8 → List UInt8 → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: as, b :: bs => decide (a.toNat < b.toNat) || (decide (a = b) && bytesLt as bs)

/-- Order of two non-NULL values of one scalar type; `none` for other pairs. Texts by code
points. A comparison with NaN is FALSE. -/
def ltD : Datum → Datum → Option Bool
  | .int a, .int b | .date a, .date b | .timestamp a, .timestamp b | .numeric a, .numeric b | .bignumeric a, .bignumeric b
  | .time a, .time b | .datetime a, .datetime b => some (decide (a < b))
  | .bytes a, .bytes b => some (bytesLt a b)
  | .interval m d u, .interval m' d' u' => some (decide (intervalMicros m d u < intervalMicros m' d' u'))
  | .range a b, .range a' b' => some (rangeLt a b a' b')
  | .float a, .float b => some (a.lt b)
  | .bool a, .bool b => some (!a && b)
  | .str a, .str b => some (decide (a < b))
  | _, _ => none

def leD : Datum → Datum → Option Bool
  | .int a, .int b | .date a, .date b | .timestamp a, .timestamp b | .numeric a, .numeric b | .bignumeric a, .bignumeric b
  | .time a, .time b | .datetime a, .datetime b => some (decide (a ≤ b))
  | .bytes a, .bytes b => some (!bytesLt b a)
  | .interval m d u, .interval m' d' u' => some (decide (intervalMicros m d u ≤ intervalMicros m' d' u'))
  | .range a b, .range a' b' => some (!rangeLt a' b' a b)
  | .float a, .float b => some (a.le b)
  | .bool a, .bool b => some (!a || b)
  | .str a, .str b => some (decide (a ≤ b))
  | _, _ => none

/-- Equality of two non-NULL values of one scalar type; `none` for other pairs. ARRAY, STRUCT,
JSON and GEOGRAPHY have rules of their own and are not compared. Two INTERVAL values are equal if they are as long,
also where their parts differ (1 month, 30 days). -/
def eqD : Datum → Datum → Option Bool
  | .int a, .int b | .date a, .date b | .timestamp a, .timestamp b | .numeric a, .numeric b | .bignumeric a, .bignumeric b
  | .time a, .time b | .datetime a, .datetime b => some (decide (a = b))
  | .bytes a, .bytes b => some (decide (a = b))
  | .interval m d u, .interval m' d' u' => some (decide (intervalMicros m d u = intervalMicros m' d' u'))
  | .range a b, .range a' b' => some (decide (a = a' ∧ b = b'))
  | .float a, .float b => some (a.beq b)
  | .bool a, .bool b => some (a == b)
  | .str a, .str b => some (decide (a = b))
  | _, _ => none

/-- NULL in, NULL out. -/
def strict1 (f : Datum → Except Err Value) : List Value → Except Err Value
  | [none] => .ok none
  | [some a] => f a
  | _ => .error .typeMismatch

def strict2 (f : Datum → Datum → Except Err Value) : List Value → Except Err Value
  | [some a, some b] => f a b
  | [_, _] => .ok none
  | _ => .error .typeMismatch

def arith (f : Int → Int → Int) (g : Float.Model → Float.Model → Float.Model) : List Value → Except Err Value :=
  strict2 fun
    | .int a, .int b => int64? (f a b)
    | .float a, .float b => float? a b (g a b)
    | _, _ => .error .typeMismatch

def cmp (f : Datum → Datum → Option Bool) : List Value → Except Err Value :=
  strict2 fun a b =>
    match f a b with
    | some b => .ok (some (.bool b))
    | none => .error .typeMismatch

def intOp (f : Int → Int → Int) : List Value → Except Err Value :=
  strict2 fun
    | .int a, .int b => if b = 0 then .error .divByZero else int64? (f a b)
    | _, _ => .error .typeMismatch

/-- 意味: 関数を引数の値に適用した結果（値かエラー）。 -/
def Fn.app (env : Env) : Fn → List Value → Except Err Value
  | .add => arith (· + ·) (· + ·)
  | .sub => arith (· - ·) (· - ·)
  | .mul => arith (· * ·) (· * ·)
  | .div => intOp Int.tdiv
  | .mod => intOp Int.tmod
  | .fdiv => strict2 fun
    | .float a, .float b => if b.beq (.ofInt 0) then .error .divByZero else float? a b (a / b)
    | _, _ => .error .typeMismatch
  | .neg => strict1 fun
    | .int a => int64? (-a)
    | .float a => .ok (some (.float (-a)))
    | _ => .error .typeMismatch
  | .abs => strict1 fun
    | .int a => int64? a.natAbs
    | .float a => .ok (some (.float a.abs))
    | _ => .error .typeMismatch
  | .eq => cmp eqD
  | .lt => cmp ltD
  | .le => cmp leD
  | .not => strict1 fun
    | .bool b => .ok (some (.bool !b))
    | _ => .error .typeMismatch
  | .isNull => fun
    | [v] => .ok (some (.bool v.isNone))
    | _ => .error .typeMismatch
  | .is b => fun
    | [v] => if v.isBoolish then .ok (some (.bool (decide (v = some (.bool b))))) else .error .typeMismatch
    | _ => .error .typeMismatch
  | .concat => strict2 fun
    | .str a, .str b => .ok (some (.str (a ++ b)))
    | _, _ => .error .typeMismatch
  | .length => strict1 fun
    | .str a => size? .length a.length
    | _ => .error .typeMismatch
  | .dateAdd => strict2 fun
    | .date d, .int n => date? (d + n)
    | _, _ => .error .typeMismatch
  | .dateDiff => strict2 fun
    | .date a, .date b => int64? (a - b)
    | _, _ => .error .typeMismatch
  | .dateTruncMonth => strict1 fun
    | .date d => date? (truncMonth d)
    | _ => .error .typeMismatch
  | .extract p => strict1 fun
    | .date d =>
      let c := civil d
      int64? (match p with | .year => c.1 | .month => c.2.1 | .day => c.2.2)
    | _ => .error .typeMismatch
  | .currentDate => fun
    | [] => .ok (some (.date env.today))
    | _ => .error .typeMismatch
  | .toFloat => strict1 fun
    | .int a => .ok (some (.float (.ofInt a)))
    | _ => .error .typeMismatch
  | .field i => strict1 fun
    | .struct xs => match xs[i]? with
      | some v => .ok v
      | none => .error .typeMismatch
    | _ => .error .typeMismatch
  | .arrayLength => strict1 fun
    | .arr xs => size? .length xs.length
    | _ => .error .typeMismatch
  | .offset => strict2 fun
    | .arr xs, .int i => if 0 ≤ i then match xs[i.toNat]? with
        | some v => .ok v
        | none => .error .outOfRange
      else .error .outOfRange
    | _, _ => .error .typeMismatch

/-! ## Types -/

/-- Types whose values `eq`, `lt` and `le` compare. -/
def SqlType.comparable : SqlType → Bool
  | .bool | .int64 | .float64 | .string | .date | .timestamp | .numeric | .bignumeric | .bytes | .time | .datetime | .interval
  | .range _ => true
  | _ => false

/-- 意味: 引数の型の並びに対する、関数の結果の型。定めていない組には無い。 -/
def Fn.sig : Fn → List SqlType → Option SqlType
  | .add, [.int64, .int64] | .sub, [.int64, .int64] | .mul, [.int64, .int64] => some .int64
  | .add, [.float64, .float64] | .sub, [.float64, .float64] | .mul, [.float64, .float64] => some .float64
  | .div, [.int64, .int64] | .mod, [.int64, .int64] => some .int64
  | .fdiv, [.float64, .float64] => some .float64
  | .neg, [.int64] | .abs, [.int64] => some .int64
  | .neg, [.float64] | .abs, [.float64] => some .float64
  | .eq, [a, b] | .lt, [a, b] | .le, [a, b] => if a = b ∧ a.comparable = true then some .bool else none
  | .not, [.bool] => some .bool
  | .isNull, [_] => some .bool
  | .is _, [.bool] => some .bool
  | .concat, [.string, .string] => some .string
  | .length, [.string] => some .int64
  | .dateAdd, [.date, .int64] => some .date
  | .dateDiff, [.date, .date] => some .int64
  | .dateTruncMonth, [.date] => some .date
  | .extract _, [.date] => some .int64
  | .currentDate, [] => some .date
  | .toFloat, [.int64] => some .float64
  | .field i, [.struct fs] => (fs.map (·.2))[i]?
  | .arrayLength, [.array _] => some .int64
  | .offset, [.array t, .int64] => some t
  | _, _ => none

/-- Functions that cannot fail on arguments of a signature. The others fail for some values:
overflow, division by zero, an index outside the array, a length beyond INT64. -/
def Fn.total : Fn → Bool
  | .eq | .lt | .le | .not | .isNull | .is _ | .concat | .dateDiff | .dateTruncMonth | .extract _
  | .currentDate | .toFloat | .field _ => true
  | _ => false

theorem allHaveType_get : ∀ {xs : List Value} {t : SqlType} {i : Nat} {v : Value},
    Datum.AllHaveType xs t → xs[i]? = some v → v.HasType t
  | [], _, _, _, _, h => by simp at h
  | x :: xs, t, i, v, h, hi => by
    simp only [Datum.AllHaveType] at h
    cases i with
    | zero => simp at hi; subst hi; exact Datum.optHasType_iff.1 h.1
    | succ i => simp at hi; exact allHaveType_get h.2 hi

theorem hasType_some {d : Datum} {t : SqlType} : Value.HasType (some d) t ↔ d.HasType t :=
  ⟨fun h => h d rfl, fun h _ e => by cases e; exact h⟩

theorem Value.HasType.cases {v : Value} {t : SqlType} (h : v.HasType t) : v = none ∨ ∃ d, v = some d ∧ d.HasType t := by
  cases v with
  | none => exact .inl rfl
  | some d => exact .inr ⟨d, rfl, h d rfl⟩

/-- 2引数の関数の型の保存。 -/
theorem strict2_typed {f : Datum → Datum → Except Err Value} {a b : Value} {t t' u : SqlType} {v : Value}
    (ha : a.HasType t) (hb : b.HasType t') (h : strict2 f [a, b] = .ok v)
    (hf : ∀ x y w, x.HasType t → y.HasType t' → f x y = .ok w → w.HasType u) : v.HasType u := by
  rcases ha.cases with rfl | ⟨x, rfl, hx⟩ <;> rcases hb.cases with rfl | ⟨y, rfl, hy⟩ <;>
    simp only [strict2] at h
  · cases h; exact Value.null_hasType _
  · cases h; exact Value.null_hasType _
  · cases h; exact Value.null_hasType _
  · exact hf _ _ _ hx hy h

theorem strict1_typed {f : Datum → Except Err Value} {a : Value} {t u : SqlType} {v : Value}
    (ha : a.HasType t) (h : strict1 f [a] = .ok v)
    (hf : ∀ x w, x.HasType t → f x = .ok w → w.HasType u) : v.HasType u := by
  rcases ha.cases with rfl | ⟨x, rfl, hx⟩ <;> simp only [strict1] at h
  · cases h; exact Value.null_hasType _
  · exact hf _ _ hx h

theorem int64?_ok {x : Int} {v : Value} (h : int64? x = .ok v) : v.HasType .int64 := by
  unfold int64? at h; split at h <;> cases h; exact hasType_some.2 ‹_›

theorem int64?_total {x : Int} (h : InInt64 x) : ∃ v, int64? x = .ok v := ⟨_, ite_eq_left h⟩
theorem date?_total {x : Int} (h : dateMin ≤ x ∧ x ≤ dateMax) : ∃ v, date? x = .ok v := ⟨_, ite_eq_left h⟩

theorem date?_ok {x : Int} {v : Value} (h : date? x = .ok v) : v.HasType .date := by
  unfold date? at h; split at h <;> cases h; exact hasType_some.2 ‹_›

theorem size?_ok {k : SizeKind} {x : Nat} {v : Value} (h : size? k x = .ok v) : v.HasType .int64 := by
  unfold size? at h; split at h <;> cases h; exact hasType_some.2 ‹_›

theorem float?_ok {a b r : Float.Model} {v : Value} (h : float? a b r = .ok v) : v.HasType .float64 := by
  unfold float? at h; split at h <;> cases h; exact hasType_some.2 trivial

theorem fieldsHaveType_get : ∀ {xs : List Value} {ts : List SqlType} {i : Nat} {t : SqlType} {v : Value},
    Datum.FieldsHaveType xs ts → ts[i]? = some t → xs[i]? = some v → v.HasType t := by
  intro xs ts i t v h ht hv
  obtain ⟨w, hw, hwt⟩ := Row.Typed.get h ht
  rw [hv] at hw; cases hw; exact hwt

theorem typed_one {vs : List Value} {a : SqlType} (h : Row.Typed vs [a]) : ∃ v, vs = [v] ∧ v.HasType a := by
  match vs, h with
  | [v], h => exact ⟨v, rfl, Datum.optHasType_iff.1 h.1⟩
  | _ :: _ :: _, h => exact h.2.elim

theorem typed_two {vs : List Value} {a b : SqlType} (h : Row.Typed vs [a, b]) :
    ∃ v w, vs = [v, w] ∧ v.HasType a ∧ w.HasType b := by
  match vs, h with
  | [v, w], h => exact ⟨v, w, rfl, Datum.optHasType_iff.1 h.1, Datum.optHasType_iff.1 h.2.1⟩
  | [_], h => exact h.2.elim
  | _ :: _ :: _ :: _, h => exact h.2.2.elim

theorem cmp_typed {f : Datum → Datum → Option Bool} {a b : Value} {v : Value}
    (h : cmp f [a, b] = .ok v) : v.HasType .bool := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [cmp, strict2] at h
  all_goals (try (cases h; exact Value.null_hasType _))
  split at h <;> cases h
  exact hasType_some.2 trivial

/-- 題名: どの関数も、引数の型から決まる型の値を返す

**Types are preserved by every function.**

**どの関数も、引数の型の並びに対して定めた型の値を返す。** -/
theorem Fn.app_typed (env : Env) (f : Fn) {vs : List Value} {ts : List SqlType} {u : SqlType} {v : Value}
    (hs : f.sig ts = some u) (ht : Row.Typed vs ts) (h : f.app env vs = .ok v) : v.HasType u := by
  unfold Fn.sig at hs
  split at hs
  -- comparisons
  case h_14 | h_15 | h_16 =>
    split at hs <;> cases hs
    obtain ⟨a, b, rfl, -, -⟩ := typed_two ht
    exact cmp_typed h
  case h_28 =>
    obtain ⟨a, rfl, ha⟩ := typed_one ht
    refine strict1_typed ha h fun x w hx hw => ?_
    cases x <;> simp only [Datum.HasType] at hx
    simp only at hw
    split at hw <;> cases hw
    exact fieldsHaveType_get hx hs ‹_›
  all_goals cases hs
  all_goals first
    | (obtain ⟨a, b, rfl, ha, hb⟩ := typed_two ht
       refine strict2_typed ha hb h fun x y w hx hy hw => ?_
       cases x <;> simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy <;>
         simp only at hw <;> (try split at hw) <;> (try split at hw) <;>
         first
           | exact int64?_ok hw
           | exact float?_ok hw
           | exact date?_ok hw
           | (cases hw; first | exact hasType_some.2 trivial | exact allHaveType_get hx.2 ‹_›)
           | cases hw)
    | (obtain ⟨a, rfl, ha⟩ := typed_one ht
       refine strict1_typed ha h fun x w hx hw => ?_
       cases x <;> simp only [Datum.HasType] at hx <;> simp only at hw <;>
         first
           | exact int64?_ok hw
           | exact size?_ok hw
           | exact date?_ok hw
           | (cases hw; exact hasType_some.2 trivial))
    | (obtain ⟨a, rfl, ha⟩ := typed_one ht
       simp only [Fn.app] at h
       (try split at h) <;> cases h
       exact hasType_some.2 trivial)
    | (cases vs with
       | nil => cases h; exact hasType_some.2 env.today_ok
       | cons _ _ => exact ht.elim)

theorem cmp_total {f : Datum → Datum → Option Bool} {a b : Value} {t : SqlType} (ha : a.HasType t) (hb : b.HasType t)
    (hf : ∀ x y : Datum, x.HasType t → y.HasType t → (f x y).isSome = true) : ∃ v, cmp f [a, b] = .ok v := by
  rcases ha.cases with rfl | ⟨x, rfl, hx⟩ <;> rcases hb.cases with rfl | ⟨y, rfl, hy⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hf x y hx hy)
    exact ⟨some (.bool c), by simp [cmp, strict2, hc]⟩

/-- 題名: 失敗しないと印を付けた関数は、型の合う引数で必ず値を返す

**A function marked as total does not fail** on arguments of a signature. -/
theorem Fn.app_total (env : Env) (f : Fn) {vs : List Value} {ts : List SqlType} {u : SqlType}
    (hs : f.sig ts = some u) (ht : Row.Typed vs ts) (hf : f.total = true) : ∃ v, f.app env vs = .ok v := by
  unfold Fn.sig at hs
  split at hs
  case h_14 | h_15 | h_16 =>
    split at hs <;> cases hs
    rename_i hc
    obtain ⟨rfl, hc⟩ := hc
    obtain ⟨a, b, rfl, ha, hb⟩ := typed_two ht
    refine cmp_total ha hb fun x y hx hy => ?_
    rename_i t
    cases t <;> simp only [SqlType.comparable, Bool.false_eq_true] at hc <;> cases x <;>
      simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy <;> rfl
  case h_28 =>
    obtain ⟨a, rfl, ha⟩ := typed_one ht
    rcases ha.cases with rfl | ⟨x, rfl, hx⟩
    · exact ⟨_, rfl⟩
    · cases x <;> simp only [Datum.HasType] at hx
      obtain ⟨w, hw, -⟩ := Row.Typed.get hx hs
      exact ⟨w, by simp [Fn.app, strict1, hw]⟩
  all_goals first
    | (cases hf; done)
    | skip
  all_goals cases hs
  all_goals first
    | (cases vs with
       | nil => exact ⟨_, rfl⟩
       | cons _ _ => exact ht.elim)
    | (obtain ⟨a, b, rfl, ha, hb⟩ := typed_two ht
       rcases ha.cases with rfl | ⟨x, rfl, hx⟩ <;> rcases hb.cases with rfl | ⟨y, rfl, hy⟩
       · exact ⟨_, rfl⟩
       · exact ⟨_, rfl⟩
       · exact ⟨_, rfl⟩
       · cases x <;> simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy
         first
           | exact ⟨_, rfl⟩
           | exact int64?_total (by simp only [InInt64, int64Min, int64Max, dateMin, dateMax] at *; omega))
    | (obtain ⟨a, rfl, ha⟩ := typed_one ht
       rcases a with _ | a <;> exact ⟨_, rfl⟩)
    | (obtain ⟨a, rfl, ha⟩ := typed_one ht
       first
         | exact ⟨_, rfl⟩
         | (rcases ha.cases with rfl | ⟨x, rfl, hx⟩
            · exact ⟨_, rfl⟩
            · cases x <;> simp only [Datum.HasType] at hx
              first
                | exact ⟨_, rfl⟩
                | exact date?_total ⟨dateMin_le_truncMonth hx.1, Int.le_trans (truncMonth_le _) hx.2⟩
                | (have := civil_range hx
                   exact int64?_total (by simp only [InInt64, int64Min, int64Max]; split <;> omega))))

/-- The size a function measures.

意味: 関数の結果が表す「大きさ」の種類。結果が INT64 に収まることを、環境の前提とする。 -/
def Fn.measures : Fn → Option SizeKind
  | .length | .arrayLength => some .length
  | _ => none

/-- Functions whose only possible error, on arguments of a signature, is a size beyond INT64. -/
def Fn.static (f : Fn) : Bool := f.total || f.measures.isSome

/-- Only a function that measures a size gives the error of a size. -/
theorem Fn.app_size {env : Env} {f : Fn} {vs : List Value} {k : SizeKind} (h : f.app env vs = .error (.size k)) :
    f.measures = some k := by
  cases f <;> simp only [Fn.app, arith, cmp, intOp, strict1, strict2, int64?, date?, float?, size?] at h <;>
    (repeat' split at h) <;> simp_all [Fn.measures]

/-- A static function fails on arguments of a signature with the error of a size only. -/
theorem Fn.app_static (env : Env) (f : Fn) {vs : List Value} {ts : List SqlType} {u : SqlType} {e : Err}
    (hs : f.sig ts = some u) (ht : Row.Typed vs ts) (hf : f.static = true) (h : f.app env vs = .error e) :
    ∃ k, e = .size k := by
  simp only [Fn.static, Bool.or_eq_true] at hf
  rcases hf with hf | hf
  · obtain ⟨v, hv⟩ := f.app_total env hs ht hf
    rw [hv] at h; cases h
  · cases f <;> simp only [Fn.measures, Option.isSome_none, Bool.false_eq_true] at hf <;>
      unfold Fn.sig at hs <;> split at hs <;> simp_all <;> obtain ⟨a, rfl, ha⟩ := typed_one ht <;>
      rcases ha.cases with rfl | ⟨x, rfl, hx⟩ <;> simp only [Fn.app, strict1] at h <;> try cases h
    all_goals
      cases x <;> simp only [Datum.HasType] at hx
      simp only [size?] at h
      split at h <;> cases h
      exact ⟨_, rfl⟩

end Flowtract.GoogleSql.Core
