import Flowtract.GoogleSql.Core.Value

/-!
# Flowtract.GoogleSql.Core.Scalar — what the functions of the core are built from

The calendar, the order and the equality of values, the checks of ranges, and NULL in, NULL out, with what they give for
arguments of the right types. The functions themselves are in `Core.Fn` and in the families under `Core.Lib`.
-/

namespace Flowtract.GoogleSql.Core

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

/-! ## Types -/

/-- Types whose values `eq`, `lt` and `le` compare. -/
def SqlType.comparable : SqlType → Bool
  | .bool | .int64 | .float64 | .string | .date | .timestamp | .numeric | .bignumeric | .bytes | .time | .datetime | .interval
  | .range _ => true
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

theorem cmp_total {f : Datum → Datum → Option Bool} {a b : Value} {t : SqlType} (ha : a.HasType t) (hb : b.HasType t)
    (hf : ∀ x y : Datum, x.HasType t → y.HasType t → (f x y).isSome = true) : ∃ v, cmp f [a, b] = .ok v := by
  rcases ha.cases with rfl | ⟨x, rfl, hx⟩ <;> rcases hb.cases with rfl | ⟨y, rfl, hy⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hf x y hx hy)
    exact ⟨some (.bool c), by simp [cmp, strict2, hc]⟩

theorem int64?_err {x : Int} {e : Err} (h : int64? x = .error e) : e.ofPlan = false := by
  unfold int64? at h; split at h <;> cases h; rfl
theorem date?_err {x : Int} {e : Err} (h : date? x = .error e) : e.ofPlan = false := by
  unfold date? at h; split at h <;> cases h; rfl
theorem size?_err {k : SizeKind} {x : Nat} {e : Err} (h : size? k x = .error e) : e.ofPlan = false := by
  unfold size? at h; split at h <;> cases h; rfl
theorem float?_err {a b r : Float.Model} {e : Err} (h : float? a b r = .error e) : e.ofPlan = false := by
  unfold float? at h; split at h <;> cases h; rfl

/-- The types without parts whose values have a meaning. -/
def plainTypes : List SqlType :=
  [.bool, .int64, .numeric, .bignumeric, .float64, .string, .bytes, .date, .time, .datetime, .timestamp, .interval, .json, .geography,
    .range .date, .range .datetime, .range .timestamp]

/-- Every other type is an array or a struct: the list is complete. -/
theorem plainTypes_complete (t : SqlType) : t ∈ plainTypes ∨ (∃ u, t = .array u) ∨ ∃ us, t = .struct us := by
  cases t with
  | range r => cases r <;> simp [plainTypes]
  | _ => simp [plainTypes]

/-- 意味: 関数の一覧で引数の型として挙げるもの。部分を持たない型と、その配列。 -/
def listedTypes : List SqlType := plainTypes ++ plainTypes.map .array

end Flowtract.GoogleSql.Core
