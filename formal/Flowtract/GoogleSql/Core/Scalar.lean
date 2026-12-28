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

/-- An INTERVAL in nanoseconds, a month taken as 30 days and a day as 24 hours: how two of them are compared. -/
def intervalNanos (months days ns : Int) : Int := (months * 30 + days) * dayNanos + ns

/-- The rest of the months goes to the days, the rest of the days to the hours; every quotient is cut toward zero (`IntervalValue::Divide` of the source, and
what BigQuery gave). The page on operators says it only by examples: `INTERVAL 1 MONTH / 12` is 2 days and 12 hours.

意味: INTERVAL（`m` か月、`d` 日、`ns` ナノ秒）を `n` で割ったもの。割り切れない月は 30 日、割り切れない日は 24 時間として、小さい部分に送る。最後の部分は、
0 に近い方へ、ナノ秒に切り捨てる。`n` は 0 でないものとする。 -/
def intervalQuotient (m d ns n : Int) : Int × Int × Int :=
  let days := d + 30 * m.tmod n
  (m.tdiv n, days.tdiv n, (ns + days.tmod n * dayNanos).tdiv n)

/-- What BigQuery gave (December 2026). The source cuts so in one of its modes (`round_to_micros`) and keeps the nanoseconds in the other; which mode BigQuery
has is documented nowhere. So the conversion permits both results (`TwofoldFact.intervalOver`, `avgInterval`).

意味: `intervalQuotient` の最後の部分を、さらに、0 に近い方へ、マイクロ秒の整数倍に切り捨てたもの。 -/
def dividedInterval (m d ns n : Int) : Int × Int × Int :=
  let q := intervalQuotient m d ns n
  (q.1, q.2.1, q.2.2.tdiv 1000 * 1000)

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
  | .interval m d u, .interval m' d' u' => some (decide (intervalNanos m d u < intervalNanos m' d' u'))
  | .range a b, .range a' b' => some (rangeLt a b a' b')
  | .float a, .float b => some (a.lt b)
  | .bool a, .bool b => some (!a && b)
  | .str a, .str b => some (decide (a < b))
  | _, _ => none

def leD : Datum → Datum → Option Bool
  | .int a, .int b | .date a, .date b | .timestamp a, .timestamp b | .numeric a, .numeric b | .bignumeric a, .bignumeric b
  | .time a, .time b | .datetime a, .datetime b => some (decide (a ≤ b))
  | .bytes a, .bytes b => some (!bytesLt b a)
  | .interval m d u, .interval m' d' u' => some (decide (intervalNanos m d u ≤ intervalNanos m' d' u'))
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
  | .interval m d u, .interval m' d' u' => some (decide (intervalNanos m d u = intervalNanos m' d' u'))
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

/-- AND of two results, the errors included. -/
def bothTrue : Except Err Value → Except Err Value → Except Err Value
  | .ok (some (.bool a)), .ok (some (.bool b)) => .ok (some (.bool (a && b)))
  | .ok (some (.bool false)), .ok none | .ok none, .ok (some (.bool false)) => .ok (some (.bool false))
  | .ok none, .ok (some (.bool true)) | .ok (some (.bool true)), .ok none | .ok none, .ok none => .ok none
  | .error e, _ => .error e
  | _, .error e => .error e
  | _, _ => .error .typeMismatch

mutual
/-- 意味: 2 つの STRUCT の欄を、並びの順に比べた結果。NULL でない値の組に等しくないものがあれば FALSE、無くて NULL の組があれば NULL、
どれも等しければ TRUE。欄の名前は見ない。 -/
def eqFields : List Value → List Value → Except Err Value
  | [], [] => .ok (some (.bool true))
  | x :: xs, y :: ys => bothTrue (eqCell x y) (eqFields xs ys)
  | _, _ => .error .typeMismatch
def eqCell : Option Datum → Option Datum → Except Err Value
  | some a, some b => eqDatum a b
  | _, _ => .ok none
def eqDatum : Datum → Datum → Except Err Value
  | .struct xs, .struct ys => eqFields xs ys
  | a, b => cmp eqD [some a, some b]
end

/-- 意味: `a = b` の値。どちらかが NULL なら NULL。STRUCT は、欄ごとに比べる（`eqFields`）。比べる型でない組はエラー。 -/
def equal : List Value → Except Err Value
  | [some (.struct xs), some (.struct ys)] => eqFields xs ys
  | vs => cmp eqD vs

/-- The answer of `a = b`, if it is TRUE or FALSE. -/
def equal? (a b : Value) : Option Bool := match equal [a, b] with
  | .ok (some (.bool b)) => some b
  | _ => none

/-- The example of the documentation: STRUCT(1, NULL) against STRUCT(1, NULL), STRUCT(2, NULL), and STRUCT(1, 2). -/
example : equal [some (.struct [some (.int 1), none]), some (.struct [some (.int 1), none])] = .ok none ∧
    equal? (some (.struct [some (.int 1), none])) (some (.struct [some (.int 2), none])) = some false ∧
    equal [some (.struct [some (.int 1), some (.int 2)]), some (.struct [some (.int 1), none])] = .ok none := ⟨rfl, rfl, rfl⟩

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

mutual
/-- Types whose values `=` compares: the types above, and a STRUCT of them. -/
def SqlType.equatable : SqlType → Bool
  | .struct fs => SqlType.equatableAll fs
  | t => t.comparable
def SqlType.equatableField : String × SqlType → Bool
  | (_, t) => t.equatable
def SqlType.equatableAll : List (String × SqlType) → Bool
  | [] => true
  | f :: fs => SqlType.equatableField f && SqlType.equatableAll fs
end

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

theorem bothTrue_ok {a b : Except Err Value} {v : Value} (h : bothTrue a b = .ok v) : v = none ∨ ∃ c, v = some (.bool c) := by
  unfold bothTrue at h
  split at h <;> cases h
  · exact .inr ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩
  all_goals exact .inl rfl

theorem equal_bool {a b v : Value} (h : equal [a, b] = .ok v) : v = none ∨ ∃ c, v = some (.bool c) := by
  unfold equal at h
  split at h
  · rename_i xs ys _
    cases xs <;> cases ys <;> simp only [eqFields] at h
    · cases h; exact .inr ⟨_, rfl⟩
    · cases h
    · cases h
    · exact bothTrue_ok h
  · unfold cmp strict2 at h
    split at h
    · dsimp only at h; split at h <;> cases h; exact .inr ⟨_, rfl⟩
    · cases h; exact .inl rfl
    · cases h

theorem bothTrue_size {a b : Except Err Value} (ha : ∀ k, a ≠ .error (.size k)) (hb : ∀ k, b ≠ .error (.size k)) (k : SizeKind) :
    bothTrue a b ≠ .error (.size k) := by
  intro h
  unfold bothTrue at h
  split at h <;> cases h
  · exact ha k rfl
  · exact hb k rfl

theorem cmp_size {f : Datum → Datum → Option Bool} {vs : List Value} (k : SizeKind) : cmp f vs ≠ .error (.size k) := by
  intro h
  unfold cmp strict2 at h
  split at h
  · dsimp only at h; split at h <;> cases h
  · cases h
  · cases h

mutual
theorem eqFields_size : ∀ (xs ys : List Value) (k : SizeKind), eqFields xs ys ≠ .error (.size k)
  | [], [], _ => nofun
  | [], _ :: _, _ | _ :: _, [], _ => by unfold eqFields; nofun
  | x :: xs, y :: ys, k => by unfold eqFields; exact bothTrue_size (eqCell_size x y) (eqFields_size xs ys) k
theorem eqCell_size : ∀ (x y : Option Datum) (k : SizeKind), eqCell x y ≠ .error (.size k)
  | some a, some b, k => eqDatum_size a b k
  | none, none, _ | none, some _, _ | some _, none, _ => nofun
theorem eqDatum_size : ∀ (x y : Datum) (k : SizeKind), eqDatum x y ≠ .error (.size k)
  | .struct xs, y, k => by
    cases y <;> first | exact eqFields_size xs _ k | exact cmp_size k
  | .bool _, _, k | .int _, _, k | .float _, _, k | .str _, _, k | .date _, _, k | .timestamp _, _, k | .json _, _, k | .numeric _, _, k
  | .bignumeric _, _, k | .bytes _, _, k | .time _, _, k | .datetime _, _, k | .interval .., _, k | .geography _, _, k | .range .., _, k
  | .arr _, _, k => cmp_size k
end

theorem equal_typed {a b v : Value} (h : equal [a, b] = .ok v) : v.HasType .bool := by
  rcases equal_bool h with rfl | ⟨c, rfl⟩
  · exact Value.null_hasType _
  · exact hasType_some.2 trivial

theorem bothTrue_total {a b : Except Err Value} (ha : ∃ v, a = .ok v ∧ v.HasType .bool) (hb : ∃ v, b = .ok v ∧ v.HasType .bool) :
    ∃ v, bothTrue a b = .ok v ∧ v.HasType .bool := by
  have key : ∃ v, bothTrue a b = .ok v := by
    obtain ⟨v, rfl, hv⟩ := ha
    obtain ⟨u, rfl, hu⟩ := hb
    rcases hv.cases with rfl | ⟨x, rfl, hx⟩ <;> rcases hu.cases with rfl | ⟨y, rfl, hy⟩
    · exact ⟨_, rfl⟩
    · cases y <;> simp only [Datum.HasType] at hy; rename_i c; cases c <;> exact ⟨_, rfl⟩
    · cases x <;> simp only [Datum.HasType] at hx; rename_i c; cases c <;> exact ⟨_, rfl⟩
    · cases x <;> simp only [Datum.HasType] at hx; cases y <;> simp only [Datum.HasType] at hy; exact ⟨_, rfl⟩
  obtain ⟨v, h⟩ := key
  refine ⟨v, h, ?_⟩
  rcases bothTrue_ok h with rfl | ⟨c, rfl⟩
  · exact Value.null_hasType _
  · exact hasType_some.2 trivial

theorem eqD_total {t : SqlType} (hc : t.comparable = true) {x y : Datum} (hx : x.HasType t) (hy : y.HasType t) : (eqD x y).isSome = true := by
  cases t <;> simp only [SqlType.comparable, Bool.false_eq_true] at hc <;> cases x <;>
    simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy <;> rfl

theorem eqDatum_plain {t : SqlType} (hc : t.comparable = true) {x y : Datum} (hx : x.HasType t) (hy : y.HasType t) :
    ∃ v, eqDatum x y = .ok v ∧ v.HasType .bool := by
  have h : eqDatum x y = cmp eqD [some x, some y] := by
    cases x <;> cases y <;> first | rfl | skip
    cases t <;> simp only [SqlType.comparable, Bool.false_eq_true] at hc <;> simp only [Datum.HasType] at hx
  obtain ⟨v, hv⟩ := cmp_total (hasType_some.2 hx) (hasType_some.2 hy) fun x y hx hy => eqD_total hc hx hy
  exact ⟨v, h.trans hv, cmp_typed hv⟩

mutual
theorem eqDatum_total : ∀ {t : SqlType} {x y : Datum}, t.equatable = true → x.HasType t → y.HasType t → ∃ v, eqDatum x y = .ok v ∧ v.HasType .bool
  | .struct fs, .struct xs, .struct ys, hc, hx, hy => by
    unfold eqDatum
    exact eqFields_total (by unfold SqlType.equatable at hc; exact hc) (by unfold Datum.HasType at hx; exact hx) (by unfold Datum.HasType at hy; exact hy)
  | .struct _, .bool _, _, _, hx, _ | .struct _, .int _, _, _, hx, _ | .struct _, .float _, _, _, hx, _ | .struct _, .str _, _, _, hx, _
  | .struct _, .date _, _, _, hx, _ | .struct _, .timestamp _, _, _, hx, _ | .struct _, .json _, _, _, hx, _ | .struct _, .numeric _, _, _, hx, _
  | .struct _, .bignumeric _, _, _, hx, _ | .struct _, .bytes _, _, _, hx, _ | .struct _, .time _, _, _, hx, _ | .struct _, .datetime _, _, _, hx, _
  | .struct _, .interval .., _, _, hx, _ | .struct _, .geography _, _, _, hx, _ | .struct _, .range .., _, _, hx, _ | .struct _, .arr _, _, _, hx, _ => by
    simp only [Datum.HasType] at hx
  | .struct _, .struct _, .bool _, _, _, hy | .struct _, .struct _, .int _, _, _, hy | .struct _, .struct _, .float _, _, _, hy
  | .struct _, .struct _, .str _, _, _, hy | .struct _, .struct _, .date _, _, _, hy | .struct _, .struct _, .timestamp _, _, _, hy
  | .struct _, .struct _, .json _, _, _, hy | .struct _, .struct _, .numeric _, _, _, hy | .struct _, .struct _, .bignumeric _, _, _, hy
  | .struct _, .struct _, .bytes _, _, _, hy | .struct _, .struct _, .time _, _, _, hy | .struct _, .struct _, .datetime _, _, _, hy
  | .struct _, .struct _, .interval .., _, _, hy | .struct _, .struct _, .geography _, _, _, hy | .struct _, .struct _, .range .., _, _, hy
  | .struct _, .struct _, .arr _, _, _, hy => by simp only [Datum.HasType] at hy
  | .bool, _, _, hc, hx, hy | .int64, _, _, hc, hx, hy | .float64, _, _, hc, hx, hy | .string, _, _, hc, hx, hy | .date, _, _, hc, hx, hy
  | .timestamp, _, _, hc, hx, hy | .json, _, _, hc, hx, hy | .numeric, _, _, hc, hx, hy | .bignumeric, _, _, hc, hx, hy | .bytes, _, _, hc, hx, hy
  | .time, _, _, hc, hx, hy | .datetime, _, _, hc, hx, hy | .interval, _, _, hc, hx, hy | .geography, _, _, hc, hx, hy | .range _, _, _, hc, hx, hy
  | .array _, _, _, hc, hx, hy => eqDatum_plain (by unfold SqlType.equatable at hc; exact hc) hx hy
theorem eqFields_total : ∀ {fs : List (String × SqlType)} {xs ys : List Value}, SqlType.equatableAll fs = true → Datum.FieldsHaveType xs (fs.map (·.2)) →
    Datum.FieldsHaveType ys (fs.map (·.2)) → ∃ v, eqFields xs ys = .ok v ∧ v.HasType .bool
  | [], [], [], _, _, _ => ⟨_, rfl, hasType_some.2 trivial⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | [], [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, _, h => h.elim
  | (_, t) :: fs, x :: xs, y :: ys, hc, hx, hy => by
    simp only [SqlType.equatableAll, SqlType.equatableField, Bool.and_eq_true] at hc
    unfold eqFields
    refine bothTrue_total ?_ (eqFields_total hc.2 hx.2 hy.2)
    match x, y, hx.1, hy.1 with
    | none, none, _, _ | none, some _, _, _ | some _, none, _, _ => exact ⟨_, rfl, Value.null_hasType _⟩
    | some a, some b, h1, h2 => exact eqDatum_total hc.1 h1 h2
end

theorem equal_total {a b : Value} {t : SqlType} (hc : t.equatable = true) (ha : a.HasType t) (hb : b.HasType t) : ∃ v, equal [a, b] = .ok v := by
  rcases ha.cases with rfl | ⟨x, rfl, hx⟩ <;> rcases hb.cases with rfl | ⟨y, rfl, hy⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, by cases x <;> rfl⟩
  · obtain ⟨v, h, _⟩ := eqDatum_total hc hx hy
    exact ⟨v, by rw [← h]; cases x <;> first | rfl | (cases y <;> rfl)⟩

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
