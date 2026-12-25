import Flowtract.GoogleSql.Core.Lib.Family
import Flowtract.GoogleSql.Core.Lib.Cast.Read

/-!
# Flowtract.GoogleSql.Core.Lib.Cast — conversions between types

The conversions of `CAST` whose result is settled for every value (Conversion functions, "CAST AS …"; Conversion rules).
The others are in `Core.Builtin.Cast`. TIMESTAMP is read and written in UTC; that UTC is the default
time zone is an outside premise (`Tree.zonePremise`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 型の変換のうち、どの値についても結果が決まっているもの。名前は、元の型と先の型。 -/
inductive CastFn where
  | boolToInt | boolToString
  | intToBool | intToNumeric | intToBignumeric | intToString
  | numericToInt | numericToBignumeric | numericToFloat | numericToString
  | bignumericToInt | bignumericToNumeric | bignumericToFloat | bignumericToString
  | floatToInt | floatToNumeric | floatToBignumeric
  | stringToBool | stringToBytes | stringToDate
  | bytesToString
  | dateToString | dateToDatetime | dateToTimestamp
  | datetimeToString | datetimeToDate | datetimeToTime | datetimeToTimestamp
  | timeToString
  | timestampToString | timestampToDate | timestampToDatetime | timestampToTime
  | intervalToString
  | dateRangeToString | datetimeRangeToString | timestampRangeToString
  deriving DecidableEq, Repr

/-- 意味: FLOAT64 の値の `scale` 倍に最も近い整数。ちょうど中間なら、0 から遠いほう。無限大と NaN では「なし」。 -/
def floatScaled? (scale : Nat) (x : Float.Model) : Option Int :=
  match x.unpack with
  | .zero _ => some 0
  | .finite s m e _ =>
    let n : Int := s.apply (m * scale)
    some (if 0 ≤ e then n * (2 ^ e.toNat : Nat) else roundHalfAway n (2 ^ (-e).toNat))
  | _ => none

namespace CastFn

/-- 意味: 変換の、元の型。 -/
def source : CastFn → SqlType
  | .boolToInt | .boolToString => .bool
  | .intToBool | .intToNumeric | .intToBignumeric | .intToString => .int64
  | .numericToInt | .numericToBignumeric | .numericToFloat | .numericToString => .numeric
  | .bignumericToInt | .bignumericToNumeric | .bignumericToFloat | .bignumericToString => .bignumeric
  | .floatToInt | .floatToNumeric | .floatToBignumeric => .float64
  | .stringToBool | .stringToBytes | .stringToDate => .string
  | .bytesToString => .bytes
  | .dateToString | .dateToDatetime | .dateToTimestamp => .date
  | .datetimeToString | .datetimeToDate | .datetimeToTime | .datetimeToTimestamp => .datetime
  | .timeToString => .time
  | .timestampToString | .timestampToDate | .timestampToDatetime | .timestampToTime => .timestamp
  | .intervalToString => .interval
  | .dateRangeToString => .range .date
  | .datetimeRangeToString => .range .datetime
  | .timestampRangeToString => .range .timestamp

/-- 意味: 変換の、先の型。 -/
def target : CastFn → SqlType
  | .intToBool | .stringToBool => .bool
  | .boolToInt | .numericToInt | .bignumericToInt | .floatToInt => .int64
  | .intToNumeric | .bignumericToNumeric | .floatToNumeric => .numeric
  | .intToBignumeric | .numericToBignumeric | .floatToBignumeric => .bignumeric
  | .numericToFloat | .bignumericToFloat => .float64
  | .stringToBytes => .bytes
  | .stringToDate | .datetimeToDate | .timestampToDate => .date
  | .dateToDatetime | .timestampToDatetime => .datetime
  | .datetimeToTime | .timestampToTime => .time
  | .dateToTimestamp | .datetimeToTimestamp => .timestamp
  | _ => .string

/-- 意味: 変換が、その型のどの値でも失敗しないこと。 -/
def always : CastFn → Bool
  | .numericToInt | .bignumericToInt | .bignumericToNumeric | .floatToInt | .floatToNumeric | .floatToBignumeric
  | .stringToBool | .stringToDate | .bytesToString => false
  | _ => true

def give (d : Datum) : Except Err Value := .ok (some d)
def text (cs : List Char) : Except Err Value := give (.str (String.ofList cs))

/-- 意味: 値があればその値、無ければエラー `e`。 -/
def orErr (e : Err) : Option Datum → Except Err Value
  | some d => give d
  | none => .error e

/-- 意味: 文字列が、大文字と小文字を区別せずに `true` なら TRUE、`false` なら FALSE。ほかは「なし」。 -/
def boolOf? (s : String) : Option Datum :=
  let cs := s.toList.map Char.toLower
  if cs = "true".toList then some (.bool true) else if cs = "false".toList then some (.bool false) else none

/-- 意味: NULL でない値の変換。

* 整数でない数は、最も近い整数や桁に丸める。ちょうど中間なら、0 から遠いほうにする。型の範囲を外れれば桁あふれ。
* 日付から日付と時刻への変換は、その日の 0 時。日付と時刻から日付や時刻への変換は、その部分だけを取り出す。時点は UTC で見る。
* FLOAT64 への変換は、最も近い FLOAT64 の値になる。 -/
def conv : CastFn → Datum → Except Err Value
  | .boolToInt, .bool b => give (.int (if b then 1 else 0))
  | .boolToString, .bool b => text (if b then "true".toList else "false".toList)
  | .intToBool, .int i => give (.bool (decide (i ≠ 0)))
  | .intToNumeric, .int i => give (.numeric (i * (10 ^ 9 : Nat)))
  | .intToBignumeric, .int i => give (.bignumeric (i * (10 ^ 38 : Nat)))
  | .intToString, .int i => text (intChars i)
  | .numericToInt, .numeric n => int64? (roundHalfAway n (10 ^ 9))
  | .numericToBignumeric, .numeric n => give (.bignumeric (n * (10 ^ 29 : Nat)))
  | .numericToFloat, .numeric n => give (.float (decimalFloat (decide (n < 0)) n.natAbs (-9)))
  | .numericToString, .numeric n => text (decimalChars 9 n)
  | .bignumericToInt, .bignumeric n => int64? (roundHalfAway n (10 ^ 38))
  | .bignumericToNumeric, .bignumeric n => orErr .overflow (numericDatum? (roundHalfAway n (10 ^ 29)))
  | .bignumericToFloat, .bignumeric n => give (.float (decimalFloat (decide (n < 0)) n.natAbs (-38)))
  | .bignumericToString, .bignumeric n => text (decimalChars 38 n)
  | .floatToInt, .float x => match floatScaled? 1 x with
    | some n => int64? n
    | none => .error .argument
  | .floatToNumeric, .float x => match floatScaled? (10 ^ 9) x with
    | some n => orErr .overflow (numericDatum? n)
    | none => .error .argument
  | .floatToBignumeric, .float x => match floatScaled? (10 ^ 38) x with
    | some n => orErr .overflow (bignumericDatum? n)
    | none => .error .argument
  | .stringToBool, .str s => orErr .argument (boolOf? s)
  | .stringToBytes, .str s => give (.bytes (utf8Bytes s.toList))
  | .stringToDate, .str s => orErr .argument ((dateOf? s.toList).map .date)
  | .bytesToString, .bytes bs => orErr .argument ((utf8Chars? bs).map fun cs => .str (String.ofList cs))
  | .dateToString, .date d => text (dateChars d)
  | .dateToDatetime, .date d => give (.datetime (d * dayMicros))
  | .dateToTimestamp, .date d => give (.timestamp (d * dayMicros))
  | .datetimeToString, .datetime t => text (datetimeChars t)
  | .datetimeToDate, .datetime t => give (.date (t / dayMicros))
  | .datetimeToTime, .datetime t => give (.time (t % dayMicros))
  | .datetimeToTimestamp, .datetime t => give (.timestamp t)
  | .timeToString, .time t => text (timeChars t.toNat)
  | .timestampToString, .timestamp t => text (timestampChars t)
  | .timestampToDate, .timestamp t => give (.date (t / dayMicros))
  | .timestampToDatetime, .timestamp t => give (.datetime t)
  | .timestampToTime, .timestamp t => give (.time (t % dayMicros))
  | .intervalToString, .interval m d u => text (intervalChars m d u)
  | .dateRangeToString, .range a b => text (rangeChars dateChars a b)
  | .datetimeRangeToString, .range a b => text (rangeChars datetimeChars a b)
  | .timestampRangeToString, .range a b => text (rangeChars timestampChars a b)
  | _, _ => .error .typeMismatch

def sig (f : CastFn) (ts : List SqlType) : Option SqlType := if ts = [f.source] then some f.target else none

def app (f : CastFn) : List Value → Except Err Value := strict1 f.conv

theorem orErr_judged {e : Err} {o : Option Datum} {u : SqlType} (he : e.ofPlan = false) (h : ∀ d, o = some d → d.HasType u) :
    Judged (orErr e o) u := by
  cases o with
  | none => exact he
  | some d => exact hasType_some.2 (h d rfl)

theorem int64?_judged (n : Int) : Judged (int64? n) .int64 := by
  unfold Judged; split
  · exact int64?_ok ‹_›
  · exact int64?_err ‹_›

theorem numericDatum?_typed {n : Int} (d : Datum) (h : numericDatum? n = some d) : d.HasType .numeric := by
  unfold numericDatum? at h; split at h <;> cases h; assumption

theorem bignumericDatum?_typed {n : Int} (d : Datum) (h : bignumericDatum? n = some d) : d.HasType .bignumeric := by
  unfold bignumericDatum? at h; split at h <;> cases h; assumption

theorem dateOf?_range {cs : List Char} {z : Int} (h : dateOf? cs = some z) : dateMin ≤ z ∧ z ≤ dateMax := by
  unfold dateOf? at h
  split at h
  · split at h
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨h, rfl⟩ := h; exact h.2
    · cases h
  · cases h

/-- A conversion that cannot fail gives a value of its type. -/
theorem conv_fine {f : CastFn} {d : Datum} (hf : f.always = true) (hd : d.HasType f.source) : Fine (f.conv d) f.target := by
  cases f <;> cases hf <;> cases d <;> simp only [source, Datum.HasType] at hd
  all_goals
    refine ⟨_, rfl, hasType_some.2 ?_⟩
    simp only [target, Datum.HasType, InInt64, int64Min, int64Max, numericMax, bignumericMin, bignumericMax, timestampMin,
      timestampMax, dateMin, dateMax, dayMicros] at *
  all_goals first | trivial | (split <;> decide) | omega

theorem conv_judged' {f : CastFn} {d : Datum} (hf : f.always = false) (hd : d.HasType f.source) : Judged (f.conv d) f.target := by
  cases f <;> cases hf <;> cases d <;> simp only [source, Datum.HasType] at hd
  case numericToInt.refl.numeric => exact int64?_judged _
  case bignumericToInt.refl.bignumeric => exact int64?_judged _
  case bignumericToNumeric.refl.bignumeric => exact orErr_judged rfl numericDatum?_typed
  case floatToInt.refl.float => simp only [conv]; split <;> first | exact int64?_judged _ | rfl
  case floatToNumeric.refl.float => simp only [conv]; split <;> first | exact orErr_judged rfl numericDatum?_typed | rfl
  case floatToBignumeric.refl.float => simp only [conv]; split <;> first | exact orErr_judged rfl bignumericDatum?_typed | rfl
  case stringToBool.refl.str =>
    refine orErr_judged rfl fun d h => ?_
    unfold boolOf? at h; simp only at h
    (repeat' split at h) <;> cases h <;> trivial
  case stringToDate.refl.str =>
    refine orErr_judged rfl fun d h => ?_
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨z, h, rfl⟩ := h; exact dateOf?_range h
  case bytesToString.refl.bytes =>
    refine orErr_judged rfl fun d h => ?_
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨z, h, rfl⟩ := h; trivial

theorem conv_judged {f : CastFn} {d : Datum} (hd : d.HasType f.source) : Judged (f.conv d) f.target := by
  cases hf : f.always with
  | true => exact (conv_fine hf hd).sound
  | false => exact conv_judged' hf hd

theorem judged {f : CastFn} {ts : List SqlType} {u : SqlType} {vs : List Value} (hs : f.sig ts = some u) (ht : Row.Typed vs ts) :
    Judged (f.app vs) u := by
  simp only [sig, Option.ite_none_right_eq_some, Option.some.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  obtain ⟨a, rfl, ha⟩ := typed_one ht
  rcases ha.cases with rfl | ⟨x, rfl, hx⟩
  · exact Value.null_hasType _
  · exact conv_judged hx

theorem fine {f : CastFn} {ts : List SqlType} {u : SqlType} {vs : List Value} (hs : f.sig ts = some u) (ht : Row.Typed vs ts)
    (hf : f.always = true) : Fine (f.app vs) u := by
  simp only [sig, Option.ite_none_right_eq_some, Option.some.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  obtain ⟨a, rfl, ha⟩ := typed_one ht
  rcases ha.cases with rfl | ⟨x, rfl, hx⟩
  · exact ⟨_, rfl, Value.null_hasType _⟩
  · exact conv_fine hf hx

theorem orErr_size {e : Err} {o : Option Datum} {k : SizeKind} (he : e ≠ .size k) : orErr e o ≠ .error (.size k) := by
  cases o <;> simp [orErr, give, he]

theorem int64?_size {n : Int} {k : SizeKind} : int64? n ≠ .error (.size k) := by unfold int64?; split <;> simp

theorem size {f : CastFn} {vs : List Value} {k : SizeKind} : f.app vs ≠ .error (.size k) := by
  intro h
  simp only [app, strict1] at h
  split at h
  · cases h
  · unfold conv at h
    split at h
    all_goals first
      | cases h
      | exact int64?_size h
      | exact orErr_size (e := .overflow) nofun h | exact orErr_size (e := .argument) nofun h
      | (split at h <;> first | cases h | exact int64?_size h | exact orErr_size (e := .overflow) nofun h)
  · cases h

/-- 意味: すべての変換。 -/
def all : List CastFn :=
  [.boolToInt, .boolToString, .intToBool, .intToNumeric, .intToBignumeric, .intToString, .numericToInt, .numericToBignumeric, .numericToFloat,
   .numericToString, .bignumericToInt, .bignumericToNumeric, .bignumericToFloat, .bignumericToString, .floatToInt, .floatToNumeric, .floatToBignumeric,
   .stringToBool, .stringToBytes, .stringToDate, .bytesToString, .dateToString, .dateToDatetime, .dateToTimestamp,
   .datetimeToString, .datetimeToDate, .datetimeToTime, .datetimeToTimestamp, .timeToString, .timestampToString,
   .timestampToDate, .timestampToDatetime, .timestampToTime, .intervalToString, .dateRangeToString, .datetimeRangeToString,
   .timestampRangeToString]

theorem all_get (f : CastFn) : all[f.ctorIdx]? = some f := by cases f <;> rfl

def name : CastFn → String
  | .boolToInt => "boolToInt" | .boolToString => "boolToString"
  | .intToBool => "intToBool" | .intToNumeric => "intToNumeric" | .intToBignumeric => "intToBignumeric"
  | .intToString => "intToString"
  | .numericToInt => "numericToInt" | .numericToBignumeric => "numericToBignumeric" | .numericToFloat => "numericToFloat"
  | .numericToString => "numericToString"
  | .bignumericToInt => "bignumericToInt" | .bignumericToNumeric => "bignumericToNumeric"
  | .bignumericToFloat => "bignumericToFloat" | .bignumericToString => "bignumericToString"
  | .floatToInt => "floatToInt" | .floatToNumeric => "floatToNumeric" | .floatToBignumeric => "floatToBignumeric"
  | .stringToBool => "stringToBool" | .stringToBytes => "stringToBytes" | .stringToDate => "stringToDate"
  | .bytesToString => "bytesToString"
  | .dateToString => "dateToString" | .dateToDatetime => "dateToDatetime" | .dateToTimestamp => "dateToTimestamp"
  | .datetimeToString => "datetimeToString" | .datetimeToDate => "datetimeToDate" | .datetimeToTime => "datetimeToTime"
  | .datetimeToTimestamp => "datetimeToTimestamp"
  | .timeToString => "timeToString"
  | .timestampToString => "timestampToString" | .timestampToDate => "timestampToDate"
  | .timestampToDatetime => "timestampToDatetime" | .timestampToTime => "timestampToTime"
  | .intervalToString => "intervalToString"
  | .dateRangeToString => "dateRangeToString" | .datetimeRangeToString => "datetimeRangeToString"
  | .timestampRangeToString => "timestampRangeToString"

end CastFn

instance : Family CastFn where
  sig := CastFn.sig
  forms f := [[f.source]]
  app := CastFn.app
  total := CastFn.always
  text f := "a cast of " ++ f.source.text ++ " to " ++ f.target.text
  code f := [f.ctorIdx]
  ctor f := .mk f.name []
  forms_all hs _ := by
    simp only [CastFn.sig, Option.ite_none_right_eq_some] at hs
    simp [hs.1]
  code_inj {f g} h := by
    simp only [List.cons.injEq, and_true] at h
    have := CastFn.all_get f
    rw [h, CastFn.all_get g] at this
    exact (Option.some.inj this).symm
  typed hs ht h := by have := CastFn.judged hs ht; rw [h] at this; exact this
  totals hs ht hf := by obtain ⟨v, h, _⟩ := CastFn.fine hs ht hf; exact ⟨v, h⟩
  proper hs ht h := by have := CastFn.judged hs ht; rw [h] at this; exact this
  size h := absurd h CastFn.size
  statics hs ht hf h := by obtain ⟨v, h1, _⟩ := CastFn.fine hs ht hf; rw [h1] at h; cases h

section
open CastFn
private def one (f : CastFn) (d : Datum) : Except Err Value := f.app [some d]
private def is (r : Except Err Value) (v : Value) : Bool := match r with
  | .ok w => decide (w = v)
  | _ => false
private def bad (r : Except Err Value) (e : Err) : Bool := match r with
  | .error x => decide (x = e)
  | _ => false

example : is (one numericToInt (.numeric 2500000000)) (some (.int 3)) ∧ is (one numericToInt (.numeric (-2500000000))) (some (.int (-3))) ∧
    is (one numericToInt (.numeric 2499999999)) (some (.int 2)) := by decide +kernel
example : is (one floatToInt (.float (.ofScientific 15 (-1)))) (some (.int 2)) ∧ is (one floatToInt (.float (.neg (.ofScientific 5 (-1))))) (some (.int (-1))) ∧
    bad (one floatToInt (.float .nan)) .argument ∧ bad (one floatToInt (.float (.ofScientific 1 19))) .overflow := by decide +kernel
example : is (one floatToNumeric (.float (.ofScientific 1 (-1)))) (some (.numeric 100000000)) ∧
    is (one numericToFloat (.numeric 100000000)) (some (.float (.ofScientific 1 (-1)))) ∧ bad (one floatToNumeric (.float .inf)) .argument ∧
    is (one bignumericToFloat (.bignumeric (-(10 ^ 38 : Nat)))) (some (.float (.ofInt (-1)))) := by decide +kernel
example : is (one stringToBool (.str "TrUe")) (some (.bool true)) ∧ bad (one stringToBool (.str "yes")) .argument ∧
    is (one stringToBytes (.str "©")) (some (.bytes [0xC2, 0xA9])) ∧ bad (one bytesToString (.bytes [0xFF])) .argument := by decide +kernel
example : is (one timestampToDate (.timestamp (-1))) (some (.date (-1))) ∧ is (one timestampToTime (.timestamp (-1))) (some (.time 86399999999)) ∧
    is (one dateToTimestamp (.date 1)) (some (.timestamp 86400000000)) := by decide +kernel
end

end Flowtract.GoogleSql.Core
