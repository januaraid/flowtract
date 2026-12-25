import Flowtract.GoogleSql.Core.Builtin.Shape
import Flowtract.GoogleSql.Core.Lib.Cast

/-!
# Flowtract.GoogleSql.Core.Builtin.Cast — conversions of which some results are not settled

Texts read as numbers, times, intervals and ranges, and FLOAT64 written as a text (Conversion functions, "CAST AS …",
PARSE_NUMERIC, PARSE_BIGNUMERIC). For the texts of the documented formats the value is known; it is open for a named time
zone, a 60th second, blanks around a number and the other forms `TextRead.unsettled` names.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 型の変換のうち、一部の値について結果を定めていないもの。名前は、元の型と先の型。 -/
inductive CastFact where
  | stringToInt
  | stringToNumeric
  | stringToBignumeric
  | stringToFloat
  | stringToTime
  | stringToDatetime
  | stringToTimestamp
  | stringToInterval
  | stringToDateRange
  | stringToDatetimeRange
  | stringToTimestampRange
  | floatToString
  | parseNumeric
  | parseBignumeric
  deriving DecidableEq, Repr

/-- FLOAT64 as a text: whole numbers of up to 15 digits, which every way of writing the shortest or the first 15 digits
writes alike. The text of a zero is open: BigQuery was seen to write `-0` for a computed -0.0, `0` for a constant one and `0` after it was
stored in a table, and a zero of the model may have the other sign in BigQuery, because a table never holds -0.0 (`Core.Stored`).

意味: FLOAT64 の値の書き方。0 でなく、絶対値が 10¹⁵ より小さい整数は、整数として書く。0 と、ほかの値は、決まっていないものとする。 -/
def writeFloat (x : Float.Model) : TextRead :=
  match floatScaled? 1 x with
  | some n =>
    if n ≠ 0 ∧ n.natAbs < 10 ^ 15 ∧ Float.Model.ofInt n = x then .value (.str (String.ofList (intChars n))) else .unsettled
  | none => .unsettled

namespace CastFact

def source : CastFact → SqlType
  | .floatToString => .float64
  | _ => .string

def target : CastFact → SqlType
  | .stringToInt => .int64
  | .stringToNumeric | .parseNumeric => .numeric
  | .stringToBignumeric | .parseBignumeric => .bignumeric
  | .stringToFloat => .float64
  | .stringToTime => .time
  | .stringToDatetime => .datetime
  | .stringToTimestamp => .timestamp
  | .stringToInterval => .interval
  | .stringToDateRange => .range .date
  | .stringToDatetimeRange => .range .datetime
  | .stringToTimestampRange => .range .timestamp
  | .floatToString => .string

/-- 意味: 文字列の読み方。 -/
def readText : CastFact → List Char → TextRead
  | .stringToInt => readTrimmed readInt
  | .stringToNumeric => readTrimmed (readScaled 9 numericDatum?)
  | .stringToBignumeric => readTrimmed (readScaled 38 bignumericDatum?)
  | .stringToFloat => readTrimmed readFloat
  | .stringToTime => readTime
  | .stringToDatetime => readDatetime
  | .stringToTimestamp => readTimestamp
  | .stringToInterval => readInterval
  | .stringToDateRange => readRange .date
  | .stringToDatetimeRange => readRange .datetime
  | .stringToTimestampRange => readRange .timestamp
  | .parseNumeric => readLoose (readScaled 9 numericDatum?)
  | .parseBignumeric => readLoose (readScaled 38 bignumericDatum?)
  | .floatToString => fun _ => .unsettled

/-- 意味: NULL でない値の変換。値、失敗、または、決まっていないこと。 -/
def read : CastFact → Datum → TextRead
  | .floatToString, .float x => writeFloat x
  | .floatToString, _ => .unsettled
  | f, .str s => f.readText s.toList
  | _, _ => .unsettled

/-- 意味: 値を定めている引数での結果。NULL には NULL。 -/
def known (f : CastFact) : List Value → Option (Except Err Value)
  | [none] => some (.ok none)
  | [some d] => match f.read d with
    | .value e => if e.HasType f.target then some (.ok (some e)) else none
    | .fails => if f = .floatToString then none else some (.error .argument)
    | .unsettled => none
  | _ => none

/-- 意味: 型変換（CAST）でなく、名前のある関数であること。 -/
def isParse (f : CastFact) : Bool := f = .parseNumeric || f = .parseBignumeric

def text : CastFact → String
  | .parseNumeric => "PARSE_NUMERIC"
  | .parseBignumeric => "PARSE_BIGNUMERIC"
  | f => "a cast of " ++ f.source.text ++ " to " ++ f.target.text

/-- 意味: 結果について言えること。FLOAT64 の 0 を文字列にしたものは、`0` か `-0` である。ほかの変換と、ほかの値では、何も述べない。 -/
def fact (f : CastFact) (vs : List Value) (d : Datum) : Bool :=
  (f.known vs).isSome || match f, vs with
    | .floatToString, [some (.float x)] => !x.beq (.ofInt 0) || d == .str "0" || d == .str "-0"
    | _, _ => true

/-- 意味: `fact` に合う結果の 1 つ。 -/
def sample : CastFact → Datum
  | .floatToString => .str "0"
  | f => f.target.someValue

/-- The page calls the text of a FLOAT64 approximate, and does not say how a text is rounded to a FLOAT64.

意味: 結果が、変換する値のほかに依るもの。TIMESTAMP として読む文字列は、規則の変わりうるタイムゾーンの名前を含みうる。含まなければ、既定のタイムゾーンで読む。
FLOAT64 を書いた文字列と、文字列から読む FLOAT64 は、BigQuery の版に依る。 -/
def rests : CastFact → RestsOn
  | .stringToTimestamp | .stringToTimestampRange => .always [.zoneRules, .defaultZone]
  | .floatToString | .stringToFloat => .always [.engine]
  | .stringToInt | .stringToNumeric | .stringToBignumeric | .stringToTime | .stringToDatetime | .stringToInterval
  | .stringToDateRange | .stringToDatetimeRange | .parseNumeric | .parseBignumeric => []

def entry (f : CastFact) : Entry :=
  { Entry.of f.text [[f.source]] f.target with
    strict := true, nonNull := true
    known := f.known, total := decide (f = .floatToString), fails := Entry.outside f.known, fact := f.fact, sample := fun _ => f.sample }

theorem fact_known {f : CastFact} {vs : List Value} {r : Except Err Value} (h : f.known vs = some r) (d : Datum) : f.fact vs d = true := by
  unfold fact
  simp only [h, Option.isSome_some, Bool.true_or]

theorem sample_ok (f : CastFact) (vs : List Value) : f.sample.HasType f.target ∧ f.fact vs f.sample = true := by
  constructor
  · cases f with
    | floatToString => exact trivial
    | _ => dsimp only [sample]; exact SqlType.someValue_hasType _
  · unfold fact
    rw [Bool.or_eq_true]
    refine .inr ?_
    cases f with
    | floatToString => split <;> first | simp [sample] | rfl
    | _ => rfl

theorem known_error {f : CastFact} {vs : List Value} {x : Err} (h : f.known vs = some (.error x)) : f ≠ .floatToString ∧ x = .argument := by
  unfold known at h
  split at h
  · cases h
  · split at h
    · split at h <;> cases h
    · split at h <;> cases h; exact ⟨‹_›, rfl⟩
    · cases h
  · cases h

theorem entry_ok (f : CastFact) : f.entry.Ok := by
  refine Entry.ok_of (takes := (decide <| · ∈ [[f.source]])) (u := f.target) rfl rfl
    (fun h _ => by simpa [entry, Entry.of, Entry.giving] using h) (fun {ts vs r} _ _ h => ?_) (fun h => (known_error h).2)
    (fun h h' => by have := h'.2.2.1; simp [entry, Entry.outside, Entry.gives, show f.known _ = _ from h] at this) f.sample_ok
  change f.known vs = some r at h
  refine ⟨?_, fun x hx => (known_error (hx ▸ h)).2⟩
  match r, h with
  | .error x, h =>
    obtain ⟨hf, rfl⟩ := known_error h
    refine ⟨fun _ hn => ?_, by simp [entry, hf], by simp [entry, Entry.outside, Entry.gives, h], rfl⟩
    unfold known at h
    split at h <;> simp at h hn
  | .ok none, h =>
    refine .inr ?_
    unfold known at h
    split at h
    · simp
    · (repeat' split at h) <;> cases h
    · cases h
  | .ok (some d), h =>
    have hf : f.entry.fact vs d = true := fact_known h d
    suffices hs : (f.entry.strict = true → none ∉ vs) ∧ d.HasType f.target from ⟨hs.1, hs.2, hf⟩
    unfold known at h
    split at h
    · cases h
    · split at h
      · split at h <;> cases h; exact ⟨by simp, ‹_›⟩
      · split at h <;> cases h
      · cases h
    · cases h

def all : List CastFact :=
  [.stringToInt, .stringToNumeric, .stringToBignumeric, .stringToFloat, .stringToTime, .stringToDatetime, .stringToTimestamp,
   .stringToInterval, .stringToDateRange, .stringToDatetimeRange, .stringToTimestampRange, .floatToString, .parseNumeric, .parseBignumeric]

theorem all_get (f : CastFact) : all[f.ctorIdx]? = some f := by cases f <;> rfl

def name : CastFact → String
  | .stringToInt => "stringToInt"
  | .stringToNumeric => "stringToNumeric"
  | .stringToBignumeric => "stringToBignumeric"
  | .stringToFloat => "stringToFloat"
  | .stringToTime => "stringToTime"
  | .stringToDatetime => "stringToDatetime"
  | .stringToTimestamp => "stringToTimestamp"
  | .stringToInterval => "stringToInterval"
  | .stringToDateRange => "stringToDateRange"
  | .stringToDatetimeRange => "stringToDatetimeRange"
  | .stringToTimestampRange => "stringToTimestampRange"
  | .floatToString => "floatToString"
  | .parseNumeric => "parseNumeric"
  | .parseBignumeric => "parseBignumeric"

end CastFact

instance : Partly CastFact where
  entry := CastFact.entry
  rests := CastFact.rests
  code f := [f.ctorIdx]
  ctor f := .mk f.name []
  all := CastFact.all
  code_inj {f g} h := by
    simp only [List.cons.injEq, and_true] at h
    have := CastFact.all_get f
    rw [h, CastFact.all_get g] at this
    exact (Option.some.inj this).symm
  ok := CastFact.entry_ok

section
private def one (f : CastFact) (d : Datum) : Option (Except Err Value) := f.known [some d]
private def is (r : Option (Except Err Value)) (v : Value) : Bool := match r with
  | some (.ok w) => decide (w = v)
  | _ => false
private def bad (r : Option (Except Err Value)) : Bool := match r with
  | some (.error _) => true
  | _ => false

-- a zero of either sign: the text is open, and is `0` or `-0`
example : (one .floatToString (.float (.ofInt 0))).isNone ∧ CastFact.fact .floatToString [some (.float (.ofInt 0))] (.str "-0") = true ∧
    CastFact.fact .floatToString [some (.float (.neg (.ofInt 0)))] (.str "0.0") = false := by decide +kernel
example : is (one .floatToString (.float (.ofInt 1))) (some (.str "1")) ∧
    (one .floatToString (.float (.neg (.ofInt 0)))).isNone ∧
    is (one .floatToString (.float (.ofInt (-120)))) (some (.str "-120")) ∧ (one .floatToString (.float (.ofScientific 5 (-1)))).isNone ∧
    (one .floatToString (.float .nan)).isNone ∧ (one .floatToString (.float (.ofScientific 1 15))).isNone := by decide +kernel
example : bad (one .stringToInt (.str "apple")) ∧ is (one .stringToInt (.str "0x123")) (some (.int 291)) := by decide +kernel
example : is (one .parseNumeric (.str "123.45")) (some (.numeric 123450000000)) ∧ bad (one .parseNumeric (.str "$12.34")) ∧
    (one .parseNumeric (.str "12.34e-1-")).isNone ∧ (one .parseNumeric (.str "  1,2,,3,.45 + ")).isNone := by decide +kernel
end

end Flowtract.GoogleSql.Core
