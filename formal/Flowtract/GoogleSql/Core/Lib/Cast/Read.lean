import Flowtract.GoogleSql.Core.Lib.Cast.Write

/-!
# Flowtract.GoogleSql.Core.Lib.Cast.Read — values read from texts

How `CAST(s AS T)` reads a STRING (Conversion functions, "CAST AS …"; the canonical formats of Data types; the literals
of Lexical structure). Where neither the documentation nor the source of GoogleSQL settles a form, the answer is
`TextRead.unsettled`: the value is left open and nothing is claimed.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 文字列を値として読んだ結果。値、読めないこと（変換は失敗する）、または、公式の文書から決まらないこと。 -/
inductive TextRead where
  | value (d : Datum)
  | fails
  | unsettled

def TextRead.ofOption : Option Datum → TextRead
  | some d => .value d
  | none => .fails

/-- 意味: 文字の並びを、`sep` のあるところで分けたもの。`sep` 自身は残さない。 -/
def splitChars (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = sep then [] :: splitChars sep cs
    else match splitChars sep cs with
      | [] => [[c]]
      | p :: ps => (c :: p) :: ps

/-- 意味: 文字の並びを、条件を満たす最初の文字の前で 2 つに分けたもの。 -/
def cutChars (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if p c then ([], c :: cs) else let r := cutChars p cs; (c :: r.1, r.2)

/-- 意味: 十進法の数字だけの、空でない並びが表す自然数。ほかの文字があるか、空なら「なし」。 -/
def natOf? (cs : List Char) : Option Nat :=
  if cs ≠ [] ∧ cs.all Char.isDigit = true then some (Nat.ofDigitChars 10 cs 0) else none

/-- 意味: `lo` 桁以上 `hi` 桁以下の数字の並びが表す自然数。 -/
def natIn? (lo hi : Nat) (cs : List Char) : Option Nat := if lo ≤ cs.length ∧ cs.length ≤ hi then natOf? cs else none

/-- 意味: 先頭の符号（`+` か `-`、無くてもよい）を外したもの。負かどうかと、残り。 -/
def signOf : List Char → Bool × List Char
  | '-' :: cs => (true, cs)
  | '+' :: cs => (false, cs)
  | cs => (false, cs)

def applySign (neg : Bool) (n : Nat) : Int := if neg then -(n : Int) else n

/-- 意味: 十六進法の 1 桁が表す数。 -/
def hexDigit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hexOf? (cs : List Char) : Option Nat :=
  if cs = [] then none else cs.foldl (fun n c => do return (← n) * 16 + (← hexDigit? c)) (some 0)

def isBlank (c : Char) : Bool := c = ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

/-- 意味: 両端の空白を除いた文字の並び。 -/
def trimBlanks (cs : List Char) : List Char := ((cs.dropWhile isBlank).reverse.dropWhile isBlank).reverse

/-- The documents say nothing about blanks around a number: a text that is a number without them is left open.

意味: 空白を含まない文字列は `read` のとおりに読む。空白を含む文字列は、両端の空白を除いても読めなければ失敗し、読めるなら、決まっていないものとする。 -/
def readTrimmed (read : List Char → TextRead) (cs : List Char) : TextRead :=
  if cs.any isBlank then match read (trimBlanks cs) with
    | .fails => .fails
    | _ => .unsettled
  else read cs

def intDatum? (i : Int) : Option Datum := if InInt64 i then some (.int i) else none

/-- A sign and digits, or a sign, `0x` and hexadecimal digits. The documents say nothing about a hexadecimal number that
does not fit.

意味: 文字列を INT64 として読むこと。符号（無くてもよい）と十進法の数字、または、符号と `0x` と十六進法の数字。範囲に収まらない数と、
ほかの形は読めない。範囲に収まらない十六進法の数は、決まっていないものとする。 -/
def readInt (cs : List Char) : TextRead :=
  let (neg, ds) := signOf cs
  match natOf? ds with
  | some n => .ofOption (intDatum? (applySign neg n))
  | none => match ds with
    | '0' :: x :: ds =>
      if x = 'x' ∨ x = 'X' then
        match hexOf? ds with
        | some n => match intDatum? (applySign neg n) with
          | some d => .value d
          | none => .unsettled
        | none => .fails
      else .fails
    | _ => .fails

/-- 意味: 分数 `n / d` に最も近い整数。ちょうど中間なら、0 から遠いほう。`d` は正の数。 -/
def roundHalfAway (n : Int) (d : Nat) : Int :=
  let q := (2 * n.natAbs + d) / (2 * d)
  if n < 0 then -(q : Int) else q

namespace NumberFact

/-- 意味: `x / u` に最も近い整数の `u` 倍。ちょうど中間なら、偶数のほう。 -/
def halfEven (x u : Int) : Int :=
  if 2 * (x % u) < u ∨ (2 * (x % u) = u ∧ x / u % 2 = 0) then x / u * u else (x / u + 1) * u

end NumberFact

/-- 意味: 十進法で書いた数。符号、小数点を除いた数字の並びが表す自然数、10 の何乗を掛けるか。 -/
structure Decimal where
  neg : Bool
  digits : Nat
  exponent : Int

/-- Up to four digits: a larger exponent is no number anybody writes, and its power would have to be computed. -/
def exponentOf (cs : List Char) : Option (Option Int) :=
  let (neg, ds) := signOf cs
  match natOf? ds with
  | none => some none
  | some n => if ds.length ≤ 4 then some (some (applySign neg n)) else none

/-- 意味: 十進法の数を読んだ結果。数、数でないこと、決まっていないこと。 -/
inductive DecimalReading where
  | number (d : Decimal)
  | fails
  | unsettled

/-- A sign, digits with at most one point among, before or after them, and an exponent.

意味: 十進法の数の読み方。符号（無くてもよい）、数字と多くても 1 つの小数点（数字は 1 つ以上）、`e` か `E` と指数（無くてもよい）。
指数が 5 桁以上のものは、決まっていないものとする。 -/
def readDecimal (cs : List Char) : DecimalReading :=
  let (neg, rest) := signOf cs
  let (mantissa, tail) := cutChars (fun c => c = 'e' || c = 'E') rest
  let whole? : Option (List Char × List Char) := match splitChars '.' mantissa with
    | [a] => some (a, [])
    | [a, b] => some (a, b)
    | _ => none
  match whole? with
  | none => .fails
  | some (a, b) => match natOf? (a ++ b) with
    | none => .fails
    | some n => match tail with
      | [] => .number ⟨neg, n, -b.length⟩
      | _ :: es => match exponentOf es with
        | some (some e) => .number ⟨neg, n, e - b.length⟩
        | some none => .fails
        | none => .unsettled

/-- 意味: 十進法の数を 10 の `scale` 乗倍し、整数に丸めた数。ちょうど中間なら、0 から遠いほうに丸める。 -/
def Decimal.scaled (d : Decimal) (scale : Nat) : Int :=
  let e := d.exponent + scale
  let n := applySign d.neg d.digits
  if 0 ≤ e then n * (10 ^ e.toNat : Nat) else roundHalfAway n (10 ^ (-e).toNat)

/-- `.5e-9` is no NUMERIC in BigQuery, `.5e-10` and `0.5e-9` are (observed). Which of these forms fail is documented nowhere.

意味: 文字列を、小数点の後ろが `scale` 桁の数として読むこと。`make` は、10 の `scale` 乗倍した整数を値にする関数で、範囲を外れれば「なし」。小数点の前に数字が無く、
指数が負のものは、決まっていないものとする。 -/
def readScaled (scale : Nat) (make : Int → Option Datum) (cs : List Char) : TextRead :=
  match readDecimal cs with
  | .number d => if (signOf cs).2.head? = some '.' ∧ (cutChars (fun c => c = 'e' || c = 'E') (signOf cs).2).2.contains '-' = true then .unsettled
    else .ofOption (make (d.scaled scale))
  | .fails => .fails
  | .unsettled => .unsettled

def numericDatum? (n : Int) : Option Datum := if -numericMax ≤ n ∧ n ≤ numericMax then some (.numeric n) else none
def bignumericDatum? (n : Int) : Option Datum := if bignumericMin ≤ n ∧ n ≤ bignumericMax then some (.bignumeric n) else none

/-- 意味: 符号、自然数、10 の何乗かで表した数に最も近い FLOAT64 の値。ちょうど中間なら、仮数が偶数のほう。大きすぎれば無限大になる。 -/
def decimalFloat (neg : Bool) (digits : Nat) (exponent : Int) : Float.Model :=
  let x := Float.Model.ofScientific digits exponent
  if neg then x.neg else x

/-- 意味: 文字列を FLOAT64 として読むこと。十進法の数か、大文字と小文字を区別せずに `inf`、`infinity`、`nan`（符号を付けられる）。無限大になるほど大きな数と、
十六進法の数、`nan(` で始まるものは、決まっていないものとする。 -/
def readFloat (cs : List Char) : TextRead :=
  let (neg, rest) := signOf cs
  let word := rest.map Char.toLower
  if word = "inf".toList ∨ word = "infinity".toList then
    .value (.float (if neg then Float.Model.inf.neg else Float.Model.inf))
  else if word = "nan".toList then .value (.float Float.Model.nan)
  else if "nan(".toList.isPrefixOf word ∨ "0x".toList.isPrefixOf word then .unsettled
  else match readDecimal cs with
    | .number d =>
      let x := decimalFloat d.neg d.digits d.exponent
      if x.isInf then .unsettled else .value (.float x)
    | .fails => .fails
    | .unsettled => .unsettled

/-- What PARSE_NUMERIC and PARSE_BIGNUMERIC take beyond CAST: commas in the whole number, blanks, a sign after the number.

意味: PARSE_NUMERIC と PARSE_BIGNUMERIC の読み方。CAST で読める文字列は同じに読む。読めない文字列のうち、数字、`,`、`.`、符号、`e`、空白だけから成るものは、
決まっていないものとし、ほかは失敗する。 -/
def readLoose (read : List Char → TextRead) (cs : List Char) : TextRead :=
  match read cs with
  | .value d => .value d
  | _ => if cs.all fun c => c.isDigit || ",.+-eE".toList.contains c || isBlank c || 128 ≤ c.toNat then .unsettled else .fails

/-! ## Dates and times -/

/-- 意味: `YYYY-[M]M-[D]D` の形の文字の並びが表す日付。1970-01-01 から何日目か。その日付が無いか、形が違えば「なし」。 -/
def dateOf? (cs : List Char) : Option Int :=
  match splitChars '-' cs with
  | [y, m, d] => match natIn? 4 4 y, natIn? 1 2 m, natIn? 1 2 d with
    | some y, some m, some d =>
      let z := daysFromCivil y m d
      if civil z = ((y : Int), (m : Int), (d : Int)) ∧ dateMin ≤ z ∧ z ≤ dateMax then some z else none
    | _, _, _ => none
  | _ => none

/-- 意味: 時刻を読んだ結果。真夜中からのマイクロ秒、読めないこと、決まっていないこと。 -/
inductive TimeReading where
  | micros (us : Nat)
  | fails
  | unsettled

/-- 意味: `[H]H:[M]M:[S]S[.F]` の形の時刻の読み方。小数の部分は 6 桁まで。秒が 60 のものは、決まっていないものとする。 -/
def readClock (cs : List Char) : TimeReading :=
  match splitChars ':' cs with
  | [h, m, s] =>
    let part : Option (List Char × Nat) := match splitChars '.' s with
      | [s] => some (s, 0)
      | [s, f] => (natIn? 1 6 f).map fun n => (s, n * 10 ^ (6 - f.length))
      | _ => none
    match natIn? 1 2 h, natIn? 1 2 m, part with
    | some h, some m, some (s, f) => match natIn? 1 2 s with
      | some s =>
        if h < 24 ∧ m < 60 ∧ s < 60 then .micros (((h * 60 + m) * 60 + s) * 1000000 + f)
        else if h < 24 ∧ m < 60 ∧ s = 60 then .unsettled
        else .fails
      | none => .fails
    | _, _, _ => .fails
  | _ => .fails

def readTime (cs : List Char) : TextRead :=
  match readClock cs with
  | .micros us => .value (.time us)
  | .fails => .fails
  | .unsettled => .unsettled

/-- The date part and what follows its separator, a blank, `T` or `t`. -/
def cutDate (cs : List Char) : List Char × List Char := cutChars (fun c => c = ' ' || c = 'T' || c = 't') cs

/-- 意味: 文字列を DATETIME として読むこと。日付だけなら、その日の 0 時。日付の後に空白か `T` か `t` を 1 つ置いて、時刻を続けられる。 -/
def readDatetime (cs : List Char) : TextRead :=
  let (day, rest) := cutDate cs
  match dateOf? day with
  | none => .fails
  | some z => match rest with
    | [] => .value (.datetime (z * dayMicros))
    | _ :: clock => match readClock clock with
      | .micros us => .value (.datetime (z * dayMicros + us))
      | .fails => .fails
      | .unsettled => .unsettled

/-- 意味: 符号の後に `H[H]`、`H[H]:MM`、`HHMM` の形で書いた、UTC との差。マイクロ秒。14 時間まで。ほかの書き方は「なし」。 -/
def signedOffset? (cs : List Char) : Option Int :=
  match cs with
  | c :: ds =>
    if c = '+' ∨ c = '-' then
      let parts : Option (Nat × Nat) := match splitChars ':' ds with
        | [[a, b, c, d]] => match natIn? 2 2 [a, b], natIn? 2 2 [c, d] with
          | some h, some m => some (h, m)
          | _, _ => none
        | [h] => (natIn? 1 2 h).map (·, 0)
        | [h, m] => match natIn? 1 2 h, natIn? 2 2 m with
          | some h, some m => some (h, m)
          | _, _ => none
        | _ => none
      match parts with
      | some (h, m) => if m < 60 ∧ h * 60 + m ≤ 840 then some (applySign (c = '-') ((h * 60 + m) * 60000000)) else none
      | none => none
    else none
  | [] => none

/-- 意味: 時刻の後に書いた、UTC との差。マイクロ秒。何も無いもの、`Z`、` UTC` は 0、`+HH`、`+HHMM`、`-HH:MM` は書いてあるとおりの差（`signedOffset?`）。
` UTC` の後に差を続けた ` UTC+9` も、その差。ほかの書き方（時間帯の名前など）は「なし」。 -/
def offsetOf? (cs : List Char) : Option Int :=
  match cs with
  | [] | ['Z'] | ['z'] | [' ', 'U', 'T', 'C'] => some 0
  | ' ' :: 'U' :: 'T' :: 'C' :: cs => signedOffset? cs
  | cs => signedOffset? cs

def isClockChar (c : Char) : Bool := c.isDigit || c = ':' || c = '.'

def stampRead (t : Int) : TextRead := .ofOption (if timestampMin ≤ t ∧ t ≤ timestampMax then some (.timestamp t) else none)

/-- The rules are those of `ParseStringToTimestampParts` in the source of GoogleSQL (`date_time_util.cc`): behind the date and one separator there is a
time with its seconds, or an offset with its sign, and nothing else; a name of a time zone needs a time before it; and no blank stands between a time
and an offset. BigQuery gave the same for each of these forms (observed 2026-12-26; finitely many texts).

意味: 文字列を TIMESTAMP として読むこと。DATETIME と同じ形に、UTC との差を続けられる。何も続けなければ UTC。日付だけの後には、空白を 1 つ置いて、
符号の付いた差だけを続けられる。日付だけや、秒の無い時刻に時間帯の名前を続けたもの、時刻と差の間に空白があるものは、失敗する。時刻に時間帯の名前などを続けたものと、
年が 5 桁のもの、日付が 0000-12-31 のもの（UTC との差によっては、TIMESTAMP の範囲に入る）、ほかの書き方の差は、決まっていないものとする。 -/
def readTimestamp (cs : List Char) : TextRead :=
  let (day, rest) := cutDate cs
  match dateOf? day with
  | none => if (cutChars (· = '-') day).1.length = 5 ∨ day = "0000-12-31".toList then .unsettled else .fails
  | some z => match rest with
    | [] => .value (.timestamp (z * dayMicros))
    | [_] => .fails
    | sep :: c :: tail =>
      if c = '+' ∨ c = '-' then match sep, signedOffset? (c :: tail) with
        | ' ', some o => stampRead (z * dayMicros - o)
        | _, _ => .unsettled
      else if !c.isDigit then .fails
      else
        let (clock, zone) := cutChars (fun c => !isClockChar c) (c :: tail)
        match readClock clock with
        | .micros us => match offsetOf? zone with
          | some o => stampRead (z * dayMicros + us - o)
          | none => match zone with
            | ' ' :: '+' :: _ | ' ' :: '-' :: _ => .fails
            | _ => .unsettled
        | .fails => .fails
        | .unsettled => .unsettled

/-! ## Intervals and ranges -/

/-- 意味: 文字列を INTERVAL として読むこと。`年-月 日 時:分:秒` の形（月は 12 未満、分と秒は 60 未満、秒の小数点の後は
9 桁まで）だけを定め、省いた形や ISO 8601 の形など、
ほかの文字列は決まっていないものとする。 -/
def readInterval (cs : List Char) : TextRead :=
  match splitChars ' ' cs with
  | [ym, d, clock] =>
    let (negMonths, ym) := signOf ym
    let (negDays, d) := signOf d
    let (negClock, clock) := signOf clock
    let hms := match splitChars ':' clock with
      | [h, m, s] => match splitChars '.' s with
        | [s] => some (h, m, s, 0)
        | [s, f] => (natIn? 1 9 f).map fun n => (h, m, s, n * 10 ^ (9 - f.length))
        | _ => none
      | _ => none
    match splitChars '-' ym, hms with
    | [y, m], some (h, mi, s, f) => match natIn? 1 5 y, natIn? 1 2 m, natIn? 1 7 d, natIn? 1 8 h, natIn? 1 2 mi, natIn? 1 2 s with
      | some y, some m, some d, some h, some mi, some s =>
        let v := Datum.interval (applySign negMonths (y * 12 + m)) (applySign negDays d)
          (applySign negClock (((h * 60 + mi) * 60 + s) * 1000000000 + f))
        if m < 12 ∧ mi < 60 ∧ s < 60 ∧ v.HasType .interval then .value v else .unsettled
      | _, _, _, _, _, _ => .unsettled
    | _, _ => .unsettled
  | _ => .unsettled

/-- 意味: 範囲の端を読んだ結果。端の値、端が無いこと、読めないこと、決まっていないこと。 -/
inductive BoundReading where
  | bound (x : Option Int)
  | fails
  | unsettled

/-- 意味: DATE、DATETIME、TIMESTAMP の値が持つ、日やマイクロ秒の数。 -/
def Datum.point? : Datum → Option Int
  | .date x | .datetime x | .timestamp x => some x
  | _ => none

def readPoint (r : RangeOf) (cs : List Char) : TextRead :=
  match r with
  | .date => .ofOption ((dateOf? cs).map .date)
  | .datetime => readDatetime cs
  | .timestamp => readTimestamp cs

def readBound (r : RangeOf) (cs : List Char) : BoundReading :=
  if cs = "UNBOUNDED".toList ∨ cs = "NULL".toList then .bound none
  else match readPoint r cs with
    | .value d => match d.point? with
      | some x => .bound (some x)
      | none => .unsettled
    | .fails => .unsettled
    | .unsettled => .unsettled

/-- 意味: 文字列を RANGE として読むこと。`[始まり, 終わり)` の形で、端は値か `UNBOUNDED` か `NULL`。始まりが終わりより前でなければ失敗する。端が
読めないものなど、ほかの文字列は決まっていないものとする。 -/
def readRange (r : RangeOf) (cs : List Char) : TextRead :=
  match cs with
  | '[' :: cs => match splitChars ',' cs with
    | [a, ' ' :: b] =>
      if b.getLast? = some ')' then
        match readBound r a, readBound r b.dropLast with
        | .bound a, .bound b => .ofOption (if r.Holds a b then some (.range a b) else none)
        | _, _ => .unsettled
      else .unsettled
    | _ => .unsettled
  | _ => .unsettled

/-! ## Examples: the values of the documentation and of the source of GoogleSQL -/

section
private def shows (r : TextRead) (d : Option Datum) : Bool := match r, d with
  | .value a, some b => a.beq b
  | .fails, none => true
  | _, _ => false
private def opens (r : TextRead) : Bool := match r with
  | .unsettled => true
  | _ => false

example : shows (readTrimmed readInt "0x123".toList) (some (.int 291)) ∧ shows (readTrimmed readInt "-0x123".toList) (some (.int (-291))) ∧
    shows (readTrimmed readInt "007".toList) (some (.int 7)) ∧ shows (readTrimmed readInt "1.0".toList) none ∧
    shows (readTrimmed readInt "apple".toList) none ∧ shows (readTrimmed readInt "".toList) none ∧
    shows (readTrimmed readInt "9223372036854775808".toList) none ∧ shows (readTrimmed readInt "a b".toList) none ∧
    opens (readTrimmed readInt " 1".toList) := by decide +kernel
example : shows (readScaled 9 numericDatum? "1.0123456789".toList) (some (.numeric 1012345679)) ∧
    shows (readScaled 9 numericDatum? "12.34E27".toList) (some (.numeric 12340000000000000000000000000000000000)) ∧
    shows (readScaled 9 numericDatum? "-.5".toList) (some (.numeric (-500000000))) ∧
    shows (readScaled 9 numericDatum? "123.45e-1".toList) (some (.numeric 12345000000)) ∧
    shows (readScaled 9 numericDatum? "$12.34".toList) none ∧ shows (readScaled 9 numericDatum? "1e30".toList) none ∧
    opens (readScaled 9 numericDatum? "-.5e-9".toList) ∧ shows (readScaled 9 numericDatum? "0.5e-9".toList) (some (.numeric 1)) ∧
    shows (readScaled 9 numericDatum? ".25e1".toList) (some (.numeric 2500000000)) ∧ shows (readScaled 9 numericDatum? ".".toList) none ∧ shows (readScaled 9 numericDatum? "e1".toList) none := by decide +kernel
example : shows (readFloat "-1.5e3".toList) (some (.float (.ofInt (-1500)))) ∧ shows (readFloat "-INF".toList) (some (.float Float.Model.inf.neg)) ∧
    shows (readFloat "0.1".toList) (some (.float (.ofBits 0x3FB999999999999A))) ∧ shows (readFloat "N/A".toList) none ∧
    shows (readFloat "2.2250738585072011e-308".toList) (some (.float (.ofBits 0x000FFFFFFFFFFFFF))) ∧
    shows (readFloat "9007199254740993".toList) (some (.float (.ofBits 0x4340000000000000))) ∧ opens (readFloat "1e400".toList) := by decide +kernel
example : dateOf? "2026-12-22".toList = some 20809 ∧ dateOf? "2014-9-7".toList = some 16320 ∧ dateOf? "2023-02-29".toList = none ∧
    dateOf? "2024-02-29".toList = some 19782 ∧ dateOf? "0000-01-01".toList = none ∧ dateOf? "2020-01-01 ".toList = none := by decide +kernel
example : shows (readTime "12:34:56.789".toList) (some (.time 45296789000)) ∧ shows (readTime "24:00:00".toList) none ∧
    opens (readTime "23:59:60".toList) := by decide +kernel
example : shows (readTimestamp "2020-06-02 17:00:53.110+00:00".toList) (some (.timestamp 1591117253110000)) ∧
    shows (readTimestamp "2014-09-27T12:30:00+08".toList) (some (.timestamp 1411792200000000)) ∧
    shows (readTimestamp "2008-12-25 15:30:00-08:00".toList) (some (.timestamp 1230247800000000)) ∧
    opens (readTimestamp "2008-12-25 15:30:00 America/Los_Angeles".toList) ∧
    opens (readTimestamp "0000-12-31 23:00:00-02".toList) ∧ shows (readTimestamp "0000-00-00 00:00:00".toList) none ∧
    shows (readTimestamp "2020-06-02 17:00:53.1234567".toList) none := by decide +kernel
/-- Observed of BigQuery 2026-12-26: the texts that are no TIMESTAMP, and those that are the same instant. -/
example : ["2020-01-01 UTC", "2020-01-01 Asia/Tokyo", "2020-01-01 00:00 UTC", "2020-01-01+09", "2020-01-01Z", "2020-01-01 00:00:00 +09:00",
      "2020-01-01 00:00:00 +0900", "2020-01-01 "].all (fun s => shows (readTimestamp s.toList) none) ∧
    ["2020-01-01 +09", "2020-01-01 +0900", "2020-01-01 +09:00", "2020-01-01 00:00:00+0900", "2020-01-01 00:00:00+9", "2020-01-01 00:00:00 UTC+9"].all
      (fun s => shows (readTimestamp s.toList) (some (.timestamp 1577804400000000))) ∧
    shows (readTimestamp "2020-01-01 00:00:00-0930".toList) (some (.timestamp 1577871000000000)) ∧
    shows (readTimestamp "2020-01-01 00:00:00 UTC".toList) (some (.timestamp 1577836800000000)) ∧
    ["2020-01-01 00:00:00+900", "2020-01-01 00:00:00+1500", "2020-01-01 00:00:00+0960", "2020-01-01 00:00:60"].all (fun s => opens (readTimestamp s.toList)) := by
  decide +kernel
example : ["2020-01-01 UTC", "2020-01-01 +09", "2020-01-01 00:00:00+0900", "2020-01-01 00:00:00 UTC", "2020-01-01 "].all
    (fun s => shows (readDatetime s.toList) none && (dateOf? s.toList).isNone) ∧
    opens (readRange .timestamp "[2020-01-01 UTC, 2020-01-02 UTC)".toList) := by decide +kernel
example : shows (readInterval "1-2 3 10:20:30.456".toList) (some (.interval 14 3 37230456000000)) ∧
    shows (readInterval "-1-0 -3 -4:5:6".toList) (some (.interval (-12) (-3) (-14706000000000))) ∧ opens (readInterval "P1Y".toList) := by decide +kernel
example : shows (readInterval "0-0 0 -0:0:0.0000009".toList) (some (.interval 0 0 (-900))) ∧
    shows (readInterval "0-0 0 87840000:0:0".toList) (some (.interval 0 0 316224000000000000000)) ∧
    opens (readInterval "0-0 0 87840000:0:0.000000001".toList) ∧ opens (readInterval "0-0 0 0:0:0.1234567890".toList) := by decide +kernel
example : shows (readRange .date "[2020-01-01, 2020-01-02)".toList) (some (.range (some 18262) (some 18263))) ∧
    shows (readRange .date "[2020-01-01, NULL)".toList) (some (.range (some 18262) none)) ∧
    shows (readRange .date "[2020-01-02, 2020-01-01)".toList) none := by decide +kernel
end

end Flowtract.GoogleSql.Core
