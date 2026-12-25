import Flowtract.GoogleSql.Core.Builtin.Time.Format
import Flowtract.GoogleSql.Core.Builtin

/-!
# Flowtract.GoogleSql.Core.Builtin.CastFormat — `CAST(… AS … FORMAT …)`: which formats cannot fail, and what they write

Source: the page "Format elements" of the documentation ("Format clause for CAST"). How a format is split into elements — the longest name
first, whatever the case of the letters — and that writing a date or a time fails for the format alone is taken from the source of GoogleSQL
(`cast_date_time.cc`), because the page does not say it.

The value is open where the page contradicts itself or the source: `DAY` (padded or not), `D` (the first day of the week), `FFn` (rounded or
cut). It is open too for the offset of a time zone, for `A.M.` and `P.M.`, and for names that are not written in capitals.
-/

namespace Flowtract.GoogleSql.Core.CastFormat

/-- 意味: 書式の 1 つの部分。`text` は、そのまま書く文字。`part` は、名前が `name` の要素で、`capital` は、大文字だけで書かれていること。 -/
inductive Piece where
  | text (cs : List Char)
  | part (name : String) (capital : Bool)
  deriving DecidableEq, Repr

/-- All names of elements, the supported and the others, the longer ones first: a name that is not supported must not be read as two that are. -/
def names : List String :=
  ["Y,YYY", "SYYYY", "SYEAR", "MONTH", "SSSSS",
   "YYYY", "RRRR", "IYYY", "YEAR", "HH12", "HH24", "FF10", "FF11", "FF12", "A.M.", "P.M.", "A.D.", "B.C.", "SPTH", "THSP",
   "YYY", "IYY", "MON", "DDD", "DAY", "FF1", "FF2", "FF3", "FF4", "FF5", "FF6", "FF7", "FF8", "FF9", "TZH", "TZM", "SCC",
   "YY", "RR", "IY", "MM", "RM", "DD", "DY", "HH", "MI", "SS", "AM", "PM", "CC", "IW", "WW", "AD", "BC", "SP", "TH", "FM",
   "Y", "I", "D", "J", "Q", "W"]

example : names.Pairwise fun a b => b.toList.length ≤ a.toList.length := by decide +kernel

/-- The text up to the closing quote, and what follows. Only `\"` and `\\` are escapes. -/
def unquote (seen : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: rest => some (seen.reverse, rest)
  | '\\' :: '"' :: rest => unquote ('"' :: seen) rest
  | '\\' :: '\\' :: rest => unquote ('\\' :: seen) rest
  | '\\' :: _ => none
  | c :: rest => unquote (c :: seen) rest

/-- 意味: 書式の最初の部分と、残り。どの要素でもなければ「なし」。 -/
def first : List Char → Option (Piece × List Char)
  | [] => none
  | '"' :: cs => (unquote [] cs).map fun r => (.text r.1, r.2)
  | c :: cs =>
    if "-./,';: ".toList.contains c then some (.text [c], cs)
    else
      let capitals := ((c :: cs).take 5).map Char.toUpper
      (names.find? fun n => n.toList.isPrefixOf capitals).map fun n =>
        (.part n (n.toList.isPrefixOf (c :: cs)), (c :: cs).drop n.toList.length)

/-- The number bounds the parts. -/
def pieces : Nat → List Char → Option (List Piece)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, c :: cs => match first (c :: cs) with
    | some (p, rest) => (pieces n rest).map (p :: ·)
    | none => none

/-- 意味: 書式を、部分の並びに分けたもの。要素でない文字があれば「なし」。 -/
def split (f : String) : Option (List Piece) := pieces f.toList.length f.toList

def dayParts : List String := ["YYYY", "YYY", "YY", "Y", "RRRR", "RR", "MM", "MON", "MONTH", "D", "DD", "DDD", "DAY", "DY"]
def timeParts : List String :=
  ["HH", "HH12", "HH24", "MI", "SS", "SSSSS", "FF1", "FF2", "FF3", "FF4", "FF5", "FF6", "FF7", "FF8", "FF9", "AM", "PM", "A.M.", "P.M."]

/-- 意味: 型 `a` の値を書くときに使える要素の名前。日付も時刻も持たない型には無い。 -/
def partsOf : SqlType → List String
  | .date => dayParts
  | .time => timeParts
  | .datetime => dayParts ++ timeParts
  | .timestamp => dayParts ++ timeParts ++ ["TZH", "TZM"]
  | _ => []

/-- 意味: 型 `a` の日付や時刻を、書式 `f` で書けること。書式のどの部分も、文字か、その型に使える要素で、書式が長すぎない（1,000 文字以下）。 -/
def writes (a : SqlType) (f : String) : Bool :=
  !(partsOf a).isEmpty && decide (f.toList.length ≤ 1000) && match split f with
    | some ps => ps.all fun
      | .text _ => true
      | .part n _ => (partsOf a).contains n
    | none => false

/-- 意味: 書式の英小文字を、大文字に変えたもの。BYTES と STRING の間の変換の書式は、大文字と小文字を区別しない。 -/
def upper (f : String) : String := String.ofList (f.toList.map Char.toUpper)

/-- `BASE32` is left out: the page lists it, the source of GoogleSQL (`string.cc`, `GetConversionFuncMap`) does not know it.

意味: 型 `a` から `t` への、書式 `f` での変換が、`a` のどの値でも失敗しないと分かっていること。 -/
def steady : SqlType → SqlType → String → Bool
  | .bytes, .string, f => ["HEX", "BASE2", "BASE8", "BASE16", "BASE64", "BASE64M"].contains (upper f)
  | .string, .bytes, f => ["UTF-8", "UTF8"].contains (upper f)
  | a, .string, f => writes a f
  | _, _, _ => false

/-- 意味: `CAST(値 AS t FORMAT 書式 AT TIME ZONE タイムゾーン)` が失敗しうること。`a` は値の型。タイムゾーンは、TIMESTAMP を文字列にするときの、
知っているものだけを、失敗しないものとする。 -/
def fails (a t : SqlType) : List Value → Bool
  | [_, some (.str f)] => !steady a t f
  | [_, some (.str f), some (.str z)] => !(decide (a = .timestamp ∧ t = .string) && steady a t f && (zoneOf z).isSome)
  | _ => true

/-- A text becomes a DATE, a DATETIME or a TIMESTAMP with the year and the month of the moment of the query where the format does not give them, and the
year of `YYY`, `YY`, `Y` and `RR` is completed from it (page "Format elements", "Format string as year part" and "as month part"; the source:
`ParseTimeWithFormatElements` in `cast_date_time.cc`). Of `YYYY` the page has an example that completes the text `18` to 2018, the source reads the
year 18. So the year counts as given only where the format begins with it and the text with four digits. All else a format leaves out has a fixed
value: the first day, midnight. A TIME takes nothing from the clock.

意味: `CAST(値 AS t FORMAT 書式)` の引数から、足りない年や月を補わないと分かること。書式が 4 桁の年で始まって月も含み、文字列が 4 つ以上の数字で始まるとき
だけ、そうである。

例: `CAST('2024-02-03' AS DATE FORMAT 'YYYY-MM-DD')` はそうである。`CAST('03' AS DATE FORMAT 'DD')` は、実行した月の 3 日になるので、そうでない。 -/
def dated : List Value → Bool
  | some (.str s) :: some (.str f) :: _ => match split f with
    | some (.part y _ :: ps) => ["YYYY", "RRRR"].contains y && decide (4 ≤ (s.toList.takeWhile fun c => '0' ≤ c && c ≤ '9').length) &&
        ps.any fun
          | .part m _ => ["MM", "MON", "MONTH"].contains m
          | .text _ => false
    | _ => false
  | _ => false

/-- 意味: 型 `t` への、書式を指定した変換の結果が、引数のほかに依るもの。文字列から DATE、DATETIME、TIMESTAMP への変換では、足りない年や月を、実行した時点から、
既定のタイムゾーンで補うことがある。TIMESTAMP の読み書きは、タイムゾーンの引数があればその規則に、無ければ既定のタイムゾーンに依る。FLOAT64 を書いた文字列と、
文字列から読んだ FLOAT64 は、BigQuery の版に依る。 -/
def rests (t : SqlType) : RestsOn :=
  (if t = .date ∨ t = .datetime ∨ t = .timestamp then RestsOn.when (fun vs => !dated vs) [.moment, .defaultZone] else []) ++
  (if t = .timestamp then RestsOn.always [.defaultZone] else RestsOn.when (Datum.anyHolds (·.isTimestamp)) [.defaultZone]) ++
  (if t = .float64 then RestsOn.always [.engine] else RestsOn.when (Datum.anyHolds (·.isFloat)) [.engine]) ++ RestsOn.when (fun vs => decide (2 < vs.length)) [.zoneRules]

/-! ## Values -/

/-- The elements that write what an element of `FORMAT_DATE` or `FORMAT_TIME` writes. -/
def dayDigits : List (String × Char) := [("MM", 'm'), ("DD", 'd'), ("DDD", 'j')]
def dayNames : List (String × Char) := [("MON", 'b'), ("MONTH", 'B'), ("DY", 'a')]
def timeDigits : List (String × Char) := [("HH24", 'H'), ("HH", 'I'), ("HH12", 'I'), ("MI", 'M'), ("SS", 'S')]
def halfDays : List (String × Char) := [("AM", 'p'), ("PM", 'p')]
/-- The last digits of the year, and how many. -/
def yearDigits : List (String × Nat) := [("YYY", 3), ("YY", 2), ("RR", 2), ("Y", 1)]

/-- 意味: 書式の 1 つの部分が書く文字。書き方をここで定めていない要素では「なし」。 -/
def Piece.write (x : Moment) : Piece → Option (List Char)
  | .text cs => some cs
  | .part n capital =>
    let year := if n = "YYYY" ∨ n = "RRRR" then x.day.map fun d => padChars 4 (civil d).1.toNat
      else (yearDigits.lookup n).bind fun k => x.day.map fun d => padChars k ((civil d).1.toNat % 10 ^ k)
    let day := (dayDigits.lookup n).bind fun c => x.day.bind fun d => dayElement d c
    let time := (timeDigits.lookup n).bind fun c => x.time.bind fun t => timeElement t c
    let seconds := if n = "SSSSS" then x.time.map fun t => padChars 5 (t / 1000000).toNat else none
    let named := if capital then
        ((dayNames.lookup n).bind fun c => x.day.bind fun d => (dayElement d c).map (·.map Char.toUpper)).or
          ((halfDays.lookup n).bind fun c => x.time.bind fun t => timeElement t c)
      else none
    year.or (day.or (time.or (seconds.or named)))

/-- 意味: 書く値の、日付と時刻。TIMESTAMP は、タイムゾーンが無ければ UTC、あれば、そのタイムゾーンでのもの。 -/
def moment : List Value → Option Moment
  | [some (.date d), _] => some { day := some d }
  | [some (.time t), _] => some { time := some t }
  | [some (.datetime t), _] | [some (.timestamp t), _] => some { day := some (t / dayMicros), time := some (t % dayMicros) }
  | [some (.timestamp t), _, some (.str z)] => do
    let l ← (← zoneOf z).toLocal t
    if timestampMin ≤ l ∧ l ≤ timestampMax then some { day := some (l / dayMicros), time := some (l % dayMicros) } else none
  | _ => none

/-- 意味: NULL でない引数での値。`t` は、変換の先の型。定めていなければ「なし」。 -/
def value (a t : SqlType) (vs : List Value) : Option Datum :=
  match t, vs with
  | .string, _ :: some (.str f) :: _ =>
    if writes a f then do
      let x ← moment vs
      let texts ← (← split f).mapM (·.write x)
      some (.str (String.ofList texts.flatten))
    else none
  | .bytes, [some (.str s), some (.str f)] => if ["UTF-8", "UTF8"].contains (upper f) then some (.bytes (utf8Bytes s.toList)) else none
  | _, _ => none

-- The date BigQuery was asked for, and the examples of the page.
example : value .date .string [some (.date 19756), some (.str "YYYYMMDD")] = some (.str "20240203") ∧
    value .date .string [some (.date 17561), some (.str "YYY YY Y MM MON MONTH")] = some (.str "018 18 8 01 JAN JANUARY") ∧
    value .time .string [some (.time 77400000000), some (.str "HH24:MI HH12 PM")] = some (.str "21:30 09 PM") ∧
    value .timestamp .string [some (.timestamp 1230219000000000), some (.str "yyyy-mm-dd\"T\"hh24:mi:ss SSSSS")] =
      some (.str "2008-12-25T15:30:00 55800") := by decide +kernel
-- An hour of a DATE, an element that is not supported, and an unknown letter are errors; `DAY` cannot fail and has no value here.
example : steady .date .string "YYYYMMDD" ∧ steady .date .string "Day, DD \"of\" Month" ∧ !steady .date .string "HH24" ∧ !steady .date .string "IYYY" ∧
    !steady .date .string "Y,YYY" ∧ !steady .date .string "YYYYT" ∧ !steady .date .string "\"a" ∧ !steady .string .date "YYYYMMDD" ∧
    !steady .int64 .string "999" ∧ steady .timestamp .string "HH24:MI TZH" ∧ (value .date .string [some (.date 0), some (.str "DAY")]).isNone := by decide +kernel
example : steady .bytes .string "hex" ∧ steady .bytes .string "BASE64M" ∧ !steady .bytes .string "BASE32" ∧ !steady .bytes .string "ASCII" ∧
    steady .string .bytes "utf-8" ∧ !steady .string .bytes "HEX" ∧
    value .string .bytes [some (.str "$"), some (.str "utf-8")] = some (.bytes [0x24]) := by decide +kernel

end Flowtract.GoogleSql.Core.CastFormat
