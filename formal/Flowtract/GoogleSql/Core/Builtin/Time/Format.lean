import Flowtract.GoogleSql.Core.Builtin.Time.Zone
import Flowtract.GoogleSql.Core.Lib.Cast.Read

/-!
# Flowtract.GoogleSql.Core.Builtin.Time.Format — texts of dates and times by a format, and the reading of texts

Source: the page "Format elements" of the documentation. An element is here only if that page says exactly what it writes for the value at
hand. The others are left open: `%J`, `%E*S`, elements of a time in the format of a DATE, fractions that would be cut, the elements `%C`, `%G` and `%c`
in years below 1000 (for `%C` the page says 00 to 99; BigQuery was seen to write `0` for the year 5). Written after the source of GoogleSQL, because the page only gives an example: `%Z` for an offset from UTC (`UTC+9`, `UTC+0530`).

The reading (`PARSE_DATE` and the functions beside it) is known for texts with exactly the digits the format asks for.
-/

namespace Flowtract.GoogleSql.Core

/-- What a format can write about: the parts a value has.

意味: 書式で書くもの。`day` は日付（1970-01-01 からの日数）、`time` は 0 時からのマイクロ秒数、`zone` は UTC との差（分）、`instant` は時刻そのもの。
値が持たない部分は「なし」。 -/
structure Moment where
  day : Option Int := none
  time : Option Int := none
  zone : Option Int := none
  instant : Option Int := none

def weekdayNames : List String := ["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"]
def monthNames : List String := ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"]

/-- A number without leading zeros, and one of two places that begins with a space. -/
def plainNo (n : Int) : List Char := (toString n.toNat).toList
def spaced (n : Int) : List Char := if n < 10 then ' ' :: plainNo n else plainNo n
def two (n : Int) : List Char := padChars 2 n.toNat

/-- 意味: 日付についての書式の要素が書く文字。 -/
def dayElement (d : Int) (c : Char) : Option (List Char) :=
  let (y, m, k) := civil d
  let name (l : List String) (i : Int) : List Char := (l.getD i.toNat "").toList
  match c with
  | 'A' => some (name weekdayNames (weekdayNo d))
  | 'a' => some ((name weekdayNames (weekdayNo d)).take 3)
  | 'B' => some (name monthNames (m - 1))
  | 'b' | 'h' => some ((name monthNames (m - 1)).take 3)
  | 'C' => if 1000 ≤ y then some (two (y / 100)) else none
  | 'D' | 'x' => some (two m ++ '/' :: two k ++ '/' :: two (y % 100))
  | 'd' => some (two k)
  | 'e' => some (spaced k)
  | 'F' => some (plainNo y ++ '-' :: two m ++ '-' :: two k)
  | 'G' => if 1000 ≤ isoYear d then some (plainNo (isoYear d)) else none
  | 'g' => some (two (isoYear d % 100))
  | 'j' => some (padChars 3 (dayOfYear d).toNat)
  | 'm' => some (two m)
  | 'Q' => some (plainNo ((m - 1) / 3 + 1))
  | 'U' => some (two (weekOfYear .sunday d))
  | 'u' => some (plainNo ((weekdayNo d + 6) % 7 + 1))
  | 'V' => some (two (isoWeek d))
  | 'W' => some (two (weekOfYear .monday d))
  | 'w' => some (plainNo (weekdayNo d))
  | 'Y' => some (plainNo y)
  | 'y' => some (two (y % 100))
  | _ => none

/-- 意味: 時刻についての書式の要素が書く文字。 -/
def timeElement (t : Int) (c : Char) : Option (List Char) :=
  let h := t / 3600000000
  let mi := t / 60000000 % 60
  let s := t / 1000000 % 60
  let h12 := (h + 11) % 12 + 1
  match c with
  | 'H' => some (two h)
  | 'I' => some (two h12)
  | 'k' => some (spaced h)
  | 'l' => some (spaced h12)
  | 'M' => some (two mi)
  | 'P' => some (if h < 12 then ['a', 'm'] else ['p', 'm'])
  | 'p' => some (if h < 12 then ['A', 'M'] else ['P', 'M'])
  | 'R' => some (two h ++ ':' :: two mi)
  | 'S' => some (two s)
  | 'T' | 'X' => some (two h ++ ':' :: two mi ++ ':' :: two s)
  | _ => none

/-- 意味: UTC との差（分）を、符号と時と分で書いたもの。 -/
def offsetChars (sep : List Char) (z : Int) : List Char :=
  (if z < 0 then '-' else '+') :: padChars 2 (z.natAbs / 60) ++ sep ++ padChars 2 (z.natAbs % 60)

/-- 意味: `%Z` が書く文字。差が無ければ `UTC`、あれば `UTC+9`、`UTC+0530`。 -/
def zoneChars (z : Int) : List Char :=
  if z = 0 then ['U', 'T', 'C']
  else if z.natAbs % 60 = 0 then ['U', 'T', 'C', if z < 0 then '-' else '+'] ++ plainNo (z.natAbs / 60)
  else ['U', 'T', 'C'] ++ offsetChars [] z

/-- 意味: `%` に続く 1 文字の要素が書く文字。 -/
def Moment.element (x : Moment) (c : Char) : Option (List Char) :=
  match c with
  | '%' => some ['%']
  | 'n' => some ['\n']
  | 't' => some ['\t']
  | 'Z' => x.zone.map zoneChars
  | 'z' => x.zone.map (offsetChars [])
  | 's' => match x.instant with
    | some t => if 0 ≤ t then some (plainNo (t / 1000000)) else none
    | none => none
  | 'c' => match x.day, x.time with
    | some d, some t => if 1000 ≤ (civil d).1 then do
        some ((← dayElement d 'a') ++ ' ' :: (← dayElement d 'b') ++ ' ' :: (← dayElement d 'e') ++ ' ' :: (← timeElement t 'T') ++ ' ' :: (← dayElement d 'Y'))
      else none
    | _, _ => none
  | c => (x.day.bind fun d => dayElement d c).orElse fun _ => x.time.bind fun t => timeElement t c

/-- The seconds with `n` places of a fraction, where nothing is cut off. -/
def secondsWith (t : Int) (c : Char) : Option (List Char) := do
  let n ← digit? c
  let unit := 10 ^ (6 - n)
  let f := (t % 1000000).toNat
  if 1 ≤ n ∧ n ≤ 6 ∧ f % unit = 0 then some (two (t / 1000000 % 60) ++ '.' :: padChars n (f / unit)) else none

/-- 意味: 書式 `f` で書いた文字列。どれかの要素の書き方が分からなければ「なし」。 -/
def Moment.format (x : Moment) : List Char → Option (List Char)
  | [] => some []
  | '%' :: 'E' :: '4' :: 'Y' :: r => do some (padChars 4 (civil (← x.day)).1.toNat ++ (← x.format r))
  | '%' :: 'E' :: 'z' :: r => do some (offsetChars [':'] (← x.zone) ++ (← x.format r))
  | '%' :: 'E' :: n :: 'S' :: r => do some ((← secondsWith (← x.time) n) ++ (← x.format r))
  | '%' :: c :: r => do some ((← x.element c) ++ (← x.format r))
  | c :: r => if c = '%' ∨ c = '\x00' then none else (x.format r).map (c :: ·)

/-- 意味: 文字がどれも、書式の要素の表にある書き方の一部か、要素でない文字であること。`%J` は除く（GoogleSQL の参照実装は、これを断る。BigQuery が書いた例はある）。 -/
def listedFormat : List Char → Bool
  | [] => true
  | '%' :: 'E' :: '4' :: 'Y' :: r | '%' :: 'E' :: 'z' :: r | '%' :: 'E' :: '*' :: 'S' :: r => listedFormat r
  | '%' :: 'E' :: n :: 'S' :: r => ['1', '2', '3', '4', '5', '6'].contains n && listedFormat r
  | '%' :: c :: r => "%AaBbCcDdeFGgHhIjklMmnPpQRSsTtUuVWwXxYyZz".toList.contains c && listedFormat r
  | c :: r => c != '%' && c != '\x00' && listedFormat r

/-- Writing a date or a time by such a format does not fail. The page names no error, and the source of GoogleSQL (`date_time_util.cc`) has
none for these elements but one for an engine's own largest size of a format, which the page does not state; hence the 100 characters.

意味: この書式で書くことは、失敗しない。 -/
def steady (f : String) : Bool := decide (f.toList.length ≤ 100) && listedFormat f.toList

example : steady "%Y-%m-%dT%H:%M:%E3S%Ez" ∧ steady "100%% %E*S" ∧ steady "%J" = false ∧ steady "%" = false ∧ steady "%E" = false ∧
    steady "%q" = false := by decide +kernel

/-! ## Reading -/

/-- 意味: 文字列から読んだ、年、月、日、時、分、秒。書かれていなければ「なし」。 -/
structure Fields where
  year : Option Nat := none
  month : Option Nat := none
  day : Option Nat := none
  hour : Option Nat := none
  minute : Option Nat := none
  second : Option Nat := none
  deriving DecidableEq

/-- 意味: 要素 `c` の値として読んだ数 `n` を書き入れる。同じ要素が 2 度あれば「なし」。 -/
def Fields.put (x : Fields) (c : Char) (n : Nat) : Option Fields :=
  match c with
  | 'Y' => if x.year.isNone then some { x with year := some n } else none
  | 'm' => if x.month.isNone then some { x with month := some n } else none
  | 'd' => if x.day.isNone then some { x with day := some n } else none
  | 'H' => if x.hour.isNone then some { x with hour := some n } else none
  | 'M' => if x.minute.isNone then some { x with minute := some n } else none
  | 'S' => if x.second.isNone then some { x with second := some n } else none
  | _ => none

/-- 意味: 書式の `%F` を `%Y-%m-%d` に、`%T` を `%H:%M:%S` に開いたもの。 -/
def spelledOut : List Char → List Char
  | '%' :: 'F' :: r => '%' :: 'Y' :: '-' :: '%' :: 'm' :: '-' :: '%' :: 'd' :: spelledOut r
  | '%' :: 'T' :: r => '%' :: 'H' :: ':' :: '%' :: 'M' :: ':' :: '%' :: 'S' :: spelledOut r
  | '%' :: c :: r => '%' :: c :: spelledOut r
  | c :: r => c :: spelledOut r
  | [] => []

/-- The text is read with the format: four digits for `%Y`, two for `%m %d %H %M %S`, any other character that is no digit for itself.

意味: 書式 `f` で文字の並び `s` を読む。数字の個数がちょうど合い、ほかの文字が一致するときだけ値がある。 -/
def scan : List Char → List Char → Fields → Option Fields
  | [], [], x => some x
  | '%' :: c :: f, s, x => do
    let (n, r) ← readDigits (if c = 'Y' then 4 else 2) s 0
    scan f r (← x.put c n)
  | c :: f, c' :: s, x => if c = c' ∧ c ≠ '%' ∧ (digit? c).isNone ∧ ' ' ≤ c ∧ c.toNat < 127 then scan f s x else none
  | _, _, _ => none

/-- 意味: 読んだ日付。書かれていない部分は 1970-01-01 のもの。その日が無ければ「なし」。 -/
def Fields.date? (x : Fields) : Option Int :=
  let y : Int := x.year.getD 1970
  let m : Int := x.month.getD 1
  let d : Int := x.day.getD 1
  if isDay y m d then some (daysFromCivil y m d) else none

/-- 意味: 読んだ時刻。書かれていない部分は 0。秒が 60 のものは「なし」。 -/
def Fields.time? (x : Fields) : Option Int :=
  let h : Int := x.hour.getD 0
  let m : Int := x.minute.getD 0
  let s : Int := x.second.getD 0
  if isClock h m s ∧ s ≤ 59 then some (clockMicros h m s) else none

def Fields.noDate (x : Fields) : Bool := x.year.isNone && x.month.isNone && x.day.isNone
def Fields.noTime (x : Fields) : Bool := x.hour.isNone && x.minute.isNone && x.second.isNone

/-- 意味: 書式 `f` で文字列 `s` を読んだもの。 -/
def parsed (f s : String) : Option Fields := scan (spelledOut f.toList) s.toList {}

/-- 意味: 文字列を、最後の空白の前と後ろに分けたもの。空白が無ければ「なし」。 -/
def atLastBlank (s : List Char) : Option (List Char × List Char) :=
  match s.reverse.dropWhile (· ≠ ' ') with
  | [] => none
  | _ :: r => some (r.reverse, (s.reverse.takeWhile (· ≠ ' ')).reverse)

/-- A date alone, or a time without its seconds, before a name is no TIMESTAMP (`readTimestamp`).

意味: 日付と、秒まで書いた時刻に、空白 1 つと、名前のあるタイムゾーンを続けた文字列を、日付と時刻と、名前に分けたもの。時刻の無い日付に名前を続けたものなど、ほかの文字列では「なし」。 -/
def namedText (s : String) : Option (Int × String) :=
  match atLastBlank s.toList with
  | some (l, name) => if (offsetMinutes name).isSome ∨ (cutDate l).2 = [] then none else match readDatetime l with
    | .value (.datetime l) => some (l, String.ofList name)
    | _ => none
  | none => none

/-- The text of a TIMESTAMP: as `CAST` reads it (`readTimestamp`), and with a name of `zoneOf` at the end.

意味: 文字列に書かれた時刻。タイムゾーンが書かれていなければ、UTC の時刻とみる。読み方がここでは決まらなければ「なし」。 -/
def instantOf (s : String) : Option Int :=
  match readTimestamp s.toList with
  | .value (.timestamp t) => some t
  | .unsettled => do
    let (l, name) ← namedText s
    (← zoneOf name).toUtc l
  | _ => none

end Flowtract.GoogleSql.Core
