import Flowtract.GoogleSql.Core.Lib.Time.Calendar

/-!
# Flowtract.GoogleSql.Core.Lib.Time.Text — dates and times as texts

The canonical texts of DATE, TIME, DATETIME and TIMESTAMP: what `STRING` and `CAST … AS STRING` give (documentation:
"Conversion functions"; `ConvertTimestampToString` and the functions beside it in `date_time_util.cc`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 数の、一の位の数字。 -/
def digit (n : Nat) : Char := Char.ofNat (48 + n % 10)

/-- 意味: 数 `n` を、ちょうど `k` 桁の数字で書いたもの。足りない桁は 0 で埋める。 -/
def digits : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, n => digits k (n / 10) ++ [digit n]

/-- 意味: 日付の文字列。`YYYY-MM-DD`。 -/
def dateChars (d : Int) : List Char :=
  digits 4 (civil d).1.toNat ++ '-' :: digits 2 (civil d).2.1.toNat ++ '-' :: digits 2 (civil d).2.2.toNat

/-- The part of a second: nothing, three digits or six. -/
def fractionChars (us : Nat) : List Char :=
  if us = 0 then [] else if us % 1000 = 0 then '.' :: digits 3 (us / 1000) else '.' :: digits 6 us

/-- 意味: 時刻の文字列。`HH:MM:SS`。1 秒に満たない部分があれば、3 桁か 6 桁で続ける。 -/
def timeChars (t : Int) : List Char :=
  let u := t.toNat
  digits 2 (u / 3600000000) ++ ':' :: digits 2 (u / 60000000 % 60) ++ ':' :: digits 2 (u / 1000000 % 60) ++ fractionChars (u % 1000000)

/-- 意味: 日付と時刻の文字列。`YYYY-MM-DD HH:MM:SS`。 -/
def datetimeChars (t : Int) : List Char := dateChars (t / dayMicros) ++ ' ' :: timeChars (t % dayMicros)

example : String.ofList (dateChars 0) = "1970-01-01" ∧ String.ofList (datetimeChars (-1000)) = "1969-12-31 23:59:59.999" ∧
    String.ofList (datetimeChars (1230219000000001)) = "2008-12-25 15:30:00.000001" := by decide

end Flowtract.GoogleSql.Core
