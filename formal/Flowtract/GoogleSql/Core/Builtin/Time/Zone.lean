import Flowtract.GoogleSql.Core.Lib.Time

/-!
# Flowtract.GoogleSql.Core.Builtin.Time.Zone — the time zones of which the offset is known

A time zone is a text: an offset from UTC, or a name of the tz database (documentation: "Data types", "Time zones"). The rules of the
names are not in Flowtract. Known are UTC, the offsets as the documentation writes them (`{+|-}H[H][:M[M]]`), and Asia/Tokyo.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: UTC との差が分かっているタイムゾーン。`fixed m` は、UTC より `m` 分進んだもの。 -/
inductive Zone where
  | fixed (minutes : Int)
  | tokyo
  deriving DecidableEq, Repr

def digit? (c : Char) : Option Nat := if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48) else none

/-- 意味: ちょうど `k` 個の数字を読む。読んだ数と、残りの文字。 -/
def readDigits : Nat → List Char → Nat → Option (Nat × List Char)
  | 0, cs, acc => some (acc, cs)
  | _ + 1, [], _ => none
  | k + 1, c :: cs, acc => match digit? c with
    | some d => readDigits k cs (acc * 10 + d)
    | none => none

/-- 意味: 1 桁か 2 桁の数だけからなる文字の並び。 -/
def oneOrTwo (cs : List Char) : Option Nat :=
  match readDigits 1 cs 0, readDigits 2 cs 0 with
  | some (n, []), _ => some n
  | _, some (n, []) => some n
  | _, _ => none

/-- `H[H][:M[M]]`, at most 14 hours. -/
def hoursMinutes (cs : List Char) : Option Int := do
  let h ← oneOrTwo (cs.takeWhile (· ≠ ':'))
  let m ← match cs.dropWhile (· ≠ ':') with
    | [] => some 0
    | _ :: ms => oneOrTwo ms
  if h * 60 + m ≤ 840 ∧ m ≤ 59 then some ((h * 60 + m : Nat) : Int) else none

/-- 意味: `+9`、`-08:00` のように書いた、UTC との差（分）。 -/
def offsetMinutes : List Char → Option Int
  | '+' :: cs => hoursMinutes cs
  | '-' :: cs => (hoursMinutes cs).map (- ·)
  | _ => none

/-- 意味: 文字列の表すタイムゾーン。UTC との差がここでは分からないものは「なし」。 -/
def zoneOf (z : String) : Option Zone :=
  if z = "UTC" ∨ z = "Etc/UTC" then some (.fixed 0)
  else if z = "Asia/Tokyo" then some .tokyo
  else (offsetMinutes z.toList).map .fixed

/-- The instants at which Asia/Tokyo is certainly 9 hours ahead of UTC. The tz database has local mean time (9:18:59) until the end of
1887 and summer times from 1948 to 1951; for the years with one and for all before 1888 nothing is said.

意味: 東京の時刻が UTC より 9 時間進んでいることが確かな時刻。1888 年から 1947 年までと、1952 年以後。 -/
def tokyoSure (t : Int) : Bool :=
  decide (-29950 * dayMicros ≤ t ∧ t < -8036 * dayMicros) || decide (-6575 * dayMicros ≤ t)

/-- 意味: 時刻 `t`（UTC）での、UTC との差（分）。分からなければ「なし」。 -/
def Zone.minutes : Zone → Int → Option Int
  | .fixed m, _ => some m
  | .tokyo, t => if tokyoSure t then some 540 else none

/-- 意味: 時刻 `t` を、そのタイムゾーンでの日付と時刻にしたもの。 -/
def Zone.toLocal (z : Zone) (t : Int) : Option Int := (z.minutes t).map fun m => t + m * 60000000

/-- 意味: そのタイムゾーンでの日付と時刻 `l` の表す時刻。 -/
def Zone.toUtc : Zone → Int → Option Int
  | .fixed m, l => some (l - m * 60000000)
  | .tokyo, l => if tokyoSure (l - 540 * 60000000) then some (l - 540 * 60000000) else none

/-- Names of the tz database that have been in it for decades. The documentation takes every such name; its rules (offsets, daylight saving
time) are not stated here, only that the name is one. The names the documentation writes itself are among them. A name that is not in the
list leaves the failure open.

意味: 規則は述べないが、タイムゾーンの名前であることは確かなもの。 -/
def zoneNames : List String :=
  ["America/Los_Angeles", "America/Denver", "America/Chicago", "America/New_York", "America/Argentina/Buenos_Aires", "America/Sao_Paulo",
    "America/Toronto", "America/Mexico_City", "Europe/London", "Europe/Paris", "Europe/Berlin", "Europe/Madrid", "Europe/Rome",
    "Europe/Amsterdam", "Europe/Moscow", "Africa/Cairo", "Africa/Johannesburg", "Asia/Dubai", "Asia/Kolkata", "Asia/Bangkok",
    "Asia/Singapore", "Asia/Hong_Kong", "Asia/Shanghai", "Asia/Taipei", "Asia/Seoul", "Australia/Sydney", "Pacific/Auckland"]

/-- 意味: 文字列が、タイムゾーンを表すことが確かなこと。 -/
def isZone (z : String) : Bool := (zoneOf z).isSome || zoneNames.contains z

/-- An offset from UTC is less than a day, and a truncation goes back by less than 400 days (an ISO year has at most 371).

意味: 時刻が範囲の端から離れていて、どのタイムゾーンでの日付、時刻、切り捨ての結果も範囲を出ないこと。 -/
def inner (t : Int) : Bool := decide (timestampMin + 400 * dayMicros ≤ t ∧ t ≤ timestampMax - dayMicros)

example : isZone "America/New_York" ∧ isZone "-08:00" ∧ isZone "Asia/Nowhere" = false ∧ isZone "asia/tokyo" = false ∧ isZone "" = false := by
  decide +kernel
example : ["+09", "+9:00", "-08:00", "-8:15", "+07:30", "-7", "+14:00"].map (fun z => zoneOf z) =
    [540, 540, -480, -495, 450, -420, 840].map fun m => some (.fixed m) := by decide
example : ["", "Z", "+", "+15", "+14:30", "+9:", "+09:60", "+123", "America/Los_Angeles", "9"].map (fun z => zoneOf z) =
    List.replicate 10 none := by decide
-- 1950-07-01 (summer time) and 1887-12-31 are left open.
example : Zone.tokyo.toLocal 0 = some 32400000000 ∧ Zone.tokyo.toLocal (-7124 * dayMicros) = none ∧
    Zone.tokyo.toLocal (-29951 * dayMicros) = none := by decide

end Flowtract.GoogleSql.Core
