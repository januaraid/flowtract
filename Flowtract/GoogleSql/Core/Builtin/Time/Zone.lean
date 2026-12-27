import Flowtract.GoogleSql.Core.Builtin.Time.ZoneTable

/-!
# Flowtract.GoogleSql.Core.Builtin.Time.Zone — the time zones of which the offset is known

A time zone is a text: an offset from UTC, or a name of the tz database (documentation: "Data types", "Time zones"). Known are

* UTC, the offsets as the documentation writes them (`{+|-}H[H][:M[M]]`), and the names that the database defines by an offset (`fixedNames`);
* Asia/Tokyo in the years in which it is certain (`tokyoSure`);
* the names of `zoneRows`, for the years that their row states: from 1970, or a later year, to the end of 2026. The rows are data of the tz database, and state only what
  several of its editions agree on. BigQuery "syncs intermittently" with that database, so nothing is said of later years, whose rules may still change.

For every other name, and outside the years, the value of a conversion stays open, with the facts of `Core.TimeFact`.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: UTC との差が分かっているタイムゾーン。`fixed m` は、UTC より `m` 分進んだもの。`ruled r` は、`r` の期間だけ、`r` のとおりに時計の進むもの。 -/
inductive Zone where
  | fixed (minutes : Int)
  | tokyo
  | ruled (r : ClockRules)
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

/-- The names that the tz database defines by one offset for all times: UTC under its other names, and `Etc/GMT±n`, where the sign is the other way round
(`Etc/GMT+9` is nine hours behind UTC).

意味: タイムゾーンの名前のうち、いつも同じ差を表すものと、その差（分）。 -/
def fixedNames : List (String × Int) :=
  ["UCT", "GMT", "GMT0", "GMT+0", "GMT-0", "Greenwich", "Universal", "Zulu"].flatMap (fun n => [(n, 0), ("Etc/" ++ n, 0)]) ++
    [("Etc/GMT+1", -60), ("Etc/GMT+2", -120), ("Etc/GMT+3", -180), ("Etc/GMT+4", -240), ("Etc/GMT+5", -300), ("Etc/GMT+6", -360),
      ("Etc/GMT+7", -420), ("Etc/GMT+8", -480), ("Etc/GMT+9", -540), ("Etc/GMT+10", -600), ("Etc/GMT+11", -660), ("Etc/GMT+12", -720),
      ("Etc/GMT-1", 60), ("Etc/GMT-2", 120), ("Etc/GMT-3", 180), ("Etc/GMT-4", 240), ("Etc/GMT-5", 300), ("Etc/GMT-6", 360), ("Etc/GMT-7", 420),
      ("Etc/GMT-8", 480), ("Etc/GMT-9", 540), ("Etc/GMT-10", 600), ("Etc/GMT-11", 660), ("Etc/GMT-12", 720), ("Etc/GMT-13", 780), ("Etc/GMT-14", 840)]

/-- 意味: 名前 `z` の行。無ければ「なし」。 -/
def zoneRow? (z : String) : Option ZoneRow :=
  let k := zoneCode z
  if k = 0 then none else zoneRows.find? fun r => r.names.any fun x => x.2.beq k && decide (x.1 = z)

/-- 意味: 文字列の表すタイムゾーン。UTC との差がここでは分からないものは「なし」。 -/
def zoneOf (z : String) : Option Zone :=
  if z = "UTC" ∨ z = "Etc/UTC" then some (.fixed 0)
  else if z = "Asia/Tokyo" then some .tokyo
  else match offsetMinutes z.toList with
    | some m => some (.fixed m)
    | none => match zoneRow? z with
      | some r => some (.ruled r.rules)
      | none => if "GMT".isPrefixOf z || "Etc/".isPrefixOf z || z ∈ ["UCT", "Greenwich", "Universal", "Zulu"] then (fixedNames.lookup z).map .fixed else none

/-- The instants at which Asia/Tokyo is certainly 9 hours ahead of UTC. The tz database has local mean time (9:18:59) until the end of
1887 and summer times from 1948 to 1951; for the years with one and for all before 1888 nothing is said.

意味: 東京の時刻が UTC より 9 時間進んでいることが確かな時刻。1888 年から 1947 年までと、1949 年 11 月半ばから 1950 年 3 月半ばまで（夏時間の間の冬で、`TIMESTAMP_BUCKET` の
起点を含む）と、1952 年以後。 -/
def tokyoSure (t : Int) : Bool :=
  decide (-29950 * dayMicros ≤ t ∧ t < -8036 * dayMicros) || decide (-7350 * dayMicros ≤ t ∧ t < -7230 * dayMicros) || decide (-6575 * dayMicros ≤ t)

/-- 意味: 時刻 `t`（UTC）での、UTC との差（分）。分からなければ「なし」。 -/
def Zone.minutes : Zone → Int → Option Int
  | .fixed m, _ => some m
  | .tokyo, t => if tokyoSure t then some 540 else none
  | .ruled r, t => r.minutes t

/-- 意味: 時刻 `t` を、そのタイムゾーンでの日付と時刻にしたもの。 -/
def Zone.toLocal (z : Zone) (t : Int) : Option Int := (z.minutes t).map fun m => t + m * 60000000

/-- 意味: そのタイムゾーンでの日付と時刻 `l` の表す時刻。時計の変わり目での決め方は `ClockRules.toUtc`。 -/
def Zone.toUtc : Zone → Int → Option Int
  | .fixed m, l => some (l - m * 60000000)
  | .tokyo, l => if tokyoSure (l - 540 * 60000000) then some (l - 540 * 60000000) else none
  | .ruled r, l => r.toUtc l

/-- Names of the tz database of which its editions state different rules up to the present, or which have no row for another reason. The documentation takes every
name of the database; that these are names is certain, their rules are not. A name that is known nowhere here leaves the failure open.

意味: 規則は述べないが、タイムゾーンの名前であることは確かなもの。 -/
def zoneNames : List String := ["America/Asuncion", "Europe/Chisinau", "Europe/Tiraspol"]

/-- 意味: 文字列が、タイムゾーンを表すことが確かなこと。 -/
def isZone (z : String) : Bool := (zoneOf z).isSome || zoneNames.contains z

/-- `SET @@time_zone` takes a name and no offset: `+09:00` was refused there (observed; the page says "a valid time zone name").

意味: 文字列が、タイムゾーンの名前であることが確かなこと。UTC との差（`+09:00` など）は、名前ではない。 -/
def isZoneName (z : String) : Bool := isZone z && (offsetMinutes z.toList).isNone

/-- An offset from UTC is less than a day, and a truncation goes back by less than 400 days (an ISO year has at most 371).

意味: 時刻が範囲の端から離れていて、どのタイムゾーンでの日付、時刻、切り捨ての結果も範囲を出ないこと。 -/
def inner (t : Int) : Bool := decide (timestampMin + 400 * dayMicros ≤ t ∧ t ≤ timestampMax - dayMicros)

/-! The table is checked in a form that costs the kernel little for each row. A check with `decide` on the definitions themselves needed more than 4 GB: for every
name the kernel took the text apart from its bytes, and it compared the changes as `Int`. So the names are compared as lists of characters, and the changes as natural
numbers, for which the kernel has operations of its own. -/

/-- The changes in `n` after the minute `p`: each at least two days after the one before, and each offset at most 15 hours. -/
private def codeOk : (fuel p n : Nat) → Bool
  | 0, _, _ => true
  | k + 1, p, n => n.beq 0 || ((p + 2880).ble (n % 2 ^ 28) && Nat.ble 1148 (n / 2 ^ 28 % 2 ^ 12) && (n / 2 ^ 28 % 2 ^ 12).ble 2948 && codeOk k (n % 2 ^ 28) (n / 2 ^ 40))

private theorem codeOk_spaced : ∀ (k p n : Nat) (m : Int), codeOk k p n = true → -900 ≤ m ∧ m ≤ 900 → ClockRules.spaced p m (decodeChanges k n) = true
  | 0, _, _, _, _, hm => by simpa [decodeChanges, ClockRules.spaced] using hm
  | k + 1, p, n, m, h, hm => by
    unfold decodeChanges
    split
    · simpa [ClockRules.spaced] using hm
    · rename_i hn
      simp only [codeOk, Bool.or_eq_true, Nat.beq_eq, hn, false_or, Bool.and_eq_true, Nat.ble_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      simp only [ClockRules.spaced, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hm.1, hm.2, by omega⟩, codeOk_spaced k _ _ _ h4 (by omega)⟩

/-- The years of a row begin in 1970 or later, so its first minute is a natural number. -/
private def rowOk (r : ZoneRow) : Bool :=
  decide (0 ≤ yearMinutes r.start) && decide (-900 ≤ r.first ∧ r.first ≤ 900) && codeOk 400 (yearMinutes r.start).toNat r.code

private theorem rowOk_spaced {r : ZoneRow} (h : rowOk r = true) : ClockRules.spaced r.rules.start r.rules.first r.rules.changes = true := by
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have := codeOk_spaced _ _ _ _ h.2 h.1.2
  rwa [Int.toNat_of_nonneg h.1.1] at this

private theorem named {l : List Char} {n : Nat} {ns : List (String × Nat)} (h : (n == l.foldl (fun n c => n * 256 + c.toNat) 0) = true)
    (hs : (ns.all fun x => x.2 == zoneCode x.1) = true) : (((String.ofList l, n) :: ns).all fun x => x.2 == zoneCode x.1) = true := by
  rw [List.all_cons, hs, Bool.and_true, zoneCode, String.toList_ofList]; exact h

private theorem rows_changes : ∀ r ∈ zoneRows, rowOk r = true := List.all_eq_true.1 (by decide +kernel)

private theorem rows_names : ∀ r ∈ zoneRows, (r.names.all fun x => x.2 == zoneCode x.1) = true := by
  unfold zoneRows
  repeat refine List.forall_mem_cons.2 ⟨by (repeat refine named (by exact rfl) ?_); exact rfl, ?_⟩
  exact List.forall_mem_nil _

/-- 題名: 表のどの行でも、差は 15 時間以内で、変わり目は 2 日より近くには並ばず、名前を表す数は、その名前のものである -/
theorem zoneRows_ok : zoneRows.all (fun r => ClockRules.spaced r.rules.start r.rules.first r.rules.changes && r.names.all fun x => x.2 == zoneCode x.1) = true :=
  List.all_eq_true.2 fun r hr => by rw [rowOk_spaced (rows_changes r hr), rows_names r hr]; rfl

theorem zoneOf_spaced {z : String} {r : ClockRules} (h : zoneOf z = some (.ruled r)) : ClockRules.spaced r.start r.first r.changes = true := by
  unfold zoneOf at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i row hr
          cases h
          unfold zoneRow? at hr
          dsimp only at hr
          split at hr
          · cases hr
          · have := List.all_eq_true.1 zoneRows_ok row (List.mem_of_find?_eq_some hr)
            exact (Bool.and_eq_true _ _ ▸ this).1
        · split at h
          · simp at h
          · cases h

/-- **A local time in a named zone.** The two cases of the documentation where the clocks change ("Data types", "Daylight saving time").

題名: 名前のあるタイムゾーンの日付と時刻は、時計がそれを指す最初の時刻を表し、時計が飛ばす時刻は、1 時間後を指す時刻を表す

変数:
* `z` — タイムゾーンの名前
* `r` — その時計の進み方
* `l` — 日付と時刻
* `t` — それが表すものとして求めた時刻
* `u` — 時計が `l` を指す、ほかの時刻 -/
theorem toUtc_named {z : String} {r : ClockRules} (hz : zoneOf z = some (.ruled r)) {l t : Int} (ht : (Zone.ruled r).toUtc l = some t) :
    ((Zone.ruled r).toLocal t = some l ∨
      ((Zone.ruled r).toLocal t = some (l + 3600000000) ∧ ∀ u, (Zone.ruled r).toLocal u ≠ some l)) ∧
    ∀ u, (Zone.ruled r).toLocal u = some l → t ≤ u :=
  ClockRules.toUtc_spec (zoneOf_spaced hz) ht

example : isZone "America/New_York" ∧ isZone "-08:00" ∧ isZone "Pacific/Auckland" ∧ isZone "Etc/GMT+9" ∧ isZone "Asia/Nowhere" = false ∧ isZone "asia/tokyo" = false ∧ isZone "" = false := by
  decide +kernel
example : ["+09", "+9:00", "-08:00", "-8:15", "+07:30", "-7", "+14:00"].map (fun z => zoneOf z) =
    [540, 540, -480, -495, 450, -420, 840].map fun m => some (.fixed m) := by decide +kernel
example : ["", "Z", "+", "+15", "+14:30", "+9:", "+09:60", "+123", "GMT+9", "9"].map (fun z => zoneOf z) =
    List.replicate 10 none := by decide +kernel
-- 1950-07-01 (summer time) and 1887-12-31 are left open.
example : Zone.tokyo.toLocal 0 = some 32400000000 ∧ Zone.tokyo.toLocal (-7124 * dayMicros) = none ∧
    Zone.tokyo.toLocal (-29951 * dayMicros) = none := by decide

-- The local times of the documentation in Los Angeles: 2024-03-10 02:30 is skipped, 2024-11-03 01:30 occurs twice.
example : (zoneOf "America/Los_Angeles").bind (·.toUtc 1710037800000000) = some 1710066600000000 ∧
    (zoneOf "America/Los_Angeles").bind (·.toUtc 1730597400000000) = some 1730622600000000 := by decide +kernel
-- New York in July, and after the years that are stated; half an hour is skipped on Lord Howe Island.
example : (zoneOf "America/New_York").bind (·.minutes 1720000000000000) = some (-240) ∧ (zoneOf "America/New_York").bind (·.minutes 1800000000000000) = none ∧
    (zoneOf "Australia/Lord_Howe").bind (·.toUtc 1728180900000000) = none ∧ (zoneOf "Etc/GMT+9").bind (·.minutes 0) = some (-540) := by decide +kernel

end Flowtract.GoogleSql.Core
