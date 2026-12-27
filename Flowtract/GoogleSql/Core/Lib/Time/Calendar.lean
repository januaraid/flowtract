import Flowtract.GoogleSql.Core.Scalar

/-!
# Flowtract.GoogleSql.Core.Lib.Time.Calendar — parts of dates and times, and the calendar behind them

A date is its day number (0 is 1970-01-01), a date and time the microseconds from 1970-01-01 00:00:00. Sources: the pages
"Date functions", "Datetime functions", "Timestamp functions" and "Time functions" of the documentation for the parts and
their meaning, `public/functions/date_time_util.cc` of GoogleSQL for the borders of the range.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 曜日。 -/
inductive Weekday where
  | sunday | monday | tuesday | wednesday | thursday | friday | saturday
  deriving DecidableEq, Repr

/-- 意味: 曜日の番号。日曜日が 0、土曜日が 6。 -/
def Weekday.num : Weekday → Int
  | .sunday => 0 | .monday => 1 | .tuesday => 2 | .wednesday => 3 | .thursday => 4 | .friday => 5 | .saturday => 6

/-- The parts of a date and time the functions take. `WEEK` is `WEEK(SUNDAY)`.

意味: 日付と時刻の関数が取る単位や部分。`week w` は、曜日 `w` から始まる週。`isoweek` は ISO 8601 の週（月曜日から）、`isoyear` は ISO 8601 の
週で数える年。`dayofweek` と `dayofyear` は、取り出す（EXTRACT）ときだけ使う。

例: `DATE_TRUNC(d, WEEK(MONDAY))` の単位は `week monday`。 -/
inductive TimePart where
  | microsecond | millisecond | second | minute | hour | day
  | week (first : Weekday)
  | isoweek | month | quarter | year | isoyear | dayofweek | dayofyear
  deriving DecidableEq, Repr

namespace TimePart

/-- The number of the analyzer for a part (`googlesql.functions.DateTimestampPart`). -/
def num : TimePart → Nat
  | .year => 1 | .month => 2 | .day => 3 | .dayofweek => 4 | .dayofyear => 5 | .quarter => 6 | .hour => 7 | .minute => 8
  | .second => 9 | .millisecond => 10 | .microsecond => 11 | .week .sunday => 14 | .isoyear => 17 | .isoweek => 18
  | .week .monday => 19 | .week .tuesday => 20 | .week .wednesday => 21 | .week .thursday => 22 | .week .friday => 23
  | .week .saturday => 24

def all : List TimePart :=
  [.microsecond, .millisecond, .second, .minute, .hour, .day, .week .sunday, .week .monday, .week .tuesday, .week .wednesday,
    .week .thursday, .week .friday, .week .saturday, .isoweek, .month, .quarter, .year, .isoyear, .dayofweek, .dayofyear]

theorem mem_all (p : TimePart) : p ∈ all := by
  cases p with
  | week w => cases w <;> decide
  | _ => decide

theorem num_inj {p q : TimePart} (h : p.num = q.num) : p = q := by
  have key : ∀ p ∈ all, ∀ q ∈ all, p.num = q.num → p = q := by decide
  exact key p (mem_all p) q (mem_all q) h

/-- 意味: 単位の、SQL での書き方。 -/
def text : TimePart → String
  | .microsecond => "MICROSECOND" | .millisecond => "MILLISECOND" | .second => "SECOND" | .minute => "MINUTE" | .hour => "HOUR"
  | .day => "DAY" | .week .sunday => "WEEK" | .week .monday => "WEEK(MONDAY)" | .week .tuesday => "WEEK(TUESDAY)"
  | .week .wednesday => "WEEK(WEDNESDAY)" | .week .thursday => "WEEK(THURSDAY)" | .week .friday => "WEEK(FRIDAY)"
  | .week .saturday => "WEEK(SATURDAY)" | .isoweek => "ISOWEEK" | .month => "MONTH" | .quarter => "QUARTER" | .year => "YEAR"
  | .isoyear => "ISOYEAR" | .dayofweek => "DAYOFWEEK" | .dayofyear => "DAYOFYEAR"

/-- 意味: 一日より短い単位であること。 -/
def isTime : TimePart → Bool
  | .microsecond | .millisecond | .second | .minute | .hour => true
  | _ => false

/-- 意味: 単位の長さのマイクロ秒数。長さが決まっている、一日以下の単位についてのもの。 -/
def micros : TimePart → Int
  | .microsecond => 1 | .millisecond => 1000 | .second => 1000000 | .minute => 60000000 | .hour => 3600000000
  | _ => dayMicros

end TimePart

/-! ## Days -/

/-- The number of a month, counted through all years.

意味: 年×12＋月−1。月を通して数えた番号。 -/
def monthNo (d : Int) : Int := (civil d).1 * 12 + (civil d).2.1 - 1

/-- 意味: 通し番号 `n` の月の 1 日。 -/
def monthStart (n : Int) : Int := daysFromCivil (n / 12) (n % 12 + 1) 1

/-- 意味: 曜日の番号。日曜日が 0。 -/
def weekdayNo (d : Int) : Int := (d + 4) % 7

/-- 意味: 日 `d` 以前で最も近い、曜日 `w` の日。 -/
def weekStart (w : Weekday) (d : Int) : Int := d - (d + 4 - w.num) % 7

/-- 意味: 年の 1 月 1 日。 -/
def yearStart (d : Int) : Int := monthStart ((civil d).1 * 12)

/-- 意味: 年の中で何日目か。1 月 1 日が 1。 -/
def dayOfYear (d : Int) : Int := d - yearStart d + 1

/-- The Thursday of the ISO week of a day: the week belongs to the year of its Thursday. -/
def isoThursday (d : Int) : Int := weekStart .monday d + 3

/-- 意味: ISO 8601 の週で数える年。その週の木曜日の年。 -/
def isoYear (d : Int) : Int := (civil (isoThursday d)).1

/-- 意味: ISO 8601 の週の番号。1 から 53。 -/
def isoWeek (d : Int) : Int := (dayOfYear (isoThursday d) - 1) / 7 + 1

/-- 意味: ISO 8601 の週で数える年の、最初の日（月曜日）。 -/
def isoYearStart (d : Int) : Int := weekStart .monday d - 7 * (isoWeek d - 1)

/-- 意味: 曜日 `w` から始まる週の、年の中での番号。その年の最初の曜日 `w` より前の日は 0。 -/
def weekOfYear (w : Weekday) (d : Int) : Int := (dayOfYear d + 6 - (d + 4 - w.num) % 7) / 7

/-- 意味: 日 `d` に `n` か月を足した日。月の日数を超えるときは、その月の末日。 -/
def addMonths (d n : Int) : Int :=
  min (monthStart (monthNo d + n) + (civil d).2.2 - 1) (monthStart (monthNo d + n + 1) - 1)

/-- 意味: 日 `d` に、単位 `p` の `n` 個を足した日。 -/
def shiftDate (p : TimePart) (d n : Int) : Int :=
  match p with
  | .week _ | .isoweek => d + 7 * n
  | .month => addMonths d n
  | .quarter => addMonths d (3 * n)
  | .year => addMonths d (12 * n)
  | _ => d + n

/-- Every element is counted from the one before it: 31 January, 29 February, 29 March (`public/functions/generate_array.h`). The documentation does
not say so, and the conversion permits counting from the first one as well (`TwofoldFact.dates`). `k` bounds the number of elements; `monthSteps_enough` says
which bound changes nothing.

意味: `a` から `b` まで（両端を含む）、`n` か月おきの日の並び。次の日は、すぐ前の日に `n` か月を足した日。向きが合わなければ空。`k` は個数の上限。

例: 2024-01-31 から 1 か月おきなら、2024-01-31、2024-02-29、2024-03-29 と続く。 -/
def monthSteps (a b n : Int) : Nat → List Int
  | 0 => []
  | k + 1 => if 0 < n ∧ a ≤ b ∨ n < 0 ∧ b ≤ a then a :: monthSteps (addMonths a n) b n k else []

/-- 意味: 日 `d` を、単位 `p` の始まりの日に切り捨てたもの。 -/
def truncDate (p : TimePart) (d : Int) : Int :=
  match p with
  | .week w => weekStart w d
  | .isoweek => weekStart .monday d
  | .month => truncMonth d
  | .quarter => monthStart (monthNo d / 3 * 3)
  | .year => yearStart d
  | .isoyear => isoYearStart d
  | _ => d

/-- 意味: 日 `d` を含む単位 `p` の、最後の日。 -/
def lastDate (p : TimePart) (d : Int) : Int :=
  match p with
  | .week w => weekStart w d + 6
  | .isoweek => weekStart .monday d + 6
  | .month => monthStart (monthNo d + 1) - 1
  | .quarter => monthStart (monthNo d / 3 * 3 + 3) - 1
  | .year => monthStart ((civil d).1 * 12 + 12) - 1
  | .isoyear =>
    let s := isoYearStart d
    if isoYearStart (s + 364) = s then s + 370 else s + 363
  | _ => d

/-- 意味: 日 `b` から日 `a` までの間に越える、単位 `p` の境の数。`a` が前なら負。 -/
def diffDate (p : TimePart) (a b : Int) : Int :=
  match p with
  | .week w => (weekStart w a - weekStart w b) / 7
  | .isoweek => (weekStart .monday a - weekStart .monday b) / 7
  | .month => monthNo a - monthNo b
  | .quarter => monthNo a / 3 - monthNo b / 3
  | .year => (civil a).1 - (civil b).1
  | .isoyear => isoYear a - isoYear b
  | _ => a - b

/-- 意味: 日 `d` の、単位 `p` に当たる部分。 -/
def dateField (p : TimePart) (d : Int) : Int :=
  match p with
  | .dayofweek => weekdayNo d + 1
  | .dayofyear => dayOfYear d
  | .week w => weekOfYear w d
  | .isoweek => isoWeek d
  | .month => (civil d).2.1
  | .quarter => ((civil d).2.1 - 1) / 3 + 1
  | .year => (civil d).1
  | .isoyear => isoYear d
  | _ => (civil d).2.2

/-! ## Dates and times

A TIMESTAMP is treated like a DATETIME of the time zone UTC, except by its difference. -/

/-- 意味: 時刻を含む値 `t` に、単位 `p` の `n` 個を足したもの。 -/
def shiftMicros (p : TimePart) (t n : Int) : Int :=
  if p.isTime then t + n * p.micros else shiftDate p (t / dayMicros) n * dayMicros + t % dayMicros

/-- 意味: 時刻を含む値 `t` を、単位 `p` の始まりに切り捨てたもの。 -/
def truncMicros (p : TimePart) (t : Int) : Int :=
  if p.isTime then t - t % p.micros else truncDate p (t / dayMicros) * dayMicros

/-- Ground: "Gets the number of unit boundaries between two DATETIME values" (page of DATETIME_DIFF, its first sentence). The same page also speaks of decimals
that are truncated, which read by itself would give another number for 09:59:59 to 10:00:01 in hours; the source counts the boundaries (`DiffDatetimes`),
and BigQuery was seen to do so.

意味: DATETIME か TIME の `b` から `a` までの間に越える、単位 `p` の境の数。 -/
def diffMicros (p : TimePart) (a b : Int) : Int :=
  if p.isTime then a / p.micros - b / p.micros else diffDate p (a / dayMicros) (b / dayMicros)

/-- 意味: 時刻を含む値 `t` の、単位 `p` に当たる部分。MILLISECOND と MICROSECOND は、1 秒に満たない部分。 -/
def microsField (p : TimePart) (t : Int) : Int :=
  match p with
  | .hour => t % dayMicros / 3600000000
  | .minute => t % 3600000000 / 60000000
  | .second => t % 60000000 / 1000000
  | .millisecond => t % 1000000 / 1000
  | .microsecond => t % 1000000
  | p => dateField p (t / dayMicros)

/-! ## The range -/

theorem civil_day {d : Int} : 1 ≤ (civil d).2.2 ∧ (civil d).2.2 ≤ 31 := by
  simp only [civil]; omega

theorem civil_month {d : Int} : 1 ≤ (civil d).2.1 ∧ (civil d).2.1 ≤ 12 := by
  simp only [civil]; omega

theorem civil_year {d : Int} (h : dateMin ≤ d ∧ d ≤ dateMax) : 1 ≤ (civil d).1 ∧ (civil d).1 ≤ 9999 := by
  simp only [civil, dateMin, dateMax] at *; split <;> omega

/-- The same a few days beyond the last day. -/
theorem civil_year' {d : Int} (h : dateMin ≤ d ∧ d ≤ dateMax + 10) : 1 ≤ (civil d).1 ∧ (civil d).1 ≤ 10000 := by
  simp only [civil, dateMin, dateMax] at *; split <;> omega

/-- The day of a year that begins in March, from the day of an era of 400 years. -/
theorem dayInEra {doe yoe : Int} (h : 0 ≤ doe ∧ doe ≤ 146096) (hy : yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365) :
    0 ≤ doe - (365 * yoe + yoe / 4 - yoe / 100) ∧ doe - (365 * yoe + yoe / 4 - yoe / 100) ≤ 365 := by
  have hb : doe / 36524 = 0 ∨ doe / 36524 = 1 ∨ doe / 36524 = 2 ∨ doe / 36524 = 3 ∨ doe / 36524 = 4 := by omega
  have hc : yoe / 100 = 0 ∨ yoe / 100 = 1 ∨ yoe / 100 = 2 ∨ yoe / 100 = 3 := by omega
  have he : doe / 146096 = 0 ∨ doe / 146096 = 1 := by omega
  have hu : yoe = 4 * (yoe / 4) + yoe % 4 := by omega
  have hv : yoe % 4 = 0 ∨ yoe % 4 = 1 ∨ yoe % 4 = 2 ∨ yoe % 4 = 3 := by omega
  generalize yoe / 4 = u at *
  generalize yoe % 4 = v at *
  obtain ⟨a, r, ha, hd, hr⟩ : ∃ a r, doe / 1460 = a ∧ doe = 1460 * a + r ∧ 0 ≤ r ∧ r < 1460 :=
    ⟨doe / 1460, doe % 1460, rfl, by omega, by omega, by omega⟩
  rw [ha] at hy
  have h1 : 365 * yoe ≤ doe - a + doe / 36524 - doe / 146096 ∧ doe - a + doe / 36524 - doe / 146096 < 365 * yoe + 365 := by omega
  rcases hb with hb | hb | hb | hb | hb <;> rcases hc with hc | hc | hc | hc <;> rcases he with he | he <;>
    rw [hb, he] at h1 <;> rw [hc] <;> first | omega | (rcases hv with rfl | rfl | rfl | rfl <;> omega)

/-- How a day lies in its year, counted from the first of March, and in its era of 400 years. -/
theorem civil_spec (d : Int) : ∃ era yoe mp : Int, (0 ≤ yoe ∧ yoe ≤ 399) ∧ (0 ≤ mp ∧ mp ≤ 11) ∧
    (civil d).1 = yoe + era * 400 + (if mp < 10 then 0 else 1) ∧ (civil d).2.1 = (if mp < 10 then mp + 3 else mp - 9) ∧
    d = era * 146097 + (yoe * 365 + yoe / 4 - yoe / 100 + ((153 * mp + 2) / 5 + (civil d).2.2 - 1)) - 719468 := by
  obtain ⟨era, h0⟩ : ∃ era, (d + 719468) / 146097 = era := ⟨_, rfl⟩
  obtain ⟨doe, h1⟩ : ∃ doe, d + 719468 - era * 146097 = doe := ⟨_, rfl⟩
  obtain ⟨yoe, h2⟩ : ∃ yoe, yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365 := ⟨_, rfl⟩
  obtain ⟨doy, h3⟩ : ∃ doy, doe - (365 * yoe + yoe / 4 - yoe / 100) = doy := ⟨_, rfl⟩
  have h5 : 0 ≤ doe ∧ doe ≤ 146096 := by omega
  have h4 := dayInEra h5 h2
  rw [h3] at h4
  refine ⟨era, yoe, (5 * doy + 2) / 153, by omega, by omega, ?_⟩
  simp only [civil, h0, h1, ← h2, h3]
  refine ⟨?_, trivial, by omega⟩
  split <;> split <;> omega

/-- 題名: 日付を年、月、日に分けて組み立て直すと、元の日付になる -/
theorem daysFromCivil_civil (d : Int) : daysFromCivil (civil d).1 (civil d).2.1 (civil d).2.2 = d := by
  obtain ⟨era, yoe, mp, h1, h2, hy, hm, hd⟩ := civil_spec d
  rw [hy, hm]
  generalize (civil d).2.2 = k at hd ⊢
  subst hd
  simp only [daysFromCivil]
  by_cases h : mp < 10
  · have e1 : (yoe + era * 400 + 0) / 400 = era := by omega
    have e2 : (mp + 3 + 9) % 12 = mp := by omega
    simp only [h, ↓reduceIte, show ¬ mp + 3 ≤ 2 by omega, e1, e2]
    omega
  · have e1 : (yoe + era * 400 + 1 - 1) / 400 = era := by omega
    have e2 : (mp - 9 + 9) % 12 = mp := by omega
    simp only [h, ↓reduceIte, show mp - 9 ≤ 2 by omega, e1, e2]
    omega

/-- A month begins with its first day. -/
theorem monthStart_monthNo (d : Int) : monthStart (monthNo d) = truncMonth d := by
  have h := daysFromCivil_civil d
  have hm := civil_month (d := d)
  simp only [monthStart, monthNo, truncMonth]
  rw [show ((civil d).1 * 12 + (civil d).2.1 - 1) / 12 = (civil d).1 by omega,
    show ((civil d).1 * 12 + (civil d).2.1 - 1) % 12 + 1 = (civil d).2.1 by omega]
  simp only [daysFromCivil] at h ⊢
  omega

/-- 意味: 1 年 1 月から 9999 年 12 月までの月の始まりは、日付の範囲にある。 -/
theorem monthStart_range {n : Int} (h : 12 ≤ n ∧ n ≤ 120000) : dateMin ≤ monthStart n ∧ monthStart n ≤ dateMax + 1 := by
  have h1 : n = n / 12 * 12 + n % 12 := by omega
  have hr : n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨ n % 12 = 4 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨
      n % 12 = 8 ∨ n % 12 = 9 ∨ n % 12 = 10 ∨ n % 12 = 11 := by omega
  simp only [monthStart, dateMin, dateMax]
  generalize n / 12 = y at *
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;> rw [hr] at h1 ⊢ <;> subst h1 <;>
    simp only [daysFromCivil] <;> split <;> omega

theorem monthNo_range {d : Int} (h : dateMin ≤ d ∧ d ≤ dateMax) : 12 ≤ monthNo d ∧ monthNo d ≤ 119999 := by
  have := civil_year h; have := civil_month (d := d); simp only [monthNo]; omega

theorem monthStart_at (y r : Int) (h : 0 ≤ r ∧ r < 12) : monthStart (y * 12 + r) = daysFromCivil y (r + 1) 1 := by
  rw [monthStart, show (y * 12 + r) / 12 = y by omega, show (y * 12 + r) % 12 = r by omega]

theorem monthStart_next (y : Int) : monthStart (y * 12 + 12) = daysFromCivil (y + 1) 1 1 := by
  rw [show y * 12 + 12 = (y + 1) * 12 + 0 by omega, monthStart_at _ _ (by omega)]; rfl

/-- The months of a year after its first day, and the first day of the next year. -/
theorem monthStart_year (y r : Int) (h : 0 ≤ r ∧ r < 12) :
    monthStart (y * 12) + 28 * r ≤ monthStart (y * 12 + r) ∧ monthStart (y * 12 + r) ≤ monthStart (y * 12) + 31 * r ∧
      monthStart (y * 12 + r) + 16 ≤ monthStart (y * 12 + r + 1) ∧ monthStart (y * 12 + r + 1) ≤ monthStart (y * 12 + r) + 31 := by
  have h0 := monthStart_at y 0 (by omega)
  rw [Int.add_zero] at h0
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [Int.add_assoc]
    simp only [Int.reduceAdd]
    rw [h0, monthStart_at _ _ (by omega)]
    first | rw [monthStart_at _ _ (by omega)] | rw [monthStart_next]
    simp only [daysFromCivil, Int.reduceAdd, Int.reduceLE, Int.reduceMod, Int.reduceMul, Int.reduceDiv, Int.reduceSub, ↓reduceIte,
      Int.add_sub_cancel]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The start of the next month is later, by at most 31 days. The lower bound is loose. -/
theorem monthStart_succ (n : Int) : monthStart n + 16 ≤ monthStart (n + 1) ∧ monthStart (n + 1) ≤ monthStart n + 31 := by
  have h := (monthStart_year (n / 12) (n % 12) (by omega)).2.2
  rwa [show n / 12 * 12 + n % 12 = n by omega] at h

theorem monthStart_mono {m n : Int} (h : m ≤ n) : monthStart m ≤ monthStart n := by
  have key : ∀ k : Nat, monthStart m ≤ monthStart (m + k) := by
    intro k
    induction k with
    | zero => exact Int.le_of_eq (congrArg monthStart (by omega))
    | succ k ih =>
      have h1 := (monthStart_succ (m + k)).1
      rw [show m + ((k + 1 : Nat) : Int) = m + k + 1 by omega]
      omega
  have h1 := key (n - m).toNat
  rwa [show m + ((n - m).toNat : Int) = n by omega] at h1

/-- Adding months moves a day, in the direction of the sign. -/
theorem addMonths_moves (d n : Int) : (0 < n → d < addMonths d n) ∧ (n < 0 → addMonths d n < d) := by
  have h1 := monthStart_monthNo d
  have h2 := civil_day (d := d)
  simp only [truncMonth] at h1
  have h3 := (monthStart_succ (monthNo d)).1
  have h4 := (monthStart_succ (monthNo d + 1)).1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h5 := monthStart_mono (show monthNo d + 1 ≤ monthNo d + n by omega)
    have h6 := monthStart_mono (show monthNo d + 1 + 1 ≤ monthNo d + n + 1 by omega)
    simp only [addMonths]; omega
  · have h5 := monthStart_mono (show monthNo d + n + 1 ≤ monthNo d by omega)
    simp only [addMonths]; omega

/-- 題名: 月おきの日の並びの要素は、どれも始まりと終わりの間にある -/
theorem monthSteps_between {b n : Int} : ∀ (k : Nat) (a x : Int), x ∈ monthSteps a b n k →
    (0 < n ∧ a ≤ x ∧ x ≤ b) ∨ (n < 0 ∧ b ≤ x ∧ x ≤ a)
  | 0, _, _, h => by simp only [monthSteps] at h; cases h
  | k + 1, a, x, h => by
    simp only [monthSteps] at h
    split at h
    · rename_i hc
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · have h1 := monthSteps_between k _ x h
        rcases hc with hc | hc
        · have h2 := (addMonths_moves a n).1 hc.1; omega
        · have h2 := (addMonths_moves a n).2 hc.1; omega
    · cases h

theorem monthSteps_length {b n : Int} : ∀ (k : Nat) (a : Int), (monthSteps a b n k).length ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, a => by
    simp only [monthSteps]
    split
    · exact Nat.succ_le_succ (monthSteps_length k _)
    · exact Nat.zero_le _

theorem monthSteps_nil {a b n : Int} (h : ¬ (0 < n ∧ a ≤ b ∨ n < 0 ∧ b ≤ a)) : ∀ k : Nat, monthSteps a b n k = []
  | 0 => rfl
  | k + 1 => by rw [monthSteps, ite_eq_right h]

/-- 題名: 月おきの日の並びは、個数の上限が始まりと終わりの間の日数より多ければ、上限によらない -/
theorem monthSteps_enough {b n : Int} : ∀ (k j : Nat) (a : Int), (b - a).natAbs < k → monthSteps a b n (k + j) = monthSteps a b n k
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, j, a, h => by
    rw [show k + 1 + j = k + j + 1 by omega]
    simp only [monthSteps]
    by_cases hc : 0 < n ∧ a ≤ b ∨ n < 0 ∧ b ≤ a
    · rw [ite_eq_left hc, ite_eq_left hc]
      by_cases hd : 0 < n ∧ addMonths a n ≤ b ∨ n < 0 ∧ b ≤ addMonths a n
      · have h1 : (b - addMonths a n).natAbs < k := by
          rcases hc with hc | hc
          · have h2 := (addMonths_moves a n).1 hc.1; omega
          · have h2 := (addMonths_moves a n).2 hc.1; omega
        rw [monthSteps_enough k j (addMonths a n) h1]
      · rw [monthSteps_nil hd (k + j), monthSteps_nil hd k]
    · rw [ite_eq_right hc, ite_eq_right hc]

/-- A day lies in its year. The upper bound is loose: it is enough for the ranges below. -/
theorem yearStart_spec (d : Int) : yearStart d ≤ truncMonth d ∧ yearStart d ≤ d ∧ d ≤ yearStart d + 371 := by
  have h1 := monthStart_monthNo d
  have h2 := civil_month (d := d)
  have h3 := civil_day (d := d)
  have h4 := monthStart_year (civil d).1 ((civil d).2.1 - 1) (by omega)
  rw [show (civil d).1 * 12 + ((civil d).2.1 - 1) = monthNo d by simp only [monthNo]; omega, h1] at h4
  simp only [yearStart, truncMonth] at *
  omega

theorem dayOfYear_bound (d : Int) : 1 ≤ dayOfYear d ∧ dayOfYear d ≤ 372 := by
  have := yearStart_spec d; simp only [dayOfYear]; omega

theorem isoWeek_bound (d : Int) : 1 ≤ isoWeek d ∧ isoWeek d ≤ 54 := by
  have := dayOfYear_bound (isoThursday d); simp only [isoWeek]; omega

theorem weekStart_bound (w : Weekday) (d : Int) : d - 6 ≤ weekStart w d ∧ weekStart w d ≤ d := by
  simp only [weekStart]; omega

/-- 1 January of the year 1 is a Monday. -/
theorem weekStart_monday {d : Int} (h : dateMin ≤ d) : dateMin ≤ weekStart .monday d := by
  simp only [weekStart, Weekday.num, dateMin] at *; omega

theorem isoThursday_bound {d : Int} (h : dateMin ≤ d) : dateMin ≤ isoThursday d ∧ isoThursday d ≤ d + 3 := by
  have := weekStart_monday h; have := weekStart_bound .monday d; simp only [isoThursday]; omega

/-- 意味: 日の範囲を出ることのない、切り捨ての単位。月曜日のほかの曜日で始まる週は、最初の日より前に始まることがある。 -/
def TimePart.truncTotal : TimePart → Bool
  | .week .monday => true
  | .week _ => false
  | _ => true

theorem isoYearStart_range {d : Int} (h : dateMin ≤ d ∧ d ≤ dateMax) : dateMin ≤ isoYearStart d ∧ isoYearStart d ≤ d := by
  have h1 := isoWeek_bound d
  have h2 := weekStart_bound .monday d
  refine ⟨?_, by simp only [isoYearStart]; omega⟩
  have h3 := isoThursday_bound h.1
  have h4 := civil_year' (d := isoThursday d) (by omega)
  have h5 := (monthStart_range (n := (civil (isoThursday d)).1 * 12) (by omega)).1
  have h6 : dateMin ≤ yearStart (isoThursday d) := h5
  simp only [isoYearStart, isoWeek, dayOfYear]
  generalize yearStart (isoThursday d) = y at *
  simp only [isoThursday, weekStart, Weekday.num, dateMin] at *
  omega

theorem truncDate_range {p : TimePart} {d : Int} (hp : p.truncTotal = true) (h : dateMin ≤ d ∧ d ≤ dateMax) :
    dateMin ≤ truncDate p d ∧ truncDate p d ≤ dateMax := by
  have hn := monthNo_range h
  cases p with
  | week w => cases w <;> first | (cases hp; done) | exact ⟨weekStart_monday h.1, Int.le_trans (weekStart_bound _ d).2 h.2⟩
  | isoweek => exact ⟨weekStart_monday h.1, Int.le_trans (weekStart_bound _ d).2 h.2⟩
  | month => exact ⟨dateMin_le_truncMonth h.1, Int.le_trans (truncMonth_le d) h.2⟩
  | quarter =>
    have h1 := monthStart_range (n := monthNo d / 3 * 3) (by omega)
    have h2 := (monthStart_range (n := monthNo d / 3 * 3 + 1) (by omega)).2
    have h3 := monthStart_succ (monthNo d / 3 * 3)
    simp only [truncDate]; omega
  | year => have := civil_year h; exact ⟨(monthStart_range (by omega)).1, Int.le_trans (yearStart_spec d).2.1 h.2⟩
  | isoyear => exact ⟨(isoYearStart_range h).1, Int.le_trans (isoYearStart_range h).2 h.2⟩
  | _ => exact h

/-- 意味: 最後の日が、いつも日の範囲にある単位。 -/
def TimePart.lastTotal : TimePart → Bool
  | .week _ | .isoweek | .isoyear => false
  | _ => true

theorem lastDate_range {p : TimePart} {d : Int} (hp : p.lastTotal = true) (h : dateMin ≤ d ∧ d ≤ dateMax) :
    dateMin ≤ lastDate p d ∧ lastDate p d ≤ dateMax := by
  have hn := monthNo_range h
  have hy := civil_year h
  have key : ∀ n : Int, 12 ≤ n → n < 120000 → dateMin ≤ monthStart (n + 1) - 1 ∧ monthStart (n + 1) - 1 ≤ dateMax := by
    intro n h1 h2
    have h3 := monthStart_succ n
    have h4 := (monthStart_range (n := n) (by omega)).1
    have h5 := (monthStart_range (n := n + 1) (by omega)).2
    omega
  cases p with
  | week w | isoweek | isoyear => cases hp
  | month => exact key _ hn.1 (by omega)
  | quarter =>
    have := key (monthNo d / 3 * 3 + 2) (by omega) (by omega)
    rwa [Int.add_assoc] at this
  | year =>
    have := key ((civil d).1 * 12 + 11) (by omega) (by omega)
    rwa [Int.add_assoc] at this
  | _ => exact h

/-- The parts are small numbers. -/
theorem dateField_bound (p : TimePart) {d : Int} (h : dateMin ≤ d ∧ d ≤ dateMax) : 0 ≤ dateField p d ∧ dateField p d ≤ 10000 := by
  have h1 := civil_year h
  have h2 := civil_month (d := d)
  have h3 := civil_day (d := d)
  have h4 := dayOfYear_bound d
  have h5 := isoWeek_bound d
  have h6 := isoThursday_bound h.1
  have h7 := civil_year' (d := isoThursday d) (by omega)
  cases p <;> simp only [dateField, weekdayNo, weekOfYear, isoYear] <;> omega

/-- 意味: 日の差は、どの単位で数えても小さい数になる。 -/
theorem diffDate_bound (p : TimePart) {a b : Int} (ha : dateMin ≤ a ∧ a ≤ dateMax) (hb : dateMin ≤ b ∧ b ≤ dateMax) :
    -4000000 ≤ diffDate p a b ∧ diffDate p a b ≤ 4000000 := by
  have a1 := civil_year ha; have b1 := civil_year hb
  have a2 := monthNo_range ha; have b2 := monthNo_range hb
  have a3 := isoThursday_bound ha.1; have b3 := isoThursday_bound hb.1
  have a4 := civil_year' (d := isoThursday a) (by omega); have b4 := civil_year' (d := isoThursday b) (by omega)
  cases p <;> simp only [diffDate, weekStart, isoYear, dateMin, dateMax] at * <;> omega

/-- A quotient and a rest are no larger than what is divided. -/
theorem natAbs_tdiv_le (a k : Int) : (a.tdiv k).natAbs ≤ a.natAbs := by
  rw [Int.natAbs_tdiv]; exact Nat.div_le_self ..

theorem natAbs_tmod_le (a k : Int) : (a.tmod k).natAbs ≤ a.natAbs := by
  rw [Int.natAbs_tmod]; exact Nat.mod_le ..

/-! ## Values of the documentation -/

/-- 2015-12-31 and 2016-01-01 lie in one ISO week and one ISO year. -/
example : let d := daysFromCivil 2016 1 1
    isoYear d = 2015 ∧ isoWeek d = 53 ∧ weekOfYear .sunday d = 0 ∧ isoYearStart d = daysFromCivil 2014 12 29 ∧ weekdayNo d = 5 := by decide

example : addMonths (daysFromCivil 2016 1 31) 1 = daysFromCivil 2016 2 29 ∧ addMonths (daysFromCivil 2016 1 31) (-2) = daysFromCivil 2015 11 30 := by
  decide

/-- One month at a time from 2024-01-31: the day 29 of February stays. -/
example : monthSteps 19753 19904 1 152 = [19753, 19782, 19811, 19842, 19872, 19903] := by decide +kernel

/-- `LAST_DAY` of 2008-11-10 for the parts of the documentation. -/
example : let d := daysFromCivil 2008 11 10
    lastDate .month d = daysFromCivil 2008 11 30 ∧ lastDate .year d = daysFromCivil 2008 12 31 ∧
      lastDate (.week .sunday) d = daysFromCivil 2008 11 15 ∧ lastDate (.week .monday) d = daysFromCivil 2008 11 16 ∧
      lastDate .quarter d = daysFromCivil 2008 12 31 ∧ lastDate .isoyear d = daysFromCivil 2008 12 28 := by decide

end Flowtract.GoogleSql.Core
