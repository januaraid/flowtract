import Flowtract.GoogleSql.Core.Lib.Time.Calendar
import Flowtract.GoogleSql.Core.Lib.Time.Checked

/-!
# Flowtract.GoogleSql.Core.Lib.Time — functions on DATE, TIME, DATETIME and TIMESTAMP

Sources: the pages "Date functions", "Datetime functions", "Time functions", "Timestamp functions" and "Array functions"
(`GENERATE_DATE_ARRAY`, `GENERATE_TIMESTAMP_ARRAY`) of the documentation; `date_time_util.cc` and `generate_array.h` of
GoogleSQL where these say nothing: second 60, the week that begins before the first day, the steps of months in an array; `reference_impl/function.cc` for
numbers beyond 32 bits in `DATE`, `TIME` and `DATETIME`. A function follows the types of its arguments, whatever its
name: `DATE_ADD` of a TIMESTAMP is `TIMESTAMP_ADD`. Without a time zone a TIMESTAMP is seen in UTC; that UTC is the default is
an outside premise (`Tree.zonePremise`). The forms with a time
zone, and those that read a text, are in `Core.Builtin.Time`; INTERVAL is in `Core.Lib.Time.Interval`.
-/

namespace Flowtract.GoogleSql.Core

/-- What the functions compute. The name of the constructor says what the function does; the SQL names are those of
`TimeFn.name`.

意味: 日付と時刻の関数。引数の型（DATE、DATETIME、TIMESTAMP）に従って計算する。`shift p` と `unshift p` は、単位 `p` をいくつか足す、引く。`diff p` は、間に越える
境の数（TIMESTAMP では、ちょうどの単位の数）。`trunc p` は切り捨て。`time…` は、TIME についてのもの。 -/
inductive TimeFn where
  | timestampMicros | timestampMillis | timestampSeconds | dateDays
  | ofMicros | ofMillis | ofSeconds | ofDays
  | shift (p : TimePart) | unshift (p : TimePart) | diff (p : TimePart) | trunc (p : TimePart)
  | lastDay (p : TimePart) | extract (p : TimePart)
  | timeShift (p : TimePart) | timeUnshift (p : TimePart) | timeDiff (p : TimePart) | timeTrunc (p : TimePart)
  | dateOf | datetimeOf | timeOf | timestampOf
  | dateOfParts | datetimeOfParts | timeOfParts
  | dates (p : TimePart) | timestamps (p : TimePart)
  deriving DecidableEq, Repr

/-- 意味: 単位の数。DATE と DATETIME に足すことができる単位。 -/
def TimePart.shifts : TimePart → Bool
  | .week .sunday | .day | .month | .quarter | .year => true
  | p => p.isTime

/-- 意味: 一日以上の単位であること。 -/
def TimePart.isDate : TimePart → Bool
  | .dayofweek | .dayofyear => false
  | p => !p.isTime

/-- 意味: 単位に当たる月の数。月で数えない単位では「なし」。 -/
def TimePart.months? : TimePart → Option Int
  | .month => some 1 | .quarter => some 3 | .year => some 12
  | _ => none

/-- 意味: INTERVAL から取り出せる部分であること。 -/
def TimePart.ofInterval : TimePart → Bool
  | .year | .month | .day => true
  | p => p.isTime

/-- The parts of an INTERVAL. The months are years and months, the nanoseconds hours and what is shorter; each part has the sign of its number.

意味: INTERVAL（月、日、ナノ秒）の、単位 `p` に当たる部分。割り切れないところは、0 に近い方へ切り捨てる。 -/
def intervalField (p : TimePart) (m d u : Int) : Int :=
  match p with
  | .year => m.tdiv 12
  | .month => m.tmod 12
  | .hour => u.tdiv 3600000000000
  | .minute => (u.tmod 3600000000000).tdiv 60000000000
  | .second => (u.tmod 60000000000).tdiv 1000000000
  | .millisecond => (u.tmod 1000000000).tdiv 1000000
  | .microsecond => (u.tmod 1000000000).tdiv 1000
  | _ => d

/-- 意味: 時、分、秒が、時刻であること。秒は 60 でもよい（うるう秒）。 -/
def isClock (h m s : Int) : Prop := (0 ≤ h ∧ h ≤ 23) ∧ (0 ≤ m ∧ m ≤ 59) ∧ 0 ≤ s ∧ s ≤ 60

instance (h m s : Int) : Decidable (isClock h m s) := by unfold isClock; infer_instance

/-- 意味: 時、分、秒の、0 時からのマイクロ秒数。 -/
def clockMicros (h m s : Int) : Int := ((h * 60 + m) * 60 + s) * 1000000

/-- 意味: 年、月、日が、1 年から 9999 年までの日付であること。 -/
def isDay (y m d : Int) : Prop := (1 ≤ y ∧ y ≤ 9999) ∧ (1 ≤ m ∧ m ≤ 12) ∧ 1 ≤ d ∧ monthStart (y * 12 + m - 1) + d ≤ monthStart (y * 12 + m)

instance (y m d : Int) : Decidable (isDay y m d) := by unfold isDay; infer_instance

/-- What `DATE`, `TIME` and `DATETIME` read from a number: GoogleSQL hands their INT64 arguments to parameters of 32 bits without a check.
BigQuery was seen to do so for the year, the month and the hour. The conversion permits an error as well (`TwofoldFact.dateOfParts`).

意味: 数 `n` の下位 32 ビットを、符号付きの数とみたもの。−2,147,483,648 から 2,147,483,647 までの数は変わらない。

例: 4294969320 は 2024 になる。 -/
def int32 (n : Int) : Int := (n + 2147483648) % 4294967296 - 2147483648

/-- 題名: 32 ビットに収まる数は、下位 32 ビットを取っても変わらない -/
theorem int32_eq {n : Int} (h : -2147483648 ≤ n ∧ n ≤ 2147483647) : int32 n = n := by
  simp only [int32]; omega

/-- The largest array BigQuery makes this way. -/
def arrayMax : Int := 1048576

/-- The numbers from `a` to `b` in steps of `n`, both ends included. A step that goes the other way gives none; a step of 0
and too many elements are errors.

意味: `a` から `b` まで（両端を含む）、`n` おきの数の並び。向きが合わなければ空。`n` が 0 のときと、1,048,576 個を超えるときはエラー。 -/
def steps (a b n : Int) : Except Fault (List Int) :=
  if n = 0 then .error .argument
  else if a = b then .ok [a]
  else if decide (a < b) = decide (0 < n) then
    if arrayMax ≤ (b - a).tdiv n then .error .argument
    else .ok ((List.range ((b - a).tdiv n).toNat.succ).map fun k : Nat => a + n * k)
  else .ok []

/-- With steps of months an array never becomes too large: the years 1 to 9999 have fewer than 120,000 months.

意味: `a` から `b` まで（両端を含む）、単位 `p` の `n` 個おきの日の並び。`n` が 0 のときと、1,048,576 個を超えるときはエラー。 -/
def dateSteps (p : TimePart) (a b n : Int) : Except Fault (List Int) :=
  match p.months? with
  | some m => if n = 0 then .error .argument else .ok (monthSteps a b (m * n) ((b - a).natAbs + 1))
  | none => steps a b (if p = .day then n else 7 * n)

namespace TimeFn

/-- 意味: 関数が取る引数の型と、結果の型のすべて。 -/
def table : TimeFn → List (List SqlType × SqlType)
  | .timestampMicros | .timestampMillis | .timestampSeconds => [([.timestamp], .int64)]
  | .dateDays => [([.date], .int64)]
  | .ofMicros | .ofMillis | .ofSeconds => [([.int64], .timestamp)]
  | .ofDays => [([.int64], .date)]
  | .shift p | .unshift p =>
    if !p.shifts then []
    else if p.isTime then [([.datetime, .int64], .datetime), ([.timestamp, .int64], .timestamp)]
    else if p = .day then [([.date, .int64], .date), ([.datetime, .int64], .datetime), ([.timestamp, .int64], .timestamp)]
    else [([.date, .int64], .date), ([.datetime, .int64], .datetime)]
  | .diff p =>
    if p.isTime then [([.datetime, .datetime], .int64), ([.timestamp, .timestamp], .int64)]
    else if p = .day then [([.date, .date], .int64), ([.datetime, .datetime], .int64), ([.timestamp, .timestamp], .int64)]
    else if p.isDate then [([.date, .date], .int64), ([.datetime, .datetime], .int64)]
    else []
  | .trunc p =>
    if p.isTime then [([.datetime], .datetime), ([.timestamp], .timestamp)]
    else if p.isDate then [([.date], .date), ([.datetime], .datetime), ([.timestamp], .timestamp)]
    else []
  | .lastDay p => if p.isDate && p ≠ .day then [([.date], .date), ([.datetime], .date)] else []
  | .extract p =>
    [([.datetime], .int64), ([.timestamp], .int64)] ++ (if p.isTime then [([.time], .int64)] else [([.date], .int64)]) ++
      if p.ofInterval then [([.interval], .int64)] else []
  | .timeShift p | .timeUnshift p => if p.isTime then [([.time, .int64], .time)] else []
  | .timeDiff p => if p.isTime then [([.time, .time], .int64)] else []
  | .timeTrunc p => if p.isTime then [([.time], .time)] else []
  | .dateOf => [([.date], .date), ([.datetime], .date), ([.timestamp], .date)]
  | .datetimeOf => [([.date], .datetime), ([.datetime], .datetime), ([.timestamp], .datetime)]
  | .timeOf => [([.time], .time), ([.datetime], .time), ([.timestamp], .time)]
  | .timestampOf => [([.date], .timestamp), ([.datetime], .timestamp), ([.timestamp], .timestamp)]
  | .dateOfParts => [([.int64, .int64, .int64], .date)]
  | .datetimeOfParts => [([.int64, .int64, .int64, .int64, .int64, .int64], .datetime)]
  | .timeOfParts => [([.int64, .int64, .int64], .time)]
  | .dates p =>
    if p = .day then [([.date, .date], .array .date), ([.date, .date, .int64], .array .date)]
    else if p = .week .sunday ∨ p.months?.isSome then [([.date, .date, .int64], .array .date)] else []
  | .timestamps p => if p.isTime || p = .day then [([.timestamp, .timestamp, .int64], .array .timestamp)] else []

/-- 意味: 関数の計算。結果が型の範囲に収まるかどうかは、ここでは見ない。 -/
def raw : TimeFn → List Datum → Except Fault Datum
  | .timestampMicros, [.timestamp t] => .ok (.int t)
  | .timestampMillis, [.timestamp t] => .ok (.int (t / 1000))
  | .timestampSeconds, [.timestamp t] => .ok (.int (t / 1000000))
  | .dateDays, [.date d] => .ok (.int d)
  | .ofMicros, [.int n] => .ok (.timestamp n)
  | .ofMillis, [.int n] => .ok (.timestamp (n * 1000))
  | .ofSeconds, [.int n] => .ok (.timestamp (n * 1000000))
  | .ofDays, [.int n] => .ok (.date n)
  | .shift p, [.date d, .int n] => .ok (.date (shiftDate p d n))
  | .shift p, [.datetime t, .int n] => .ok (.datetime (shiftMicros p t n))
  | .shift p, [.timestamp t, .int n] => .ok (.timestamp (t + n * p.micros))
  | .unshift p, [.date d, .int n] => .ok (.date (shiftDate p d (-n)))
  | .unshift p, [.datetime t, .int n] => .ok (.datetime (shiftMicros p t (-n)))
  | .unshift p, [.timestamp t, .int n] => .ok (.timestamp (t - n * p.micros))
  | .diff p, [.date a, .date b] => .ok (.int (diffDate p a b))
  | .diff p, [.datetime a, .datetime b] => .ok (.int (diffMicros p a b))
  | .diff p, [.timestamp a, .timestamp b] => .ok (.int ((a - b).tdiv p.micros))
  | .trunc p, [.date d] => .ok (.date (truncDate p d))
  | .trunc p, [.datetime t] => .ok (.datetime (truncMicros p t))
  | .trunc p, [.timestamp t] => .ok (.timestamp (truncMicros p t))
  | .lastDay p, [.date d] => .ok (.date (lastDate p d))
  | .lastDay p, [.datetime t] => .ok (.date (lastDate p (t / dayMicros)))
  | .extract p, [.date d] => .ok (.int (dateField p d))
  | .extract p, [.time t] | .extract p, [.datetime t] | .extract p, [.timestamp t] => .ok (.int (microsField p t))
  | .extract p, [.interval m d u] => .ok (.int (intervalField p m d u))
  | .timeShift p, [.time t, .int n] => .ok (.time ((t + n * p.micros) % dayMicros))
  | .timeUnshift p, [.time t, .int n] => .ok (.time ((t - n * p.micros) % dayMicros))
  | .timeDiff p, [.time a, .time b] => .ok (.int (a / p.micros - b / p.micros))
  | .timeTrunc p, [.time t] => .ok (.time (t - t % p.micros))
  | .dateOf, [.date d] => .ok (.date d)
  | .dateOf, [.datetime t] | .dateOf, [.timestamp t] => .ok (.date (t / dayMicros))
  | .datetimeOf, [.date d] => .ok (.datetime (d * dayMicros))
  | .datetimeOf, [.datetime t] | .datetimeOf, [.timestamp t] => .ok (.datetime t)
  | .timeOf, [.time t] => .ok (.time t)
  | .timeOf, [.datetime t] | .timeOf, [.timestamp t] => .ok (.time (t % dayMicros))
  | .timestampOf, [.date d] => .ok (.timestamp (d * dayMicros))
  | .timestampOf, [.datetime t] | .timestampOf, [.timestamp t] => .ok (.timestamp t)
  | .dateOfParts, [.int y, .int m, .int d] =>
    let y := int32 y; let m := int32 m; let d := int32 d
    if isDay y m d then .ok (.date (daysFromCivil y m d)) else .error .argument
  | .datetimeOfParts, [.int y, .int m, .int d, .int h, .int mi, .int s] =>
    let y := int32 y; let m := int32 m; let d := int32 d; let h := int32 h; let mi := int32 mi; let s := int32 s
    if isDay y m d ∧ isClock h mi s then
      let t := daysFromCivil y m d * dayMicros + clockMicros h mi s
      if t ≤ timestampMax then .ok (.datetime t) else .error .argument
    else .error .argument
  | .timeOfParts, [.int h, .int m, .int s] =>
    let h := int32 h; let m := int32 m; let s := int32 s
    if isClock h m s then .ok (.time (clockMicros h m s % dayMicros)) else .error .argument
  | .dates _, [.date a, .date b] => (steps a b 1).map fun l => .arr (l.map fun d => some (.date d))
  | .dates p, [.date a, .date b, .int n] => (dateSteps p a b n).map fun l => .arr (l.map fun d => some (.date d))
  | .timestamps p, [.timestamp a, .timestamp b, .int n] =>
    (steps a b (n * p.micros)).map fun l => .arr (l.map fun t => some (.timestamp t))
  | _, _ => .error .shape

/-- 意味: 引数の型が合えば失敗しない関数。 -/
def total : TimeFn → Bool
  | .ofMicros | .ofMillis | .ofSeconds | .ofDays | .shift _ | .unshift _ | .dateOfParts | .datetimeOfParts | .timeOfParts
  | .dates _ | .timestamps _ => false
  | .trunc p => p.truncTotal
  | .lastDay p => p.lastTotal
  | _ => true

def name : TimeFn → String
  | .timestampMicros => "UNIX_MICROS" | .timestampMillis => "UNIX_MILLIS" | .timestampSeconds => "UNIX_SECONDS"
  | .dateDays => "UNIX_DATE" | .ofMicros => "TIMESTAMP_MICROS" | .ofMillis => "TIMESTAMP_MILLIS"
  | .ofSeconds => "TIMESTAMP_SECONDS" | .ofDays => "DATE_FROM_UNIX_DATE"
  | .shift p => "DATE_ADD " ++ p.text | .unshift p => "DATE_SUB " ++ p.text | .diff p => "DATE_DIFF " ++ p.text
  | .trunc p => "DATE_TRUNC " ++ p.text | .lastDay p => "LAST_DAY " ++ p.text | .extract p => "EXTRACT " ++ p.text
  | .timeShift p => "TIME_ADD " ++ p.text | .timeUnshift p => "TIME_SUB " ++ p.text | .timeDiff p => "TIME_DIFF " ++ p.text
  | .timeTrunc p => "TIME_TRUNC " ++ p.text
  | .dateOf | .dateOfParts => "DATE" | .datetimeOf | .datetimeOfParts => "DATETIME" | .timeOf | .timeOfParts => "TIME"
  | .timestampOf => "TIMESTAMP"
  | .dates p => "GENERATE_DATE_ARRAY " ++ p.text | .timestamps p => "GENERATE_TIMESTAMP_ARRAY " ++ p.text

/-- 意味: 関数の単位。単位を取らない関数では「なし」。 -/
def part? : TimeFn → Option TimePart
  | .shift p | .unshift p | .diff p | .trunc p | .lastDay p | .extract p | .timeShift p | .timeUnshift p | .timeDiff p
  | .timeTrunc p | .dates p | .timestamps p => some p
  | _ => none

/-- How a part is written in Lean. -/
def partCtor : TimePart → Ctor
  | .week w => .mk "week" [.mk (match w with
      | .sunday => "sunday" | .monday => "monday" | .tuesday => "tuesday" | .wednesday => "wednesday" | .thursday => "thursday"
      | .friday => "friday" | .saturday => "saturday") []]
  | .microsecond => .mk "microsecond" [] | .millisecond => .mk "millisecond" [] | .second => .mk "second" []
  | .minute => .mk "minute" [] | .hour => .mk "hour" [] | .day => .mk "day" [] | .isoweek => .mk "isoweek" []
  | .month => .mk "month" [] | .quarter => .mk "quarter" [] | .year => .mk "year" [] | .isoyear => .mk "isoyear" []
  | .dayofweek => .mk "dayofweek" [] | .dayofyear => .mk "dayofyear" []

def ctor (f : TimeFn) : Ctor :=
  .mk (match f with
    | .timestampMicros => "timestampMicros" | .timestampMillis => "timestampMillis" | .timestampSeconds => "timestampSeconds"
    | .dateDays => "dateDays" | .ofMicros => "ofMicros" | .ofMillis => "ofMillis" | .ofSeconds => "ofSeconds" | .ofDays => "ofDays"
    | .shift _ => "shift" | .unshift _ => "unshift" | .diff _ => "diff" | .trunc _ => "trunc" | .lastDay _ => "lastDay"
    | .extract _ => "extract" | .timeShift _ => "timeShift" | .timeUnshift _ => "timeUnshift" | .timeDiff _ => "timeDiff"
    | .timeTrunc _ => "timeTrunc" | .dateOf => "dateOf" | .datetimeOf => "datetimeOf" | .timeOf => "timeOf"
    | .timestampOf => "timestampOf" | .dateOfParts => "dateOfParts" | .datetimeOfParts => "datetimeOfParts"
    | .timeOfParts => "timeOfParts" | .dates _ => "dates" | .timestamps _ => "timestamps")
    (f.part?.toList.map partCtor)

def code (f : TimeFn) : List Nat := f.ctorIdx :: f.part?.toList.map TimePart.num

theorem code_inj {f g : TimeFn} (h : code f = code g) : f = g := by
  simp only [code, List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := h
  cases f <;> cases g <;> first
    | rfl
    | (cases h1; done)
    | (simp only [part?, Option.toList, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2; rw [TimePart.num_inj h2])

/-! ### The results lie in the ranges -/

theorem day_range {t : Int} (h : timestampMin ≤ t ∧ t ≤ timestampMax) : dateMin ≤ t / dayMicros ∧ t / dayMicros ≤ dateMax := by
  simp only [timestampMin, timestampMax, dayMicros, dateMin, dateMax] at *; omega

theorem micros_pos (p : TimePart) : 1 ≤ p.micros ∧ p.micros ≤ dayMicros := by
  cases p <;> simp only [TimePart.micros, dayMicros] <;> omega

/-- A whole number of units in a day, so cutting to the unit stays within the day. -/
theorem trunc_time {p : TimePart} {t : Int} (hp : p.isTime = true) (h : timestampMin ≤ t ∧ t ≤ timestampMax) :
    timestampMin ≤ t - t % p.micros ∧ t - t % p.micros ≤ timestampMax := by
  cases p <;> first
    | (cases hp; done)
    | (simp only [TimePart.micros, timestampMin, timestampMax, dateMin, dateMax] at *; omega)

/-- A quotient by a unit is no larger than what is divided. -/
theorem quot_bound {a : Int} (p : TimePart) (h : -400000000000000000 ≤ a ∧ a ≤ 400000000000000000) :
    -400000000000000000 ≤ a / p.micros ∧ a / p.micros ≤ 400000000000000000 := by
  cases p <;> simp only [TimePart.micros, dayMicros] <;> omega

theorem tquot_bound {a k : Int} (h : -400000000000000000 ≤ a ∧ a ≤ 400000000000000000) :
    -400000000000000000 ≤ a.tdiv k ∧ a.tdiv k ≤ 400000000000000000 := by
  have := natAbs_tdiv_le a k; omega

theorem table_seen (f : TimeFn) : (f.table.all fun x => x.1.all SqlType.seen) = true := by
  cases f <;> first
    | rfl
    | (rename_i p; cases p <;> first | rfl | (rename_i w; cases w <;> rfl))

theorem steps_shape {a b n : Int} {g : Int → Datum} {t : SqlType} :
    Calculated false t ((steps a b n).map fun l => .arr (l.map fun d => some (g d))) := by
  unfold steps
  (repeat' split) <;> first | exact ⟨rfl, nofun⟩ | exact nofun

theorem dateSteps_shape {p : TimePart} {a b n : Int} {g : Int → Datum} {t : SqlType} :
    Calculated false t ((dateSteps p a b n).map fun l => .arr (l.map fun d => some (g d))) := by
  unfold dateSteps
  split
  · split <;> first | exact ⟨rfl, nofun⟩ | exact nofun
  · exact steps_shape

theorem int_head {ds : List Datum} {ts : List SqlType} (h : Row.Typed (ds.map some) (.int64 :: ts)) :
    ∃ n rest, ds = .int n :: rest ∧ InInt64 n ∧ Row.Typed (rest.map some) ts := by
  cases ds with
  | nil => exact h.elim
  | cons d l =>
    have h1 := Datum.optHasType_iff.1 h.1 d rfl
    cases d <;> simp only [Datum.HasType] at h1
    exact ⟨_, _, rfl, h1, h.2⟩

/-- 意味: 時刻を含む値の範囲。 -/
def InMicros (t : Int) : Prop := timestampMin ≤ t ∧ t ≤ timestampMax

theorem small {n : Int} (h : -400000000000000000 ≤ n ∧ n ≤ 400000000000000000) : InInt64 n := by
  simp only [InInt64, int64Min, int64Max]; omega

theorem micros_bound {t : Int} (h : InMicros t) : -400000000000000000 ≤ t ∧ t ≤ 400000000000000000 := by
  simp only [InMicros, timestampMin, timestampMax, dateMin, dateMax] at h; omega

theorem time_micros {t : Int} (h : 0 ≤ t ∧ t < dayMicros) : InMicros t := by
  simp only [InMicros, timestampMin, timestampMax, dayMicros, dateMin, dateMax] at *; omega

theorem diffMicros_bound (p : TimePart) {a b : Int} (ha : InMicros a) (hb : InMicros b) : InInt64 (diffMicros p a b) := by
  unfold diffMicros
  split
  · have h1 := quot_bound p (micros_bound ha); have h2 := quot_bound p (micros_bound hb)
    simp only [InInt64, int64Min, int64Max]; omega
  · have := diffDate_bound p (day_range ha) (day_range hb); exact small (by omega)

theorem duration_bound (p : TimePart) {a b : Int} (ha : InMicros a) (hb : InMicros b) : InInt64 ((a - b).tdiv p.micros) := by
  have := natAbs_tdiv_le (a - b) p.micros
  have := micros_bound ha; have := micros_bound hb
  simp only [InInt64, int64Min, int64Max]; omega

theorem field_bound (p : TimePart) {t : Int} (h : InMicros t) : InInt64 (microsField p t) := by
  have h1 := dateField_bound p (day_range h)
  cases p <;> first
    | (exact small ⟨by have := h1.1; simp only [microsField] at this ⊢; omega, by have := h1.2; simp only [microsField] at this ⊢; omega⟩)
    | (simp only [microsField, dayMicros, InInt64, int64Min, int64Max]; omega)

theorem dates_bound (p : TimePart) {a b : Int} (ha : dateMin ≤ a ∧ a ≤ dateMax) (hb : dateMin ≤ b ∧ b ≤ dateMax) :
    InInt64 (diffDate p a b) := by
  have := diffDate_bound p ha hb; exact small (by omega)

theorem date_bound (p : TimePart) {d : Int} (h : dateMin ≤ d ∧ d ≤ dateMax) : InInt64 (dateField p d) := by
  have := dateField_bound p h; exact small (by omega)

theorem times_bound (p : TimePart) {a b : Int} (ha : 0 ≤ a ∧ a < dayMicros) (hb : 0 ≤ b ∧ b < dayMicros) :
    InInt64 (a / p.micros - b / p.micros) := by
  have h1 := quot_bound p (micros_bound (time_micros ha)); have h2 := quot_bound p (micros_bound (time_micros hb))
  simp only [InInt64, int64Min, int64Max]; omega

theorem cut_time (p : TimePart) {t : Int} (h : 0 ≤ t ∧ t < dayMicros) : 0 ≤ t - t % p.micros ∧ t - t % p.micros < dayMicros := by
  have := micros_pos p
  have h1 := Int.emod_nonneg t (b := p.micros) (by omega)
  have h2 := Int.mul_ediv_add_emod t p.micros
  have h3 := Int.mul_nonneg (show 0 ≤ p.micros by omega) (Int.ediv_nonneg h.1 (show 0 ≤ p.micros by omega))
  omega

theorem interval_bound (p : TimePart) {m d u : Int} (hm : -400000000000000000 ≤ m ∧ m ≤ 400000000000000000)
    (hd : -400000000000000000 ≤ d ∧ d ≤ 400000000000000000) (hu : -400000000000000000000 ≤ u ∧ u ≤ 400000000000000000000) :
    InInt64 (intervalField p m d u) := by
  have r (a : Int) (k : Nat) (hk : 0 < k) (h : k ≤ 400000000000000000) : -400000000000000000 ≤ a.tmod k ∧ a.tmod k ≤ 400000000000000000 := by
    have : (a.tmod k).natAbs < k := by rw [Int.natAbs_tmod, Int.natAbs_natCast]; exact Nat.mod_lt _ hk
    omega
  cases p
  case hour =>
    have h1 : (u.tdiv 3600000000000).natAbs = u.natAbs / 3600000000000 := by rw [Int.natAbs_tdiv]; rfl
    simp only [intervalField, InInt64, int64Min, int64Max]; omega
  case year => exact small (tquot_bound hm)
  case month => exact small (r m 12 (by omega) (by omega))
  case minute => exact small (tquot_bound (r u 3600000000000 (by omega) (by omega)))
  case second => exact small (tquot_bound (r u 60000000000 (by omega) (by omega)))
  case millisecond | microsecond => exact small (tquot_bound (r u 1000000000 (by omega) (by omega)))
  all_goals exact small hd

theorem trunc_range {p : TimePart} {t : Int} (hp : p.truncTotal = true) (h : InMicros t) : InMicros (truncMicros p t) := by
  unfold truncMicros
  split
  · rename_i h1; exact trunc_time h1 h
  · have := truncDate_range hp (day_range h)
    simp only [InMicros, timestampMin, timestampMax, dayMicros] at *; omega

theorem good {f : TimeFn} {ts : List SqlType} {u : SqlType} {ds : List Datum} (hm : (ts, u) ∈ f.table)
    (ht : Row.Typed (ds.map some) ts) : Calculated f.total u (f.raw ds) := by
  cases f
  case datetimeOfParts =>
    simp only [table, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨y, _, rfl, -, ht⟩ := int_head ht
    obtain ⟨m, _, rfl, -, ht⟩ := int_head ht
    obtain ⟨d, _, rfl, -, ht⟩ := int_head ht
    obtain ⟨h, _, rfl, -, ht⟩ := int_head ht
    obtain ⟨mi, _, rfl, -, ht⟩ := int_head ht
    obtain ⟨s, l, rfl, -, ht⟩ := int_head ht
    cases l with
    | cons _ _ => exact ht.elim
    | nil =>
      simp only [raw]
      (repeat' split) <;> first | exact ⟨rfl, nofun⟩ | (intro h; cases h)
  all_goals
    simp only [table] at hm
    (repeat' split at hm)
    all_goals
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      try (exfalso; exact hm)
      repeat' (refine Or.elim hm ?_ ?_ <;> clear hm <;> intro hm)
    all_goals obtain ⟨rfl, rfl⟩ := hm
  all_goals first
    | (obtain ⟨x, rfl, hx⟩ := typed_some_one ht; cases x <;> simp only [Datum.HasType] at hx)
    | (obtain ⟨x, y, rfl, hx, hy⟩ := typed_some_two ht
       cases x <;> simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy)
    | (obtain ⟨x, y, z, rfl, hx, hy, hz⟩ := typed_some_three ht
       cases x <;> simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy <;> cases z <;>
         simp only [Datum.HasType] at hz)
  all_goals simp only [raw]
  all_goals first
    | exact steps_shape
    | exact dateSteps_shape
    | (split <;> first | exact ⟨rfl, nofun⟩ | (intro h; cases h; done))
    | (intro h; cases h; done)
    | exact fun _ => trivial
    | exact fun _ => hx
    | exact fun _ => diffMicros_bound _ hx hy
    | exact fun _ => duration_bound _ hx hy
    | exact fun _ => dates_bound _ hx hy
    | exact fun _ => field_bound _ hx
    | exact fun _ => field_bound _ (time_micros hx)
    | exact fun _ => date_bound _ hx
    | exact fun _ => times_bound _ hx hy
    | exact fun _ => cut_time _ hx
    | exact fun h => truncDate_range h hx
    | exact fun h => trunc_range h hx
    | exact fun h => lastDate_range h hx
    | exact fun h => lastDate_range h (day_range hx)
    | exact fun _ => day_range hx
    | exact fun _ => interval_bound _ (by omega) (by omega) (by omega)
    | (intro _; simp only [Datum.HasType, InInt64, int64Min, int64Max, timestampMin, timestampMax, dayMicros, dateMin, dateMax] at *; omega)

end TimeFn

instance : Checked TimeFn where
  table := TimeFn.table
  raw := TimeFn.raw
  total := TimeFn.total
  text := TimeFn.name
  code := TimeFn.code
  ctor := TimeFn.ctor
  code_inj := TimeFn.code_inj
  seen h t ht := by
    have := List.all_eq_true.1 (List.all_eq_true.1 (TimeFn.table_seen _) _ h) t ht
    exact this
  good := TimeFn.good

instance : Family TimeFn := Checked.family

namespace TimeFn

/-- What a function gives for arguments that are not NULL. -/
def of (f : TimeFn) (ds : List Datum) : Except Err Value := Family.app f (ds.map some)

/-- 題名: 月、四半期、年おきの日付の配列（GENERATE_DATE_ARRAY）は、間隔が 0 でなければ失敗しない -/
theorem dates_by_months {p : TimePart} {m a b n : Int} (hp : p.months? = some m) (ha : dateMin ≤ a ∧ a ≤ dateMax)
    (hb : dateMin ≤ b ∧ b ≤ dateMax) (hn : InInt64 n) (h0 : n ≠ 0) :
    of (.dates p) [.date a, .date b, .int n] =
      .ok (some (.arr ((monthSteps a b (m * n) ((b - a).natAbs + 1)).map fun d => some (.date d)))) := by
  have hs : Checked.sig (TimeFn.dates p) [.date, .date, .int64] = some (.array .date) := by
    cases p <;> first | (cases hp; done) | rfl | decide +kernel
  have ht : Row.Typed ([Datum.date a, .date b, .int n].map some) [.date, .date, .int64] := ⟨ha, hb, hn, trivial⟩
  have hty : (Datum.arr ((monthSteps a b (m * n) ((b - a).natAbs + 1)).map fun d => some (.date d))).HasType (.array .date) := by
    refine ⟨?_, allHaveType_iff.2 fun v hv => ?_⟩
    · have h1 := monthSteps_length (b := b) (n := m * n) ((b - a).natAbs + 1) a
      simp only [dateMin, dateMax] at ha hb
      simp only [List.length_map, InInt64, int64Min, int64Max]
      omega
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      have h1 := monthSteps_between _ _ x hx
      exact hasType_some.2 (show dateMin ≤ x ∧ x ≤ dateMax by omega)
  have h1 : of (.dates p) [.date a, .date b, .int n] = Checked.on (TimeFn.dates p) [.date a, .date b, .int n] := rfl
  have h2 : Checked.raw (TimeFn.dates p) [.date a, .date b, .int n] =
      .ok (.arr ((monthSteps a b (m * n) ((b - a).natAbs + 1)).map fun d => some (.date d))) := by
    show raw (.dates p) [.date a, .date b, .int n] = _
    simp only [raw, dateSteps, hp, h0, ↓reduceIte, Except.map]
  rw [h1, Checked.on_eq hs ht, h2]
  exact ite_eq_left hty

/-! ### Values of the documentation

2008-12-25 is the day 14238; 2017-10-14 a Saturday, 17453; 2017-12-18 17518; 2016-02-29 16860. -/

example : of (.shift .day) [.date 14238, .int 5] = .ok (some (.date 14243)) := rfl
example : of (.unshift .day) [.date 14238, .int 5] = .ok (some (.date 14233)) := rfl
example : of (.shift .month) [.date 30, .int 1] = .ok (some (.date 58)) := rfl
example : of (.shift .day) [.date 2932896, .int 1] = .error .overflow := rfl
example : of (.diff (.week .sunday)) [.date 17454, .date 17453] = .ok (some (.int 1)) := rfl
example : of (.diff .day) [.date 17454, .date 17453] = .ok (some (.int 1)) := rfl
example : of (.trunc .month) [.date 14238] = .ok (some (.date 14214)) := rfl
example : of (.lastDay .month) [.date 14238] = .ok (some (.date 14244)) := rfl
example : of (.extract .day) [.date 14238] = .ok (some (.int 25)) := rfl
example : of .dateDays [.date 14238] = .ok (some (.int 14238)) := rfl
example : of .ofSeconds [.int 1230219000] = .ok (some (.timestamp 1230219000000000)) := rfl
example : of .timestampSeconds [.timestamp (-1)] = .ok (some (.int (-1))) := rfl
example : of .dateOfParts [.int 2016, .int 12, .int 25] = .ok (some (.date 17160)) := rfl
example : of .dateOfParts [.int 2015, .int 2, .int 29] = .error .argument := rfl
example : of .dateOfParts [.int 4294969320, .int 1, .int 1] = .ok (some (.date 19723)) := rfl
example : of .timeOfParts [.int 15, .int 30, .int 0] = .ok (some (.time 55800000000)) := rfl
example : of (.timeShift .hour) [.time 84600000000, .int 1] = .ok (some (.time 1800000000)) := rfl
example : of (.timeUnshift .hour) [.time 1800000000, .int 1] = .ok (some (.time 84600000000)) := rfl
example : of (.dates .day) [.date 17079, .date 17082] =
    .ok (some (.arr [some (.date 17079), some (.date 17080), some (.date 17081), some (.date 17082)])) := rfl
example : of (.dates .day) [.date 17079, .date 17086, .int (-3)] = .ok (some (.arr [])) := rfl
example : of (.dates .day) [.date 17079, .date 17086, .int 0] = .error .argument := rfl
example : of (.dates .year) [.date 0, .date 1, .int 0] = .error .argument := rfl
example : of (.timestamps .day) [.timestamp 0, .timestamp 0, .int 1] = .ok (some (.arr [some (.timestamp 0)])) := rfl

end TimeFn

end Flowtract.GoogleSql.Core
