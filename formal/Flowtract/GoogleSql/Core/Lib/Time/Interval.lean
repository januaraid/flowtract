import Flowtract.GoogleSql.Core.Lib.Time
import Flowtract.GoogleSql.Ground

/-!
# Flowtract.GoogleSql.Core.Lib.Time.Interval — INTERVAL: how it is made, its arithmetic, and buckets of time

Sources: the pages "Interval functions", "Operators" (datetime subtraction, interval arithmetic) and "Time series functions"
(`DATE_BUCKET` and the two beside it) of the documentation; `interval_value.cc` and `date_time_util.cc` of GoogleSQL for the order in which the
parts are added, for the division, and for the last day of a month in a bucket of months. An INTERVAL has three parts that are never mixed: months, days, nanoseconds.

A date or a time has no part finer than a microsecond. A finer INTERVAL cannot be added to one or taken from one, and is no width of a bucket: BigQuery fails
(observed December 2026). For the buckets the source says the same (`TimestampBucketizer`, "with nanoseconds precision is not allowed"). For `+` and `-` it does not:
the reference implementation cuts the INTERVAL to microseconds. The model takes what BigQuery does. A goal has to exclude the failure in either case.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: INTERVAL の関数と演算。`plus`、`minus`、`times`、`over`、`negate` は `+`、`-`、`*`、`/`、符号の `-` のうち、日付、時刻、INTERVAL についてのもの。
`ofPart p` は `INTERVAL n p`、`make` は MAKE_INTERVAL、`justify…` は JUSTIFY_…、`bucket` は DATE_BUCKET、DATETIME_BUCKET、TIMESTAMP_BUCKET。 -/
inductive IntervalFn where
  | ofPart (p : TimePart) | make
  | plus | minus | times | over | negate
  | justifyHours | justifyDays | justify
  | bucket
  deriving DecidableEq, Repr

/-- 意味: INTERVAL を作れる単位。 -/
def TimePart.makesInterval : TimePart → Bool
  | .year | .quarter | .month | .week .sunday | .day => true
  | p => p.isTime

/-- The parts of a day and more that two numbers of different signs share: the first gives one to the second.

意味: 大きい単位の数 `a` と小さい単位の数 `b` の符号をそろえる。`k` は、大きい単位 1 つに当たる小さい単位の数。 -/
def sameSign (k a b : Int) (after : Int := 0) : Int × Int :=
  if 0 < a ∧ (b < 0 ∨ b = 0 ∧ after < 0) then (a - 1, b + k)
  else if a < 0 ∧ (0 < b ∨ b = 0 ∧ 0 < after) then (a + 1, b - k)
  else (a, b)

/-- Months first, then days, then the rest; each step has to stay in the range. That a rest which is no whole number of microseconds fails is known from
observation only, and no specification says it: the source cuts the rest to microseconds in one of its modes and adds it exactly in the other. The failure is the safe side:
an established verification shows that no such rest reaches the operation, so it holds under either mode.

意味: 日付と時刻 `t` に INTERVAL（`m` か月、`d` 日、`ns` ナノ秒）を足した値。マイクロ秒より細かい INTERVAL を足すと失敗する。この失敗は、BigQuery での観察だけによる。 -/
def addInterval (t m d ns : Int) : Except Fault Int :=
  let t1 := shiftMicros .month t m
  let t2 := t1 + d * dayMicros
  if t1 < timestampMin ∨ timestampMax < t1 ∨ t2 < timestampMin ∨ timestampMax < t2 then .error .range
  else if ns % 1000 ≠ 0 then .error .argument else .ok (t2 + ns / 1000)

/-- 意味: TIMESTAMP に INTERVAL を足した値。1 日は 24 時間。月のある INTERVAL は足せない。 -/
def addDuration (t m d ns : Int) : Except Fault Int :=
  if m ≠ 0 then .error .argument else addInterval t 0 d ns

/-- The start of the bucket of the width `w` in which `x` lies; the buckets are counted from `o`. -/
def bucketStart (x o w : Int) : Int := x - (x - o) % w

/-- 意味: 月の最後の日であること。 -/
def isLastDay (d : Int) : Bool := d + 1 == monthStart (monthNo d + 1)

/-- The same for a width of `w` months. The day of the origin is kept, or the last day of a shorter month; the last day of a month
counts as the day of the origin where this is a last day too. -/
def monthBucket (x o w : Int) : Int :=
  let dx := x / dayMicros
  let d := o / dayMicros
  let day := (civil d).2.2
  let rem := (monthNo dx - monthNo d).tmod w
  let within := (if isLastDay d && isLastDay dx then day else (civil dx).2.2) * dayMicros + x % dayMicros
  let n := monthNo dx - rem - (if rem < 0 ∨ rem = 0 ∧ within < day * dayMicros + o % dayMicros then w else 0)
  min (monthStart n + day - 1) (monthStart (n + 1) - 1) * dayMicros + o % dayMicros

/-- 意味: DATETIME の値 `x` を含む区間の始まり。区間は、`o` から両側に、幅（`m` か月、`d` 日、`ns` ナノ秒のどれか 1 つ）ごとに続く。マイクロ秒より細かい幅は使えない。 -/
def civilBucket (x o m d ns : Int) : Except Fault Int :=
  if m < 0 ∨ d < 0 ∨ ns < 0 ∨ ns % 1000 ≠ 0 then .error .argument
  else if 0 < m ∧ d = 0 ∧ ns = 0 then .ok (monthBucket x o m)
  else if m = 0 ∧ 0 < d ∧ ns = 0 then .ok (bucketStart x o (d * dayMicros))
  else if m = 0 ∧ d = 0 ∧ 0 < ns then .ok (bucketStart x o (ns / 1000))
  else .error .argument

/-- 1950-01-01, the origin of the buckets where none is named. -/
def bucketOrigin : Int := -7305

namespace IntervalFn

def pairs (ts : List SqlType) (u : SqlType → SqlType) : List (List SqlType × SqlType) := ts.map fun t => ([t, t], u t)

/-- 意味: 関数が取る引数の型と、結果の型のすべて。 -/
def table : IntervalFn → List (List SqlType × SqlType)
  | .ofPart p => if p.makesInterval then [([.int64], .interval)] else []
  | .make => [([.int64, .int64, .int64, .int64, .int64, .int64], .interval)]
  | .plus => [([.date, .int64], .date), ([.int64, .date], .date), ([.date, .interval], .datetime), ([.interval, .date], .datetime),
      ([.datetime, .interval], .datetime), ([.interval, .datetime], .datetime), ([.timestamp, .interval], .timestamp),
      ([.interval, .timestamp], .timestamp), ([.interval, .interval], .interval)]
  | .minus => [([.date, .int64], .date), ([.date, .interval], .datetime), ([.datetime, .interval], .datetime),
      ([.timestamp, .interval], .timestamp)] ++ pairs [.date, .datetime, .timestamp, .time, .interval] fun _ => .interval
  | .times => [([.interval, .int64], .interval), ([.int64, .interval], .interval)]
  | .over => [([.interval, .int64], .interval)]
  | .negate | .justifyHours | .justifyDays | .justify => [([.interval], .interval)]
  | .bucket => [([.date, .interval], .date), ([.date, .interval, .date], .date), ([.datetime, .interval], .datetime),
      ([.datetime, .interval, .datetime], .datetime), ([.timestamp, .interval], .timestamp), ([.timestamp, .interval, .timestamp], .timestamp)]

/-- 意味: 関数の計算と、その根拠。結果が型の範囲に収まるかどうかは、ここでは見ない。 -/
def calculation : IntervalFn → Grounded (List Datum → Except Fault Datum)
  | .ofPart p => {
      rule := fun
        | [.int n] => .ok (match p with
          | .year => .interval (12 * n) 0 0
          | .quarter => .interval (3 * n) 0 0
          | .month => .interval n 0 0
          | .week _ => .interval 0 (7 * n) 0
          | .day => .interval 0 n 0
          | p => .interval 0 0 (n * p.micros * 1000))
        | _ => .error .shape
      grounds := [.states "data-types#interval_type", .source "public/interval_value.cc"] }
  | .make => {
      rule := fun
        | [.int y, .int m, .int d, .int h, .int mi, .int s] =>
          if InInt64 (12 * y) then .ok (.interval (12 * y + m) d (clockMicros h mi s * 1000)) else .error .range
        | _ => .error .shape
      grounds := [.states "interval_functions#make_interval", .source "public/interval_value.cc"] }
  | .plus => {
      rule := fun
        | [.date d, .int n] | [.int n, .date d] => .ok (.date (d + n))
        | [.date t, .interval m d u] | [.interval m d u, .date t] => (addInterval (t * dayMicros) m d u).map .datetime
        | [.datetime t, .interval m d u] | [.interval m d u, .datetime t] => (addInterval t m d u).map .datetime
        | [.timestamp t, .interval m d u] | [.interval m d u, .timestamp t] => (addDuration t m d u).map .timestamp
        | [.interval m d u, .interval m' d' u'] => .ok (.interval (m + m') (d + d') (u + u'))
        | _ => .error .shape
      grounds := .states "operators#date_arithmetics_operators" :: added }
  | .minus => {
      rule := fun
        | [.date d, .int n] => .ok (.date (d - n))
        | [.date t, .interval m d u] => (addInterval (t * dayMicros) (-m) (-d) (-u)).map .datetime
        | [.datetime t, .interval m d u] => (addInterval t (-m) (-d) (-u)).map .datetime
        | [.timestamp t, .interval m d u] => (addDuration t (-m) (-d) (-u)).map .timestamp
        | [.date a, .date b] => .ok (.interval 0 (a - b) 0)
        | [.datetime a, .datetime b] => .ok (.interval 0 ((a - b).tdiv dayMicros) ((a - b).tmod dayMicros * 1000))
        | [.timestamp a, .timestamp b] | [.time a, .time b] => .ok (.interval 0 0 ((a - b) * 1000))
        | [.interval m d u, .interval m' d' u'] => .ok (.interval (m - m') (d - d') (u - u'))
        | _ => .error .shape
      grounds := .states "operators#datetime_subtraction" :: .states "operators#date_arithmetics_operators" :: added }
  | .times => {
      rule := fun
        | [.interval m d u, .int n] | [.int n, .interval m d u] => .ok (.interval (m * n) (d * n) (u * n))
        | _ => .error .shape
      grounds := [.states "operators#interval_arithmetic_operators", .source "public/interval_value.cc"] }
  | .over => {
      rule := fun
        | [.interval m d u, .int n] =>
          if n = 0 then .error .zero else
            let q := dividedInterval m d u n
            .ok (.interval q.1 q.2.1 q.2.2)
        | _ => .error .shape
      grounds := [.states "operators#interval_arithmetic_operators", .source "public/interval_value.cc",
        .seen "the last part cut to microseconds; the source has a mode that keeps the nanoseconds, so that the conversion permits both (TwofoldFact.intervalOver)"] }
  | .negate => {
      rule := fun
        | [.interval m d u] => .ok (.interval (-m) (-d) (-u))
        | _ => .error .shape
      grounds := [.source "public/interval_value.h"] }
  | .justifyHours => {
      rule := fun
        | [.interval m d u] =>
          let r := sameSign dayNanos (d + u.tdiv dayNanos) (u.tmod dayNanos)
          .ok (.interval m r.1 r.2)
        | _ => .error .shape
      grounds := [.states "interval_functions#justify_hours", .source "public/interval_value.cc"] }
  | .justifyDays => {
      rule := fun
        | [.interval m d u] =>
          let r := sameSign 30 (m + d.tdiv 30) (d.tmod 30)
          .ok (.interval r.1 r.2 u)
        | _ => .error .shape
      grounds := [.states "interval_functions#justify_days", .source "public/interval_value.cc"] }
  | .justify => {
      rule := fun
        | [.interval m d u] =>
          let d1 := d + u.tdiv dayNanos
          let r := sameSign 30 (m + d1.tdiv 30) (d1.tmod 30) (u.tmod dayNanos)
          let s := sameSign dayNanos r.2 (u.tmod dayNanos)
          .ok (.interval r.1 s.1 s.2)
        | _ => .error .shape
      grounds := [.states "interval_functions#justify_interval", .source "public/interval_value.cc"] }
  | .bucket => {
      rule := fun
        | [.date x, .interval m d u] => dateBucket x bucketOrigin m d u
        | [.date x, .interval m d u, .date o] => dateBucket x o m d u
        | [.datetime x, .interval m d u] => (civilBucket x (bucketOrigin * dayMicros) m d u).map .datetime
        | [.datetime x, .interval m d u, .datetime o] => (civilBucket x o m d u).map .datetime
        | [.timestamp x, .interval m d u] => timestampBucket x (bucketOrigin * dayMicros) m d u
        | [.timestamp x, .interval m d u, .timestamp o] => timestampBucket x o m d u
        | _ => .error .shape
      grounds := [.states "time-series-functions", .source "public/functions/date_time_util.cc",
        .seen "DATE_BUCKET with hours below 0 beside months or days, and with a part finer than a microsecond"] }
where
  added : List Ground := [.states "operators#interval_arithmetic_operators", .source "public/functions/date_time_util.cc",
    .seen "an INTERVAL finer than a microsecond fails with a date or a time; the source cuts it, or adds it exactly, by its mode",
    .conservative "for such an INTERVAL the source and BigQuery disagree and no page says anything, so that it fails"]
  /-- A width with hours is none for a DATE. Hours below 0 beside months or days are passed over, as `DateBucketizer` of GoogleSQL does; not so a part finer
  than a microsecond, which it holds as a positive number of its own (all three observed). -/
  dateBucket (x o m d u : Int) : Except Fault Datum :=
    if 0 < u ∨ u % 1000 ≠ 0 then .error .argument else (civilBucket (x * dayMicros) (o * dayMicros) m d 0).map fun t => .date (t / dayMicros)
  /-- A width in months is none for a TIMESTAMP. -/
  timestampBucket (x o m d u : Int) : Except Fault Datum :=
    if m ≠ 0 then .error .argument else (civilBucket x o 0 d u).map .timestamp

/-- 意味: 関数の計算（`calculation` の規則）。結果が型の範囲に収まるかどうかは、ここでは見ない。 -/
def raw (f : IntervalFn) : List Datum → Except Fault Datum := f.calculation.rule

/-- 意味: 引数の型が合えば失敗しない関数。 -/
def total : IntervalFn → Bool
  | .negate => true
  | _ => false

def name : IntervalFn → String
  | .ofPart p => "INTERVAL " ++ p.text | .make => "MAKE_INTERVAL"
  | .plus => "+" | .minus | .negate => "-" | .times => "*" | .over => "/"
  | .justifyHours => "JUSTIFY_HOURS" | .justifyDays => "JUSTIFY_DAYS" | .justify => "JUSTIFY_INTERVAL" | .bucket => "DATE_BUCKET"

def part? : IntervalFn → Option TimePart
  | .ofPart p => some p
  | _ => none

def ctor (f : IntervalFn) : Ctor :=
  .mk (match f with
    | .ofPart _ => "ofPart" | .make => "make" | .plus => "plus" | .minus => "minus" | .times => "times" | .over => "over"
    | .negate => "negate" | .justifyHours => "justifyHours" | .justifyDays => "justifyDays" | .justify => "justify" | .bucket => "bucket")
    (f.part?.toList.map TimeFn.partCtor)

def code (f : IntervalFn) : List Nat := f.ctorIdx :: f.part?.toList.map TimePart.num

theorem code_inj {f g : IntervalFn} (h : code f = code g) : f = g := by
  simp only [code, List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := h
  cases f <;> cases g <;> first
    | rfl
    | (cases h1; done)
    | (simp only [part?, Option.toList, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2; rw [TimePart.num_inj h2])

theorem table_seen (f : IntervalFn) : (f.table.all fun x => x.1.all SqlType.seen) = true := by
  cases f <;> first
    | rfl
    | (rename_i p; cases p <;> first | rfl | (rename_i w; cases w <;> rfl))

/-- A calculation of a function that may fail has only to avoid the error of a wrong shape. -/
theorem may_fail {u : SqlType} {r : Except Fault Datum} (h : r ≠ .error .shape) : Calculated false u r := by
  cases r with
  | ok d => exact nofun
  | error e => exact ⟨rfl, fun h1 => h (h1 ▸ rfl)⟩

theorem map_shape {r : Except Fault Int} {g : Int → Datum} (h : r ≠ .error .shape) : r.map g ≠ .error .shape := by
  cases r with
  | ok d => exact nofun
  | error e => intro h1; exact h (by cases h1; rfl)

theorem addInterval_shape {t m d u : Int} : addInterval t m d u ≠ .error .shape := by
  unfold addInterval; dsimp only; (repeat' split) <;> exact nofun

theorem addDuration_shape {t m d u : Int} : addDuration t m d u ≠ .error .shape := by
  unfold addDuration; split
  · exact nofun
  · exact addInterval_shape

theorem civilBucket_shape {x o m d u : Int} : civilBucket x o m d u ≠ .error .shape := by
  unfold civilBucket; (repeat' split) <;> exact nofun

theorem good {f : IntervalFn} {ts : List SqlType} {u : SqlType} {ds : List Datum} (hm : (ts, u) ∈ f.table)
    (ht : Row.Typed (ds.map some) ts) : Calculated f.total u (f.raw ds) := by
  cases f
  case make =>
    simp only [table, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨y, _, rfl, -, ht⟩ := TimeFn.int_head ht
    obtain ⟨m, _, rfl, -, ht⟩ := TimeFn.int_head ht
    obtain ⟨d, _, rfl, -, ht⟩ := TimeFn.int_head ht
    obtain ⟨h, _, rfl, -, ht⟩ := TimeFn.int_head ht
    obtain ⟨mi, _, rfl, -, ht⟩ := TimeFn.int_head ht
    obtain ⟨s, l, rfl, -, ht⟩ := TimeFn.int_head ht
    cases l with
    | cons _ _ => exact ht.elim
    | nil => refine may_fail ?_; simp only [raw, calculation]; split <;> exact nofun
  all_goals
    simp only [table, pairs, List.map_cons, List.map_nil] at hm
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
  all_goals first
    | (intro _; simp only [Datum.HasType] at *; omega)
    | (refine may_fail ?_; simp only [raw, calculation, calculation.dateBucket, calculation.timestampBucket]; first
        | exact map_shape addInterval_shape | exact map_shape addDuration_shape | exact map_shape civilBucket_shape
        | (split <;> first | exact map_shape civilBucket_shape | (intro h; cases h; done))
        | (intro h; cases h; done))

end IntervalFn

instance : Checked IntervalFn where
  table := IntervalFn.table
  raw := IntervalFn.raw
  total := IntervalFn.total
  text := IntervalFn.name
  code := IntervalFn.code
  ctor := IntervalFn.ctor
  code_inj := IntervalFn.code_inj
  seen h t ht := by
    have := List.all_eq_true.1 (List.all_eq_true.1 (IntervalFn.table_seen _) _ h) t ht
    exact this
  good := IntervalFn.good

instance : Family IntervalFn := Checked.family

namespace IntervalFn

def of (f : IntervalFn) (ds : List Datum) : Except Err Value := Family.app f (ds.map some)

/-! ### Values of the documentation -/

example : of .make [.int 1, .int 6, .int 15, .int 0, .int 0, .int 0] = .ok (some (.interval 18 15 0)) := rfl
example : of (.ofPart .year) [.int 10000] = .ok (some (.interval 120000 0 0)) := rfl
example : of (.ofPart .year) [.int 10001] = .error .overflow := rfl
-- JUSTIFY_DAYS: 31 days, -65 days
example : of .justifyDays [.interval 0 31 0] = .ok (some (.interval 1 1 0)) := rfl
example : of .justifyDays [.interval 0 (-65) 0] = .ok (some (.interval (-2) (-5) 0)) := rfl
-- JUSTIFY_HOURS: -12345 minutes are -8 days and -13:45
example : of .justifyHours [.interval 0 0 (-740700000000000)] = .ok (some (.interval 0 (-8) (-49500000000000))) := rfl
-- JUSTIFY_INTERVAL: 29 days and 49 hours are 1 month, 1 day and 1 hour
example : of .justify [.interval 0 29 176400000000000] = .ok (some (.interval 1 1 3600000000000)) := rfl
-- one month after 2021-01-31 is 2021-02-28
example : of .plus [.date 18658, .interval 1 0 0] = .ok (some (.datetime (18686 * dayMicros))) := rfl
example : of .plus [.timestamp 0, .interval 1 0 0] = .error .argument := rfl
example : of .minus [.date 18765, .date 17991] = .ok (some (.interval 0 774 0)) := rfl
example : of .over [.interval 0 1 0, .int 0] = .error .divByZero := rfl
-- one month and 3 days, divided by 2
example : of .over [.interval 1 3 0, .int 2] = .ok (some (.interval 0 16 43200000000000)) := rfl
-- DATE_BUCKET: 1949-12-29 and 1949-12-30 in buckets of 2 days, 12 hours for DATETIME, 7 days with an origin of its own
example : of .bucket [.date (-7308), .interval 0 2 0] = .ok (some (.date (-7309))) := rfl
example : of .bucket [.date (-7307), .interval 0 2 0] = .ok (some (.date (-7307))) := rfl
example : of .bucket [.datetime (-7307 * dayMicros + 46800000000), .interval 0 0 43200000000000] =
    .ok (some (.datetime (-7307 * dayMicros + 43200000000))) := rfl
example : of .bucket [.date 11314, .interval 0 7 0, .date 11315] = .ok (some (.date 11308)) := rfl
-- months: 2024-02-29 lies in the bucket that begins there where the origin is 2024-01-31
example : of .bucket [.date 19782, .interval 1 0 0, .date 19753] = .ok (some (.date 19782)) := rfl
example : of .bucket [.date 0, .interval 1 1 0] = .error .argument := rfl
-- an hour below 0 beside 2 days changes nothing, an hour above 0 is refused
example : of .bucket [.date 19858, .interval 0 2 (-3600000000000)] = .ok (some (.date 19857)) := rfl
example : of .bucket [.date 19858, .interval 0 2 3600000000000] = .error .argument := rfl

/-! ### Finer than a microsecond: what BigQuery gave (December 2026) -/

example : of .plus [.timestamp 0, .interval 0 0 900] = .error .argument ∧ of .minus [.datetime 0, .interval 0 1 900] = .error .argument ∧
    of .plus [.date 0, .interval 0 0 (-900)] = .error .argument := ⟨rfl, rfl, rfl⟩
-- two halves of a microsecond are a whole one
example : of .plus [.timestamp 0, .interval 0 0 1000] = .ok (some (.timestamp 1)) := rfl
example : of .minus [.interval 0 0 500, .interval 0 0 900] = .ok (some (.interval 0 0 (-400))) := rfl
example : of .times [.interval 0 0 900, .int (-3)] = .ok (some (.interval 0 0 (-2700))) := rfl
example : of .over [.interval 0 0 1900, .int 1] = .ok (some (.interval 0 0 1000)) ∧
    of .over [.interval 0 0 (-1900), .int 1] = .ok (some (.interval 0 0 (-1000))) ∧
    of .over [.interval 13 1 1900, .int 7] = .ok (some (.interval 1 25 74057142857000)) := ⟨rfl, rfl, rfl⟩
example : of .justify [.interval 1 0 (-100)] = .ok (some (.interval 0 29 86399999999900)) ∧
    of .justify [.interval (-1) 0 100] = .ok (some (.interval 0 (-29) (-86399999999900))) ∧
    of .justifyHours [.interval 0 1 (-86399999999900)] = .ok (some (.interval 0 0 100)) := ⟨rfl, rfl, rfl⟩
example : of .bucket [.timestamp 0, .interval 0 0 1000000900] = .error .argument ∧ of .bucket [.date 19723, .interval 0 2 (-900)] = .error .argument ∧
    of .bucket [.date 19723, .interval 0 2 (-1000)] = .ok (some (.date 19723)) := ⟨rfl, rfl, rfl⟩

/-! ### A rule a proof needs -/

/-- 題名: DATE、DATETIME、TIMESTAMP に、マイクロ秒より細かい INTERVAL を足すか引く計算は、失敗する

値が返ることは、どの日付と時刻についても無い。足すときは、どちらを先に書いても同じ。

変数:
* `x` — DATE、DATETIME、TIMESTAMP の値
* `m`、`d`、`ns` — INTERVAL の月、日、ナノ秒。`ns` は 1000 で割り切れない。例: 0、0、900 -/
theorem finer_fails {x : Datum} {m d ns : Int} (hx : x.kind = some .date ∨ x.kind = some .datetime ∨ x.kind = some .timestamp) (h : ns % 1000 ≠ 0) (v : Value) :
    of .plus [x, .interval m d ns] ≠ .ok v ∧ of .plus [.interval m d ns, x] ≠ .ok v ∧ of .minus [x, .interval m d ns] ≠ .ok v := by
  have key : ∀ t m d ns, ns % 1000 ≠ 0 → ∃ e, addInterval t m d ns = .error e := by
    intro t m d ns h
    unfold addInterval; dsimp only
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have dur : ∀ t m d ns, ns % 1000 ≠ 0 → ∃ e, addDuration t m d ns = .error e := by
    intro t m d ns h
    unfold addDuration
    split
    · exact ⟨_, rfl⟩
    · exact key t 0 d ns h
  have hn : -ns % 1000 ≠ 0 := by omega
  have fin : ∀ (f : IntervalFn) (ds : List Datum), (∃ e, raw f ds = .error e) → of f ds ≠ .ok v := fun f ds ⟨e, he⟩ => Checked.app_error (f := f) (ds := ds) he v
  cases x <;> simp only [Datum.kind, Option.some.injEq, reduceCtorEq, or_self] at hx
  case date t =>
    refine ⟨fin _ _ ?_, fin _ _ ?_, fin _ _ ?_⟩ <;> simp only [raw, calculation]
    · obtain ⟨e, he⟩ := key (t * dayMicros) m d ns h; exact ⟨e, by rw [he]; rfl⟩
    · obtain ⟨e, he⟩ := key (t * dayMicros) m d ns h; exact ⟨e, by rw [he]; rfl⟩
    · obtain ⟨e, he⟩ := key (t * dayMicros) (-m) (-d) (-ns) hn; exact ⟨e, by rw [he]; rfl⟩
  case datetime t =>
    refine ⟨fin _ _ ?_, fin _ _ ?_, fin _ _ ?_⟩ <;> simp only [raw, calculation]
    · obtain ⟨e, he⟩ := key t m d ns h; exact ⟨e, by rw [he]; rfl⟩
    · obtain ⟨e, he⟩ := key t m d ns h; exact ⟨e, by rw [he]; rfl⟩
    · obtain ⟨e, he⟩ := key t (-m) (-d) (-ns) hn; exact ⟨e, by rw [he]; rfl⟩
  case timestamp t =>
    refine ⟨fin _ _ ?_, fin _ _ ?_, fin _ _ ?_⟩ <;> simp only [raw, calculation]
    · obtain ⟨e, he⟩ := dur t m d ns h; exact ⟨e, by rw [he]; rfl⟩
    · obtain ⟨e, he⟩ := dur t m d ns h; exact ⟨e, by rw [he]; rfl⟩
    · obtain ⟨e, he⟩ := dur t (-m) (-d) (-ns) hn; exact ⟨e, by rw [he]; rfl⟩

end IntervalFn

/-! ### A divided INTERVAL is one -/

theorem natAbs_tdiv_bound {a b : Int} {k : Nat} (h : a.natAbs ≤ k * b.natAbs) : (a.tdiv b).natAbs ≤ k := by
  rw [Int.natAbs_tdiv]
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact h)

/-- 題名: INTERVAL を 0 でない整数で割ったものは、INTERVAL の範囲にある -/
theorem intervalQuotient_typed {m d ns n : Int} (hn : n ≠ 0) (h : (Datum.interval m d ns).HasType .interval) :
    (Datum.interval (intervalQuotient m d ns n).1 (intervalQuotient m d ns n).2.1 (intervalQuotient m d ns n).2.2).HasType .interval := by
  simp only [Datum.HasType] at h
  have r (a : Int) : (a.tmod n).natAbs < n.natAbs := by
    rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by omega)
  have h1 := natAbs_tdiv_bound (a := m) (b := n) (k := 120000) (by omega)
  have r1 := r m
  have h2 := natAbs_tdiv_bound (a := d + 30 * m.tmod n) (b := n) (k := 3660000) (by omega)
  have r2 := r (d + 30 * m.tmod n)
  have h3 := natAbs_tdiv_bound (a := ns + (d + 30 * m.tmod n).tmod n * dayNanos) (b := n) (k := 316224000000000000000)
    (by simp only [dayNanos]; omega)
  simp only [intervalQuotient, Datum.HasType]
  omega

/-- 題名: INTERVAL を 0 でない整数で割り、マイクロ秒に切り捨てたものも、INTERVAL の範囲にある -/
theorem dividedInterval_typed {m d ns n : Int} (hn : n ≠ 0) (h : (Datum.interval m d ns).HasType .interval) :
    (Datum.interval (dividedInterval m d ns n).1 (dividedInterval m d ns n).2.1 (dividedInterval m d ns n).2.2).HasType .interval := by
  have q := intervalQuotient_typed hn h
  simp only [Datum.HasType] at q
  have h4 := natAbs_tdiv_bound (a := (intervalQuotient m d ns n).2.2) (b := 1000) (k := 316224000000000000) (by omega)
  simp only [dividedInterval, Datum.HasType]
  omega

/-- 題名: 商がマイクロ秒の整数倍なら、マイクロ秒に切り捨てても変わらない -/
theorem dividedInterval_whole {m d ns n : Int} (h : (intervalQuotient m d ns n).2.2 % 1000 = 0) : dividedInterval m d ns n = intervalQuotient m d ns n := by
  simp only [dividedInterval, Int.tdiv_mul_cancel (Int.dvd_of_emod_eq_zero h)]

end Flowtract.GoogleSql.Core
