import Flowtract.GoogleSql.Core.Builtin
import Flowtract.GoogleSql.Core.Builtin.Time.Format

/-!
# Flowtract.GoogleSql.Core.Builtin.Time — functions of dates and times that need a time zone, a format or the reading of a text

Sources: the pages "Date functions", "Datetime functions", "Time functions", "Timestamp functions" and "Format elements" of the
documentation. The value is known for the time zones of `zoneOf` (in the years that are stated there), the format elements of `Moment.format` and the texts of `scan`, `readDatetime` and `instantOf`.
Elsewhere only this is said: NULL gives NULL, the type of the result, that the clock of a time zone differs from UTC by less than a day, and the
range of a part (an hour lies between 0 and 23). Whether such a function fails is open where a time zone may be unknown to BigQuery, a text may
not fit or the result may leave the range; it does not fail for a zone of `isZone` and an instant away from the ends of the range, nor does
writing by a format of `steady` (`fails`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 値を定めきっていない日付と時刻の関数。`…At` は、最後の引数のタイムゾーンでの日付や時刻を求めるもの（`datetimeAt` は、日付と時刻を合わせる DATETIME(日付, 時刻) も兼ねる）。`timestampAt` は逆に、日付、日付と時刻、
文字列と、タイムゾーンから TIMESTAMP を求める。`toTimestamp` は引数 1 つの TIMESTAMP(…)。`format…` は FORMAT_…、`parse…` は PARSE_…。 -/
inductive TimeFact where
  | dateAt | datetimeAt | timeAt | extractAt (p : TimePart) | truncAt (p : TimePart) | textAt
  | timestampAt | toTimestamp | timestampIn | zoneName
  | formatDate | formatDatetime | formatTime
  | parseDate | parseDatetime | parseTime | parseTimestamp
  deriving DecidableEq, Repr

namespace TimeFact

/-- 意味: 関数が取る引数の型の並び。 -/
def forms : TimeFact → List (List SqlType)
  | .dateAt | .timeAt | .textAt | .extractAt _ => [[.timestamp, .string]]
  | .datetimeAt => [[.timestamp, .string], [.date, .time]]
  | .truncAt p => if p.isTime || p.isDate then [[.timestamp, .string]] else []
  | .timestampAt => [[.date, .string], [.datetime, .string], [.string, .string]]
  | .toTimestamp => [[.string], [.date], [.datetime], [.timestamp]]
  | .timestampIn => [[.string, .string]]
  | .zoneName => [[.string]]
  | .formatDate => [[.string, .date], [.string, .datetime], [.string, .timestamp], [.string, .timestamp, .string]]
  | .formatDatetime => [[.string, .datetime], [.string, .timestamp], [.string, .timestamp, .string]]
  | .formatTime => [[.string, .time]]
  | .parseDate | .parseDatetime | .parseTime => [[.string, .string]]
  | .parseTimestamp => [[.string, .string], [.string, .string, .string]]

/-- 意味: 関数の結果の型。 -/
def result : TimeFact → SqlType
  | .dateAt | .parseDate => .date
  | .datetimeAt | .parseDatetime => .datetime
  | .timeAt | .parseTime => .time
  | .extractAt _ => .int64
  | .truncAt _ | .timestampAt | .toTimestamp | .timestampIn | .parseTimestamp => .timestamp
  | .textAt | .zoneName | .formatDate | .formatDatetime | .formatTime => .string

/-- 意味: 値が分かっている引数での、結果。`some none` は、失敗することが分かっている引数。 -/
def answer : TimeFact → List Datum → Option (Option Datum)
  | .dateAt, [.timestamp t, .str z] => do some (some (.date ((← (← zoneOf z).toLocal t) / dayMicros)))
  | .datetimeAt, [.timestamp t, .str z] => do some (some (.datetime (← (← zoneOf z).toLocal t)))
  | .datetimeAt, [.date d, .time t] => some (some (.datetime (d * dayMicros + t)))
  | .timeAt, [.timestamp t, .str z] => do some (some (.time ((← (← zoneOf z).toLocal t) % dayMicros)))
  | .extractAt p, [.timestamp t, .str z] => do some (some (.int (microsField p (← local? t z))))
  | .truncAt p, [.timestamp t, .str z] => do
    let l ← local? t z
    -- the documentation: up to HOUR what is cut off the local time is subtracted from the TIMESTAMP, also where an hour occurs twice
    some (some (.timestamp (← if p.isTime then some (t - (l - truncMicros p l)) else (← zoneOf z).toUtc (truncMicros p l))))
  | .textAt, [.timestamp t, .str z] => do
    let zone ← zoneOf z
    let l ← local? t z
    let m ← zone.minutes t
    some (some (.str (String.ofList (datetimeChars l ++ if m.natAbs % 60 = 0 then (offsetChars [] m).take 3 else offsetChars [':'] m))))
  | .timestampAt, [.date d, .str z] => do some (some (.timestamp (← (← zoneOf z).toUtc (d * dayMicros))))
  | .timestampAt, [.datetime t, .str z] => do some (some (.timestamp (← (← zoneOf z).toUtc t)))
  | .timestampAt, [.str s, .str z] => do
    match readDatetime s.toList with
    | .value (.datetime l) => some (some (.timestamp (← (← zoneOf z).toUtc l)))
    | _ => none
  | .toTimestamp, [.timestamp t] | .toTimestamp, [.datetime t] => some (some (.timestamp t))
  | .toTimestamp, [.date d] => some (some (.timestamp (d * dayMicros)))
  | .toTimestamp, [.str s] => (instantOf s).map fun t => some (.timestamp t)
  | .timestampIn, [.str s, .str z] => do
    match readDatetime s.toList with
    | .value (.datetime l) => some (some (.timestamp (← (← zoneOf z).toUtc l)))
    | .fails => (instantOf s).map fun t => some (.timestamp t)
    | _ => none
  | .zoneName, [.str z] => if isZoneName z then some (some (.str z)) else none
  | .formatDate, [.str f, .date d] => str? ({ day := some d } : Moment) f
  | .formatDate, [.str f, .datetime t] | .formatDatetime, [.str f, .datetime t] =>
    str? { day := some (t / dayMicros), time := some (t % dayMicros) } f
  | .formatDate, [.str f, .timestamp t] | .formatDatetime, [.str f, .timestamp t] => str? (moment t t 0) f
  | .formatDate, [.str f, .timestamp t, .str z] | .formatDatetime, [.str f, .timestamp t, .str z] => do
    str? (moment (← local? t z) t (← (← zoneOf z).minutes t)) f
  | .formatTime, [.str f, .time t] => str? { time := some t } f
  | .parseDate, [.str f, .str s] => do
    let x ← parsed f s
    if x.noTime then some (some (.date (← x.date?))) else none
  | .parseDatetime, [.str f, .str s] => do
    let x ← parsed f s
    some (some (.datetime ((← x.date?) * dayMicros + (← x.time?))))
  | .parseTime, [.str f, .str s] => do
    let x ← parsed f s
    if x.noDate then some (some (.time (← x.time?))) else none
  | .parseTimestamp, [.str f, .str s] => do
    let x ← parsed f s
    some (some (.timestamp ((← x.date?) * dayMicros + (← x.time?))))
  | .parseTimestamp, [.str f, .str s, .str z] => do
    let x ← parsed f s
    some (some (.timestamp (← (← zoneOf z).toUtc ((← x.date?) * dayMicros + (← x.time?)))))

  | _, _ => none
where
  /-- The local time, where it is a time of the years 1 to 9999. -/
  local? (t : Int) (z : String) : Option Int := do
    let l ← (← zoneOf z).toLocal t
    if timestampMin ≤ l ∧ l ≤ timestampMax then some l else none
  moment (l t m : Int) : Moment := { day := some (l / dayMicros), time := some (l % dayMicros), zone := some m, instant := some t }
  str? (x : Moment) (f : String) : Option (Option Datum) := (x.format f.toList).map fun cs => some (.str (String.ofList cs))

/-- 意味: 時刻の部分 `p` の値の範囲。範囲を述べない部分では「なし」。 -/
def fieldRange : TimePart → Option (Int × Int)
  | .month => some (1, 12) | .day => some (1, 31) | .dayofweek => some (1, 7) | .dayofyear => some (1, 366) | .quarter => some (1, 4)
  | .hour => some (0, 23) | .minute => some (0, 59) | .second => some (0, 59) | .millisecond => some (0, 999) | .microsecond => some (0, 999999)
  | .week _ => some (0, 53) | .isoweek => some (1, 53)
  | _ => none

/-- 意味: 2 つの時刻の差が、1 日に満たないこと。 -/
def near (a b : Int) : Bool := decide (a - dayMicros < b ∧ b < a + dayMicros)

/-- 意味: 引数と、NULL でない結果との間に、いつも成り立つこと。 -/
def fact : TimeFact → List Value → Datum → Bool
  | .dateAt, some (.timestamp t) :: _, .date d => decide (t / dayMicros - 1 ≤ d ∧ d ≤ t / dayMicros + 1)
  | .datetimeAt, some (.timestamp t) :: _, .datetime l => near t l
  | .timestampAt, some (.date d) :: _, .timestamp t => near (d * dayMicros) t
  | .timestampAt, some (.datetime l) :: _, .timestamp t => near l t
  | .extractAt p, _, .int n => match fieldRange p with
    | some (a, b) => decide (a ≤ n ∧ n ≤ b)
    | none => true
  | .zoneName, some (.str z) :: _, .str r => decide (r = z)
  | _, _, _ => true

/-- 意味: 分かっていることに合う結果の 1 つ。 -/
def sample : TimeFact → List Value → Datum
  | .dateAt, some (.timestamp t) :: _ => .date (t / dayMicros)
  | .datetimeAt, some (.timestamp t) :: _ => .datetime t
  | .timestampAt, some (.date d) :: _ => .timestamp (d * dayMicros)
  | .timestampAt, some (.datetime l) :: _ => .timestamp l
  | .extractAt _, _ => .int 1
  | .zoneName, some (.str z) :: _ => .str z
  | f, _ => f.result.someValue

/-- With a time zone that is one, only an instant near the ends of the range makes a conversion fail: the source of GoogleSQL
(`date_time_util.cc`) fails for a result outside the years 1 to 9999 and for nothing else, and the documentation gives the skipped and the
repeated hour of a change of the clocks a value.

意味: 失敗しうる引数。`timestampIn` は、文字列が日付と時刻に読めて、時間帯が確かなら、失敗しない。引数 1 つの TIMESTAMP(…) は、文字列だけが失敗しうる。日付と時刻から作る DATETIME は失敗しない。確かな
タイムゾーンでの変換は、範囲の端に近い時刻でだけ失敗しうる。文字列を読む関数は、いつも失敗しうる。書式の関数は、書式が確か（`steady`）なら、失敗しない。 -/
def fails : TimeFact → List Value → Bool
  | .toTimestamp, [some (.str _)] => true
  | .toTimestamp, _ | .datetimeAt, [some (.date _), _] => false
  | .dateAt, [some (.timestamp t), some (.str z)] | .datetimeAt, [some (.timestamp t), some (.str z)]
  | .timeAt, [some (.timestamp t), some (.str z)] | .extractAt _, [some (.timestamp t), some (.str z)]
  | .truncAt _, [some (.timestamp t), some (.str z)] | .textAt, [some (.timestamp t), some (.str z)]
  | .timestampAt, [some (.datetime t), some (.str z)] => !(isZone z && inner t)
  | .timestampAt, [some (.date d), some (.str z)] => !(isZone z && inner (d * dayMicros))
  | .timestampIn, [some (.str s), some (.str z)] => !(isZone z && match readDatetime s.toList with
    | .value (.datetime l) => inner l
    | .fails => match readTimestamp s.toList, namedText s with
      | .value _, _ => true
      | .unsettled, some (l, n) => isZone n && inner l
      | _, _ => false
    | _ => false)
  | .zoneName, [some (.str z)] => !isZoneName z
  | .formatDate, [some (.str f), some _] | .formatDatetime, [some (.str f), some _] | .formatTime, [some (.str f), some _] => !steady f
  | .formatDate, [some (.str f), some (.timestamp t), some (.str z)]
  | .formatDatetime, [some (.str f), some (.timestamp t), some (.str z)] => !(steady f && isZone z && inner t)
  | _, _ => true

/-- A value is taken from `answer` only if it has the type and the facts: a result beyond the range of the type stays open. -/
def known (f : TimeFact) (vs : List Value) : Option (Except Err Value) :=
  match vs.mapM id with
  | none => some (.ok none)
  | some ds => match f.answer ds with
    | none => none
    | some none => if f.fails vs then some (.error .argument) else none
    | some (some d) => if d.HasType f.result ∧ f.fact vs d = true then some (.ok (some d)) else none

/-- The rules of a named time zone are data that are changed from time to time, for the past too. A text read as a TIMESTAMP may name a zone;
with PARSE_TIMESTAMP only where the format has the element `%Z` or `%+`.

意味: 結果が、引数のほかに依るもの。名前のあるタイムゾーンを使いうる呼び出しは、その規則と、名前が無いときの既定のタイムゾーンに依る。
値を定めているタイムゾーン（`zoneOf`）と年の結果は、これによらず 1 つに決まっている。 -/
def rests : TimeFact → RestsOn
  | .formatTime | .parseDate | .parseDatetime | .parseTime => []
  | .formatDate | .formatDatetime => .when (fun vs => decide (vs.length ≠ 2)) [.zoneRules] ++ .when (Datum.anyHolds (·.isTimestamp)) [.defaultZone]
  | .parseTimestamp => .always [.defaultZone] ++ .when (fun
      | [some (.str f), _] => f.toList.contains 'Z' || f.toList.contains '+'
      | _ => true) [.zoneRules]
  | _ => .always [.zoneRules, .defaultZone]

def name : TimeFact → String
  | .dateAt => "DATE AT TIME ZONE" | .datetimeAt => "DATETIME AT TIME ZONE" | .timeAt => "TIME AT TIME ZONE"
  | .extractAt p => "EXTRACT " ++ p.text ++ " AT TIME ZONE" | .truncAt p => "TIMESTAMP_TRUNC " ++ p.text ++ " AT TIME ZONE"
  | .textAt => "STRING AT TIME ZONE" | .timestampAt => "TIMESTAMP AT TIME ZONE" | .toTimestamp => "TIMESTAMP"
  | .timestampIn => "TIMESTAMP of a text that may name a time zone, AT TIME ZONE" | .zoneName => "the name of a time zone"
  | .formatDate => "FORMAT_DATE" | .formatDatetime => "FORMAT_DATETIME or FORMAT_TIMESTAMP" | .formatTime => "FORMAT_TIME"
  | .parseDate => "PARSE_DATE" | .parseDatetime => "PARSE_DATETIME" | .parseTime => "PARSE_TIME" | .parseTimestamp => "PARSE_TIMESTAMP"

def entry (f : TimeFact) : Entry where
  text := f.name
  sig ts := if ts ∈ f.forms then some f.result else none
  forms := f.forms
  ret _ := f.result
  known := f.known
  strict := true
  nonNull := true
  fails vs := f.fails vs && Entry.outside f.known vs
  fact := f.fact
  sample := f.sample

theorem mapM_none : ∀ {vs : List Value}, vs.mapM id = none → none ∈ vs
  | [], h => by simp at h
  | none :: _, _ => .head _
  | some d :: vs, h => by
    simp only [List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_none_iff, reduceCtorEq,
      imp_false] at h
    exact .tail _ (mapM_none (Option.eq_none_iff_forall_ne_some.2 h))

theorem mapM_some : ∀ {vs : List Value} {ds : List Datum}, vs.mapM id = some ds → none ∉ vs
  | [], _, _ => by simp
  | none :: _, _, h => by simp [List.mapM_cons] at h
  | some d :: vs, ds, h => by
    simp only [List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨es, h, _⟩ := h
    simpa using mapM_some h

theorem known_ok {f : TimeFact} {vs : List Value} {r : Except Err Value} (h : f.known vs = some r) : f.entry.Allows vs r := by
  have hk := h
  unfold known at h
  split at h
  · cases h; exact .inr (mapM_none ‹_›)
  · rename_i hm
    have hn := mapM_some hm
    (repeat' split at h) <;> cases h
    · exact ⟨fun _ => hn, rfl, by simpa [entry, Entry.outside, Entry.gives, hk] using ‹f.fails vs = true›, rfl⟩
    · rename_i h; exact ⟨fun _ => hn, h.1, h.2⟩

theorem near_self (a : Int) : near a a = true := decide_eq_true (by simp only [dayMicros]; omega)

theorem sample_ok {f : TimeFact} {ts : List SqlType} {vs : List Value} (hs : ts ∈ f.forms) (ht : Row.Typed vs ts) (hn : none ∉ vs) :
    (f.sample vs).HasType f.result ∧ f.fact vs (f.sample vs) = true := by
  have head : ∀ {t : SqlType} {rest : List SqlType}, ts = t :: rest → ∃ d vs', vs = some d :: vs' ∧ d.HasType t := by
    rintro t rest rfl
    match vs, ht, hn with
    | some d :: vs', h, _ => exact ⟨d, vs', rfl, Datum.optHasType_iff.1 h.1 d rfl⟩
    | none :: _, _, h => exact absurd (.head _) h
  cases f
  case dateAt =>
    simp only [forms, List.mem_singleton] at hs
    obtain ⟨d, vs', rfl, h⟩ := head hs
    cases d <;> simp only [Datum.HasType] at h
    exact ⟨TimeFn.day_range h, by simp only [fact, sample, decide_eq_true_eq]; omega⟩
  case datetimeAt =>
    simp only [forms, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with hs | hs <;> obtain ⟨d, vs', rfl, h⟩ := head hs <;> cases d <;> simp only [Datum.HasType] at h
    · exact ⟨h, near_self _⟩
    · exact ⟨SqlType.someValue_hasType .datetime, rfl⟩
  case timestampAt =>
    simp only [forms, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with hs | hs | hs <;> obtain ⟨d, vs', rfl, h⟩ := head hs <;> cases d <;> simp only [Datum.HasType] at h
    · refine ⟨?_, near_self _⟩
      simp only [sample, result, Datum.HasType, dateMin, dateMax, timestampMin, timestampMax, dayMicros] at *; omega
    · exact ⟨h, near_self _⟩
    · exact ⟨SqlType.someValue_hasType .timestamp, rfl⟩
  case extractAt p =>
    refine ⟨by simp only [sample, result, Datum.HasType, InInt64]; decide, ?_⟩
    cases p <;> rfl
  case zoneName =>
    simp only [forms, List.mem_singleton] at hs
    obtain ⟨d, vs', rfl, h⟩ := head hs
    cases d <;> simp only [Datum.HasType] at h
    exact ⟨h, decide_eq_true rfl⟩
  all_goals
    simp only [sample, fact, and_true]
    exact SqlType.someValue_hasType _

theorem entry_ok (f : TimeFact) : f.entry.Ok where
  forms h _ := by simp only [entry, Option.ite_none_right_eq_some] at h; exact h.1
  ret h _ _ := by simp only [entry, Option.ite_none_right_eq_some] at h; exact Option.some.inj h.2
  known _ _ h := known_ok h
  knownError h := (known_ok h).error
  settled h h' := by have := h'.2.2.1; simp [entry, Entry.outside, Entry.gives, show f.known _ = _ from h] at this
  sample h ht hn _ := by simp only [entry, Option.ite_none_right_eq_some] at h; exact sample_ok h.1 ht hn

def part? : TimeFact → Option TimePart
  | .extractAt p | .truncAt p => some p
  | _ => none

def code (f : TimeFact) : List Nat := f.ctorIdx :: f.part?.toList.map TimePart.num

theorem code_inj {f g : TimeFact} (h : code f = code g) : f = g := by
  simp only [code, List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := h
  cases f <;> cases g <;> first
    | rfl
    | (cases h1; done)
    | (simp only [part?, Option.toList, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2; rw [TimePart.num_inj h2])

def ctor (f : TimeFact) : Ctor :=
  .mk (match f with
    | .dateAt => "dateAt" | .datetimeAt => "datetimeAt" | .timeAt => "timeAt" | .extractAt _ => "extractAt" | .truncAt _ => "truncAt"
    | .textAt => "textAt" | .timestampAt => "timestampAt" | .toTimestamp => "toTimestamp"
    | .timestampIn => "timestampIn" | .zoneName => "zoneName" | .formatDate => "formatDate"
    | .formatDatetime => "formatDatetime" | .formatTime => "formatTime" | .parseDate => "parseDate" | .parseDatetime => "parseDatetime"
    | .parseTime => "parseTime" | .parseTimestamp => "parseTimestamp") (f.part?.toList.map TimeFn.partCtor)

end TimeFact

instance : Partly TimeFact where
  entry := TimeFact.entry
  rests := TimeFact.rests
  code := TimeFact.code
  ctor := TimeFact.ctor
  all := [.dateAt, .datetimeAt, .timeAt, .textAt, .timestampAt, .toTimestamp, .timestampIn, .zoneName, .formatDate, .formatDatetime, .formatTime, .parseDate,
      .parseDatetime, .parseTime, .parseTimestamp] ++ TimePart.all.flatMap fun p => [.extractAt p, .truncAt p]
  code_inj := TimeFact.code_inj
  ok := TimeFact.entry_ok

namespace TimeFact

/-- 題名: 日付から作る TIMESTAMP は、その日の 0 時（UTC）である -/
theorem toTimestamp_date {d : Int} (h : dateMin ≤ d ∧ d ≤ dateMax) :
    known .toTimestamp [some (.date d)] = some (.ok (some (.timestamp (d * dayMicros)))) := by
  have : timestampMin ≤ d * dayMicros ∧ d * dayMicros ≤ timestampMax := by
    simp only [dateMin, dateMax, timestampMin, timestampMax, dayMicros] at *; omega
  exact ite_eq_left ⟨this, rfl⟩

/-- 題名: DATETIME から作る TIMESTAMP は、それを UTC の日付と時刻とみた時刻である -/
theorem toTimestamp_datetime {t : Int} (h : timestampMin ≤ t ∧ t ≤ timestampMax) :
    known .toTimestamp [some (.datetime t)] = some (.ok (some (.timestamp t))) := ite_eq_left ⟨h, rfl⟩

/-- 題名: 日付と時刻から作る DATETIME は、その日のその時刻である -/
theorem datetimeAt_pair {d t : Int} (h : dateMin ≤ d ∧ d ≤ dateMax) (ht : 0 ≤ t ∧ t < dayMicros) :
    known .datetimeAt [some (.date d), some (.time t)] = some (.ok (some (.datetime (d * dayMicros + t)))) := by
  have : timestampMin ≤ d * dayMicros + t ∧ d * dayMicros + t ≤ timestampMax := by
    simp only [dateMin, dateMax, timestampMin, timestampMax, dayMicros] at *; omega
  exact ite_eq_left ⟨this, rfl⟩

/-- 題名: 東京の日付は、1952 年以後では、UTC の時刻を 9 時間進めた日付である -/
theorem dateAt_tokyo {t : Int} (h : -6575 * dayMicros ≤ t ∧ t + 32400000000 ≤ timestampMax) :
    known .dateAt [some (.timestamp t), some (.str "Asia/Tokyo")] = some (.ok (some (.date ((t + 32400000000) / dayMicros)))) := by
  have hs : tokyoSure t = true := by simp only [tokyoSure, Bool.or_eq_true, decide_eq_true_eq]; exact .inr h.1
  have hz : zoneOf "Asia/Tokyo" = some .tokyo := by decide +kernel
  have hc : answer .dateAt [.timestamp t, .str "Asia/Tokyo"] = some (some (.date ((t + 32400000000) / dayMicros))) := by
    simp [answer, hz, Zone.toLocal, Zone.minutes, hs]
  unfold known
  simp only [List.mapM_cons, id_eq, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, hc]
  refine ite_eq_left ⟨?_, ?_⟩
  · simp only [result, Datum.HasType, dateMin, dateMax, timestampMax, dayMicros] at *; omega
  · exact decide_eq_true (by simp only [dayMicros]; omega)

/-! ### Values of the documentation -/

/-- The known value for arguments that are not NULL. -/
def of (f : TimeFact) (ds : List Datum) : Option (Option Datum) := (known f (ds.map some)).bind fun
  | .ok v => some v
  | .error _ => none

-- 2008-12-25 15:30:00 UTC and its text by formats
def christmas : Datum := .timestamp 1230219000000000
example : of .formatDate [.str "%b-%d-%Y", .date 14238] = some (some (.str "Dec-25-2008")) := by decide +kernel
example : of .formatDatetime [.str "%c", .datetime 1230219000000000] = some (some (.str "Thu Dec 25 15:30:00 2008")) := by decide +kernel
example : of .formatTime [.str "%R", .time 55800000000] = some (some (.str "15:30")) := by decide +kernel
example : of .formatDatetime [.str "%b %Y %Ez", christmas] = some (some (.str "Dec 2008 +00:00")) := by decide +kernel
example : of .formatDate [.str "%F|%G-%V|%j|%U|%W|%u|%w|%e|%Q|%y|%D|%A|%B", .date 14238] =
    some (some (.str "2008-12-25|2008-52|360|51|51|4|4|25|4|08|12/25/08|Thursday|December")) := by decide +kernel
example : of .formatDatetime [.str "%I:%M %p|%l|%k|%Z|%z|%s|%E3S", christmas, .str "+9:00"] =
    some (some (.str "12:30 AM|12| 0|UTC+9|+0900|1230219000|00.000")) := by decide +kernel
-- The century of the year 5 is left open: the page and BigQuery differ.
example : of .formatDate [.str "%C", .date 14238] = some (some (.str "20")) ∧ of .formatDate [.str "%C", .date (-717544)] = none := by decide +kernel
-- The year 5, without and with leading zeros; an element of a time in the format of a DATE is left open.
example : of .formatDate [.str "%Y %E4Y", .date (-717700)] = some (some (.str "5 0005")) ∧ of .formatDate [.str "%H", .date 0] = none := by decide +kernel
example : of .parseDate [.str "%Y%m%d", .str "20081225"] = some (some (.date 14238)) ∧
    of .parseDate [.str "%F", .str "2023-02-29"] = none := by decide +kernel
example : of .parseDatetime [.str "%Y-%m-%d %H:%M:%S", .str "1998-10-18 13:45:55"] = some (some (.datetime 908718355000000)) := by decide +kernel
example : of .parseTime [.str "%T", .str "07:30:00"] = some (some (.time 27000000000)) := by decide +kernel
example : of .parseTimestamp [.str "%F %T", .str "2008-12-25 07:30:00", .str "-08:00"] = some (some christmas) := by decide +kernel
example : of .toTimestamp [.str "2008-12-25 15:30:00+00"] = some (some christmas) ∧
    of .toTimestamp [.str "2008-12-25T15:30:00Z"] = some (some christmas) ∧
    of .toTimestamp [.str "2008-12-25 15:30:00.5 UTC"] = some (some (.timestamp 1230219000500000)) ∧
    of .toTimestamp [.str "2008-12-26 00:30:00 Asia/Tokyo"] = some (some christmas) ∧
    of .timestampAt [.str "2008-12-25 07:30:00", .str "-08:00"] = some (some christmas) ∧
    of .timestampAt [.str "2008-12-25 07:30:00", .str "America/Los_Angeles"] = some (some christmas) ∧
    of .toTimestamp [.str "2008-12-25 07:30:00 America/Los_Angeles"] = some (some christmas) := by decide +kernel
-- Observed of BigQuery: a zone name directly behind a date is an error, and so is any zone in the text beside a zone given as an argument.
example : ["2020-01-01 UTC", "2020-01-01 Asia/Tokyo", "2020-01-01 America/New_York", "2020-01-01 00:00 UTC", "2020-01-01 00:00:00 +09:00"].all (fun s =>
      of .toTimestamp [.str s] = none ∧ fails .toTimestamp [some (.str s)] ∧ of .timestampIn [.str s, .str "Asia/Tokyo"] = none ∧ fails .timestampIn [some (.str s), some (.str "Asia/Tokyo")]) ∧
    ["2020-01-01 00:00:00 UTC", "2020-01-01 00:00:00+09", "2020-01-01 +09", "2020-01-01 UTC"].all (fun s =>
      of .timestampAt [.str s, .str "Asia/Tokyo"] = none ∧ fails .timestampAt [some (.str s), some (.str "Asia/Tokyo")]) ∧
    of .timestampIn [.str "2020-01-01 +0900", .str "UTC"] = some (some (.timestamp 1577804400000000)) := by decide +kernel
-- A text without a zone is read in the zone given beside it; a zone in the text goes first.
example : of .timestampIn [.str "2008-12-26 00:30:00", .str "Asia/Tokyo"] = some (some christmas) ∧
    of .timestampIn [.str "2008-12-25 15:30:00+00", .str "Asia/Tokyo"] = some (some christmas) ∧
    of .timestampIn [.str "2008-12-25 07:30:00 America/Los_Angeles", .str "Asia/Tokyo"] = some (some christmas) ∧
    of .timestampIn [.str "2008-12-26", .str "Asia/Tokyo"] = some (some (.timestamp 1230217200000000)) ∧
    of .timestampIn [.str "2045-07-01", .str "Europe/Paris"] = none ∧
    fails .timestampIn [some (.str "2045-07-01"), some (.str "Europe/Paris")] = false ∧
    fails .timestampIn [some (.str "2045-07-01 Asia/Nowhere"), some (.str "Europe/Paris")] = true := by decide +kernel
example : of .zoneName [.str "Asia/Tokyo"] = some (some (.str "Asia/Tokyo")) ∧ fails .zoneName [some (.str "+09:00")] = true ∧
    fails .zoneName [some (.str "asia/tokyo")] = true := by decide +kernel
example : of .textAt [christmas, .str "Asia/Tokyo"] = some (some (.str "2008-12-26 00:30:00+09")) := by decide +kernel
example : of .dateAt [christmas, .str "Asia/Tokyo"] = some (some (.date 14239)) := by decide +kernel
-- A fraction that is cut: the value is open, a failure is not permitted. `%J` may fail.
example : of .formatDatetime [.str "%E3S", .timestamp 1999999] = none ∧ fails .formatDatetime [some (.str "%E3S"), some (.timestamp 1999999)] = false ∧
    fails .formatDate [some (.str "%J"), some (.date 0)] = true := by decide +kernel
-- The day in Tokyo begins at 15:00 UTC.
example : of (.truncAt .day) [christmas, .str "Asia/Tokyo"] = some (some (.timestamp 1230217200000000)) := by decide +kernel
example : of (.extractAt .hour) [christmas, .str "Asia/Tokyo"] = some (some (.int 0)) := by decide +kernel
-- New York, before and after the clocks change on 2024-11-03, and the hour that occurs twice: `TIMESTAMP_TRUNC` stays in the second one.
example : of .datetimeAt [.timestamp 1730610000000000, .str "America/New_York"] = some (some (.datetime 1730595600000000)) ∧
    of .datetimeAt [.timestamp 1730613600000000, .str "America/New_York"] = some (some (.datetime 1730595600000000)) ∧
    of (.truncAt .hour) [.timestamp 1730613660000000, .str "America/New_York"] = some (some (.timestamp 1730613600000000)) ∧
    of (.truncAt .day) [.timestamp 1730613600000000, .str "America/New_York"] = some (some (.timestamp 1730606400000000)) ∧
    of .textAt [.timestamp 1730613600000000, .str "America/New_York"] = some (some (.str "2024-11-03 01:00:00-05")) := by decide +kernel
-- Where no rule is stated the value is open, a failure is not permitted; at the first instant of the range it is.
example : of .dateAt [.timestamp 1800000000000000, .str "America/New_York"] = none ∧
    fails .dateAt [some (.timestamp 1800000000000000), some (.str "America/New_York")] = false ∧
    fails .dateAt [some (.timestamp timestampMin), some (.str "America/New_York")] = true ∧
    fails .dateAt [some christmas, some (.str "Asia/Nowhere")] = true := by decide +kernel


end TimeFact
end Flowtract.GoogleSql.Core
