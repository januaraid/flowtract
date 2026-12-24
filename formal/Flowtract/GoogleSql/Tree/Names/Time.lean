import Flowtract.GoogleSql.Tree.Names.Op

/-!
# Flowtract.GoogleSql.Tree.Names.Time — the names of the functions of `Core.Lib.Time` and `Core.Builtin.Time`

A name with and without a time zone stands for two functions: the exact one, and one of `Core.Builtin.Time`.
-/

namespace Flowtract.GoogleSql.Tree

open Core (TimePart TimeFn IntervalFn RangeFn TimeFact SqlType)

/-- `+`, `-`, `*`, `/` and the minus sign: on dates, times and INTERVAL what `f` does, on numbers what `g` does.

意味: 結果の型が日付、時刻、INTERVAL なら `f`、数なら `g` である、`n` 個の引数を取る演算子。 -/
def timeOr (n : Nat) (f : IntervalFn) (g : Core.Fn) : Op :=
  .byForm false (([.date, .datetime, .timestamp, .interval].map fun t => ⟨some t, n, false, .lib (.interval f)⟩) ++ [⟨none, n, false, g⟩])

/-- 意味: 関数 `exact` と、引数がもう 1 つ（タイムゾーン）あるときの関数 `zoned`。`now` が真なら、どちらも今の時刻を受け取る。 -/
def orAt (exact : TimeFn) (zoned : TimeFact) (n : Nat := 1) (now : Bool := false) : List Form :=
  [⟨none, n, now, .lib (.time exact)⟩, ⟨none, n + 1, now, .builtin (.time zoned)⟩]

private def lib (f : TimeFn) : Op := .fn (.lib (.time f))
private def ofInterval (f : IntervalFn) : Op := .fn (.lib (.interval f))
private def ofRange (f : RangeFn) : Op := .fn (.lib (.range f))
private def fact (f : TimeFact) : Op := .fn (.builtin (.time f))

/-- 意味: 単位（`ps` のどれか）を取る関数の表の行。 -/
def perPart (names : List String) (ps : TimePart → Bool) (op : TimePart → Op) : List ((String × List Int) × Op) :=
  names.flatMap fun n => (TimePart.all.filter ps).map fun p => (("GoogleSQL:" ++ n, [(p.num : Int)]), op p)

/-- 意味: 単位を取らない関数の表の行。 -/
def plain (l : List (String × Op)) : List ((String × List Int) × Op) := l.map fun x => (("GoogleSQL:" ++ x.1, []), x.2)

/-- 意味: 日付と時刻の関数の表。解析器での関数名と、引数のうち日付や時刻の部分の番号の組から、関数を決める。 -/
def timeOps : List ((String × List Int) × Op) :=
  perPart ["date_add", "datetime_add", "timestamp_add"] (·.shifts) (fun p => lib (.shift p)) ++
  perPart ["date_sub", "datetime_sub", "timestamp_sub"] (·.shifts) (fun p => lib (.unshift p)) ++
  perPart ["date_diff", "datetime_diff", "timestamp_diff"] (fun p => p.isTime || p.isDate) (fun p => lib (.diff p)) ++
  perPart ["date_trunc", "datetime_trunc", "timestamp_trunc"] (fun p => p.isTime || p.isDate)
    (fun p => .byForm false (orAt (.trunc p) (.truncAt p))) ++
  perPart ["$extract"] (fun _ => true) (fun p => .byForm false (orAt (.extract p) (.extractAt p))) ++
  perPart ["last_day"] (fun p => p.isDate && p ≠ .day) (fun p => lib (.lastDay p)) ++
  perPart ["time_add"] (·.isTime) (fun p => lib (.timeShift p)) ++
  perPart ["time_sub"] (·.isTime) (fun p => lib (.timeUnshift p)) ++
  perPart ["time_diff"] (·.isTime) (fun p => lib (.timeDiff p)) ++
  perPart ["time_trunc"] (·.isTime) (fun p => lib (.timeTrunc p)) ++
  perPart ["$interval"] (·.makesInterval) (fun p => ofInterval (.ofPart p)) ++
  perPart ["generate_date_array"] (fun p => p = .day || p = .week .sunday) (fun p => lib (.dates p)) ++
  perPart ["generate_date_array"] (fun p => p = .month || p = .quarter || p = .year) (fun p => fact (.months p)) ++
  perPart ["generate_timestamp_array"] (fun p => p.isTime || p = .day) (fun p => lib (.timestamps p)) ++
  plain [
    ("current_timestamp", .fn .now),
    ("current_date", .byForm false [⟨none, 0, false, .currentDate⟩, ⟨none, 1, true, .builtin (.time .dateAt)⟩]),
    ("current_datetime", .byForm false (orAt .datetimeOf .datetimeAt 0 true)),
    ("current_time", .byForm false (orAt .timeOf .timeAt 0 true)),
    ("unix_micros", lib .timestampMicros), ("unix_millis", lib .timestampMillis), ("unix_seconds", lib .timestampSeconds),
    ("unix_date", lib .dateDays), ("timestamp_micros", lib .ofMicros), ("timestamp_millis", lib .ofMillis),
    ("timestamp_seconds", lib .ofSeconds), ("date_from_unix_date", lib .ofDays), ("last_day", lib (.lastDay .month)),
    ("$extract_date", .byForm false (orAt .dateOf .dateAt)), ("$extract_time", .byForm false (orAt .timeOf .timeAt)),
    ("$extract_datetime", .byForm false (orAt .datetimeOf .datetimeAt)),
    ("date", .byForm false (orAt .dateOf .dateAt ++ [⟨none, 3, false, .lib (.time .dateOfParts)⟩])),
    ("datetime", .byForm false (orAt .datetimeOf .datetimeAt ++ [⟨none, 6, false, .lib (.time .datetimeOfParts)⟩])),
    ("time", .byForm false (orAt .timeOf .timeAt ++ [⟨none, 3, false, .lib (.time .timeOfParts)⟩])),
    ("timestamp", .byForm false [⟨none, 1, false, .builtin (.time .toTimestamp)⟩, ⟨none, 2, false, .builtin (.time .timestampAt)⟩]),
    ("string", .byForm false (orAt .text .textAt)),
    ("format_date", fact .formatDate), ("format_datetime", fact .formatDatetime), ("format_timestamp", fact .formatDatetime),
    ("format_time", fact .formatTime), ("parse_date", fact .parseDate), ("parse_datetime", fact .parseDatetime),
    ("parse_time", fact .parseTime), ("parse_timestamp", fact .parseTimestamp), ("generate_date_array", lib (.dates .day)),
    ("make_interval", ofInterval .make), ("justify_hours", ofInterval .justifyHours), ("justify_days", ofInterval .justifyDays),
    ("justify_interval", ofInterval .justify), ("date_bucket", ofInterval .bucket), ("datetime_bucket", ofInterval .bucket),
    ("timestamp_bucket", ofInterval .bucket),
    ("range", ofRange .make), ("range_contains", ofRange .contains), ("range_overlaps", ofRange .overlaps),
    ("range_intersect", ofRange .intersect), ("range_is_start_unbounded", ofRange .startOpen), ("range_is_end_unbounded", ofRange .stopOpen),
    ("range_start", .byForm false (ranges.map fun r => ⟨some r.type, 1, false, .lib (.range (.start r))⟩)),
    ("range_end", .byForm false (ranges.map fun r => ⟨some r.type, 1, false, .lib (.range (.stop r))⟩)),
    ("generate_range_array", .byForm false (ranges.flatMap fun r =>
      [2, 3].map fun n => ⟨some (.array (.range r)), n, false, .lib (.range (.split r))⟩))]
where
  ranges : List Core.RangeOf := [.date, .datetime, .timestamp]

end Flowtract.GoogleSql.Tree
