import Flowtract.Words.Functions.Base

/-! # Flowtract.Words.Functions.Time — words for the functions of `Core.Lib.Time`, `Core.Lib.Time.Interval`, `Core.Lib.Time.Range` and `Core.Builtin.Time` -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

reading_noun timePartType : "日付と時刻の単位" := TimePart
reading_noun weekdayType : "曜日" := Weekday
reading_noun daySunday : "日曜日" := Weekday.sunday
reading_noun dayMonday : "月曜日" := Weekday.monday
reading_noun dayTuesday : "火曜日" := Weekday.tuesday
reading_noun dayWednesday : "水曜日" := Weekday.wednesday
reading_noun dayThursday : "木曜日" := Weekday.thursday
reading_noun dayFriday : "金曜日" := Weekday.friday
reading_noun daySaturday : "土曜日" := Weekday.saturday
reading_noun partMicrosecond : "マイクロ秒（MICROSECOND）" := TimePart.microsecond
reading_noun partMillisecond : "ミリ秒（MILLISECOND）" := TimePart.millisecond
reading_noun partSecond : "秒（SECOND）" := TimePart.second
reading_noun partMinute : "分（MINUTE）" := TimePart.minute
reading_noun partHour : "時（HOUR）" := TimePart.hour
reading_noun partDay : "日（DAY）" := TimePart.day
reading_noun partIsoweek : "ISO 8601 の週（ISOWEEK）" := TimePart.isoweek
reading_noun partMonth : "月（MONTH）" := TimePart.month
reading_noun partQuarter : "四半期（QUARTER）" := TimePart.quarter
reading_noun partYear : "年（YEAR）" := TimePart.year
reading_noun partIsoyear : "ISO 8601 の年（ISOYEAR）" := TimePart.isoyear
reading_noun partDayofweek : "曜日の番号（DAYOFWEEK）" := TimePart.dayofweek
reading_noun partDayofyear : "年の初めからの日数（DAYOFYEAR）" := TimePart.dayofyear
reading_phrase partWeek (w : Weekday) : "{w}に始まる週（WEEK）" := TimePart.week w

reading_noun fnUnixMicros : "時刻のマイクロ秒での値（UNIX_MICROS）" := TimeFn.timestampMicros
reading_noun fnTimeTimestampMillis : "時刻のミリ秒での値（UNIX_MILLIS）" := TimeFn.timestampMillis
reading_noun fnTimeTimestampSeconds : "時刻の秒での値（UNIX_SECONDS）" := TimeFn.timestampSeconds
reading_noun fnTimeDateDays : "日付の日数での値（UNIX_DATE）" := TimeFn.dateDays
reading_noun fnTimeOfMicros : "マイクロ秒の数からの時刻（TIMESTAMP_MICROS）" := TimeFn.ofMicros
reading_noun fnTimeOfMillis : "ミリ秒の数からの時刻（TIMESTAMP_MILLIS）" := TimeFn.ofMillis
reading_noun fnTimeOfSeconds : "秒の数からの時刻（TIMESTAMP_SECONDS）" := TimeFn.ofSeconds
reading_noun fnTimeOfDays : "日数からの日付（DATE_FROM_UNIX_DATE）" := TimeFn.ofDays
reading_noun fnTimeDateOf : "日付への変換（DATE）" := TimeFn.dateOf
reading_noun fnTimeDatetimeOf : "日付と時刻への変換（DATETIME）" := TimeFn.datetimeOf
reading_noun fnTimeTimeOf : "時刻の部分への変換（TIME）" := TimeFn.timeOf
reading_noun fnTimeTimestampOf : "時点への変換（TIMESTAMP）" := TimeFn.timestampOf
reading_noun fnTimeDateOfParts : "年と月と日からの日付（DATE）" := TimeFn.dateOfParts
reading_noun fnTimeDatetimeOfParts : "年から秒までの数からの日付と時刻（DATETIME）" := TimeFn.datetimeOfParts
reading_noun fnTimeTimeOfParts : "時と分と秒からの時刻（TIME）" := TimeFn.timeOfParts
reading_phrase fnTimeShift (p : TimePart) : "{p}を単位とする加算（DATE_ADD）" := TimeFn.shift p
reading_phrase fnTimeUnshift (p : TimePart) : "{p}を単位とする減算（DATE_SUB）" := TimeFn.unshift p
reading_phrase fnTimeDiff (p : TimePart) : "{p}を単位とする差（DATE_DIFF）" := TimeFn.diff p
reading_phrase fnTimeTrunc (p : TimePart) : "{p}の単位での切り捨て（DATE_TRUNC）" := TimeFn.trunc p
reading_phrase fnTimeLastDay (p : TimePart) : "{p}の単位での最後の日（LAST_DAY）" := TimeFn.lastDay p
reading_phrase fnTimeExtract (p : TimePart) : "{p}の取り出し（EXTRACT）" := TimeFn.extract p
reading_phrase fnTimeTimeShift (p : TimePart) : "{p}を単位とする、時刻だけの加算（TIME_ADD）" := TimeFn.timeShift p
reading_phrase fnTimeTimeUnshift (p : TimePart) : "{p}を単位とする、時刻だけの減算（TIME_SUB）" := TimeFn.timeUnshift p
reading_phrase fnTimeTimeDiff (p : TimePart) : "{p}を単位とする、時刻だけの差（TIME_DIFF）" := TimeFn.timeDiff p
reading_phrase fnTimeTimeTrunc (p : TimePart) : "{p}の単位での、時刻だけの切り捨て（TIME_TRUNC）" := TimeFn.timeTrunc p
reading_phrase fnTimeDates (p : TimePart) : "{p}おきの日付の配列（GENERATE_DATE_ARRAY）" := TimeFn.dates p
reading_phrase fnTimeTimestamps (p : TimePart) : "{p}おきの時刻の配列（GENERATE_TIMESTAMP_ARRAY）" := TimeFn.timestamps p

reading_phrase fnIntervalOfPart (p : TimePart) : "{p}を単位とする数からの作成（INTERVAL）" := IntervalFn.ofPart p
reading_noun fnIntervalMake : "6 つの数からの作成（MAKE_INTERVAL）" := IntervalFn.make
reading_noun fnIntervalPlus : "加算（+）" := IntervalFn.plus
reading_noun fnIntervalMinus : "減算（-）" := IntervalFn.minus
reading_noun fnIntervalTimes : "整数倍（*）" := IntervalFn.times
reading_noun fnIntervalOver : "整数での除算（/）" := IntervalFn.over
reading_noun fnIntervalNegate : "符号の反転（-）" := IntervalFn.negate
reading_noun fnIntervalJustifyHours : "24 時間ごとの日への繰り上げ（JUSTIFY_HOURS）" := IntervalFn.justifyHours
reading_noun fnIntervalJustifyDays : "30 日ごとの月への繰り上げ（JUSTIFY_DAYS）" := IntervalFn.justifyDays
reading_noun fnIntervalJustify : "日と月への繰り上げ（JUSTIFY_INTERVAL）" := IntervalFn.justify
reading_noun fnIntervalBucket : "幅での区切りの始まり（DATE_BUCKET、DATETIME_BUCKET、TIMESTAMP_BUCKET）" := IntervalFn.bucket

reading_noun fnRangeMake : "両端からの作成（RANGE）" := RangeFn.make
reading_noun fnRangeContains : "包含の判定（RANGE_CONTAINS）" := RangeFn.contains
reading_noun fnRangeOverlaps : "重なりの判定（RANGE_OVERLAPS）" := RangeFn.overlaps
reading_noun fnRangeIntersect : "重なる部分（RANGE_INTERSECT）" := RangeFn.intersect
reading_noun fnRangeStartOpen : "始まりに限りが無いことの判定（RANGE_IS_START_UNBOUNDED）" := RangeFn.startOpen
reading_noun fnRangeStopOpen : "終わりに限りが無いことの判定（RANGE_IS_END_UNBOUNDED）" := RangeFn.stopOpen
reading_phrase fnRangeStart (r : RangeOf) : "{r}の始まり（RANGE_START）" := RangeFn.start r
reading_phrase fnRangeStop (r : RangeOf) : "{r}の終わり（RANGE_END）" := RangeFn.stop r
reading_phrase fnRangeSplit (r : RangeOf) : "{r}の範囲の、幅ごとの分割（GENERATE_RANGE_ARRAY）" := RangeFn.split r

reading_phrase fnIsZone (z : String) : "{z}が、タイムゾーンを表すことの確かな文字列かどうか" := isZone z
reading_phrase fnInner (t : Int) : "時刻{t}が、扱える範囲の端から離れているかどうか"
  note "範囲の始まりから 400 日以上後で、終わりから 1 日以上前。どのタイムゾーンでの日付、時刻、切り捨ての結果も範囲を出ない。" := inner t
reading_noun fnFactDateAt : "タイムゾーンでの日付（DATE）" := TimeFact.dateAt
reading_noun fnFactDatetimeAt : "タイムゾーンでの日付と時刻、日付と時刻の組み合わせ（DATETIME）" := TimeFact.datetimeAt
reading_noun fnFactTimeAt : "タイムゾーンでの時刻（TIME）" := TimeFact.timeAt
reading_noun fnFactTextAt : "タイムゾーンでの文字列（STRING）" := TimeFact.textAt
reading_noun fnFactTimestampAt : "タイムゾーンを指定した時点への変換（TIMESTAMP）" := TimeFact.timestampAt
reading_noun fnFactToTimestamp : "文字列や日付から時点への変換（TIMESTAMP）" := TimeFact.toTimestamp
reading_phrase fnListed (f : List Char) : "書式{f}が、要素の表にある書き方（%J を除く）だけでできているかどうか" := listedFormat f
reading_phrase fnSteady (f : String) : "書式{f}で書くことが、失敗しないと分かっているかどうか" := steady f
reading_noun fnFactFormatDate : "書式での文字列（FORMAT_DATE）" := TimeFact.formatDate
reading_noun fnFactFormatDatetime : "書式での文字列（FORMAT_DATETIME、FORMAT_TIMESTAMP）" := TimeFact.formatDatetime
reading_noun fnFactFormatTime : "書式での文字列（FORMAT_TIME）" := TimeFact.formatTime
reading_noun fnFactParseDate : "書式での日付の読み取り（PARSE_DATE）" := TimeFact.parseDate
reading_noun fnFactParseDatetime : "書式での日付と時刻の読み取り（PARSE_DATETIME）" := TimeFact.parseDatetime
reading_noun fnFactParseTime : "書式での時刻の読み取り（PARSE_TIME）" := TimeFact.parseTime
reading_noun fnFactParseTimestamp : "書式での時点の読み取り（PARSE_TIMESTAMP）" := TimeFact.parseTimestamp
reading_phrase fnFactExtractAt (p : TimePart) : "タイムゾーンでの{p}の取り出し（EXTRACT … AT TIME ZONE）" := TimeFact.extractAt p
reading_phrase fnFactTruncAt (p : TimePart) : "タイムゾーンでの{p}の単位での切り捨て（TIMESTAMP_TRUNC）" := TimeFact.truncAt p


end Flowtract.Words
