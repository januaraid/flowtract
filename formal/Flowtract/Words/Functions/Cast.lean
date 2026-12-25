import Flowtract.Words.Functions.Base

/-! # Flowtract.Words.Functions.Cast — words for the functions of `Core.Lib.Cast` and `Core.Builtin.Cast` -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

reading_noun fnBoolToInt : "BOOL から INT64 への変換" := CastFn.boolToInt
reading_noun fnBoolToString : "BOOL から STRING への変換" := CastFn.boolToString
reading_noun fnIntToBool : "INT64 から BOOL への変換" := CastFn.intToBool
reading_noun fnIntToNumeric : "INT64 から NUMERIC への変換" := CastFn.intToNumeric
reading_noun fnIntToBignumeric : "INT64 から BIGNUMERIC への変換" := CastFn.intToBignumeric
reading_noun fnIntToString : "INT64 から STRING への変換" := CastFn.intToString
reading_noun fnNumericToInt : "NUMERIC から INT64 への変換" := CastFn.numericToInt
reading_noun fnNumericToBignumeric : "NUMERIC から BIGNUMERIC への変換" := CastFn.numericToBignumeric
reading_noun fnNumericToFloat : "NUMERIC から FLOAT64 への変換" := CastFn.numericToFloat
reading_noun fnNumericToString : "NUMERIC から STRING への変換" := CastFn.numericToString
reading_noun fnBignumericToInt : "BIGNUMERIC から INT64 への変換" := CastFn.bignumericToInt
reading_noun fnBignumericToNumeric : "BIGNUMERIC から NUMERIC への変換" := CastFn.bignumericToNumeric
reading_noun fnBignumericToFloat : "BIGNUMERIC から FLOAT64 への変換" := CastFn.bignumericToFloat
reading_noun fnBignumericToString : "BIGNUMERIC から STRING への変換" := CastFn.bignumericToString
reading_noun fnFloatToInt : "FLOAT64 から INT64 への変換" := CastFn.floatToInt
reading_noun fnFloatToNumeric : "FLOAT64 から NUMERIC への変換" := CastFn.floatToNumeric
reading_noun fnFloatToBignumeric : "FLOAT64 から BIGNUMERIC への変換" := CastFn.floatToBignumeric
reading_noun fnStringToBool : "STRING から BOOL への変換" := CastFn.stringToBool
reading_noun fnStringToBytes : "STRING から BYTES への変換" := CastFn.stringToBytes
reading_noun fnStringToDate : "STRING から DATE への変換" := CastFn.stringToDate
reading_noun fnBytesToString : "BYTES から STRING への変換" := CastFn.bytesToString
reading_noun fnDateToString : "DATE から STRING への変換" := CastFn.dateToString
reading_noun fnDateToDatetime : "DATE から DATETIME への変換" := CastFn.dateToDatetime
reading_noun fnDateToTimestamp : "DATE から TIMESTAMP への変換" := CastFn.dateToTimestamp
reading_noun fnDatetimeToString : "DATETIME から STRING への変換" := CastFn.datetimeToString
reading_noun fnDatetimeToDate : "DATETIME から DATE への変換" := CastFn.datetimeToDate
reading_noun fnDatetimeToTime : "DATETIME から TIME への変換" := CastFn.datetimeToTime
reading_noun fnDatetimeToTimestamp : "DATETIME から TIMESTAMP への変換" := CastFn.datetimeToTimestamp
reading_noun fnTimeToString : "TIME から STRING への変換" := CastFn.timeToString
reading_noun fnTimestampToString : "TIMESTAMP から STRING への変換" := CastFn.timestampToString
reading_noun fnTimestampToDate : "TIMESTAMP から DATE への変換" := CastFn.timestampToDate
reading_noun fnTimestampToDatetime : "TIMESTAMP から DATETIME への変換" := CastFn.timestampToDatetime
reading_noun fnTimestampToTime : "TIMESTAMP から TIME への変換" := CastFn.timestampToTime
reading_noun fnIntervalToString : "INTERVAL から STRING への変換" := CastFn.intervalToString
reading_noun fnDateRangeToString : "日付の範囲 から STRING への変換" := CastFn.dateRangeToString
reading_noun fnDatetimeRangeToString : "日付と時刻の範囲 から STRING への変換" := CastFn.datetimeRangeToString
reading_noun fnTimestampRangeToString : "時点の範囲 から STRING への変換" := CastFn.timestampRangeToString

reading_noun fnStringToInt : "STRING から INT64 への変換" := CastFact.stringToInt
reading_noun fnStringToNumeric : "STRING から NUMERIC への変換" := CastFact.stringToNumeric
reading_noun fnStringToBignumeric : "STRING から BIGNUMERIC への変換" := CastFact.stringToBignumeric
reading_noun fnStringToFloat : "STRING から FLOAT64 への変換" := CastFact.stringToFloat
reading_noun fnStringToTime : "STRING から TIME への変換" := CastFact.stringToTime
reading_noun fnStringToDatetime : "STRING から DATETIME への変換" := CastFact.stringToDatetime
reading_noun fnStringToTimestamp : "STRING から TIMESTAMP への変換" := CastFact.stringToTimestamp
reading_noun fnStringToInterval : "STRING から INTERVAL への変換" := CastFact.stringToInterval
reading_noun fnStringToDateRange : "STRING から 日付の範囲 への変換" := CastFact.stringToDateRange
reading_noun fnStringToDatetimeRange : "STRING から 日付と時刻の範囲 への変換" := CastFact.stringToDatetimeRange
reading_noun fnStringToTimestampRange : "STRING から 時点の範囲 への変換" := CastFact.stringToTimestampRange
reading_noun fnFloatToString : "FLOAT64 から STRING への変換" := CastFact.floatToString
reading_noun fnParseNumeric : "文字列を数として読むこと（PARSE_NUMERIC）" := CastFact.parseNumeric
reading_noun fnParseBignumeric : "文字列を数として読むこと（PARSE_BIGNUMERIC）" := CastFact.parseBignumeric

end Flowtract.Words
