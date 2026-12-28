import Flowtract.GoogleSql.Core.Rel
import Flowtract.GoogleSql.Ground

/-!
# Flowtract.GoogleSql.Core.Grounds — why a function is taken not to fail

For most functions the model says for which arguments a call can fail; for the others it does not. **That it does not fail there is
trusted, not proved.** This file records for every function on which grounds. There are five kinds, and none is complete by itself:

* the page of the documentation says itself what the specification states;
* the page of the documentation says that the function never fails;
* the page, or the page on its operators, names cases of failure: others are then left out by it. A page need not be exhaustive;
* the published implementation (GoogleSQL, at the commit the analyzer is built from) has no other failing path. BigQuery need not agree with it;
* BigQuery was seen to give a result, a finite number of times.

A page that says nothing about failure is no ground. Where two grounds disagree, the model permits the failure: by BigQuery a long pattern
of LIKE and a deeply nested JSON fail, although no page says so. **A function without a ground may fail for all arguments** (`BuiltinFn.grounded`).
Limits on the size of texts, arrays and results are not failures of a function here (`Err.size`, `TrustBoundary`).

A new function has to be given its grounds here: the lists go through all constructors.
-/

namespace Flowtract.Ground

abbrev textSource : Ground := .source "public/functions/string.cc"
abbrev strings : Ground := .named "string_functions"
abbrev timeSource : Ground := .source "public/functions/date_time_util.cc"
abbrev maths : Ground := .named "mathematical_functions"
abbrev mathSource : Ground := .source "public/functions/math.cc"
abbrev operators : Ground := .named "operators"
abbrev json : Ground := .named "json_functions"
abbrev jsonSource : Ground := .source "public/functions/json.cc"
abbrev engine : Ground := .source "reference_impl/function.cc"
abbrev casts : Ground := .named "conversion_functions"

abbrev callRule : Ground := .states "functions-reference"

end Flowtract.Ground

namespace Flowtract.GoogleSql.Core

open Ground

/-- 意味: 文字列とバイト列の関数を、挙げた場合のほかに失敗しないとみなす根拠。 -/
def TextFn.grounds : TextFn → List Ground
  | .substr | .left | .right | .lpad | .rpad | .repeated | .translate | .fromHex => [strings, textSource]
  | .editDistance => [strings, .source "public/functions/distance.cc"]
  | .startsWith | .endsWith | .byteLength | .charLength | .trim | .ltrim | .rtrim | .replace | .split | .strpos | .reverse | .toHex
  | .toBase64 | .toBase32 | .unicode | .toCodePoints | .codePointsToBytes => [textSource]

/-- 意味: 日付と時刻の関数を、挙げた場合のほかに失敗しないとみなす根拠。 -/
def TimeFn.grounds : TimeFn → List Ground
  | .diff _ | .timeDiff _ | .lastDay _ => [.named "datetime_functions", timeSource]
  | .dates _ | .timestamps _ => [.named "array_functions", .source "public/functions/generate_array.h"]
  | .timestampMicros | .timestampMillis | .timestampSeconds | .dateDays | .ofMicros | .ofMillis | .ofSeconds | .ofDays | .shift _ | .unshift _
  | .trunc _ | .extract _ | .timeShift _ | .timeUnshift _ | .timeTrunc _ | .dateOf | .datetimeOf | .timeOf | .timestampOf | .dateOfParts
  | .datetimeOfParts | .timeOfParts => [timeSource]

/-- 意味: INTERVAL の関数を、挙げた場合のほかに失敗しないとみなす根拠。 -/
def IntervalFn.grounds : IntervalFn → List Ground
  | .bucket => [timeSource]
  | .ofPart _ | .make | .plus | .minus | .times | .over | .negate | .justifyHours | .justifyDays | .justify => [.source "public/interval_value.cc"]

/-- 意味: RANGE の関数を、挙げた場合のほかに失敗しないとみなす根拠。 -/
def RangeFn.grounds : RangeFn → List Ground
  | .make | .intersect => [.named "range-functions", .source "reference_impl/functions/range.cc"]
  | .split _ => [.source "public/functions/range.cc"]
  | .contains | .overlaps | .startOpen | .stopOpen | .start _ | .stop _ => [.source "reference_impl/functions/range.cc"]

/-- 意味: 数の演算と関数を、挙げた場合のほかに失敗しないとみなす根拠。 -/
def NumberFn.grounds : NumberFn → List Ground
  | .add | .sub | .mul | .divide | .neg => [operators, .source "public/functions/arithmetics.h"]
  | .div | .mod | .abs => [maths, .source "public/functions/arithmetics.h"]
  | .sign | .ceil | .floor | .isNan | .isInf => [.source "public/functions/math.h"]
  | .bitAnd | .bitOr | .bitXor | .shiftLeft | .shiftRight => [operators, .source "public/functions/bitwise.cc"]
  | .bitNot | .bitCount => [.source "public/functions/bitwise.cc"]
  | .rangeBucket => [maths, engine, .seen "NULL and NaN as the point, with an array that is not sorted or holds a NaN"]

/-- 意味: 配列の関数を、挙げた場合のほかに失敗しないとみなす根拠。 -/
def ArrFn.grounds : ArrFn → List Ground
  | .first | .last => [.named "array_functions", engine]
  | .ordinal => [operators, engine]
  | .slice => [.source "common/builtin_function_array.cc"]
  | .reverse | .make | .concat | .toString | .inArray => [engine]

/-- 意味: 型変換を、挙げた場合のほかに失敗しないとみなす根拠。 -/
def CastFn.grounds (_ : CastFn) : List Ground := [casts, .source "public/cast.cc"]

/-- 意味: STRUCT と配列の型変換と、型の長さや桁の制限を、挙げた場合のほかに失敗しないとみなす根拠。 -/
def NestedFn.grounds (_ : NestedFn) : List Ground := [casts, .source "public/cast.cc"]

/-- 意味: ハッシュ関数を、失敗しないとみなす根拠。 -/
def HashFn.grounds (_ : HashFn) : List Ground := [.source "public/functions/hash.cc"]

/-- 意味: ほかの厳密な関数を、挙げた場合のほかに失敗しないとみなす根拠。 -/
def OtherFn.grounds : OtherFn → List Ground
  | .ipNetMask | .ipTrunc | .ipv4FromInt | .ipv4ToInt => [.named "net_functions", .source "public/functions/net.cc"]
  | .raised _ => [.named "debugging_functions"]
  | .distinct _ | .pi | .allDistinct | .groupKey | .signed => [engine]

/-- 意味: 厳密な意味を定めた関数を、挙げた場合のほかに失敗しないとみなす根拠。 -/
def LibFn.grounds : LibFn → List Ground
  | .text f => f.grounds
  | .time f => f.grounds
  | .number f => f.grounds
  | .arr f => f.grounds
  | .cast f => f.grounds
  | .other f => f.grounds
  | .interval f => f.grounds
  | .range f => f.grounds
  | .nested f => f.grounds
  | .hash f => f.grounds

/-- 意味: 値を定めきっていない文字列の関数を、失敗しうるとした引数のほかでは失敗しないとみなす根拠。 -/
def TextFact.grounds : TextFact → List Ground
  | .chr | .instr => [strings, textSource]
  | .upper | .lower | .initcap | .normalize _ | .normalizeAndCasefold _ | .soundex | .ascii | .codePointsToString | .safeConvertBytesToString
  | .fromBase64 | .fromBase32 => [textSource]
  | .format => [strings, .source "public/functions/string_format.cc"]
  | .like | .likeAny | .likeAll | .notLikeAny | .notLikeAll | .likeAnyArray | .likeAllArray | .notLikeAnyArray | .notLikeAllArray =>
    [.source "public/functions/like.cc", .seen "patterns of 1,000 and of 10,000 characters"]
  | .regexpContains | .regexpExtract | .regexpExtractAll | .regexpInstr | .regexpReplace =>
    [strings, .source "public/functions/regexp.cc", .seen "large patterns of plain characters, classes and repetitions"]

/-- 意味: 値を定めきっていない数の関数を、失敗しうるとした引数のほかでは失敗しないとみなす根拠。 -/
def NumberFact.grounds : NumberFact → List Ground
  | .trunc | .cos | .sin | .asinh | .tanh | .atan | .sech | .ieeeDivide => [.never "mathematical_functions", mathSource]
  | .round | .roundMode _ | .sqrt | .pow | .exp | .ln | .log | .log10 | .cosh | .acos | .acosh | .sinh | .asin | .tan | .atanh | .csc | .csch | .cot
  | .coth => [maths, mathSource]
  | .greatest | .least => [engine]
  | .cbrt | .atan2 | .sec => [mathSource]

/-- 意味: 値を定めきっていない配列の関数を、失敗しうるとした引数のほかでは失敗しないとみなす根拠。 -/
def ArrFact.grounds : ArrFact → List Ground
  | .generateArray => [.named "array_functions", .source "public/functions/generate_array.h"]
  | .cosineDistance | .euclideanDistance => [maths, .source "public/functions/distance.cc"]

/-- 意味: 値を定めきっていない日付と時刻の関数を、失敗しうるとした引数のほかでは失敗しないとみなす根拠。 -/
def TimeFact.grounds : TimeFact → List Ground
  | .parseDate => [.named "date_functions", .source "public/functions/parse_date_time.cc"]
  | .parseDatetime => [.named "datetime_functions", .source "public/functions/parse_date_time.cc"]
  | .parseTime => [.named "time_functions", .source "public/functions/parse_date_time.cc"]
  | .parseTimestamp => [.named "timestamp_functions", .source "public/functions/parse_date_time.cc"]
  | .dateAt | .datetimeAt | .timeAt | .extractAt _ | .truncAt _ | .textAt | .timestampAt | .toTimestamp | .timestampIn | .zoneName => [timeSource]
  | .formatDate | .formatDatetime | .formatTime => [timeSource, .seen "a long format"]

/-- 意味: 値を定めきっていない型変換を、失敗しうるとした引数のほかでは失敗しないとみなす根拠。 -/
def CastFact.grounds : CastFact → List Ground
  | .floatToString => [.source "public/functions/convert_string.cc"]
  | .parseNumeric | .parseBignumeric => [casts, .source "public/numeric_value.cc"]
  | .stringToInt | .stringToNumeric | .stringToBignumeric | .stringToFloat | .stringToTime | .stringToDatetime | .stringToTimestamp
  | .stringToInterval | .stringToDateRange | .stringToDatetimeRange | .stringToTimestampRange => [casts, .source "public/cast.cc"]

/-- 意味: JSON の関数を、失敗しうるとした引数のほかでは失敗しないとみなす根拠。 -/
def JsonFact.grounds : JsonFact → List Ground
  | .toJson => [json, .source "public/functions/to_json.cc", .seen "values nested 500 deep"]
  | .toJsonString => [.source "public/functions/json_format.cc", .seen "a GEOGRAPHY and a value nested 500 deep"]
  | .parseJson => [json, .source "public/json_value.cc"]
  | .value _ | .query _ | .valueArray _ | .queryArray _ => [json, jsonSource, .seen "texts nested 1,000 deep"]
  | .toBool | .toInt | .toFloat | .toText | .keys => [json, jsonSource]
  -- the page of JSON_TYPE names an error for a value that is of no JSON type. A value of the type JSON is an object, an array, a string,
  -- a number, a boolean or null, and for each of them the page gives the result, so no argument leads to that error
  | .jsonType => [json, jsonSource]
  | .laxBool | .laxInt | .laxFloat | .laxText | .subscript => [jsonSource]
  | .array | .object | .set | .arrayAppend | .arrayInsert | .remove | .stripNulls => [json, jsonSource, .seen "results nested 500 deep"]
  | .flatten => [jsonSource, .seen "a value nested 500 deep"]

/-- 意味: ほかの、値を定めきっていない関数を、失敗しうるとした引数のほかでは失敗しないとみなす根拠。 -/
def OtherFact.grounds : OtherFact → List Ground
  | .raise => [.named "debugging_functions"]
  -- the page names no failure and does not say that there is none, so it is no ground
  | .sessionUser => [.seen "one call"]
  | .host | .publicSuffix | .regDomain => [.source "public/functions/net.cc"]
  | .safeIpFromString => [.never "net_functions", .source "public/functions/net.cc"]
  | .ipFromString | .ipToString => [.named "net_functions", .source "public/functions/net.cc"]
  | .compress | .decompressToBytes | .decompressToString => [.named "compression-functions", .source "public/functions/compression.cc"]
  -- the page names two failures and no condition of success; where the published distances fail beside them, it may fail too (`DistanceKind.fits`)
  | .mlDistance => [.named "bigqueryml-syntax-distance",
      .seen "no failure for INT64 (the largest and the smallest value), NUMERIC (9e28 and -9e28) and BIGNUMERIC (5e38 and -5e38), with each kind of distance",
      .seen "single runs of 2026-12-28 with FLOAT64, no failure with each kind of distance: [1e140] and [-1e140], eight components of 1e140 and of -1e140, [1e140, 1.0] and [1.0, -1e140], [1e-140] with itself (COSINE 0), and sizes of 1e150",
      .seen "single runs of 2026-12-28 with FLOAT64 at 1e160: EUCLIDEAN and COSINE fail with \"double overflow\", MANHATTAN does not; [1e-200] with itself fails with COSINE (a zero vector); NaN and +inf give NaN or an infinite value, no failure",
      .conservative "the page states no condition of success. For sizes above those of the rule, for NaN and infinite values, and for an identifier that only one vector has, a call may fail in the model, also where single runs did not"]

/-- 意味: 引数の型ごとに分けた関数を、失敗しうるとした引数のほかでは失敗しないとみなす根拠。 -/
def TypedKind.grounds : TypedKind → List Ground
  | .toJson => JsonFact.toJson.grounds
  | .toJsonString => JsonFact.toJsonString.grounds
  | .jsonArray => JsonFact.array.grounds
  | .jsonObject => JsonFact.object.grounds
  | .jsonSet => JsonFact.set.grounds
  | .jsonArrayAppend => JsonFact.arrayAppend.grounds
  | .jsonArrayInsert => JsonFact.arrayInsert.grounds
  | .format => TextFact.format.grounds
  | .typeName => [.source "reference_impl/value_expr.cc"]
  | .castTo _ => [casts, .source "public/functions/cast_date_time.cc", .source "public/functions/convert_string_with_format.cc"]
  | .castNested _ => [casts, .source "public/cast.cc"]
  | .castInner _ => [.never "conversion_functions", .source "public/cast.cc"]
  | .date => [timeSource]
  | .contains => [strings, .seen "texts, also long ones, an empty search value, a JSON, a STRUCT with NaN, BYTES that are no text, a DATE, an array and a NULL"]
  | .groups _ => TextFact.regexpExtract.grounds
  | .raiseAs _ => OtherFact.raise.grounds

/-- No page names all failures of these functions, and their implementation is not published.

意味: 地理の関数を、失敗しないとみなす根拠。失敗する場合を文書がはっきり書いているのは `ST_GEOGPOINT` だけで、ほかには根拠が無い。 -/
def GeoFact.grounds : GeoFact → List Ground
  | .geogPoint => [.named "geography_functions"]
  | _ => []

/-- 意味: 暗号の関数を、失敗しないとみなす根拠。どの関数にも無い。 -/
def CryptFact.grounds (_ : CryptFact) : List Ground := []

/-- 意味: スケッチを読む関数を、失敗しないとみなす根拠。`HLL_COUNT.EXTRACT` は、NULL に 0 を返すと文書が述べている。ほかには根拠が無い。 -/
def SketchFact.grounds : SketchFact → List Ground
  | .hllExtract => [.named "hll_functions"]
  | .kllExtractInt | .kllExtractFloat | .kllExtractPointInt | .kllExtractPointFloat => []

/-- 意味: 文書だけでは結果が決まらない引数がある関数を、失敗しうるとした引数のほかでは失敗しないとみなす根拠。もとの関数のもの。 -/
def TwofoldFact.grounds (f : TwofoldFact) : List Ground := f.fn.grounds

/-- 意味: 値を定めきっていない関数を、失敗しうるとした引数のほかでは失敗しないとみなす根拠。空なら、根拠が無い。 -/
def BuiltinFn.grounds : BuiltinFn → List Ground
  | .text f => f.grounds
  | .number f => f.grounds
  | .arr f => f.grounds
  | .time f => f.grounds
  | .cast f => f.grounds
  | .json f => f.grounds
  | .other f => f.grounds
  | .typed f => f.kind.grounds
  | .geo f => f.grounds
  | .crypt f => f.grounds
  | .sketch f => f.grounds
  | .twofold f => f.grounds

/-- 意味: 行ごとの関数を、モデルが失敗しうるとした引数のほかでは失敗しないとみなす根拠。空なら、根拠が無い。 -/
def Fn.grounds : Fn → List Ground
  | .add | .sub | .mul | .fdiv | .neg => [operators, .source "public/functions/arithmetics.h"]
  | .div | .mod | .abs => [maths, .source "public/functions/arithmetics.h"]
  | .field _ | .offset => [operators, engine]
  | .eq | .lt | .le | .not | .isNull | .is _ | .struct _ | .arrayLength | .currentDate | .now => [engine]
  | .concat | .length => [textSource]
  | .dateAdd | .dateDiff | .dateTruncMonth | .extract _ => [timeSource]
  | .toFloat => [casts, .source "public/cast.cc"]
  | .lib f => f.grounds
  | .builtin f => f.grounds

theorem LibFn.grounds_ne (f : LibFn) : f.grounds ≠ [] := by
  cases f with
  | text f | time f | number f | arr f | cast f | other f | interval f | range f | nested f | hash f => cases f <;> exact List.cons_ne_nil _ _

/-- **Without a ground a function may fail for all arguments**, and no value is given for any.

題名: 失敗しないとみなす根拠の無い組み込み関数は、どの引数でも失敗しうるとしている -/
theorem BuiltinFn.grounded (f : BuiltinFn) (h : f.grounds = []) : f.entry.total = false ∧ ∀ vs, f.entry.fails vs = true := by
  cases f with
  | geo f => cases f <;> first | exact ⟨rfl, fun _ => rfl⟩ | cases h
  | crypt f => cases f <;> exact ⟨rfl, fun _ => rfl⟩
  | sketch f => cases f <;> first | exact ⟨rfl, fun _ => rfl⟩ | cases h
  | typed f => obtain ⟨k, ts⟩ := f; cases k <;> cases h
  | twofold f => exact absurd h f.fn.grounds_ne
  | text f | number f | arr f | time f | cast f | json f | other f => cases f <;> cases h

/-- 題名: 行ごとの関数には、失敗しないとみなす根拠が書かれているか、どの引数でも失敗しうるとしている -/
theorem Fn.grounded (f : Fn) : f.grounds ≠ [] ∨ ∃ b : BuiltinFn, f = .builtin b ∧ b.entry.total = false ∧ ∀ vs, b.entry.fails vs = true := by
  cases f with
  | lib f => exact .inl f.grounds_ne
  | builtin f => exact if h : f.grounds = [] then .inr ⟨f, rfl, f.grounded h⟩ else .inl h
  | _ => exact .inl (List.cons_ne_nil _ _)

/-! ## NULL

That a NULL argument gives NULL (`Entry.strict`), and that arguments that are not NULL do not give NULL (`Entry.nonNull`), are claims too. An
entry that does not state them claims nothing. -/

/-- The rule for every function: "If an operand is NULL, the function result is NULL", "unless explicitly indicated otherwise in the function
description". -/
abbrev Ground.callRule : Ground := .states "functions-reference"

/-- 意味: 値を定めきっていない文字列の関数が、NULL の引数に NULL を返すとみなす根拠。空なら、そうはみなさない。 -/
def TextFact.strictGrounds : TextFact → List Ground
  | .upper | .lower | .normalize _ | .normalizeAndCasefold _ | .soundex | .ascii | .chr | .codePointsToString | .safeConvertBytesToString
  | .fromBase64 | .fromBase32 | .regexpContains | .regexpExtract | .regexpExtractAll | .regexpReplace => [callRule]
  | .initcap | .instr => [callRule, .states "string_functions"]
  | .regexpInstr => [callRule, .states "string_functions"]
  | .like => [.states "operators"]
  | .format | .likeAny | .likeAll | .notLikeAny | .notLikeAll | .likeAnyArray | .likeAllArray | .notLikeAnyArray | .notLikeAllArray => []

/-- No page says this of a text function in so many words.

意味: 値を定めきっていない文字列の関数が、NULL でない引数に NULL を返さないとみなす根拠。空なら、そうはみなさない。 -/
def TextFact.nonNullGrounds : TextFact → List Ground
  | .upper | .lower | .initcap | .normalize _ | .normalizeAndCasefold _ | .soundex | .ascii | .chr | .instr | .safeConvertBytesToString
  | .fromBase64 | .fromBase32 => [textSource]
  | .format => [.source "public/functions/string_format.cc"]
  | .like => [.source "public/functions/like.cc"]
  | .regexpContains | .regexpExtractAll | .regexpInstr | .regexpReplace => [.source "public/functions/regexp.cc"]
  | .codePointsToString | .regexpExtract | .likeAny | .likeAll | .notLikeAny | .notLikeAll | .likeAnyArray | .likeAllArray
  | .notLikeAnyArray | .notLikeAllArray => []

/-- 意味: 値を定めきっていない数の関数が、NULL の引数に NULL を返すとみなす根拠。 -/
def NumberFact.strictGrounds : NumberFact → List Ground
  | .greatest | .least => [.states "mathematical_functions"]
  | .trunc | .cos | .sin | .asinh | .tanh | .atan | .sech | .ieeeDivide | .round | .roundMode _ | .sqrt | .pow | .exp | .ln | .log | .log10
  | .cosh | .acos | .acosh | .sinh | .asin | .tan | .atanh | .csc | .csch | .cot | .coth | .cbrt | .atan2 | .sec => [callRule]

/-- 意味: 値を定めきっていない数の関数が、NULL でない引数に NULL を返さないとみなす根拠。 -/
def NumberFact.nonNullGrounds : NumberFact → List Ground
  | .greatest | .least => [engine]
  | .trunc | .cos | .sin | .asinh | .tanh | .atan | .sech | .ieeeDivide | .round | .roundMode _ | .sqrt | .pow | .exp | .ln | .log | .log10
  | .cosh | .acos | .acosh | .sinh | .asin | .tan | .atanh | .csc | .csch | .cot | .coth | .cbrt | .atan2 | .sec => [mathSource]

/-- 意味: 値を定めきっていない配列の関数が、NULL の引数に NULL を返すとみなす根拠。 -/
def ArrFact.strictGrounds : ArrFact → List Ground
  | .generateArray => [.states "array_functions"]
  | .cosineDistance | .euclideanDistance => [.states "mathematical_functions"]

/-- 意味: 値を定めきっていない配列の関数が、NULL でない引数に NULL を返さないとみなす根拠。 -/
def ArrFact.nonNullGrounds : ArrFact → List Ground
  | .generateArray => [.source "public/functions/generate_array.h"]
  | .cosineDistance | .euclideanDistance => [.source "public/functions/distance.cc"]

/-- 意味: 値を定めきっていない日付と時刻の関数が、NULL の引数に NULL を返すとみなす根拠。 -/
def TimeFact.strictGrounds (_ : TimeFact) : List Ground := [callRule]

/-- 意味: 値を定めきっていない日付と時刻の関数が、NULL でない引数に NULL を返さないとみなす根拠。 -/
def TimeFact.nonNullGrounds : TimeFact → List Ground
  | .parseDate | .parseDatetime | .parseTime | .parseTimestamp => [.source "public/functions/parse_date_time.cc"]
  | _ => [timeSource]

/-- 意味: 値を定めきっていない型変換が、NULL の引数に NULL を返すとみなす根拠。 -/
def CastFact.strictGrounds (_ : CastFact) : List Ground := [callRule, .source "public/cast.cc"]

/-- 意味: 値を定めきっていない型変換が、NULL でない引数に NULL を返さないとみなす根拠。 -/
def CastFact.nonNullGrounds (_ : CastFact) : List Ground := [.source "public/cast.cc"]

/-- 意味: JSON の関数が、NULL の引数に NULL を返すとみなす根拠。 -/
def JsonFact.strictGrounds : JsonFact → List Ground
  | .parseJson | .value _ | .query _ | .valueArray _ | .queryArray _ => [callRule]
  | .toBool | .toInt | .toFloat | .toText | .jsonType | .laxBool | .laxInt | .laxFloat | .laxText | .flatten => [.states "json_functions"]
  | .subscript => [.source "reference_impl/functions/json.cc"]
  | .toJson | .toJsonString | .array | .object | .set | .arrayAppend | .arrayInsert | .remove | .stripNulls | .keys => []

/-- The page says of TO_JSON_STRING only what a NULL gives.

意味: JSON の関数が、NULL でない引数に NULL を返さないとみなす根拠。 -/
def JsonFact.nonNullGrounds : JsonFact → List Ground
  | .toJson => [.source "public/functions/to_json.cc"]
  | .toJsonString => [.source "public/functions/json_format.cc"]
  | .parseJson => [.source "public/json_value.cc"]
  | .toBool | .toInt | .toFloat | .toText | .jsonType | .array | .object | .set | .arrayAppend | .arrayInsert | .remove | .stripNulls | .keys
  | .flatten => [jsonSource]
  | .value _ | .query _ | .valueArray _ | .queryArray _ | .subscript | .laxBool | .laxInt | .laxFloat | .laxText => []

/-- 意味: ほかの、値を定めきっていない関数が、NULL の引数に NULL を返すとみなす根拠。SESSION_USER には引数が無いので、内容の無い主張である。 -/
def OtherFact.strictGrounds : OtherFact → List Ground
  | .raise => []
  | .sessionUser | .host | .publicSuffix | .regDomain | .safeIpFromString => [callRule]
  | .ipFromString | .ipToString => [.states "net_functions"]
  | .compress | .decompressToBytes | .decompressToString => [callRule, .states "compression-functions"]
  -- of the two vectors only: of a NULL as the kind of distance the page says nothing, and the entry neither
  | .mlDistance => [.states "bigqueryml-syntax-distance"]

/-- 意味: ほかの、値を定めきっていない関数が、NULL でない引数に NULL を返さないとみなす根拠。`ERROR` は値を返さない。 -/
def OtherFact.nonNullGrounds : OtherFact → List Ground
  | .raise => [.states "debugging_functions"]
  | .sessionUser => [.states "security_functions"]
  | .ipFromString | .ipToString => [.source "public/functions/net.cc"]
  | .compress | .decompressToBytes | .decompressToString => [.source "public/functions/compression.cc"]
  -- "Returns NULL if either vector1 or vector2 is NULL"; the page does not say that nothing else gives NULL
  | .mlDistance => [.named "bigqueryml-syntax-distance",
      .seen "no NULL for vectors that are not NULL: an error for different lengths, a NULL element and an empty or a zero vector with COSINE; 0 for two empty vectors with EUCLIDEAN"]
  | .host | .publicSuffix | .regDomain | .safeIpFromString => []

/-- 意味: 引数の型ごとに分けた関数が、NULL の引数に NULL を返すとみなす根拠。 -/
def TypedKind.strictGrounds : TypedKind → List Ground
  | .castNested _ | .castInner _ => [callRule, .source "public/cast.cc"]
  | .date => [callRule]
  | .toJson | .toJsonString | .jsonArray | .jsonObject | .jsonSet | .jsonArrayAppend | .jsonArrayInsert | .format | .typeName | .castTo _
  | .contains | .groups _ | .raiseAs _ => []

/-- 意味: 引数の型ごとに分けた関数が、NULL でない引数に NULL を返さないとみなす根拠。 -/
def TypedKind.nonNullGrounds : TypedKind → List Ground
  | .toJson => JsonFact.toJson.nonNullGrounds
  | .toJsonString => JsonFact.toJsonString.nonNullGrounds
  | .jsonArray => JsonFact.array.nonNullGrounds
  | .jsonObject => JsonFact.object.nonNullGrounds
  | .jsonSet => JsonFact.set.nonNullGrounds
  | .jsonArrayAppend => JsonFact.arrayAppend.nonNullGrounds
  | .jsonArrayInsert => JsonFact.arrayInsert.nonNullGrounds
  | .format => TextFact.format.nonNullGrounds
  | .typeName => [.source "reference_impl/value_expr.cc"]
  | .castTo _ => [.source "public/functions/cast_date_time.cc", .source "public/functions/convert_string_with_format.cc"]
  | .castNested _ => [.source "public/cast.cc"]
  | .date => [timeSource]
  | .contains => [.states "string_functions"]
  | .raiseAs _ => OtherFact.raise.nonNullGrounds
  | .castInner _ | .groups _ => []

/-- "All GoogleSQL geography functions return NULL if any input argument is NULL." -/
def GeoFact.strictGrounds (_ : GeoFact) : List Ground := [.states "geography_functions"]

/-- 意味: 地理の関数が、NULL でない引数に NULL を返さないとみなす根拠。文書は、NULL を返すほかの場合を関数ごとに挙げている。実装は公開されていない。 -/
def GeoFact.nonNullGrounds : GeoFact → List Ground
  | .angle | .azimuth | .boundingBox | .closestPoint | .distance | .maxDistance | .hausdorffDistance | .hausdorffDWithin | .convexHull | .union
  | .makeLine | .makePolygon | .makePolygonOriented | .geoHash => []
  | _ => [.named "geography_functions"]

/-- 意味: 暗号の関数が、NULL の引数に NULL を返すとみなす根拠。 -/
def CryptFact.strictGrounds : CryptFact → List Ground
  | .encrypt | .sealEqual => [.states "aead_encryption_functions"]
  | .fpeEncrypt | .fpeDecrypt => [.states "fpe_functions"]
  | _ => []

/-- 意味: 暗号の関数が、NULL でない引数に NULL を返さないとみなす根拠。文書が、NULL を返す場合を挙げている関数だけにある。 -/
def CryptFact.nonNullGrounds : CryptFact → List Ground
  | .newKeyset | .encrypt | .sealEqual => [.named "aead_encryption_functions"]
  | .fpeEncrypt | .fpeDecrypt => [.named "fpe_functions"]
  | _ => []

/-- 意味: スケッチを読む関数が、NULL の引数に NULL を返すとみなす根拠。どの関数にも無い。 -/
def SketchFact.strictGrounds (_ : SketchFact) : List Ground := []

/-- 意味: スケッチを読む関数が、NULL でない引数に NULL を返さないとみなす根拠。 -/
def SketchFact.nonNullGrounds : SketchFact → List Ground
  | .hllExtract => [.states "hll_functions"]
  | _ => []

/-- 意味: 文書だけでは結果が決まらない引数が一部にある関数が、NULL の引数に NULL を返すとみなす根拠。 -/
def TwofoldFact.strictGrounds : TwofoldFact → List Ground
  | .rangeBucket _ => []
  | .slice _ | .dates _ | .dateOfParts | .datetimeOfParts | .timeOfParts | .intervalOver => [callRule]

/-- 意味: 文書だけでは結果が決まらない引数が一部にある関数が、NULL でない引数に NULL を返さないとみなす根拠。 -/
def TwofoldFact.nonNullGrounds : TwofoldFact → List Ground
  | .rangeBucket _ => []
  | .slice _ => [.source "common/builtin_function_array.cc"]
  | .dates _ => [.source "public/functions/generate_array.h"]
  | .dateOfParts | .datetimeOfParts | .timeOfParts => [timeSource]
  | .intervalOver => [.source "public/interval_value.cc"]

/-- 意味: 値を定めきっていない関数が、NULL の引数に NULL を返すとみなす根拠。空なら、根拠が無い。 -/
def BuiltinFn.strictGrounds : BuiltinFn → List Ground
  | .text f => f.strictGrounds
  | .number f => f.strictGrounds
  | .arr f => f.strictGrounds
  | .time f => f.strictGrounds
  | .cast f => f.strictGrounds
  | .json f => f.strictGrounds
  | .other f => f.strictGrounds
  | .typed f => f.kind.strictGrounds
  | .geo f => f.strictGrounds
  | .crypt f => f.strictGrounds
  | .sketch f => f.strictGrounds
  | .twofold f => f.strictGrounds

/-- 意味: 値を定めきっていない関数が、NULL でない引数に NULL を返さないとみなす根拠。空なら、根拠が無い。 -/
def BuiltinFn.nonNullGrounds : BuiltinFn → List Ground
  | .text f => f.nonNullGrounds
  | .number f => f.nonNullGrounds
  | .arr f => f.nonNullGrounds
  | .time f => f.nonNullGrounds
  | .cast f => f.nonNullGrounds
  | .json f => f.nonNullGrounds
  | .other f => f.nonNullGrounds
  | .typed f => f.kind.nonNullGrounds
  | .geo f => f.nonNullGrounds
  | .crypt f => f.nonNullGrounds
  | .sketch f => f.nonNullGrounds
  | .twofold f => f.nonNullGrounds

/-- **Without a ground nothing is said about NULL.**

題名: 根拠の無い組み込み関数については、NULL の引数の結果も、NULL でない引数の結果が NULL でないことも、述べていない -/
theorem BuiltinFn.nulls_grounded (f : BuiltinFn) :
    (f.strictGrounds = [] → f.entry.strict = false) ∧ (f.nonNullGrounds = [] → f.entry.nonNull = false) := by
  cases f with
  | typed f => obtain ⟨k, ts⟩ := f; cases k <;> exact ⟨by first | exact fun _ => rfl | exact nofun, by first | exact fun _ => rfl | exact nofun⟩
  | text f | number f | arr f | time f | cast f | json f | other f | geo f | crypt f | sketch f | twofold f =>
    cases f <;> exact ⟨by first | exact fun _ => rfl | exact nofun, by first | exact fun _ => rfl | exact nofun⟩

/-! ## Aggregate and window functions -/

/-- 意味: スケッチの集約関数を、失敗しうるとした行のほかでは失敗しないとみなす根拠。 -/
def Sketch.grounds : Sketch → List Ground
  | .hllInit | .hllMerge | .hllMergePartial => [.named "hll_functions"]
  | .kllInitInt | .kllInitFloat | .kllMergePartial | .kllMergeInt | .kllMergeFloat | .kllPointInt | .kllPointFloat => [.named "kll_functions"]

/-- 意味: 集約関数を、失敗しうるとした行のほかでは失敗しないとみなす根拠。 -/
def AggLib.grounds : AggLib → List Ground
  | .exactSum _ | .exactAvg _ | .openSum | .openAvg | .openAvgInterval => [.named "aggregate_functions", engine]
  | .countIf | .bits _ | .extreme _ _ | .concat | .join _ | .stat _ | .pairStat _ => [engine]
  -- the page names an error of APPROX_TOP_SUM alone, and does not say that the others have none, so for these it is no ground
  | .approxCount => [.seen "no rows, NULL, INT64, BOOL, BYTES, NaN and -inf, the largest BIGNUMERIC, the first and the last DATE and TIMESTAMP, texts of 1,000,000 characters"]
  | .approxQuantiles _ => [.seen "up to 100,000 quantiles, BOOL, NaN and -inf, the largest BIGNUMERIC, the first and the last TIMESTAMP"]
  | .approxTopCount _ => [.seen "up to 10,000 values, BOOL, NaN and -inf, the largest BIGNUMERIC, the first and the last TIMESTAMP"]
  | .approxTopSum _ _ => [.named "approximate_aggregate_functions"]
  | .sketch s => s.grounds

/-- 意味: 集計の呼び出しを、失敗しうるとした行のほかでは失敗しないとみなす根拠。外部の集約関数は、契約が決めるので、ここには書かない。 -/
def AggFn.grounds : AggFn → List Ground
  | .sum => [.named "aggregate_functions", engine]
  | .countStar | .count | .countDistinct | .min | .max | .anyValue | .arrayAgg | .arrayAggBy _ _ | .stringAgg _ _ _ => [engine]
  | .ext _ _ => []
  | .of _ a => a.grounds
  | .lib f => f.grounds

/-- 意味: 位置で決まる窓関数を、失敗しうるとした行のほかでは失敗しないとみなす根拠。 -/
def PosFn.grounds : PosFn → List Ground
  | .ntile => [.named "numbering_functions", engine]
  | .shift _ | .percentileCont _ _ | .percentileDisc _ => [.named "navigation_functions", engine]
  | .rowNumber | .rank | .denseRank | .percentRank | .cumeDist | .first _ | .last _ | .nth _ => [engine]
  | .fresh .rand | .fresh .writtenTimestamp | .fresh .writtenDate | .fresh .writtenDatetime | .fresh .writtenTime => [engine]
  | .fresh .zero => [engine]
  | .fresh .uuid => [.source "public/functions/uuid.cc"]

/-- 題名: 契約のある外部の関数のほかの集約関数には、失敗しないとみなす根拠が 1 つは書いてある -/
theorem AggFn.grounded : ∀ a : AggFn, a.external = false → a.grounds ≠ []
  | .ext _ _, h => nomatch h
  | .of _ a, h => a.grounded h
  | .lib f, _ => by cases f with
    | sketch s => cases s <;> exact List.cons_ne_nil _ _
    | _ => exact List.cons_ne_nil _ _
  | .sum, _ | .countStar, _ | .count, _ | .countDistinct, _ | .min, _ | .max, _ | .anyValue, _ | .arrayAgg, _ | .arrayAggBy _ _, _
  | .stringAgg _ _ _, _ => List.cons_ne_nil _ _

/-- 題名: 位置で決まる窓関数には、失敗しないとみなす根拠が 1 つは書いてある -/
theorem PosFn.grounded (f : PosFn) : f.grounds ≠ [] := by
  cases f with
  | fresh g => cases g <;> exact List.cons_ne_nil _ _
  | _ => exact List.cons_ne_nil _ _

end Flowtract.GoogleSql.Core
