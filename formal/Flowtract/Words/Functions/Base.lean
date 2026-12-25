import Flowtract.Reading.Ja
import Flowtract.GoogleSql.Core.Fn

/-! # Flowtract.Words.Functions.Base — words for the functions of the families (`Core.Lib`, `Core.Builtin`) -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

/-! ## What the families share -/

reading_phrase famLibText (f : TextFn) : "文字列の{f}" := LibFn.text f
reading_phrase famLibTime (f : TimeFn) : "日付と時刻の{f}" := LibFn.time f
reading_phrase famLibNumber (f : NumberFn) : "数の{f}" := LibFn.number f
reading_phrase famLibArr (f : ArrFn) : "配列の{f}" := LibFn.arr f
reading_phrase famLibCast (f : CastFn) : "型を変える{f}" := LibFn.cast f
reading_phrase famLibInterval (f : IntervalFn) : "INTERVAL の{f}" := LibFn.interval f
reading_phrase famLibRange (f : RangeFn) : "RANGE の{f}" := LibFn.range f
reading_phrase famBuiltinTime (f : TimeFact) : "日付と時刻の{f}" := BuiltinFn.time f
reading_phrase famBuiltinText (f : TextFact) : "文字列の{f}" := BuiltinFn.text f
reading_phrase famBuiltinNumber (f : NumberFact) : "数の{f}" := BuiltinFn.number f
reading_phrase famBuiltinArr (f : ArrFact) : "配列の{f}" := BuiltinFn.arr f
reading_phrase famBuiltinCast (f : CastFact) : "型を変える{f}" := BuiltinFn.cast f
reading_phrase famLibOther (f : OtherFn) : "そのほかの{f}" := LibFn.other f
reading_phrase famBuiltinJson (f : JsonFact) : "JSON の{f}" := BuiltinFn.json f
reading_phrase famBuiltinOther (f : OtherFact) : "そのほかの{f}" := BuiltinFn.other f
reading_noun famOtherFn : "そのほかの関数" := OtherFn
reading_noun famJsonFact : "値を定めきっていない JSON の関数" := JsonFact
reading_noun famOtherFact : "値を定めきっていない、そのほかの関数" := OtherFact
reading_noun famTextFn : "文字列の関数" := TextFn
reading_noun famTimeFn : "日付と時刻の関数" := TimeFn
reading_noun famIntervalFn : "INTERVAL の関数" := IntervalFn
reading_noun famRangeFn : "RANGE の関数" := RangeFn
reading_noun famTimeFact : "値を定めきっていない日付と時刻の関数" := TimeFact
reading_noun famNumberFn : "数の関数" := NumberFn
reading_noun famArrFn : "配列の関数" := ArrFn
reading_noun famCastFn : "型の変換" := CastFn
reading_noun famTextFact : "値を定めきっていない文字列の関数" := TextFact
reading_noun famNumberFact : "値を定めきっていない数の関数" := NumberFact
reading_noun famArrFact : "値を定めきっていない配列の関数" := ArrFact
reading_noun famCastFact : "結果を定めきっていない型の変換" := CastFact

end Flowtract.Words
