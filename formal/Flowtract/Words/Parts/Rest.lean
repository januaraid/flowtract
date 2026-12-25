import Flowtract.Words.Parts.Funcs
import Flowtract.Words.Functions

/-! # Flowtract.Words.Parts.Rest — words for functions of which the documentation leaves a corner open -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

namespace Flowtract.Words

reading_phrase rsTwofold (f : TwofoldFact) : "{f}" := BuiltinFn.twofold f
reading_noun rsTwofoldFact : "文書だけでは結果が決まらない引数が一部にある関数" := TwofoldFact
reading_phrase rsSlice (t : SqlType) : "要素の型が{t}の配列の、位置の範囲で決まる一部（ARRAY_SLICE）"
  note "始まりも終わりも配列の先頭より前にあるときは、空の配列も、先頭の要素だけの配列も、ありうる結果とする。" := TwofoldFact.slice t
reading_phrase rsDates (p : TimePart) : "{p}おきの日付の配列（GENERATE_DATE_ARRAY）"
  note "日付を、すぐ前の日付から数えた配列と、始まりの日付から数えた配列の、どちらもありうる結果とする。2 つが違うのは、29 日以降から始まるときである。" := TwofoldFact.dates p
reading_noun rsDateParts : "年、月、日から作る日付（DATE）" note "32 ビットに収まらない数では、下位の 32 ビットから作った日付も、エラーも、ありうる結果とする。" := TwofoldFact.dateOfParts
reading_noun rsDatetimeParts : "年、月、日、時、分、秒から作る日時（DATETIME）"
  note "32 ビットに収まらない数や、60 秒では、作った日時も、エラーも、ありうる結果とする。" := TwofoldFact.datetimeOfParts
reading_noun rsTimeParts : "時、分、秒から作る時刻（TIME）"
  note "32 ビットに収まらない数や、60 秒では、作った時刻も、エラーも、ありうる結果とする。" := TwofoldFact.timeOfParts
reading_phrase rsBucket (t : SqlType) : "型{t}の値が入る区間の番号（RANGE_BUCKET）"
  note "値が NULL か NaN で、配列が昇順に並んでいないときの結果は、決めない。" := TwofoldFact.rangeBucket t
reading_phrase rsMonthsFrom (a b n : Int) (k i : Nat) : "日{a}から、{n}か月の{i}倍、その次の倍、と始まりの日から数えた日のうち、日{b}を越える前までの、多くて{k}個の並び" :=
  monthsFrom a b n k i
reading_phrase rsFirst (f : TwofoldFact) (vs : List Value) : "引数{vs}での{f}の、一つ目の読み方による結果" := f.first vs
reading_phrase rsOther (f : TwofoldFact) (vs : List Value) : "引数{vs}での{f}の、文書の別の読み方による結果（違いが無ければ値なし）" := f.other vs
reading_phrase rsStrict (f : TwofoldFact) : "{f}は、引数が NULL のとき、そのときに限って NULL を返すかどうか" := f.strict
reading_phrase rsTypes (f : TwofoldFact) : "{f}の引数の型の並び" := f.types

end Flowtract.Words
