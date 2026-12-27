import Flowtract.Words.Parts.Funcs
import Flowtract.Words.Functions
import Flowtract.GoogleSql.Tree.Sem

/-! # Flowtract.Words.Parts.Rest — words for functions of which the documentation leaves a corner open -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

namespace Flowtract.Words

reading_phrase rsTwofold (f : TwofoldFact) : "読み方が 1 つに決まらない{f}" := BuiltinFn.twofold f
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
reading_noun rsIntervalOver : "INTERVAL の整数での除算（/）"
  note "商がマイクロ秒の整数倍でないときは、マイクロ秒に切り捨てた値も、ナノ秒までの値も、ありうる結果とする。" := TwofoldFact.intervalOver
reading_phrase rsMonthsFrom (a b n : Int) (k i : Nat) : "日{a}から、{n}か月の{i}倍、その次の倍、と始まりの日から数えた日のうち、日{b}を越える前までの、多くて{k}個の並び" :=
  monthsFrom a b n k i
reading_phrase rsFirst (f : TwofoldFact) (vs : List Value) : "引数{vs}での{f}の、一つ目の読み方による結果" := f.first vs
reading_phrase rsOther (f : TwofoldFact) (vs : List Value) : "引数{vs}での{f}の、文書の別の読み方による結果（違いが無ければ値なし）" := f.other vs
reading_phrase rsStrict (f : TwofoldFact) : "{f}は、引数が NULL のとき、そのときに限って NULL を返すかどうか" := f.strict
reading_phrase rsTypes (f : TwofoldFact) : "{f}の引数の型の並び" := f.types
reading_phrase rsPresent (m : AggMods) (rows : List Row) : "行の並び{rows}のうち、修飾{m}の付いた集約関数の最初の引数が NULL でない行" := m.present rows
reading_phrase rsGiven (a : AggFn) (m : AggMods) (v : Value) (rows : List Row) : "集約関数{a}が、修飾{m}の下で、行の並び{rows}から受け取る行（{v}は、エンジンの選ぶ値）"
  note "HAVING の付いた ANY_VALUE は、値が NULL の行を、先に除いても、除かなくてもよい。ほかの関数は、すべての行を受け取る。" := a.given m v rows
reading_phrase rsReadFrom (f : Tree.Fn) (h : Option String) (k : Nat) (rows used : List (List Value)) :
    "行の並び{used}は、関数{f}（HAVING：{h}、引数の列の数：{k}）が、行の並び{rows}から受け取りうるもの" := Tree.ReadFrom f h k rows used
reading_phrase rsQuantiles (s : Sketch) : "{s}が、スケッチから分位の値を読む関数かどうか" := s.quantiles

end Flowtract.Words
