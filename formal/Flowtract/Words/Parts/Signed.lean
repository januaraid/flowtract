import Flowtract.Words.Parts.TreeParts
import Flowtract.GoogleSql.Tree.SignedMean

namespace Flowtract.Words

open Flowtract.GoogleSql
open Flowtract.GoogleSql.Core (SqlType Datum Value)

/-! ## The sign of a zero in TO_JSON_STRING -/

reading_phrase sgHoldsFloat (t : SqlType) : "型{t}が FLOAT64 か、FLOAT64 を中に含むかどうか" := SqlType.holdsFloat t
reading_phrase sgAnyHoldsFloat (fs : List (String × SqlType)) : "欄{fs}のどれかの型が、FLOAT64 か、FLOAT64 を中に含むかどうか" := SqlType.anyHoldsFloat fs
reading_phrase sgDatumUnsigned (d : Datum) : "{d}の中の FLOAT64 の -0 をどれも 0 にした値" := Datum.unsigned d
reading_phrase sgDatumAllUnsigned (ds : List (Option Datum)) : "{ds}の中の FLOAT64 の -0 をどれも 0 にした並び" := Datum.allUnsigned ds
reading_phrase sgValueUnsigned (v : Value) : "{v}の中の FLOAT64 の -0 をどれも 0 にした値" note "NULL は NULL のまま。" := Value.unsigned v
reading_phrase sgValueUnsignedFn : "値の中の FLOAT64 の -0 をどれも 0 にする関数" := Value.unsigned
reading_phrase sgMinusZero : "FLOAT64 の -0" note "SQL では 0 と等しいが、別の値で、文字列にすると違うことがある。" := Core.minusZero
reading_phrase sgSignedName : "TO_JSON_STRING の引数に Flowtract が付け加える関数の名前" note "SQL の文には現れない。" := Tree.signedName
reading_phrase sgZeroName : "0 か -0 を返す、Flowtract が付け加える関数の名前" note "SQL の文には現れない。" := Tree.zeroName
reading_phrase sgAbsName : "ABS の、解析器での名前" := Tree.absName
reading_phrase sgPlusName : "足し算の、解析器での名前" := Tree.plusName
reading_phrase sgJsonName : "TO_JSON_STRING の、解析器での名前" := Tree.jsonStringName
reading_phrase sgSignless (e : Tree.Expr) : "式{e}の形だけから、値が FLOAT64 の -0 を含まないと分かるかどうか"
  note "-0 でない定数、INT64・NUMERIC・BIGNUMERIC から FLOAT64 への型変換、ABS、0.0 との足し算。" := Tree.Expr.signless e
reading_phrase sgSigned (e : Tree.Expr) : "式{e}の値か、その中の FLOAT64 の -0 をどれも 0 にした値かの、どちらかになる式" := Tree.signed e
reading_phrase sgIsSigned (e : Tree.Expr) : "{e}が、-0 を 0 にするかもしれない関数の呼び出しかどうか" := Tree.Expr.isSigned e
reading_phrase sgJsonArgument (e : Tree.Expr) : "TO_JSON_STRING の引数{e}を、-0 が 0 になりうるように書き換えた式"
  note "型に FLOAT64 が無いか、値が -0 にならないと分かる式は、そのまま。" := Tree.jsonArgument e
reading_phrase sgJsonWritten (e : Tree.Expr) : "TO_JSON_STRING の引数として書き換えた式{e}の、もとの式" := Tree.jsonWritten e
reading_phrase sgHeldBack (hs : List Tree.Hoist) (other : String) : "条件より先に行う計算{hs}のために条件を断るときの、理由と、代わりに書けるもの（ふつうの理由：{other}）" := Tree.heldBack hs other

end Flowtract.Words
