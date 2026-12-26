import Flowtract.Words.Functions.Base

/-! # Flowtract.Words.Functions.Nested — words for the casts inside STRUCT and ARRAY and for the functions chosen by the types of their
arguments -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

reading_phrase famLibNested (f : NestedFn) : "型の{f}" := LibFn.nested f
reading_phrase famBuiltinTyped (f : TypedFact) : "引数の型で決まる{f}" := BuiltinFn.typed f
reading_noun famNestedFn : "配列や STRUCT の中の変換と、長さや桁数の制限" := NestedFn
reading_noun famTypedFact : "引数の型で決まる関数" := TypedFact
reading_noun famTypedKind : "引数の型で決まる関数の種類" := TypedKind
reading_noun famConv : "欄や要素ごとの変換" := Conv
reading_noun famTypeLimit : "型の引数による制限" := TypeLimit

reading_phrase fnNestedConvert (c : Conv) : "変換（{c}）" := NestedFn.convert c
reading_phrase fnNestedLimit (l : TypeLimit) : "制限（{l}）" := NestedFn.limit l
reading_noun fnConvKeep : "値を変えない" := Conv.keep
reading_noun fnConvToFloat : "INT64 から FLOAT64 への変換" := Conv.toFloat
reading_phrase fnConvBy (f : CastFn) : "値ごとに{f}" := Conv.by f
reading_phrase fnConvElems (c : Conv) : "配列の要素ごとに{c}" := Conv.elems c
reading_phrase fnConvStruct (c : Conv) : "STRUCT の欄を先頭から順に{c}" := Conv.struct c
reading_noun fnConvEmpty : "残りの欄は無い" := Conv.empty
reading_phrase fnConvField (n : String) (c r : Conv) : "名前{n}の欄へ{c}、続けて{r}" := Conv.field n c r
reading_phrase fnConvLimited (l : TypeLimit) (e : Bool) (n k : Nat) : "{l}を{n}、小数点以下の桁数を{k}とする制限（偶数の側への丸め：{e}）" := Conv.limited l e n k
reading_phrase fnConvNeeded (n : String) (c r : Conv) : "名前{n}の、NULL を受け付けない欄へ{c}、続けて{r}" := Conv.needed n c r
reading_phrase fnConvFull (c : Conv) : "NULL の要素を受け付けない配列の、要素ごとに{c}" := Conv.full c
reading_noun fnLimitChars : "STRING の文字数の上限" := TypeLimit.chars
reading_noun fnLimitOctets : "BYTES のバイト数の上限" := TypeLimit.octets
reading_phrase fnLimitDigits (b : Bool) : "NUMERIC の全体の桁数と小数点以下の桁数（BIGNUMERIC であるか：{b}）" := TypeLimit.digits b

reading_phrase fnTypedMk (k : TypedKind) (ts : List SqlType) : "引数の型が{ts}の{k}" := TypedFact.mk k ts
reading_noun fnTypedToJson : "JSON への変換（TO_JSON）" := TypedKind.toJson
reading_noun fnTypedToJsonString : "JSON の文字列への変換（TO_JSON_STRING）" := TypedKind.toJsonString
reading_noun fnTypedJsonArray : "値を並べた JSON の配列（JSON_ARRAY）" := TypedKind.jsonArray
reading_noun fnTypedJsonObject : "名前と値から作る JSON のオブジェクト（JSON_OBJECT）" := TypedKind.jsonObject
reading_noun fnTypedFormat : "書式による文字列（FORMAT）" := TypedKind.format
reading_noun fnTypedTypeName : "型の名前（TYPEOF）" := TypedKind.typeName
reading_phrase fnTypedRaiseAs (t : SqlType) : "{t}の場所に書かれた、必ずエラーになる関数（ERROR）" := TypedKind.raiseAs t
reading_phrase fnTypedCastTo (t : SqlType) : "書式を指定した{t}への変換" := TypedKind.castTo t
reading_noun fnTypedDate : "文字列や日付から作る日付（DATE）" := TypedKind.date
reading_noun fnTypedJsonSet : "場所の値を置き換えた JSON（JSON_SET）" := TypedKind.jsonSet
reading_noun fnTypedJsonArrayAppend : "配列の終わりに値を足した JSON（JSON_ARRAY_APPEND）" := TypedKind.jsonArrayAppend
reading_noun fnTypedJsonArrayInsert : "配列の途中に値を入れた JSON（JSON_ARRAY_INSERT）" := TypedKind.jsonArrayInsert
reading_noun fnTypedContains : "値の中に文字列が現れるかどうか（CONTAINS_SUBSTR）" := TypedKind.contains
reading_phrase fnTypedGroups (t : SqlType) : "正規表現の括弧ごとの一致を並べた{t}（REGEXP_EXTRACT_GROUPS）" := TypedKind.groups t
reading_phrase fnTypedCastNested (t : SqlType) : "一部の値だけを定めた変換を欄に含む{t}への変換" := TypedKind.castNested t
reading_phrase fnTypedCastInner (t : SqlType) : "失敗を NULL にする、{t}への変換（SAFE_CAST）" := TypedKind.castInner t

end Flowtract.Words
