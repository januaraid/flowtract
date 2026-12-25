import Flowtract.Words.Functions.Base

/-! # Flowtract.Words.Functions.Json — words for the functions on JSON -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

reading_noun fnToJson : "JSON への変換（TO_JSON）" := JsonFact.toJson
reading_noun fnToJsonString : "JSON の文字列への変換（TO_JSON_STRING）" := JsonFact.toJsonString
reading_noun fnParseJson : "文字列から JSON への変換（PARSE_JSON）" := JsonFact.parseJson
reading_phrase fnJsonValue (b : Bool) : "JSON の中の単独の値の取り出し（JSON_VALUE、旧形式の JSON_EXTRACT_SCALAR は真：{b}）" := JsonFact.value b
reading_phrase fnJsonQuery (b : Bool) : "JSON の一部の取り出し（JSON_QUERY、旧形式の JSON_EXTRACT は真：{b}）" := JsonFact.query b
reading_phrase fnJsonValueArray (b : Bool) : "JSON の配列の文字列の配列としての取り出し（JSON_VALUE_ARRAY、旧形式の JSON_EXTRACT_STRING_ARRAY は真：{b}）" := JsonFact.valueArray b
reading_phrase fnJsonQueryArray (b : Bool) : "JSON の配列の要素の取り出し（JSON_QUERY_ARRAY、旧形式の JSON_EXTRACT_ARRAY は真：{b}）" := JsonFact.queryArray b
reading_noun fnJsonSubscript : "JSON の、名前か番号で指した部分" := JsonFact.subscript
reading_noun fnJsonType : "JSON の値の種類の名前（JSON_TYPE）" := JsonFact.jsonType
reading_noun fnJsonToBool : "JSON から BOOL への変換（BOOL）" := JsonFact.toBool
reading_noun fnJsonToInt : "JSON から INT64 への変換（INT64）" := JsonFact.toInt
reading_noun fnJsonToFloat : "JSON から FLOAT64 への変換（FLOAT64）" := JsonFact.toFloat
reading_noun fnJsonToText : "JSON、日付、時刻から文字列への変換（STRING）" := JsonFact.toText
reading_noun fnLaxBool : "JSON から BOOL への緩い変換（LAX_BOOL）" := JsonFact.laxBool
reading_noun fnLaxInt : "JSON から INT64 への緩い変換（LAX_INT64）" := JsonFact.laxInt
reading_noun fnLaxFloat : "JSON から FLOAT64 への緩い変換（LAX_FLOAT64）" := JsonFact.laxFloat
reading_noun fnLaxText : "JSON から STRING への緩い変換（LAX_STRING）" := JsonFact.laxText
reading_noun fnJsonArray : "値を並べた JSON の配列（JSON_ARRAY）" := JsonFact.array
reading_noun fnJsonObject : "名前と値から作る JSON のオブジェクト（JSON_OBJECT）" := JsonFact.object
reading_noun fnJsonSet : "JSON の一部の置き換え（JSON_SET）" := JsonFact.set
reading_noun fnJsonArrayAppend : "JSON の配列の末尾への追加（JSON_ARRAY_APPEND）" := JsonFact.arrayAppend
reading_noun fnJsonArrayInsert : "JSON の配列への挿入（JSON_ARRAY_INSERT）" := JsonFact.arrayInsert
reading_noun fnJsonRemove : "JSON の一部の取り除き（JSON_REMOVE）" := JsonFact.remove
reading_noun fnJsonStripNulls : "JSON からの null の取り除き（JSON_STRIP_NULLS）" := JsonFact.stripNulls
reading_noun fnJsonKeys : "JSON に現れる名前の一覧（JSON_KEYS）" := JsonFact.keys
reading_noun fnJsonFlatten : "入れ子の JSON の配列を平らにした配列（JSON_FLATTEN）" := JsonFact.flatten

end Flowtract.Words
