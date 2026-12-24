import Flowtract.Words.Functions.Base

/-! # Flowtract.Words.Functions.Arr — words for the functions of `Core.Lib.Arr` and `Core.Builtin.Arr` -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

reading_noun fnArrayReverse : "配列の逆順（ARRAY_REVERSE）" := ArrFn.reverse
reading_noun fnArrayMake : "要素を並べた配列" := ArrFn.make
reading_noun fnArrayConcat : "配列の連結（ARRAY_CONCAT）" := ArrFn.concat
reading_noun fnArrayToString : "要素をつないだ文字列（ARRAY_TO_STRING）" := ArrFn.toString
reading_noun fnArraySlice : "配列の一部（ARRAY_SLICE）" := ArrFn.slice
reading_noun fnArrayFirst : "最初の要素（ARRAY_FIRST）" := ArrFn.first
reading_noun fnArrayLast : "最後の要素（ARRAY_LAST）" := ArrFn.last
reading_noun fnArrayOrdinal : "1 から数えた位置の要素（ORDINAL）" := ArrFn.ordinal
reading_noun fnArrayInArray : "配列に含まれるかどうか（IN UNNEST）" := ArrFn.inArray
reading_noun fnArrayGenerateArray : "数の並び（GENERATE_ARRAY）" := ArrFact.generateArray
reading_noun fnArrayCosineDistance : "コサイン距離（COSINE_DISTANCE）" := ArrFact.cosineDistance
reading_noun fnArrayEuclideanDistance : "ユークリッド距離（EUCLIDEAN_DISTANCE）" := ArrFact.euclideanDistance

end Flowtract.Words
