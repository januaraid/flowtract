import Flowtract.Words.Functions.Base
import Flowtract.Translate.Declare

/-! # Flowtract.Words.Parts.Funcs — words for the functions for geography, encryption and sketches, and others added later -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

reading_phrase famBuiltinGeo (f : GeoFact) : "地理データの{f}" := BuiltinFn.geo f
reading_phrase famBuiltinCrypt (f : CryptFact) : "暗号の{f}" := BuiltinFn.crypt f
reading_phrase famBuiltinSketch (f : SketchFact) : "スケッチの{f}" := BuiltinFn.sketch f
reading_noun famGeoFact : "値を定めきっていない地理データの関数" := GeoFact
reading_noun famCryptFact : "値を定めきっていない暗号の関数" := CryptFact
reading_noun famSketchFact : "値を定めきっていない、スケッチを読む関数" := SketchFact

reading_noun fnGeoCellIdFromPoint : "点を含む S2 のセルの番号（S2_CELLIDFROMPOINT）" := GeoFact.cellIdFromPoint
reading_noun fnGeoCoveringCellIds : "地理データを覆う S2 のセルの番号の配列（S2_COVERINGCELLIDS）" := GeoFact.coveringCellIds
reading_noun fnGeoAngle : "2 本の線のなす角（ST_ANGLE）" := GeoFact.angle
reading_noun fnGeoAzimuth : "真北から測った線の向き（ST_AZIMUTH）" := GeoFact.azimuth
reading_noun fnGeoArea : "面積（ST_AREA）" := GeoFact.area
reading_noun fnGeoLength : "線の長さの合計（ST_LENGTH）" := GeoFact.length
reading_noun fnGeoPerimeter : "多角形の周の長さ（ST_PERIMETER）" := GeoFact.perimeter
reading_noun fnGeoAsBinary : "地理データの WKB でのバイト列（ST_ASBINARY）" := GeoFact.asBinary
reading_noun fnGeoAsGeoJson : "地理データの GeoJSON での文字列（ST_ASGEOJSON）" := GeoFact.asGeoJson
reading_noun fnGeoAsText : "地理データの WKT での文字列（ST_ASTEXT）" := GeoFact.asText
reading_noun fnGeoBoundary : "地理データの境界（ST_BOUNDARY）" := GeoFact.boundary
reading_noun fnGeoBoundingBox : "地理データを囲む長方形（ST_BOUNDINGBOX）" := GeoFact.boundingBox
reading_noun fnGeoBuffer : "地理データから一定の距離までの範囲（ST_BUFFER）" := GeoFact.buffer
reading_noun fnGeoBufferWithTolerance : "地理データから一定の距離までの、誤差の上限を指定した範囲（ST_BUFFERWITHTOLERANCE）" := GeoFact.bufferWithTolerance
reading_noun fnGeoCentroid : "地理データの重心（ST_CENTROID）" := GeoFact.centroid
reading_noun fnGeoClosestPoint : "1 つ目の地理データの中で、2 つ目に最も近い点（ST_CLOSESTPOINT）" := GeoFact.closestPoint
reading_noun fnGeoContains : "1 つ目の地理データが 2 つ目を含むこと（ST_CONTAINS）" := GeoFact.contains
reading_noun fnGeoWithin : "1 つ目の地理データが 2 つ目に含まれること（ST_WITHIN）" := GeoFact.within
reading_noun fnGeoCovers : "1 つ目の地理データが 2 つ目を覆うこと（ST_COVERS）" := GeoFact.covers
reading_noun fnGeoCoveredBy : "1 つ目の地理データが 2 つ目に覆われること（ST_COVEREDBY）" := GeoFact.coveredBy
reading_noun fnGeoIntersects : "2 つの地理データに共通の点があること（ST_INTERSECTS）" := GeoFact.intersects
reading_noun fnGeoDisjoint : "2 つの地理データに共通の点が無いこと（ST_DISJOINT）" := GeoFact.disjoint
reading_noun fnGeoTouches : "2 つの地理データが境界だけで接すること（ST_TOUCHES）" := GeoFact.touches
reading_noun fnGeoSameShape : "2 つの地理データが同じ形を表すこと（ST_EQUALS）" := GeoFact.sameShape
reading_noun fnGeoDWithin : "2 つの地理データが指定した距離の内にあること（ST_DWITHIN）" := GeoFact.dWithin
reading_noun fnGeoDistance : "2 つの地理データの間の最短の距離（ST_DISTANCE）" := GeoFact.distance
reading_noun fnGeoMaxDistance : "2 つの地理データの頂点の間の最長の距離（ST_MAXDISTANCE）" := GeoFact.maxDistance
reading_noun fnGeoHausdorffDistance : "2 つの地理データのハウスドルフ距離（ST_HAUSDORFFDISTANCE）" := GeoFact.hausdorffDistance
reading_noun fnGeoHausdorffDWithin : "2 つの地理データのハウスドルフ距離が指定した値までであること（ST_HAUSDORFFDWITHIN）" := GeoFact.hausdorffDWithin
reading_noun fnGeoConvexHull : "地理データの凸包（ST_CONVEXHULL）" := GeoFact.convexHull
reading_noun fnGeoDifference : "1 つ目の地理データから 2 つ目を除いた部分（ST_DIFFERENCE）" := GeoFact.difference
reading_noun fnGeoIntersection : "2 つの地理データの共通部分（ST_INTERSECTION）" := GeoFact.intersection
reading_noun fnGeoUnion : "地理データを合わせたもの（ST_UNION）" := GeoFact.union
reading_noun fnGeoDimension : "地理データの次元（ST_DIMENSION）" := GeoFact.dimension
reading_noun fnGeoDump : "地理データを作る単純な形の配列（ST_DUMP）" := GeoFact.dump
reading_noun fnGeoGeometryType : "地理データの形の種類の名前（ST_GEOMETRYTYPE）" := GeoFact.geometryType
reading_noun fnGeoIsEmpty : "地理データが空であること（ST_ISEMPTY）" := GeoFact.isEmpty
reading_noun fnGeoIsClosed : "地理データが閉じていること（ST_ISCLOSED）" := GeoFact.isClosed
reading_noun fnGeoIsCollection : "地理データが 2 つ以上の形の集まりであること（ST_ISCOLLECTION）" := GeoFact.isCollection
reading_noun fnGeoIsRing : "地理データが輪であること（ST_ISRING）" := GeoFact.isRing
reading_noun fnGeoNumGeometries : "地理データを作る形の数（ST_NUMGEOMETRIES）" := GeoFact.numGeometries
reading_noun fnGeoNumPoints : "地理データの頂点の数（ST_NUMPOINTS）" := GeoFact.numPoints
reading_noun fnGeoStartPoint : "線の最初の点（ST_STARTPOINT）" := GeoFact.startPoint
reading_noun fnGeoEndPoint : "線の最後の点（ST_ENDPOINT）" := GeoFact.endPoint
reading_noun fnGeoPointN : "線の、指定した番号の点（ST_POINTN）" := GeoFact.pointN
reading_noun fnGeoExteriorRing : "多角形の外側の輪（ST_EXTERIORRING）" := GeoFact.exteriorRing
reading_noun fnGeoInteriorRings : "多角形の内側の輪の配列（ST_INTERIORRINGS）" := GeoFact.interiorRings
reading_noun fnGeoLineInterpolatePoint : "線の、指定した割合の位置の点（ST_LINEINTERPOLATEPOINT）" := GeoFact.lineInterpolatePoint
reading_noun fnGeoLineLocatePoint : "線の上で点に最も近い位置の、始点からの割合（ST_LINELOCATEPOINT）" := GeoFact.lineLocatePoint
reading_noun fnGeoLineSubstring : "線の、指定した割合の間の部分（ST_LINESUBSTRING）" := GeoFact.lineSubstring
reading_noun fnGeoMakeLine : "点と線をつないだ線（ST_MAKELINE）" := GeoFact.makeLine
reading_noun fnGeoMakePolygon : "輪から作った多角形（ST_MAKEPOLYGON）" := GeoFact.makePolygon
reading_noun fnGeoMakePolygonOriented : "輪の向きで内側を決めた多角形（ST_MAKEPOLYGONORIENTED）" := GeoFact.makePolygonOriented
reading_noun fnGeoGeogPoint : "経度と緯度から作った点（ST_GEOGPOINT）" := GeoFact.geogPoint
reading_noun fnGeoGeogFrom : "文字列かバイト列から読んだ地理データ（ST_GEOGFROM）" := GeoFact.geogFrom
reading_noun fnGeoGeogFromText : "WKT の文字列から読んだ地理データ（ST_GEOGFROMTEXT）" := GeoFact.geogFromText
reading_noun fnGeoGeogFromGeoJson : "GeoJSON の文字列から読んだ地理データ（ST_GEOGFROMGEOJSON）" := GeoFact.geogFromGeoJson
reading_noun fnGeoGeogFromWkb : "WKB から読んだ地理データ（ST_GEOGFROMWKB）" := GeoFact.geogFromWkb
reading_noun fnGeoGeoHash : "点の GeoHash（ST_GEOHASH）" := GeoFact.geoHash
reading_noun fnGeoGeogPointFromGeoHash : "GeoHash の示す範囲の中央の点（ST_GEOGPOINTFROMGEOHASH）" := GeoFact.geogPointFromGeoHash
reading_noun fnGeoX : "点の経度（ST_X）" := GeoFact.x
reading_noun fnGeoY : "点の緯度（ST_Y）" := GeoFact.y
reading_noun fnGeoIntersectsBox : "地理データが、経度と緯度で指定した長方形と交わること（ST_INTERSECTSBOX）" := GeoFact.intersectsBox
reading_noun fnGeoSimplify : "頂点を減らして簡単にした地理データ（ST_SIMPLIFY）" := GeoFact.simplify
reading_noun fnGeoSnapToGrid : "頂点を格子の点に寄せた地理データ（ST_SNAPTOGRID）" := GeoFact.snapToGrid

reading_noun fnCryptNewKeyset : "新しい鍵の入った鍵の束（KEYS.NEW_KEYSET）" := CryptFact.newKeyset
reading_noun fnCryptAddKey : "指定した鍵を加えた鍵の束（KEYS.ADD_KEY_FROM_RAW_BYTES）" := CryptFact.addKey
reading_noun fnCryptKeysetFromJson : "JSON の文字列から読んだ鍵の束（KEYS.KEYSET_FROM_JSON）" := CryptFact.keysetFromJson
reading_noun fnCryptKeysetToJson : "鍵の束を表す JSON の文字列（KEYS.KEYSET_TO_JSON）" := CryptFact.keysetToJson
reading_noun fnCryptKeysetLength : "鍵の束に入っている鍵の数（KEYS.KEYSET_LENGTH）" := CryptFact.keysetLength
reading_noun fnCryptRotateKeyset : "新しい鍵を主な鍵として加えた鍵の束（KEYS.ROTATE_KEYSET）" := CryptFact.rotateKeyset
reading_noun fnCryptNewWrappedKeyset : "Cloud KMS の鍵で包んだ、新しい鍵の束（KEYS.NEW_WRAPPED_KEYSET）" := CryptFact.newWrappedKeyset
reading_noun fnCryptRewrapKeyset : "別の Cloud KMS の鍵で包み直した鍵の束（KEYS.REWRAP_KEYSET）" := CryptFact.rewrapKeyset
reading_noun fnCryptRotateWrappedKeyset : "新しい鍵を加えて包み直した鍵の束（KEYS.ROTATE_WRAPPED_KEYSET）" := CryptFact.rotateWrappedKeyset
reading_noun fnCryptKeysetChain : "Cloud KMS の鍵で包んだ鍵の束の指定（KEYS.KEYSET_CHAIN）" := CryptFact.keysetChain
reading_noun fnCryptEncrypt : "AEAD で暗号にしたバイト列（AEAD.ENCRYPT）" := CryptFact.encrypt
reading_noun fnCryptDecryptString : "AEAD の暗号を解いた文字列（AEAD.DECRYPT_STRING）" := CryptFact.decryptString
reading_noun fnCryptDecryptBytes : "AEAD の暗号を解いたバイト列（AEAD.DECRYPT_BYTES）" := CryptFact.decryptBytes
reading_noun fnCryptSealEqual : "同じ値がいつも同じ暗号になる方式で暗号にしたバイト列（DETERMINISTIC_ENCRYPT）" := CryptFact.sealEqual
reading_noun fnCryptOpenEqualString : "同じ値がいつも同じ暗号になる方式の暗号を解いた文字列（DETERMINISTIC_DECRYPT_STRING）" := CryptFact.openEqualString
reading_noun fnCryptOpenEqualBytes : "同じ値がいつも同じ暗号になる方式の暗号を解いたバイト列（DETERMINISTIC_DECRYPT_BYTES）" := CryptFact.openEqualBytes
reading_noun fnCryptFpeEncrypt : "形を保つ方式で暗号にした数の並び（FPE_ENCRYPT）" := CryptFact.fpeEncrypt
reading_noun fnCryptFpeDecrypt : "形を保つ方式の暗号を解いた数の並び（FPE_DECRYPT）" := CryptFact.fpeDecrypt

reading_noun fnSketchHllExtract : "スケッチから求めた、異なる値の数の見積もり（HLL_COUNT.EXTRACT）" := SketchFact.hllExtract
reading_noun fnSketchKllExtractInt : "INT64 のスケッチから求めた分位の値の配列（KLL_QUANTILES.EXTRACT_INT64）" := SketchFact.kllExtractInt
reading_noun fnSketchKllExtractFloat : "FLOAT64 のスケッチから求めた分位の値の配列（KLL_QUANTILES.EXTRACT_FLOAT64）" := SketchFact.kllExtractFloat
reading_noun fnSketchKllExtractPointInt : "INT64 のスケッチから求めた 1 つの分位の値（KLL_QUANTILES.EXTRACT_POINT_INT64）" := SketchFact.kllExtractPointInt
reading_noun fnSketchKllExtractPointFloat : "FLOAT64 のスケッチから求めた 1 つの分位の値（KLL_QUANTILES.EXTRACT_POINT_FLOAT64）" := SketchFact.kllExtractPointFloat

/-! ## MAX_BY, CONTAINS_SUBSTR, REGEXP_EXTRACT_GROUPS -/

reading_phrase fnHoldsNull (d : Datum) : "値{d}の中に NULL の欄か要素があるかどうか" := TypedFact.holdsNull d
reading_phrase fnAnyHoldsNull (vs : List Value) : "値の並び{vs}か、その中に NULL があるかどうか" := TypedFact.anyHoldsNull vs
reading_phrase fnSearchable (t : SqlType) : "型{t}が、CONTAINS_SUBSTR で中を探せると文書にあるものかどうか" := TypedFact.searchable t
reading_phrase fnAllSearchable (fs : List (String × SqlType)) : "欄{fs}の型が、どれも CONTAINS_SUBSTR で中を探せるものかどうか" := TypedFact.allSearchable fs
reading_phrase fnKnownContains (vs : List Value) : "CONTAINS_SUBSTR の、引数{vs}での分かっている結果（分からなければ値なし）" := TypedFact.knownContains vs
reading_phrase fnContainsFact (vs : List Value) (d : Datum) : "CONTAINS_SUBSTR の引数{vs}と結果{d}について、文書から分かることが成り立つかどうか"
  note "結果が FALSE なら、探した値の中に NULL は無い。" := TypedFact.containsFact vs d
reading_phrase fnKnownGroups (k : Nat) (vs : List Value) : "括弧が{k}個の正規表現による REGEXP_EXTRACT_GROUPS の、引数{vs}での分かっている結果（分からなければ値なし）" := TypedFact.knownGroups k vs
reading_phrase fnGroupsFact (vs : List Value) (d : Datum) : "REGEXP_EXTRACT_GROUPS の引数{vs}と結果{d}について、文書から分かることが成り立つかどうか"
  note "結果の、NULL でない欄は、どれも、最初の引数の中に続いて現れる。" := TypedFact.groupsFact vs d
reading_phrase fnGroupsOf (a t : SqlType) : "型{t}が、型{a}の欄だけの、欄が 1 つ以上ある STRUCT であるかどうか" := TypedFact.groupsOf a t
reading_phrase fnGroupCount (t : SqlType) : "型{t}の STRUCT の欄の数" := TypedFact.groupCount t
reading_noun fnTypedNames : "引数の型だけで意味が決まる関数の名前の一覧" := Tree.typedNames
reading_noun fnAnyValueName : "ANY_VALUE の解析器での名前" := Tree.anyValueName
reading_noun fnMaxByName : "MAX_BY の解析器での名前" := Tree.maxByName
reading_noun fnMinByName : "MIN_BY の解析器での名前" := Tree.minByName
reading_phrase fnByKind (n : String) : "名前{n}の関数に当たる ANY_VALUE の HAVING の種類（MAX_BY なら MAX、MIN_BY なら MIN、ほかは値なし）" := Tree.byKind n
reading_phrase fnByRead (f : Tree.Fn) (es : List Tree.Expr) (h : Option (String × Tree.Expr)) :
    "集約関数{f}、引数{es}、HAVING{h}の呼び出しの、MAX_BY と MIN_BY を ANY_VALUE の HAVING に直した形" := Tree.Agg.byRead f es h
reading_phrase fnByWritten (f : Tree.Fn) (es : List Tree.Expr) (h : Option (String × Tree.Expr)) :
    "集約関数{f}、引数{es}、HAVING{h}の呼び出しの、もとが MAX_BY か MIN_BY であれば元に戻した形" := Tree.Agg.byWritten f es h
reading_phrase fnSignatureWritten (s : Tree.Signature) : "シグネチャ{s}の、SQL に書く引数の型の並び" := s.written
reading_phrase fnOwnFunctions (s : String) : "文{s}を解析する要求に載せる、解析器の知らない BigQuery の関数の宣言の一覧" := Translate.ownFunctions s

end Flowtract.Words
