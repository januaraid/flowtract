import Flowtract.GoogleSql.Tree.Names.Op
import Flowtract.GoogleSql.Tree.Syntax

/-! # Flowtract.GoogleSql.Tree.Names.Geo — names of the functions for geography, encryption and sketches -/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 地理データの関数の表。`ST_NPOINTS` は、解析器が `st_numpoints` と書く。 -/
def geoOps : List ((String × List Int) × Op) :=
  (
   [("s2_cellidfrompoint", .cellIdFromPoint), ("s2_coveringcellids", .coveringCellIds), ("st_angle", .angle), ("st_azimuth", .azimuth),
    ("st_area", .area), ("st_length", .length), ("st_perimeter", .perimeter), ("st_asbinary", .asBinary), ("st_asgeojson", .asGeoJson),
    ("st_astext", .asText), ("st_boundary", .boundary), ("st_boundingbox", .boundingBox), ("st_buffer", .buffer),
    ("st_bufferwithtolerance", .bufferWithTolerance), ("st_centroid", .centroid), ("st_closestpoint", .closestPoint), ("st_contains", .contains),
    ("st_within", .within), ("st_covers", .covers), ("st_coveredby", .coveredBy), ("st_intersects", .intersects), ("st_disjoint", .disjoint),
    ("st_touches", .touches), ("st_equals", .sameShape), ("st_dwithin", .dWithin), ("st_distance", .distance), ("st_maxdistance", .maxDistance),
    ("st_hausdorffdistance", .hausdorffDistance), ("st_hausdorffdwithin", .hausdorffDWithin), ("st_convexhull", .convexHull),
    ("st_difference", .difference), ("st_intersection", .intersection), ("st_union", .union), ("st_dimension", .dimension), ("st_dump", .dump),
    ("st_geometrytype", .geometryType), ("st_isempty", .isEmpty), ("st_isclosed", .isClosed), ("st_iscollection", .isCollection),
    ("st_isring", .isRing), ("st_numgeometries", .numGeometries), ("st_numpoints", .numPoints), ("st_startpoint", .startPoint),
    ("st_endpoint", .endPoint), ("st_pointn", .pointN), ("st_exteriorring", .exteriorRing), ("st_interiorrings", .interiorRings),
    ("st_lineinterpolatepoint", .lineInterpolatePoint), ("st_linelocatepoint", .lineLocatePoint), ("st_linesubstring", .lineSubstring),
    ("st_makeline", .makeLine), ("st_makepolygon", .makePolygon), ("st_makepolygonoriented", .makePolygonOriented), ("st_geogpoint", .geogPoint),
    ("st_geogfrom", .geogFrom), ("st_geogfromtext", .geogFromText), ("st_geogfromgeojson", .geogFromGeoJson), ("st_geogfromwkb", .geogFromWkb),
    ("st_geohash", .geoHash), ("st_geogpointfromgeohash", .geogPointFromGeoHash), ("st_x", .x), ("st_y", .y), ("st_intersectsbox", .intersectsBox),
    ("st_simplify", .simplify), ("st_snaptogrid", .snapToGrid)] : List (String × Core.GeoFact)).map
    fun (n, f) => (("GoogleSQL:" ++ n, []), .fn (.builtin (.geo f)))

/-- 意味: 鍵の束と暗号の関数の表。 -/
def cryptOps : List ((String × List Int) × Op) :=
  (
   [("keys.new_keyset", .newKeyset), ("keys.add_key_from_raw_bytes", .addKey), ("keys.keyset_from_json", .keysetFromJson),
    ("keys.keyset_to_json", .keysetToJson), ("keys.keyset_length", .keysetLength), ("keys.rotate_keyset", .rotateKeyset),
    ("keys.new_wrapped_keyset", .newWrappedKeyset), ("keys.rewrap_keyset", .rewrapKeyset), ("keys.rotate_wrapped_keyset", .rotateWrappedKeyset),
    ("keys.keyset_chain", .keysetChain), ("aead.encrypt", .encrypt), ("aead.decrypt_string", .decryptString), ("aead.decrypt_bytes", .decryptBytes),
    ("deterministic_encrypt", .sealEqual), ("deterministic_decrypt_string", .openEqualString), ("deterministic_decrypt_bytes", .openEqualBytes),
    ("fpe_encrypt", .fpeEncrypt), ("fpe_decrypt", .fpeDecrypt)] : List (String × Core.CryptFact)).map
    fun (n, f) => (("GoogleSQL:" ++ n, []), .fn (.builtin (.crypt f)))

/-- 意味: スケッチを 1 つ読む関数の表。 -/
def sketchOps : List ((String × List Int) × Op) :=
  (
   [("hll_count.extract", .hllExtract), ("kll_quantiles.extract_int64", .kllExtractInt), ("kll_quantiles.extract_float64", .kllExtractFloat),
    ("kll_quantiles.extract_point_int64", .kllExtractPointInt), ("kll_quantiles.extract_point_float64", .kllExtractPointFloat)] : List (String × Core.SketchFact)).map
    fun (n, f) => (("GoogleSQL:" ++ n, []), .fn (.builtin (.sketch f)))

/-- 意味: 評価のたびに違う値になりうる関数の、解析器での名前。読み取りが、評価のたびに新しい文字列（`GENERATE_UUID()`）を、最後の引数として付け加える。 -/
def drawnNames : List String :=
  ["GoogleSQL:st_closestpoint",
   "GoogleSQL:st_linelocatepoint",
   "GoogleSQL:keys.new_keyset",
   "GoogleSQL:keys.add_key_from_raw_bytes",
   "GoogleSQL:keys.rotate_keyset",
   "GoogleSQL:keys.new_wrapped_keyset",
   "GoogleSQL:keys.rewrap_keyset",
   "GoogleSQL:keys.rotate_wrapped_keyset",
   "GoogleSQL:aead.encrypt"]

end Flowtract.GoogleSql.Tree
