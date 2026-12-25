import Flowtract.GoogleSql.Core.Builtin.Says

/-!
# Flowtract.GoogleSql.Core.Builtin.Geo — geography functions

Source: the page "Geography functions" of the documentation. No value is known: a shape is moved by snapping and by the conversion between planar and
spherical edges, and the page gives no algorithm. "All GoogleSQL geography functions return NULL if any input argument is NULL." Where the page
names another case that gives NULL, or leaves a case open (an empty geography), the result may be NULL. The page lists errors for some functions and is silent
for the others, so all may fail; only `ST_GEOGPOINT` states for which arguments it does.

`ST_LINELOCATEPOINT` and `ST_CLOSESTPOINT` choose between equally near points, and for the first the page says that the choice is not
guaranteed. They take one more argument here, a text that is a new one at every evaluation (`Tree.drawnNames`), so that nothing says that they
choose the same point again.

Relations between different functions (`ST_DISJOINT` is the negation of `ST_INTERSECTS`, `ST_COVEREDBY(a, b)` is `ST_COVERS(b, a)`) are not stated:
a proof cannot use them. The page says that `S2_COVERINGCELLIDS` gives at most `max_cells` cells; the S2 library gives more where `min_level` asks for
it, so this is not used.
-/

namespace Flowtract.GoogleSql.Core

open Says (notNeg upToOne intIn charsUpTo full)

/-- 意味: `ST_GEOMETRYTYPE` の値として文書にある名前であること。 -/
def shapeName : Datum → Bool
  | .str s => decide (s ∈ ["ST_Point", "ST_MultiPoint", "ST_LineString", "ST_MultiLineString", "ST_Polygon", "ST_MultiPolygon",
      "ST_GeometryCollection"])
  | _ => false

/-- "Latitudes must be in the range [-90, 90]. Latitudes outside this range will result in an error." A longitude is taken modulo 360; for one that
is not finite the page says nothing.

意味: `ST_GEOGPOINT(経度, 緯度)` が失敗しうること。緯度が −90 以上 90 以下で、経度が有限なら、失敗しない。 -/
def offGlobe : List Value → Bool
  | [some (.float x), some (.float y)] => x.isNaN || x.isInf || !((Float.Model.ofInt (-90)).le y && y.le (.ofInt 90))
  | _ => true

/-- 意味: 地理データの関数。値は定めていない。 -/
inductive GeoFact where
  | cellIdFromPoint | coveringCellIds | angle | azimuth | area | length | perimeter | asBinary | asGeoJson | asText | boundary | boundingBox | buffer
  | bufferWithTolerance | centroid | closestPoint | contains | within | covers | coveredBy | intersects | disjoint | touches | sameShape | dWithin
  | distance | maxDistance | hausdorffDistance | hausdorffDWithin | convexHull | difference | intersection | union | dimension | dump | geometryType
  | isEmpty | isClosed | isCollection | isRing | numGeometries | numPoints | startPoint | endPoint | pointN | exteriorRing | interiorRings
  | lineInterpolatePoint | lineLocatePoint | lineSubstring | makeLine | makePolygon | makePolygonOriented | geogPoint | geogFrom | geogFromText
  | geogFromGeoJson | geogFromWkb | geoHash | geogPointFromGeoHash | x | y | intersectsBox | simplify | snapToGrid
  deriving DecidableEq, Repr

namespace GeoFact

/-- 意味: 関数ごとの、分かっていること。 -/
def facts : GeoFact → Says
  | .cellIdFromPoint => .of "S2_CELLIDFROMPOINT" [[.geography, .int64]] .int64
  | .coveringCellIds => { Says.of "S2_COVERINGCELLIDS" [] (.array .int64) with long := [.geography, .int64, .int64, .int64, .float64], fact := full }
  | .angle => { Says.of "ST_ANGLE" [[.geography, .geography, .geography]] .float64 with nonNull := false, fact := notNeg }
  | .azimuth => { Says.of "ST_AZIMUTH" [[.geography, .geography]] .float64 with nonNull := false, fact := notNeg }
  | .area => { Says.of "ST_AREA" [[.geography], [.geography, .bool]] .float64 with fact := notNeg }
  | .length => { Says.of "ST_LENGTH" [[.geography], [.geography, .bool]] .float64 with fact := notNeg }
  | .perimeter => { Says.of "ST_PERIMETER" [[.geography], [.geography, .bool]] .float64 with fact := notNeg }
  | .asBinary => .of "ST_ASBINARY" [[.geography]] .bytes
  | .asGeoJson => .of "ST_ASGEOJSON" [[.geography]] .string
  | .asText => .of "ST_ASTEXT" [[.geography]] .string
  | .boundary => .of "ST_BOUNDARY" [[.geography]] .geography
  | .boundingBox => { Says.of "ST_BOUNDINGBOX" [[.geography]] (.struct [("xmin", .float64), ("ymin", .float64), ("xmax", .float64), ("ymax", .float64)]) with nonNull := false, fact := full, sample := .struct (List.replicate 4 (some (.float (.ofInt 0)))) }
  | .buffer => { Says.of "ST_BUFFER" [] .geography with long := [.geography, .float64, .float64, .bool, .string, .string] }
  | .bufferWithTolerance => { Says.of "ST_BUFFERWITHTOLERANCE" [] .geography with long := [.geography, .float64, .float64, .bool, .string, .string] }
  | .centroid => .of "ST_CENTROID" [[.geography]] .geography
  | .closestPoint => { Says.of "ST_CLOSESTPOINT" [[.geography, .geography, .string], [.geography, .geography, .bool, .string]] .geography with nonNull := false }
  | .contains => .of "ST_CONTAINS" [[.geography, .geography]] .bool
  | .within => .of "ST_WITHIN" [[.geography, .geography]] .bool
  | .covers => .of "ST_COVERS" [[.geography, .geography]] .bool
  | .coveredBy => .of "ST_COVEREDBY" [[.geography, .geography]] .bool
  | .intersects => .of "ST_INTERSECTS" [[.geography, .geography]] .bool
  | .disjoint => .of "ST_DISJOINT" [[.geography, .geography]] .bool
  | .touches => .of "ST_TOUCHES" [[.geography, .geography]] .bool
  | .sameShape => .of "ST_EQUALS" [[.geography, .geography]] .bool
  | .dWithin => .of "ST_DWITHIN" [[.geography, .geography, .float64], [.geography, .geography, .float64, .bool]] .bool
  | .distance => { Says.of "ST_DISTANCE" [[.geography, .geography], [.geography, .geography, .bool]] .float64 with nonNull := false, fact := notNeg }
  | .maxDistance => { Says.of "ST_MAXDISTANCE" [[.geography, .geography], [.geography, .geography, .bool]] .float64 with nonNull := false, fact := notNeg }
  | .hausdorffDistance => { Says.of "ST_HAUSDORFFDISTANCE" [[.geography, .geography, .bool]] .float64 with nonNull := false, fact := notNeg }
  | .hausdorffDWithin => { Says.of "ST_HAUSDORFFDWITHIN" [[.geography, .geography, .float64, .bool]] .bool with nonNull := false }
  | .convexHull => { Says.of "ST_CONVEXHULL" [[.geography]] .geography with nonNull := false }
  | .difference => .of "ST_DIFFERENCE" [[.geography, .geography]] .geography
  | .intersection => .of "ST_INTERSECTION" [[.geography, .geography]] .geography
  | .union => { Says.of "ST_UNION" [[.geography, .geography], [.array .geography]] .geography with nonNull := false }
  | .dimension => { Says.of "ST_DIMENSION" [[.geography]] .int64 with fact := intIn (-1) 2 }
  | .dump => { Says.of "ST_DUMP" [[.geography], [.geography, .int64]] (.array .geography) with fact := full }
  | .geometryType => { Says.of "ST_GEOMETRYTYPE" [[.geography]] .string with fact := shapeName, sample := .str "ST_Point" }
  | .isEmpty => .of "ST_ISEMPTY" [[.geography]] .bool
  | .isClosed => .of "ST_ISCLOSED" [[.geography]] .bool
  | .isCollection => .of "ST_ISCOLLECTION" [[.geography]] .bool
  | .isRing => .of "ST_ISRING" [[.geography]] .bool
  | .numGeometries => { Says.of "ST_NUMGEOMETRIES" [[.geography]] .int64 with fact := notNeg }
  | .numPoints => { Says.of "ST_NUMPOINTS" [[.geography]] .int64 with fact := notNeg }
  | .startPoint => .of "ST_STARTPOINT" [[.geography]] .geography
  | .endPoint => .of "ST_ENDPOINT" [[.geography]] .geography
  | .pointN => .of "ST_POINTN" [[.geography, .int64]] .geography
  | .exteriorRing => .of "ST_EXTERIORRING" [[.geography]] .geography
  | .interiorRings => { Says.of "ST_INTERIORRINGS" [[.geography]] (.array .geography) with fact := full }
  | .lineInterpolatePoint => .of "ST_LINEINTERPOLATEPOINT" [[.geography, .float64]] .geography
  | .lineLocatePoint => { Says.of "ST_LINELOCATEPOINT" [[.geography, .geography, .string]] .float64 with fact := upToOne }
  | .lineSubstring => .of "ST_LINESUBSTRING" [[.geography, .float64, .float64]] .geography
  | .makeLine => { Says.of "ST_MAKELINE" [[.geography, .geography], [.array .geography]] .geography with nonNull := false }
  | .makePolygon => { Says.of "ST_MAKEPOLYGON" [[.geography], [.geography, .array .geography]] .geography with nonNull := false }
  | .makePolygonOriented => { Says.of "ST_MAKEPOLYGONORIENTED" [[.array .geography]] .geography with nonNull := false }
  | .geogPoint => { Says.of "ST_GEOGPOINT" [[.float64, .float64]] .geography with fails := offGlobe }
  | .geogFrom => .of "ST_GEOGFROM" [[.string], [.bytes]] .geography
  | .geogFromText => .of "ST_GEOGFROMTEXT" [[.string], [.string, .bool, .bool, .bool]] .geography
  | .geogFromGeoJson => .of "ST_GEOGFROMGEOJSON" [[.string], [.string, .bool]] .geography
  | .geogFromWkb => .of "ST_GEOGFROMWKB" [[.bytes], [.string], [.bytes, .bool, .bool, .bool], [.string, .bool, .bool, .bool]] .geography
  | .geoHash => { Says.of "ST_GEOHASH" [[.geography], [.geography, .int64]] .string with nonNull := false, fact := charsUpTo 20 }
  | .geogPointFromGeoHash => .of "ST_GEOGPOINTFROMGEOHASH" [[.string]] .geography
  | .x => .of "ST_X" [[.geography]] .float64
  | .y => .of "ST_Y" [[.geography]] .float64
  | .intersectsBox => { Says.of "ST_INTERSECTSBOX" [] .bool with long := [.geography, .float64, .float64, .float64, .float64] }
  | .simplify => .of "ST_SIMPLIFY" [[.geography, .float64]] .geography
  | .snapToGrid => .of "ST_SNAPTOGRID" [[.geography, .float64]] .geography

theorem facts_ok (f : GeoFact) : f.facts.Ok := by cases f <;> exact .of (by decide +kernel)

def all : List GeoFact :=
  [.cellIdFromPoint, .coveringCellIds, .angle, .azimuth, .area, .length, .perimeter, .asBinary, .asGeoJson, .asText, .boundary, .boundingBox,
   .buffer, .bufferWithTolerance, .centroid, .closestPoint, .contains, .within, .covers, .coveredBy, .intersects, .disjoint, .touches, .sameShape,
   .dWithin, .distance, .maxDistance, .hausdorffDistance, .hausdorffDWithin, .convexHull, .difference, .intersection, .union, .dimension, .dump,
   .geometryType, .isEmpty, .isClosed, .isCollection, .isRing, .numGeometries, .numPoints, .startPoint, .endPoint, .pointN, .exteriorRing,
   .interiorRings, .lineInterpolatePoint, .lineLocatePoint, .lineSubstring, .makeLine, .makePolygon, .makePolygonOriented, .geogPoint, .geogFrom,
   .geogFromText, .geogFromGeoJson, .geogFromWkb, .geoHash, .geogPointFromGeoHash, .x, .y, .intersectsBox, .simplify, .snapToGrid]

theorem all_get (f : GeoFact) : all[f.ctorIdx]? = some f := by cases f <;> rfl

def name : GeoFact → String
  | .cellIdFromPoint => "cellIdFromPoint" | .coveringCellIds => "coveringCellIds" | .angle => "angle" | .azimuth => "azimuth" | .area => "area"
  | .length => "length" | .perimeter => "perimeter" | .asBinary => "asBinary" | .asGeoJson => "asGeoJson" | .asText => "asText"
  | .boundary => "boundary" | .boundingBox => "boundingBox" | .buffer => "buffer" | .bufferWithTolerance => "bufferWithTolerance"
  | .centroid => "centroid" | .closestPoint => "closestPoint" | .contains => "contains" | .within => "within" | .covers => "covers"
  | .coveredBy => "coveredBy" | .intersects => "intersects" | .disjoint => "disjoint" | .touches => "touches" | .sameShape => "sameShape"
  | .dWithin => "dWithin" | .distance => "distance" | .maxDistance => "maxDistance" | .hausdorffDistance => "hausdorffDistance"
  | .hausdorffDWithin => "hausdorffDWithin" | .convexHull => "convexHull" | .difference => "difference" | .intersection => "intersection"
  | .union => "union" | .dimension => "dimension" | .dump => "dump" | .geometryType => "geometryType" | .isEmpty => "isEmpty"
  | .isClosed => "isClosed" | .isCollection => "isCollection" | .isRing => "isRing" | .numGeometries => "numGeometries" | .numPoints => "numPoints"
  | .startPoint => "startPoint" | .endPoint => "endPoint" | .pointN => "pointN" | .exteriorRing => "exteriorRing" | .interiorRings => "interiorRings"
  | .lineInterpolatePoint => "lineInterpolatePoint" | .lineLocatePoint => "lineLocatePoint" | .lineSubstring => "lineSubstring"
  | .makeLine => "makeLine" | .makePolygon => "makePolygon" | .makePolygonOriented => "makePolygonOriented" | .geogPoint => "geogPoint"
  | .geogFrom => "geogFrom" | .geogFromText => "geogFromText" | .geogFromGeoJson => "geogFromGeoJson" | .geogFromWkb => "geogFromWkb"
  | .geoHash => "geoHash" | .geogPointFromGeoHash => "geogPointFromGeoHash" | .x => "x" | .y => "y" | .intersectsBox => "intersectsBox"
  | .simplify => "simplify" | .snapToGrid => "snapToGrid"

end GeoFact

instance : Partly GeoFact where
  entry f := f.facts.entry
  lasting _ _ := true
  code f := [f.ctorIdx]
  ctor f := .mk f.name []
  all := GeoFact.all
  code_inj {f g} h := by
    simp only [List.cons.injEq, and_true] at h
    have := GeoFact.all_get f
    rw [h, GeoFact.all_get g] at this
    exact (Option.some.inj this).symm
  ok f := f.facts_ok.entry

end Flowtract.GoogleSql.Core
