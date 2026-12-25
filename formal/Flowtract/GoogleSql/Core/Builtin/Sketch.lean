import Flowtract.GoogleSql.Core.Builtin.Says

/-!
# Flowtract.GoogleSql.Core.Builtin.Sketch — functions that read one sketch

Source: the pages "HyperLogLog++ functions" and "KLL quantile functions" of the documentation. As for the aggregate functions over sketches (`Core.Sketch`) the bytes of
a sketch are not documented, and whether bytes are a sketch of the right kind cannot be seen, so reading one may fail. For a NULL sketch
`HLL_COUNT.EXTRACT` gives 0; the page of the KLL functions says nothing about it.
It also does not say whether a sketch can hold no value, and what its quantiles are; so these functions may give NULL for every sketch.
-/

namespace Flowtract.GoogleSql.Core

open Says (notNeg full)

/-- 意味: スケッチが NULL でないこと。 -/
def readsSketch : List Value → Bool
  | none :: _ => false
  | _ => true

/-- 意味: NULL のスケッチについて、`HLL_COUNT.EXTRACT` は 0。 -/
def noSketch : List Value → Option (Except Err Value)
  | [none] => some (.ok (some (.int 0)))
  | _ => none

/-- 意味: スケッチを 1 つ読む関数。NULL のスケッチのほかでは、値は定めていない。 -/
inductive SketchFact where
  | hllExtract | kllExtractInt | kllExtractFloat | kllExtractPointInt | kllExtractPointFloat
  deriving DecidableEq, Repr

namespace SketchFact

/-- 意味: 関数ごとの、分かっていること。 -/
def facts : SketchFact → Says
  | .hllExtract => { Says.of "HLL_COUNT.EXTRACT" [[.bytes]] .int64 with nonNull := true, strict := false, fails := readsSketch, fact := notNeg, known := noSketch }
  | .kllExtractInt => { Says.of "KLL_QUANTILES.EXTRACT_INT64" [[.bytes, .int64]] (.array .int64) with nonNull := false, strict := false, fact := full }
  | .kllExtractFloat => { Says.of "KLL_QUANTILES.EXTRACT_FLOAT64" [[.bytes, .int64]] (.array .float64) with nonNull := false, strict := false, fact := full }
  | .kllExtractPointInt => { Says.of "KLL_QUANTILES.EXTRACT_POINT_INT64" [[.bytes, .float64]] .int64 with nonNull := false, strict := false }
  | .kllExtractPointFloat => { Says.of "KLL_QUANTILES.EXTRACT_POINT_FLOAT64" [[.bytes, .float64]] .float64 with nonNull := false, strict := false }

theorem facts_ok (f : SketchFact) : f.facts.Ok := by cases f <;> exact .of (by decide +kernel)

def all : List SketchFact :=
  [.hllExtract, .kllExtractInt, .kllExtractFloat, .kllExtractPointInt, .kllExtractPointFloat]

theorem all_get (f : SketchFact) : all[f.ctorIdx]? = some f := by cases f <;> rfl

def name : SketchFact → String
  | .hllExtract => "hllExtract" | .kllExtractInt => "kllExtractInt" | .kllExtractFloat => "kllExtractFloat"
  | .kllExtractPointInt => "kllExtractPointInt" | .kllExtractPointFloat => "kllExtractPointFloat"

end SketchFact

instance : Partly SketchFact where
  entry f := f.facts.entry
  -- the page calls the results approximate
  rests _ := .always [.engine]
  code f := [f.ctorIdx]
  ctor f := .mk f.name []
  all := SketchFact.all
  code_inj {f g} h := by
    simp only [List.cons.injEq, and_true] at h
    have := SketchFact.all_get f
    rw [h, SketchFact.all_get g] at this
    exact (Option.some.inj this).symm
  ok f := f.facts_ok.entry

example : (match (SketchFact.facts .hllExtract).entry.known [none] with | some (.ok (some (.int 0))) => true | _ => false) = true := by decide +kernel

end Flowtract.GoogleSql.Core
