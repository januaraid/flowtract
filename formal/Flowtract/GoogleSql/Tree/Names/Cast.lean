import Flowtract.GoogleSql.Tree.Names.Op

/-! # Flowtract.GoogleSql.Tree.Names.Cast — which conversions between types have a meaning -/

namespace Flowtract.GoogleSql.Tree

open Core (SqlType)

/-- 意味: 型変換（CAST）の、元の型と先の型から、それを計算する関数を決める表。同じ型への変換は値を変えないので、ここには無い。 -/
def casts : List ((SqlType × SqlType) × Core.Fn) :=
  ((.int64, .float64), .toFloat) ::
    (Core.CastFn.all.map fun f => ((f.source, f.target), .lib (.cast f))) ++
    ((Core.CastFact.all.filter fun f => !f.isParse).map fun f => ((f.source, f.target), .builtin (.cast f)))

/-- Every pair of types has one function. -/
example : (casts.map (·.1)).Nodup := by decide +kernel

/-- 意味: 文字列を数として読む関数の表。 -/
def castOps : List ((String × List Int) × Op) :=
  [(("GoogleSQL:parse_numeric", []), .fn (.builtin (.cast .parseNumeric))),
   (("GoogleSQL:parse_bignumeric", []), .fn (.builtin (.cast .parseBignumeric)))]

end Flowtract.GoogleSql.Tree
