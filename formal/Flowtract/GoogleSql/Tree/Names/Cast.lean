import Flowtract.GoogleSql.Tree.Names.Op

/-! # Flowtract.GoogleSql.Tree.Names.Cast — which conversions between types have a meaning -/

namespace Flowtract.GoogleSql.Tree

open Core (SqlType)

/-- 意味: 型変換（CAST）の、元の型と先の型から、それを計算する関数を決める表。同じ型への変換は値を変えないので、ここには無い。 -/
def casts : List ((SqlType × SqlType) × Core.Fn) :=
  [((.int64, .float64), .toFloat),
   ((.bool, .int64), .lib (.cast .boolToInt))]

end Flowtract.GoogleSql.Tree
