import Flowtract.GoogleSql.Tree.Convert

/-!
# Flowtract.GoogleSql.Tree.WrittenRow — what the written arguments of a call say about the values it is given

A constant argument has its own value on every row. So a function that accepts it accepts it wherever it is computed, also on rows it should not be given.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value)

/-- 意味: 書かれた引数の並び `as` のうち、定数の値だけを残したもの。定数でない所は NULL にする。 -/
def writtenRow (as : List Expr) : Core.Row := as.map fun a => (constOf a).getD none

/-- 意味: 値の並び `r` が、書かれた引数の並び `as` の値でありうること。長さが同じで、定数の引数の所には、その値がある（NULL の定数は、定数でないものと同じに扱う）。 -/
def RowOf (as : List Expr) (r : Core.Row) : Prop := ∀ i : Nat, (r[i]? : Option Value) = (writtenRow as)[i]? ∨ (writtenRow as)[i]? = some none

end Flowtract.GoogleSql.Tree
