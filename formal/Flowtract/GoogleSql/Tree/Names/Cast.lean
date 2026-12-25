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

/-- 意味: 配列から配列へ、STRUCT から STRUCT への変換。要素や欄ごとの変換が、どれも `Core.convOf` にあるときだけ定める。 -/
def nestedCast (a t : SqlType) : Option Core.Fn :=
  match a with
  | .array _ | .struct _ => (Core.convOf a t).map fun c => .lib (.nested (.convert c))
  | _ => none

/-- 意味: 型 `a` から型 `t` への変換を計算する関数。表に無い INT64 からの変換は、解析器が、必ずエラーになる `ERROR` の呼び出しを、その型の
場所に置くためにだけ書く。その変換に、NULL でない値が来れば、エラーとする。 -/
def castFn (a t : SqlType) : Option Core.Fn :=
  ((casts.lookup (a, t)).or (nestedCast a t)).or (if a = .int64 ∧ t ≠ .int64 then (Core.listedTypes.idxOf? t).map fun i => .lib (.other (.raised i)) else none)

/-- The cast at a position goes to the type of that position. -/
example : Core.listedTypes.all fun t => match castFn .int64 t with
    | some f => f.sig [.int64] == some t
    | none => t == .int64 := by decide +kernel

/-- 意味: 文字列を数として読む関数の表。 -/
def castOps : List ((String × List Int) × Op) :=
  [(("GoogleSQL:parse_numeric", []), .fn (.builtin (.cast .parseNumeric))),
   (("GoogleSQL:parse_bignumeric", []), .fn (.builtin (.cast .parseBignumeric)))]

end Flowtract.GoogleSql.Tree
