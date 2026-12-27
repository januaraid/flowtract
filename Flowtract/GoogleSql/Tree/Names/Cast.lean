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

/-- 意味: 配列から配列へ、STRUCT から STRUCT への変換。要素や欄ごとの変換が、どれも `Core.convOf` にあるときは、値を定めた関数。STRUCT の欄の中に、値の
一部だけを定めた変換（文字列から数への変換など）があるときは、分かっていることだけを述べる関数。`SAFE_CAST`（`safe`）で、失敗しうる変換が中にあれば、
どこが NULL になるかを定めない関数（`Core.TypedKind.castInner`）。 -/
def nestedCast (a t : SqlType) (safe : Bool) : Option Core.Fn :=
  match a with
  | .array _ | .struct _ =>
    if safe && (Core.TypedFact.partCast a t).any (!·.sure) then some (.builtin (.typed ⟨.castInner t, [a]⟩)) else match Core.convOf a t with
    | some c => some (.lib (.nested (.convert c)))
    | none => if (Core.TypedFact.partCast a t).isSome then some (.builtin (.typed ⟨.castNested t, [a]⟩)) else none
  | _ => none

/-- 意味: 型 `a` から型 `t` への変換を計算する関数。`safe` は `SAFE_CAST` であること。表に無い INT64 からの変換は、解析器が、必ずエラーになる `ERROR` の呼び出しを、その型の
場所に置くためにだけ書く。その変換に、NULL でない値が来れば、エラーとする。 -/
def castFn (a t : SqlType) (safe : Bool) : Option Core.Fn :=
  ((casts.lookup (a, t)).or (nestedCast a t safe)).or (if a = .int64 ∧ t ≠ .int64 then (Core.listedTypes.idxOf? t).map fun i => .lib (.other (.raised i)) else none)

/-- The cast at a position goes to the type of that position. -/
example : Core.listedTypes.all fun t => match castFn .int64 t false with
    | some f => f.sig [.int64] == some t
    | none => t == .int64 := by decide +kernel

/-- 意味: 文字列を数として読む関数の表。 -/
def castOps : List ((String × List Int) × Op) :=
  [(("GoogleSQL:parse_numeric", []), .fn (.builtin (.cast .parseNumeric))),
   (("GoogleSQL:parse_bignumeric", []), .fn (.builtin (.cast .parseBignumeric)))]

end Flowtract.GoogleSql.Tree
