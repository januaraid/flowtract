import Flowtract.GoogleSql.Core.Expr

/-! # Flowtract.GoogleSql.Tree.Names.Op — what a name of the analyzer stands for -/

namespace Flowtract.GoogleSql.Tree

open Core (Value Datum Err SqlType)

/-- 意味: 行ごとの関数。`fn f` は、中核の関数表の関数そのもの。`safe f` は、その関数のエラーを NULL にする形
（`SAFE.` の付いた呼び出しと、SAFE_DIVIDE など）。ほかは、それらを組み合わせた意味を持つ関数。 -/
inductive Op where
  | fn (f : Core.Fn)
  | safe (f : Core.Fn)
  /-- `a > b` (`strict`), `a >= b`. -/
  | greater (strict : Bool)
  | notEqual
  | between
  | inList
  | nullIf
  | concat
  | dateSub
  deriving DecidableEq, Repr

/-- Numbers of `googlesql.functions.DateTimestampPart`. -/
def yearPart : Int := 1
def monthPart : Int := 2
def dayPart : Int := 3

end Flowtract.GoogleSql.Tree
