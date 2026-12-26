import Flowtract.GoogleSql.Tree.Keys
import Flowtract.GoogleSql.Tree.Script.Items
import Flowtract.GoogleSql.Tree.Script.VariablesScript

/-!
# Flowtract.GoogleSql.Tree.Script.AimShape — the shape a statement must have that Flowtract wrote for a condition

What each shape permits: `Flowtract.GoogleSql.Tree.Script.Aim`.
-/

namespace Flowtract.GoogleSql.Tree

/-! ## Conditions -/

/-- 意味: BOOL の変数 `n` を読むだけの式であること。 -/
def Expr.readsFlag (n : String) : Expr → Bool
  | .call f t [] => decide (f.variable? = some n) && decide (t = boolTy)
  | _ => false

/-- 意味: BOOL の定数 `b` であること。 -/
def Expr.isBool (b : Bool) : Expr → Bool
  | .lit _ (.bool c) _ _ => c == b
  | _ => false

/-- 意味: 関数 `name` を 1 つの値に使う式なら、その値の式。 -/
def Expr.under (name : String) : Expr → Option Expr
  | .call f _ [a] => if f.name = name ∧ f.safe = false ∧ partOf a = none then some a else none
  | _ => none

/-- 意味: 文が計算する式 `e` が、役目 `a` のとおりの形なら、その中の条件の式。条件の無い役目では、`e` のまま。 -/
def Aim.part (a : Aim) (e : Expr) : Option Expr :=
  match a with
  | .ask true | .flag => e.under "GoogleSQL:$is_true"
  | .ask false => (e.under "GoogleSQL:$not").bind (·.under "GoogleSQL:$is_true")
  | .raise => if e.isBool false then some e else none
  | .otherwise yes => if (e.under "GoogleSQL:$not").any (·.readsFlag yes) then some e else none

/-- 意味: 式を 1 つだけ計算する文なら、その列と式。ASSERT と、変数 1 つに値を入れる文である。 -/
def Original.value? : Original → Option (Col × Expr)
  | .other (.assert ⟨[(_, c)], .project h [(d, e)] (.singleRow _), false⟩) =>
    if d = c ∧ h = ⟨[c], false, []⟩ ∧ c.type = boolTy then some (c, e) else none
  | .set ⟨[_], [b], [.col c false], .project h [(d, e)] (.singleRow _)⟩ =>
    if d = c ∧ h = ⟨[c], false, []⟩ ∧ c.type = boolTy ∧ b.type = boolTy then some (c, e) else none
  | _ => none

/-- 意味: 文 `o` が、役目 `a` の種類の文で、計算する式が役目のとおりの形なら、その中の条件の式。 -/
def Original.aimed (a : Aim) (o : Original) : Option Expr :=
  match a, o with
  | .ask _, .other _ | .raise, .other _ | .flag, .set _ | .otherwise _, .set _ => o.value?.bind fun x => a.part x.2
  | _, _ => none

/-- 意味: 役目の中の変数の名前を、変数のテーブルの名前 `f` にしたもの。無ければ「なし」。 -/
def Aim.named (f : String → Option String) : Aim → Option Aim
  | .otherwise y => (f y).map .otherwise
  | a => some a

end Flowtract.GoogleSql.Tree
