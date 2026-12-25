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

/-- 意味: `IF(変数 gate, a, 定数 b)` の形の式なら、その `a`。`gate` が「なし」なら、式の全体。 -/
def Expr.whenFlag (b : Bool) : Option String → Expr → Option Expr
  | none, e => some e
  | some n, .call f _ [c, a, d] => if f.name = "GoogleSQL:if" ∧ c.readsFlag n = true ∧ d.isBool b = true then some a else none
  | _, _ => none

/-- 意味: 文が計算する式 `e` が、役目 `a` のとおりの形なら、その中の条件の式。条件の無い役目では、`e` のまま。 -/
def Aim.part (a : Aim) (e : Expr) : Option Expr :=
  match a with
  | .ask g true => (e.whenFlag true g).bind (·.under "GoogleSQL:$is_true")
  | .ask g false => ((e.whenFlag true g).bind (·.under "GoogleSQL:$not")).bind (·.under "GoogleSQL:$is_true")
  | .raise none => if e.isBool false then some e else none
  | .raise (some g) => if (e.under "GoogleSQL:$not").any (·.readsFlag g) then some e else none
  | .flag g => (e.under "GoogleSQL:$is_true").bind (·.whenFlag false g)
  | .otherwise g yes => if ((e.whenFlag false g).bind (·.under "GoogleSQL:$not")).any (·.readsFlag yes) then some e else none
  | .value .. => none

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
  | .ask .., .other _ | .raise _, .other _ | .flag _, .set _ | .otherwise .., .set _ => o.value?.bind fun x => a.part x.2
  | _, _ => none

/-! ## A value under a condition -/

/-- 意味: `IF(変数 g, a, d)` の形で、`d` が `shut` を満たす式なら、その `a`。 -/
def Expr.valueWhen (g : String) (shut : Expr → Bool) : Expr → Option Expr
  | .call f _ [c, a, d] => if f.name = "GoogleSQL:if" ∧ c.readsFlag g = true ∧ shut d = true then some a else none
  | _ => none

/-- 意味: 1 行だけの上で式を順に計算する走査で、どの式も `IF(変数 g, a, d)` の形なら、それぞれを `a` に置き換えたもの。 -/
def Scan.valuesWhen (g : String) (shut : Expr → Bool) : Scan → Option Scan
  | .project h cs i => (cs.mapM fun (c : Col × Expr) => (c.2.valueWhen g shut).map ((c.1, ·))).bind fun ds => (i.valuesWhen g shut).map (.project h ds)
  | .singleRow h => some (.singleRow h)
  | _ => none

/-- 意味: 変数 `n` を読むだけの式であること。 -/
def Expr.readsOwn (n : String) : Expr → Bool
  | .call f _ [] => decide (f.variable? = some n)
  | _ => false

/-- 意味: NULL の定数であること。 -/
def Expr.isNull : Expr → Bool
  | .lit _ .null _ _ => true
  | _ => false

/-- **What the value is without the condition.** `own`: the variable that keeps its value where the condition does not hold; without one the value is NULL there (a DECLARE).

意味: 条件の変数 `g` が真のときだけ値を計算する、変数に値を入れる文から、条件を除いた文。真でないときの値は、`own` があれば変数 `own`（名前と型）の前の値で、入れる変数は `own` 1 つ、
無ければ NULL である。この形でない文では「なし」。 -/
def Original.unguarded (g : String) (own : Option (String × Ty)) : Original → Option Original
  | .set a => match own with
    | some (n, t) => match a with
      | ⟨[m], [b], [.col c false], .project h [(d, e)] (.singleRow k)⟩ =>
        if m = n ∧ d = c ∧ h = ⟨[c], false, []⟩ ∧ b.type = t ∧ c.type = t then
          (e.valueWhen g fun x => x.readsOwn n && decide (x.type = t)).map fun v => .set ⟨[m], [b], [.col c false], .project h [(d, v)] (.singleRow k)⟩
        else none
      | _ => none
    | none => (a.scan.valuesWhen g Expr.isNull).map fun s => .set { a with scan := s }
  | _ => none

/-- 意味: 文 `o` が、役目 `a` のとおりの形であること。`type` は、変数の型。 -/
def Aim.fits (type : String → Option Ty) (a : Aim) (o : Original) : Bool :=
  match a with
  | .value g none => (o.unguarded g none).isSome
  | .value g (some n) => (type n).any fun t => (o.unguarded g (some (n, t))).isSome
  | a => (o.aimed a).isSome

/-- 意味: 役目の中の変数の名前を、変数のテーブルの名前 `f` にしたもの。1 つでも無ければ「なし」。 -/
def Aim.named (f : String → Option String) : Aim → Option Aim
  | .ask none w => some (.ask none w)
  | .ask (some g) w => (f g).map fun g => .ask (some g) w
  | .raise none => some (.raise none)
  | .raise (some g) => (f g).map fun g => .raise (some g)
  | .flag none => some (.flag none)
  | .flag (some g) => (f g).map fun g => .flag (some g)
  | .otherwise none y => (f y).map (.otherwise none)
  | .otherwise (some g) y => (f g).bind fun g => (f y).map (.otherwise (some g))
  | .value g none => (f g).map (.value · none)
  | .value g (some n) => (f g).bind fun g => (f n).map fun n => .value g (some n)

end Flowtract.GoogleSql.Tree
