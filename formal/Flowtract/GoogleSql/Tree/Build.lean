import Flowtract.GoogleSql.Tree.Syntax

/-!
# Flowtract.GoogleSql.Tree.Build — the expressions that Flowtract writes itself
-/

namespace Flowtract.GoogleSql.Tree

namespace Build

def boolT : Ty := .simple "BOOL"
def intT : Ty := .simple "INT64"

/-- 意味: 翻訳が加える列。 -/
def new (i : ColId) (name : String) (t : Ty) : Col := ⟨i, "", name, t⟩

/-- 意味: 翻訳が作る走査の先頭。行を、計算した順に渡す。 -/
def hd (cs : List Col) : Head := ⟨cs, true, []⟩

/-- 意味: 組み込み関数の名前から作る関数。 -/
def fn (name : String) : Fn := ⟨name, ⟨[], ⟨"", none, 0, none⟩, 0, none⟩, false⟩

def yes : Expr := .lit boolT (.bool true) false 0
def no : Expr := .lit boolT (.bool false) false 0
def num (n : Nat) : Expr := .lit intT (.int n) false 0
/-- 意味: 列 `c` の型の NULL。 -/
def nullOf (c : Col) : Expr := .lit c.type .null false 0
/-- 意味: いまの行の列。 -/
def at_ (c : Col) : Expr := .col c false
/-- 意味: 外側の行の列。 -/
def out (c : Col) : Expr := .col c true

/-- 意味: `IF(c, a, b)`。 -/
def ifE (t : Ty) (c a b : Expr) : Expr := .call (fn "GoogleSQL:if") t [c, a, b]

/-- 意味: `CASE x WHEN w THEN e … ELSE d END`。 -/
def caseE (t : Ty) (x : Expr) (ws : List (Expr × Expr)) (d : Expr) : Expr :=
  if ws = [] then d else .call (fn "GoogleSQL:$case_with_value") t (x :: (ws.flatMap (fun w => [w.1, w.2]) ++ [d]))

end Build

end Flowtract.GoogleSql.Tree
