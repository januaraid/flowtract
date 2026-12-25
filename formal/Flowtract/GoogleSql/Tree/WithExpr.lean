import Flowtract.GoogleSql.Tree.Syntax

/-!
# Flowtract.GoogleSql.Tree.WithExpr — `WITH(a AS …, b AS …, result)` as a scalar subquery

"Each expression can reference the variables that come before it" and "each variable's expression is evaluated only once" (operators,
`WITH` expression). The same value has the scalar subquery `(SELECT result FROM (SELECT *, … AS b FROM (SELECT … AS a)))`, over one row;
`withBody` writes it down. The columns of the surrounding rows are handed in as the parameters of the subquery.

A subquery is evaluated apart from the expression around it (`Apart`): `IF` and the like do not protect a failure inside it. So a failure
of a variable is permitted also where the branch is not taken; the documentation does not say that it cannot happen.
-/

namespace Flowtract.GoogleSql.Tree

mutual
/-- 意味: 式が読む、変数 `bound` 以外の列。印は、元からさらに外側の問い合わせの列かどうか。 -/
def Expr.free (bound : List ColId) : Expr → List (Col × Bool)
  | .lit .. => []
  | .col c k => if bound.contains c.id then [] else [(c, k)]
  | .call _ _ as | .makeStruct _ as => Expr.freeAll bound as
  | .cast _ a _ | .getField _ a _ => a.free bound
  | .subquery _ _ ps none _ => ps.filter fun p => !bound.contains p.1.id
  | .subquery _ _ ps (some a) _ => (ps.filter fun p => !bound.contains p.1.id) ++ a.free bound
  | .withExpr _ _ _ b => b.free bound
def Expr.freeAll (bound : List ColId) : List Expr → List (Col × Bool)
  | [] => []
  | a :: as => a.free bound ++ Expr.freeAll bound as
end

mutual
/-- 意味: 式を副問い合わせの中に移したもの。変数 `bound` 以外の列は、外側の問い合わせの列になる。 -/
def Expr.inward (bound : List ColId) : Expr → Expr
  | .lit t v e f => .lit t v e f
  | .col c k => .col c (k || !bound.contains c.id)
  | .call f t as => .call f t (Expr.inwardAll bound as)
  | .cast t a s => .cast t (a.inward bound) s
  | .makeStruct t as => .makeStruct t (Expr.inwardAll bound as)
  | .getField t a i => .getField t (a.inward bound) i
  | .subquery t k ps none s => .subquery t k (ps.map fun p => (p.1, p.2 || !bound.contains p.1.id)) none s
  | .subquery t k ps (some a) s => .subquery t k (ps.map fun p => (p.1, p.2 || !bound.contains p.1.id)) (some (a.inward bound)) s
  | .withExpr t vs r b => .withExpr t vs r (b.inward bound)
def Expr.inwardAll (bound : List ColId) : List Expr → List Expr
  | [] => []
  | a :: as => a.inward bound :: Expr.inwardAll bound as
end

/-- 意味: 変数を順に計算した 1 行を作る走査。`done` は、もう計算した変数の列。 -/
def variables : (done : List Col) → Scan → List (Col × Expr) → List Col × Scan
  | done, s, [] => (done, s)
  | done, s, (c, e) :: vs => variables (done ++ [c]) (.project ⟨done ++ [c], false, false⟩ [(c, e.inward (done.map (·.id)))] s) vs

/-- 意味: `WITH(a AS …, …, result)` を、1 行だけを返す副問い合わせとして書いたもの。変数は順に 1 度ずつ計算し、後の変数と結果の式が、それを列として読む。 -/
def withBody (t : Ty) (vars : List (Col × Expr)) (result : Expr) : Expr :=
  let ids := vars.map (·.1.id)
  let res : Col := ⟨ids.foldl max 0 + 1, "$with_expr", "$result", t⟩
  let (cols, s) := variables [] (.singleRow ⟨[], false, false⟩) vars
  .subquery t "SCALAR" ((Expr.freeAll ids (vars.map (·.2)) ++ result.free ids).eraseDups) none
    (.project ⟨[res], false, false⟩ [(res, result.inward (cols.map (·.id)))] s)

end Flowtract.GoogleSql.Tree
