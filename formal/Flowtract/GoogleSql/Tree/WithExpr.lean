import Flowtract.GoogleSql.Tree.Table
import Flowtract.GoogleSql.Tree.Script.Local

/-!
# Flowtract.GoogleSql.Tree.WithExpr — `WITH(a AS …, b AS …, result)` in the words of the other expressions

"Each expression can reference the variables that come before it" and "each variable's expression is evaluated only once" (operators,
`WITH` expression). `withBody` writes the value down in one of two ways:

* **the expression at the place of the variable** (`Expr.direct`), if every variable is a column or a constant, or is read exactly once at a place that is
  always computed. Then the expression is computed once and its error is the error of the whole, as documented, and a branch of `IF` or `CASE` that is not
  taken is protected like any other: "conditional expressions" says that errors in it are ignored. `Tree.WithDirect` proves that the outcomes are those of `WITH`.
* otherwise **a scalar subquery** `(SELECT result FROM (SELECT *, … AS b FROM (SELECT … AS a)))` over one row. The columns of the surrounding rows are handed
  in as its parameters. A subquery is evaluated apart from the expression around it (`Apart`), so a failure of a variable is then permitted
  also in a branch that is not taken: more than the documentation allows, on the safe side.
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
  | done, s, (c, e) :: vs => variables (done ++ [c]) (.project ⟨done ++ [c], false, []⟩ [(c, e.inward (done.map (·.id)))] s) vs

/-! ## The expression at the place of the variable -/

mutual
/-- 意味: いまの行の列 `w.1` を読む所に、式 `w.2` を置いたもの。副問い合わせの問い合わせの中には入らない。 -/
def Expr.put (w : Col × Expr) : Expr → Expr
  | .lit t v e f => .lit t v e f
  | .col d k => if d = w.1 ∧ k = false then w.2 else .col d k
  | .call f t as => .call f t (Expr.puts w as)
  | .cast t a s => .cast t (a.put w) s
  | .makeStruct t as => .makeStruct t (Expr.puts w as)
  | .getField t a i => .getField t (a.put w) i
  | .subquery t k ps none s => .subquery t k ps none s
  | .subquery t k ps (some a) s => .subquery t k ps (some (a.put w)) s
  | .withExpr t vs r b => .withExpr t vs r (b.put w)
def Expr.puts (w : Col × Expr) : List Expr → List Expr
  | [] => []
  | a :: as => a.put w :: Expr.puts w as
end

mutual
/-- 意味: `c` と同じ番号の列を読む所が、どれも、式に置き換えられる所であること。副問い合わせに渡る列は、置き換えられない。 -/
def Expr.loose (c : Col) : Expr → Bool
  | .lit .. => true
  | .col d k => k || decide (d.id ≠ c.id) || decide (d = c)
  | .call _ _ as => Expr.loosen c as
  | .cast _ a _ => a.loose c
  | .makeStruct _ as => Expr.loosen c as
  | .getField _ a _ => a.loose c
  | .withExpr _ _ _ b => b.loose c
  | .subquery _ _ ps none _ => decide (c.id ∉ (ps.filter (!·.2)).map (·.1.id))
  | .subquery _ _ ps (some a) _ => decide (c.id ∉ (ps.filter (!·.2)).map (·.1.id)) && a.loose c
def Expr.loosen (c : Col) : List Expr → Bool
  | [] => true
  | a :: as => a.loose c && Expr.loosen c as
end

/-- 意味: スクリプトの関数の呼び出しを表す名前の、始まり。解析器の答えに、この名前の関数は無い。 -/
def calledPrefix : String := "Flowtract:$function:"

/-- 意味: スクリプトの関数のうち、本体が引数を、必ず計算される所でちょうど 1 度だけ読むとは限らないものの、呼び出しを表す名前の始まり。 -/
def boundPrefix : String := "Flowtract:$function:WITH:"

/-- 意味: スクリプトの関数 `name` の名前。どの呼び出しの名前とも違う。例: `Flowtract:$function::f`。 -/
def functionOwn (name : String) : String := calledPrefix ++ ":" ++ name

/-- 意味: 文の中で `i` 番目の、関数 `name` の呼び出しの名前。`bound` は、本体が引数をちょうど 1 度だけ読むとは限らないこと。例: `Flowtract:$function:0:f`。 -/
def siteName (bound : Bool) (i : Nat) (name : String) : String := (if bound then boundPrefix else calledPrefix) ++ toString i ++ ":" ++ name

/-- 意味: 呼び出しの名前 `n`（`siteName`）から、呼ばれる関数の名前（`functionOwn`）を取り出したもの。 -/
def calledOwn (n : String) : String :=
  let l := n.toList
  let l := if boundPrefix.toList.isPrefixOf l then l.drop boundPrefix.length else l.drop calledPrefix.length
  functionOwn (String.ofList ((l.dropWhile Char.isDigit).drop 1))

/-- The name of a function is its own name. -/
theorem calledOwn_own (x : String) : calledOwn (functionOwn x) = functionOwn x := by
  have h : (functionOwn x).toList = calledPrefix.toList ++ ':' :: x.toList := by simp [functionOwn, String.toList_append]
  have h1 : boundPrefix.toList.isPrefixOf (functionOwn x).toList = false := by rw [h]; simp [boundPrefix, calledPrefix, List.isPrefixOf]
  have h2 : (functionOwn x).toList.drop calledPrefix.length = ':' :: x.toList := by rw [h, ← String.length_toList]; exact List.drop_left
  unfold calledOwn
  simp only [h1, h2]
  simp [Char.isDigit]

theorem calledOwn_twice (n : String) : calledOwn (calledOwn n) = calledOwn n := calledOwn_own _

/-- 意味: 引数をすべて計算し、どれかが失敗すれば必ず失敗する関数であること。`AND`・`IF` など、読まない引数のありうるものと、引数のエラーが
値を妨げないことのあるもの（`Op.Early`）を除く。スクリプトの関数では、本体の中に引数を置いてもそうなるものに限る（`boundPrefix`）。 -/
def Fn.ordinary (f : Fn) (parts : List Int) : Bool :=
  decide (f.name ∉ lazyNames) && !boundPrefix.toList.isPrefixOf f.name.toList &&
    match (opOf f.name parts).bind (·.withSafe f.safe) with
    | some .between | some .inList | some .dateSub => false
    | _ => true

mutual
/-- 意味: 式が、列 `c` を、必ず計算される所で、ちょうど 1 度だけ読むこと。 -/
def Expr.needs (c : Col) : Expr → Bool
  | .lit .. => false
  | .col d k => decide (d = c ∧ k = false)
  | .call f _ as => f.ordinary (as.filterMap partOf) && Expr.needsOne c as
  | .cast _ a _ => a.needs c
  | .makeStruct _ as => Expr.needsOne c as
  | .getField _ a _ => a.needs c
  | .withExpr _ _ _ b => b.needs c
  | .subquery .. => false
def Expr.needsOne (c : Col) : List Expr → Bool
  | [] => false
  | a :: as => (a.needs c && decide (c.id ∉ Expr.readsAll as)) || (decide (c.id ∉ a.reads) && Expr.needsOne c as)
end

/-- 意味: 計算しても失敗せず、いつも同じ値になる式。定数と列。 -/
def Expr.still : Expr → Bool
  | .lit .. | .col .. => true
  | _ => false

/-- 意味: 式 `e` の中の変数 `w.1` を、式 `w.2` に置き換えても、許される結果が変わらないと分かること。 -/
def Expr.fits (w : Col × Expr) (e : Expr) : Bool :=
  decide (w.2.type = w.1.type) && (partOf w.2).isNone && e.loose w.1 && (w.2.still || e.needs w.1)

/-- 意味: `WITH` の変数を、後のものから順に、その式に置き換えたもの。どれかを置き換えられなければ「なし」。 -/
def Expr.direct : List (Col × Expr) → Expr → Option Expr
  | [], e => some e
  | w :: vs, e => (Expr.direct vs e).bind fun b => if b.fits w then some (b.put w) else none

/-- 意味: `WITH(a AS …, …, result)` を、1 行だけを返す副問い合わせとして書いたもの。変数は順に 1 度ずつ計算し、後の変数と結果の式が、それを列として読む。 -/
def withQuery (t : Ty) (vars : List (Col × Expr)) (result : Expr) : Expr :=
  let ids := vars.map (·.1.id)
  let res : Col := ⟨ids.foldl max 0 + 1, "$with_expr", "$result", t⟩
  let (cols, s) := variables [] (.singleRow ⟨[], false, []⟩) vars
  .subquery t "SCALAR" ((Expr.freeAll ids (vars.map (·.2)) ++ result.free ids).eraseDups) none
    (.project ⟨[res], false, []⟩ [(res, result.inward (cols.map (·.id)))] s)

/-- 意味: 式 `a` が、変数の番号 `ids` の列を、もう計算した変数 `done` としてだけ読むこと。まだ計算していない変数の番号の列も、外側の問い合わせの、変数と同じ番号の列も、読まない。 -/
def Expr.readsDone (ids done : List ColId) (a : Expr) : Bool := (a.free []).all fun c => if done.contains c.1.id then !c.2 else !ids.contains c.1.id

/-- 意味: `WITH` の変数の式と結果の式の、どれもが、前の変数だけを、変数として読むこと。 -/
def readsInOrder (ids : List ColId) : (done : List ColId) → List (Col × Expr) → Expr → Bool
  | done, [], e => e.readsDone ids done
  | done, w :: vs, e => w.2.readsDone ids done && readsInOrder ids (done ++ [w.1.id]) vs e

/-- 意味: `WITH` の変数の番号が互いに違い、その番号の列を読む所が、どれも、その変数を読む所であること。 -/
def ownNumbers (vars : List (Col × Expr)) (result : Expr) : Bool :=
  decide (vars.map (·.1.id)).Nodup && readsInOrder (vars.map (·.1.id)) [] vars result

/-- 意味: `WITH(a AS …, …, result)` の意味を持つ式。変数を式に置き換えられれば、置き換えたもの。そうでなければ、副問い合わせ。 -/
def withBody (t : Ty) (vars : List (Col × Expr)) (result : Expr) : Expr :=
  match if result.type = t then Expr.direct vars result else none with
  | some b => b
  | none => withQuery t vars result

end Flowtract.GoogleSql.Tree
