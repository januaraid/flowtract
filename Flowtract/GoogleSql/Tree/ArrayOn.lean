import Flowtract.GoogleSql.Tree.Keys

/-!
# Flowtract.GoogleSql.Tree.ArrayOn — UNNEST joined under a condition

`t LEFT JOIN UNNEST(t.a) AS x ON p` keeps, for each row of `t`, the elements for which `p` holds, and the row itself with NULLs if there is none
("Correlated join", query-syntax). A condition that has to choose among the elements of one row is the condition of a query over them. So the reader
writes the same table as

  `t LEFT JOIN UNNEST(ARRAY(SELECT AS STRUCT x FROM UNNEST(t.a) AS x WHERE p)) AS row`

with the fields of `row` as the columns. The columns of `t` that `a` and `p` read are handed to the subquery. The same is written for an inner join
under a condition with a subquery. `Tree.ArrayOnMean` shows that this is what the documentation says of the join.
-/

namespace Flowtract.GoogleSql.Tree

mutual
/-- 意味: 式が、まわりの行から読む列。真偽値は、外側の問い合わせの列か。 -/
def Expr.around : Expr → List (Col × Bool)
  | .lit .. => []
  | .col c b => [(c, b)]
  | .call _ _ as => Exprs.around as
  | .cast _ a _ => a.around
  | .makeStruct _ as => Exprs.around as
  | .getField _ a _ => a.around
  | .withExpr _ _ _ b => b.around
  | .subquery _ _ ps none _ => ps
  | .subquery _ _ ps (some a) _ => ps ++ a.around
def Exprs.around : List Expr → List (Col × Bool)
  | [] => []
  | a :: as => a.around ++ Exprs.around as
end

mutual
/-- 意味: 式に、副問い合わせがあるか。 -/
def Expr.queries : Expr → Bool
  | .lit .. | .col .. => false
  | .call _ _ as => Exprs.queries as
  | .cast _ a _ => a.queries
  | .makeStruct _ as => Exprs.queries as
  | .getField _ a _ => a.queries
  | .withExpr _ _ _ b => b.queries
  | .subquery .. => true
def Exprs.queries : List Expr → Bool
  | [] => false
  | a :: as => a.queries || Exprs.queries as
end

/-- 意味: 列の出現が、副問い合わせの中から見て外側の列か。`here` は、副問い合わせの行が持つ列。 -/
def outside (here : List ColId) (c : Col × Bool) : Bool := c.2 || !here.contains c.1.id

mutual
/-- 意味: 副問い合わせの中に移した式。`here` に無い列は、外側の問い合わせの列になる。 -/
def Expr.inside (here : List ColId) : Expr → Expr
  | .lit t l e i => .lit t l e i
  | .col c b => .col c (outside here (c, b))
  | .call f t as => .call f t (Exprs.inside here as)
  | .cast t a s => .cast t (a.inside here) s
  | .makeStruct t as => .makeStruct t (Exprs.inside here as)
  | .getField t a i => .getField t (a.inside here) i
  | .withExpr t vs a b => .withExpr t vs a (b.inside here)
  | .subquery t k ps none s => .subquery t k (ps.map fun c => (c.1, outside here c)) none s
  | .subquery t k ps (some a) s => .subquery t k (ps.map fun c => (c.1, outside here c)) (some (a.inside here)) s
def Exprs.inside (here : List ColId) : List Expr → List Expr
  | [] => []
  | a :: as => a.inside here :: Exprs.inside here as
end

/-- 意味: 配列の式 `a` と条件 `p` が、まわりの行から読む列。`here` は、要素と位置の列。 -/
def arrayReads (here : List ColId) (a p : Expr) : List (Col × Bool) := (a.around ++ p.around.filter (outside here)).eraseDups

/-- The element and its position as one STRUCT. -/
def elementRow (new : List Col) : Ty := .struct (new.map fun c => ("", c.type))

/-- The column of that STRUCT, with an id no column beside it has. -/
def elementCol (h : Head) (i : Option Scan) (new : List Col) (ps : List (Col × Bool)) : Col :=
  ⟨freshId ((i.map (·.head.all)).getD [] ++ new ++ h.all ++ ps.map (·.1)), "$unnest", "row", elementRow new⟩

/-- 意味: 行ごとの、条件に合う要素の配列。要素は、値と位置の STRUCT。 -/
def elementsOn (a : Expr) (c : Col) (off : Option Col) (p : Expr) (v : Col) : Expr :=
  let new := c :: off.toList
  let here := new.map (·.id)
  let inner : Head := ⟨new, false, []⟩
  .subquery (.array v.type) "ARRAY" (arrayReads here a p) none
    (.project ⟨[v], false, []⟩ [(v, .makeStruct v.type (new.map (.col · false)))]
      (.filter inner (.array inner none [a.inside []] [c] off none false) (p.inside here)))

/-- 意味: 条件の付いた `UNNEST` の結合を、条件に合う要素の配列の展開として書いたもの。 -/
def arrayOn (h : Head) (i : Option Scan) (a : Expr) (c : Col) (off : Option Col) (p : Expr) (outer : Bool) : Scan :=
  let new := c :: off.toList
  let v := elementCol h i new (arrayReads (new.map (·.id)) a p)
  .project h ((new.zipIdx.filter fun k => h.all.any (·.id = k.1.id)).map fun k => (k.1, .getField k.1.type (.col v false) k.2))
    (.array ⟨(i.map (·.head.all)).getD [] ++ [v], false, []⟩ i [elementsOn a c off p v] [v] none none outer)

/-- The constant TRUE; as a condition it is none. -/
def Expr.isTrue : Expr → Bool
  | .lit _ (.bool true) _ _ => true
  | _ => false

/-- 意味: 書き直す条件。外部結合の、定数の TRUE でない条件か、副問い合わせのある条件で、要素の型に値の意味があり、渡す列を番号で見分けられ、走査の列が、
入力の列か、要素と位置の列である。 -/
def arrayFits (h : Head) (i : Option Scan) (a : Expr) (c : Col) (off : Option Col) (p : Expr) (outer : Bool) : Bool :=
  (outer && !p.isTrue || p.queries) && !h.ordered && (c :: off.toList).all (·.type.sql?.isSome) &&
    distinctIds (c :: off.toList) && distinctIds ((arrayReads ((c :: off.toList).map (·.id)) a p).map (·.1)) &&
    h.ids.all fun j => (c :: off.toList).any (·.id = j) || (Head.ids ⟨(i.map (·.head.all)).getD [], false, []⟩).contains j

/-- 意味: 解析器の答えの `UNNEST` の走査を、木にしたもの。書かれたとおりの走査に、必要なら、条件に合う要素の配列を展開する走査を添える。 -/
def readArray (h : Head) (i : Option Scan) (as : List Expr) (es : List Col) (off : Option Col) (on : Option Expr) (outer : Bool) : Scan :=
  match as, es, on with
  | [a], [c], some p =>
    if arrayFits h i a c off p outer then .keyed h (.array h i as es off on outer) (arrayOn h i a c off p outer) else .array h i as es off on outer
  | _, _, _ => .array h i as es off on outer

theorem readArray_eq (h : Head) (i : Option Scan) (as : List Expr) (es : List Col) (off : Option Col) (on : Option Expr) (outer : Bool) :
    readArray h i as es off on outer = .array h i as es off on outer ∨ ∃ b, readArray h i as es off on outer = .keyed h (.array h i as es off on outer) b := by
  unfold readArray; split
  · split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

end Flowtract.GoogleSql.Tree
