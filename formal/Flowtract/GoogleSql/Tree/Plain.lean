import Flowtract.GoogleSql.Tree.Convert

/-!
# Flowtract.GoogleSql.Tree.Plain — clauses written with other clauses

Some clauses of GoogleSQL need no operation of their own in the core: the same rows come out of clauses the conversion
has already. `Stmt.plain` writes them so, and the conversion reads what it writes. A clause is written anew only if the
conditions here hold; otherwise it stays, and the conversion refuses it.

`Tree.Sem` gives every clause the meaning of its documentation. That the statement written anew permits exactly the
same outcomes is `Stmt.plain_ev` (`Tree.PlainEv`).

New columns get ids that no column beside them has; the ids of other scans do not matter, because an expression reads
only the rows of the scan below it.
-/

namespace Flowtract.GoogleSql.Tree

open Core (SqlType)

/-- 意味: 列の並びのどれよりも大きい識別番号。 -/
def freshId (cs : List Col) : ColId := (cs.map (·.id)).foldr max 0 + 1

/-- A function of GoogleSQL, for the calls written here. -/
def builtin (n : String) : Fn := ⟨"GoogleSQL:" ++ n, ⟨[], ⟨"", none, 0, none⟩, 0, none⟩, false⟩

/-- 意味: 名前が、登録された外部の関数のものでないこと。 -/
def Extern.leaves (E : List Extern) (f : Fn) : Bool := E.all (·.name ≠ f.name)

def boolTy : Ty := .simple "BOOL"

/-- A constant BOOL. -/
def boolLit (b : Bool) : Expr := .lit boolTy (.bool b) false 0

/-! ## INTERSECT DISTINCT, EXCEPT DISTINCT -/

/-- 意味: 入力の行に、入力ごとに決まった真偽値の列を足す。 -/
def flagged (fcs : List Col) (i : Scan × List Col) (flags : List Bool) : Scan × List Col :=
  (.project ⟨i.2 ++ fcs, false, []⟩ (fcs.zip (flags.map boolLit)) i.1, i.2 ++ fcs)

/-- 意味: 列の値がすべて TRUE である行。 -/
def allOf (h : Head) : List Col → Scan → Scan
  | [], s => s
  | c :: cs, s => allOf h cs (.filter h s (.col c false))

/-- **INTERSECT and EXCEPT as a grouping.** Every row says from which input it comes; the rows of all inputs are grouped by their
values, and a group stays if its flags say so.

意味: 入力 `is` の行を、真偽値の列 `fcs`（入力ごとに `flags`）とともに集め、値の等しい行をまとめ、どの真偽値の列についても、集約関数 `f` の値が
TRUE である組だけを残したもの。 -/
def bySource (h : Head) (f : Fn) (fcs : List Col) (is : List (Scan × List Col)) (flags : List (List Bool)) : Scan :=
  let wide : Head := ⟨h.all ++ fcs, false, []⟩
  .project h [] (allOf wide fcs (.aggregate wide (.setOp wide "UNION_ALL" (is.zipWith (flagged fcs) flags))
    (h.all.map fun c => (c, .col c false)) (fcs.map fun c => (c, .mk f boolTy [.col c false] false "" none [] none))))

/-- 意味: `INTERSECT DISTINCT` では、入力ごとに 1 列、その入力の行であるか。`EXCEPT DISTINCT` では 1 列だけ、最初の入力の行であるか。 -/
def sourceFlags (kind : String) (n : Nat) : List (List Bool) :=
  if kind = "INTERSECT_DISTINCT" then (List.range n).map fun i => (List.range n).map (· == i)
  else (List.range n).map fun i => [i == 0]

/-- The function over the flags of a group: some row comes from the input, or every row comes from the first. -/
def sourceFn (kind : String) : Fn := if kind = "INTERSECT_DISTINCT" then builtin "logical_or" else builtin "logical_and"

/-- 意味: 書き直してよい入力。列の数がそろい、どの列の型にも値の意味がある。 -/
def setFits (h : Head) (is : List (Scan × List Col)) : Bool :=
  !is.isEmpty && !h.all.isEmpty && distinctIds h.all && h.all.all (·.type.sql?.isSome) &&
    is.all fun i => i.2.all (·.type.sql?.isSome) && i.2.length == h.all.length

/-- 意味: 集合演算。`INTERSECT DISTINCT` と `EXCEPT DISTINCT` は、グループ化で書く。 -/
def plainSet (E : List Extern) (h : Head) (kind : String) (is : List (Scan × List Col)) : Scan :=
  if (kind = "INTERSECT_DISTINCT" ∨ kind = "EXCEPT_DISTINCT") ∧ setFits h is ∧ Extern.leaves E (sourceFn kind) then
    let base := freshId (h.all ++ is.flatMap (·.2))
    let fcs := (List.range (if kind = "INTERSECT_DISTINCT" then is.length else 1)).map fun j => (⟨base + j, "$set", s!"in_{j}", boolTy⟩ : Col)
    bySource h (sourceFn kind) fcs is (sourceFlags kind is.length)
  else .setOp h kind is

/-! ## PIVOT, UNPIVOT, TABLESAMPLE -/

/-- 意味: 条件が TRUE なら TRUE、ほかは NULL。 -/
def mark (p : Expr) : Expr := .call (builtin "if") boolTy [p, boolLit true, .lit boolTy .null false 0]

/-- **The rows where a condition holds are those with the greatest mark.**

意味: 条件が TRUE の行だけを読む集約を、`HAVING MAX` で書いたもの。印は TRUE か NULL なので、最大の印を持つ行は、条件が TRUE の行である。 -/
def Agg.marked : Agg → Agg
  | .mk f t as d n h is l =>
    if h = some "WHERE" then .mk f t (as.modify (as.length - is.length - 1) mark) d n (some "MAX") is l else .mk f t as d n h is l

/-- 意味: `PIVOT`。キーでのグループ化と、値ごとの集約で書く。 -/
def plainPivot (E : List Extern) (h : Head) (i : Scan) (ks : List (Col × Expr)) (calls : List Agg) (t : Expr) (vs : List Expr) (cs : List (Col × Int × Int)) : Scan :=
  match pivotAggs calls t vs cs with
  | some as => if Extern.leaves E (builtin "$is_not_distinct_from") then .aggregate h i ks (as.map fun a => (a.1, a.2.marked)) else .pivot h i ks calls t vs cs
  | none => .pivot h i ks calls t vs cs

/-- 意味: 列 `e` の STRUCT の、`k` 番目からのフィールドのどれかが NULL でないか。`cs` は、そのフィールドの列。 -/
def anySet (e : Col) : List Col → Nat → Expr
  | [], _ => boolLit false
  | c :: cs, k => .call (builtin "if") boolTy [.call (builtin "$is_null") boolTy [.getField c.type (.col e false) k], anySet e cs (k + 1), boolLit true]

/-- 意味: 書き直してよい `UNPIVOT`。名前がどれも定数で、組の長さがそろい、出力の列が、入力から渡す列か、新しい列である。 -/
def unpivotFits (E : List Extern) (h : Head) (below : List Col) (vs : List Col) (c : Col) (ls : List Expr) (as : List (List Col)) (row : Ty) : Bool :=
  !h.ordered && (ls.mapM litOf?).isSome && ls.length == as.length && as.all (·.length == vs.length) && row.sql?.isSome &&
    h.cols.all (fun k => (kept below ++ vs ++ [c]).any (·.id = k.id)) && Extern.leaves E (builtin "$make_array") && Extern.leaves E (builtin "$is_null")

/-- **UNPIVOT as an expansion of an array.**

意味: `UNPIVOT`。行ごとに、組の列の値と名前からなる STRUCT の配列を作り、`UNNEST` で展開し、値がすべて NULL の要素を除き、フィールドを列に
取り出す。 -/
def plainUnpivot (E : List Extern) (h : Head) (i : Scan) (vs : List Col) (c : Col) (ls : List Expr) (as : List (List Col)) (ps : List (Col × Expr)) (n : Bool) : Scan :=
  let below := i.head.all ++ ps.map (·.1)
  let row : Ty := .struct ((vs ++ [c]).map fun c => ("", c.type))
  if unpivotFits E h below vs c ls as row then
    let e : Col := ⟨freshId (below ++ vs ++ [c] ++ h.all), "$unpivot", "row", row⟩
    let wide : Head := ⟨below ++ [e], false, []⟩
    let all : Scan := .array wide (some (passedOn i ps)) [.call (builtin "$make_array") (.array row) (unpivotRows row as ls)] [e] none none false
    .project h ((vs ++ [c]).zipIdx.map fun c => (c.1, .getField c.1.type (.col e false) c.2)) (if n then all else .filter wide all (anySet e vs 0))
  else .unpivot h i vs c ls as ps n
where
  /-- 意味: 組ごとの、列の値と名前からなる STRUCT。 -/
  unpivotRows (row : Ty) (as : List (List Col)) (ls : List Expr) : List Expr := (as.zip ls).map fun a => .makeStruct row (a.1.map (.col · false) ++ [a.2])

/-- 意味: `TABLESAMPLE`。行ごとに、残るかどうかが決まっていない条件での絞り込みで書く。 -/
def plainSample (E : List Extern) (h : Head) (i : Scan) (m : String) (z : Expr) (u : String) : Scan :=
  if Extern.leaves E (builtin "$less") ∧ Extern.leaves E (builtin "rand") then
    .filter h i (.call (builtin "$less") boolTy [.call (builtin "rand") (.simple "DOUBLE") [], .lit (.simple "DOUBLE") (.double 0x3FE0000000000000) false 0])
  else .sample h i m z u

/-- 意味: `UNNEST` を結合する条件。定数の TRUE（`LEFT JOIN UNNEST(a) ON TRUE`）は、条件が無いのと同じ。 -/
def plainOn : Option Expr → Option Expr
  | some (.lit _ (.bool true) _ _) => none
  | on => on

/-! ## The whole tree -/

mutual
/-- 意味: 式の中の問い合わせを書き直した式。 -/
def Expr.plain (E : List Extern) : Expr → Expr
  | .lit t l e i => .lit t l e i
  | .col c b => .col c b
  | .call f t as => .call f t (Exprs.plain E as)
  | .cast t a s => .cast t (a.plain E) s
  | .makeStruct t as => .makeStruct t (Exprs.plain E as)
  | .getField t a i => .getField t (a.plain E) i
  | .withExpr t vs a b => .withExpr t vs a (b.plain E)
  | .subquery t k ps none s => .subquery t k ps none (s.plain E)
  | .subquery t k ps (some a) s => .subquery t k ps (some (a.plain E)) (s.plain E)
def Exprs.plain (E : List Extern) : List Expr → List Expr
  | [] => []
  | a :: as => a.plain E :: Exprs.plain E as
def Expr.plain? (E : List Extern) : Option Expr → Option Expr
  | none => none
  | some a => some (a.plain E)
def Computed.plain (E : List Extern) : List (Col × Expr) → List (Col × Expr)
  | [] => []
  | (c, a) :: as => (c, a.plain E) :: Computed.plain E as
def Aggs.plain (E : List Extern) : List (Col × Agg) → List (Col × Agg)
  | [] => []
  | (c, .mk f t as d n h o l) :: rest => (c, .mk f t (Exprs.plain E as) d n h o l) :: Aggs.plain E rest
def Calls.plain (E : List Extern) : List Agg → List Agg
  | [] => []
  | .mk f t as d n h o l :: rest => .mk f t (Exprs.plain E as) d n h o l :: Calls.plain E rest
def Wins.plain (E : List Extern) : List (Col × Win) → List (Col × Win)
  | [] => []
  | (c, .mk f t as d n fr) :: rest => (c, .mk f t (Exprs.plain E as) d n fr) :: Wins.plain E rest
def Groups.plain (E : List Extern) : List WinGroup → List WinGroup
  | [] => []
  | .mk p o fs :: rest => .mk p o (Wins.plain E fs) :: Groups.plain E rest
def TvfArgs.plain (E : List Extern) : List TvfArg → List TvfArg
  | [] => []
  | .scalar e :: as => .scalar (e.plain E) :: TvfArgs.plain E as
  | .relation s cs :: as => .relation (s.plain E) cs :: TvfArgs.plain E as
  | .model n i :: as => .model n i :: TvfArgs.plain E as
def Entries.plain (E : List Extern) : List (String × Scan) → List (String × Scan)
  | [] => []
  | (n, s) :: es => (n, s.plain E) :: Entries.plain E es
def Inputs.plain (E : List Extern) : List (Scan × List Col) → List (Scan × List Col)
  | [] => []
  | (s, cs) :: is => (s.plain E, cs) :: Inputs.plain E is
def Scan.plain? (E : List Extern) : Option Scan → Option Scan
  | none => none
  | some s => some (s.plain E)
/-- 意味: 走査を、変換が持つ走査だけで書き直したもの。書き直せない走査は、そのまま残る。 -/
def Scan.plain (E : List Extern) : Scan → Scan
  | .singleRow h => .singleRow h
  | .table h n a is => .table h n a is
  | .filter h i p => .filter h (i.plain E) (p.plain E)
  | .project h cs i => .project h (Computed.plain E cs) (i.plain E)
  | .join h k l r on u => .join h k (l.plain E) (r.plain E) (Expr.plain? E on) u
  | .aggregate h i ks as => .aggregate h (i.plain E) (Computed.plain E ks) (Aggs.plain E as)
  | .grouping h i ks as gs cs b => .grouping h i ks as gs cs (b.plain E)
  | .keyed h s b => .keyed h s (b.plain E)
  | .analytic h i gs => .analytic h (i.plain E) (Groups.plain E gs)
  | .setOp h k is => plainSet E h k (Inputs.plain E is)
  | .array h i as es off on out => .array h (Scan.plain? E i) (Exprs.plain E as) es off (plainOn (Expr.plain? E on)) out
  | .withs h es q => .withs h (Entries.plain E es) (q.plain E)
  | .withRef h n => .withRef h n
  | .tvf h n a rs out as is sig => .tvf h n a rs out (TvfArgs.plain E as) is sig
  | .pivot h i ks calls t vs cs => plainPivot E h (i.plain E) (Computed.plain E ks) (Calls.plain E calls) (t.plain E) (Exprs.plain E vs) cs
  | .unpivot h i vs c ls as ps n => plainUnpivot E h (i.plain E) vs c ls as (Computed.plain E ps) n
  | .sample h i m z u => plainSample E h (i.plain E) m z u
  | .orderBy h i is => .orderBy h (i.plain E) is
  | .limit h i c d => .limit h (i.plain E) c d
end

/-- 意味: 文を、変換が持つ走査だけで書き直したもの。出力の列は変わらない。 -/
def Stmt.plain (E : List Extern) (s : Stmt) : Stmt := ⟨s.output, s.scan.plain E⟩

/-- 意味: 問い合わせ文の変換。まず文を書き直し（`Stmt.plain`）、それを変換する。結果は、出力の列の名前と、出力の列の順に並べた実行計画。 -/
def Stmt.conv (D : Decls) (s : Stmt) : V (List (String × SqlType) × Core.Rel) := (s.plain D.externs).convPlain D

end Flowtract.GoogleSql.Tree
