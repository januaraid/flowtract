import Flowtract.GoogleSql.Tree.Convert
import Flowtract.GoogleSql.Tree.Span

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

/-- 意味: 名前が、登録された外部の関数のものでないこと。 -/
def Extern.leaves (E : List Extern) (f : Fn) : Bool := E.all (·.name ≠ f.name)

/-! ## INTERSECT DISTINCT, EXCEPT DISTINCT -/

/-- 意味: 集合演算。`INTERSECT DISTINCT` と `EXCEPT DISTINCT` は、グループ化で書く。 -/
def plainSet (E : List Extern) (h : Head) (kind : String) (is : List (Scan × List Col)) : Scan :=
  if (kind = "INTERSECT_DISTINCT" ∨ kind = "EXCEPT_DISTINCT") ∧ setFits h is ∧ Extern.leaves E (sourceFn kind) then
    bySource h (sourceFn kind) (sourceCols h kind is) is (sourceFlags kind is.length)
  else .setOp h kind is

/-! ## PIVOT, UNPIVOT, TABLESAMPLE -/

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

/-! ## Arguments of a table function -/

/-- 意味: 引数の式の値を並べる列。番号は 1 から順。 -/
def argCols (es : List Expr) : List Col := es.zipIdx.map fun x => ⟨x.2 + 1, "$arguments", "", x.1.type⟩

/-- 意味: 引数の式の値を並べた、1 行だけの表。 -/
def argScan (es : List Expr) : Scan := .project ⟨argCols es, false, []⟩ ((argCols es).zip es) (.singleRow ⟨[], false, []⟩)

/-- 意味: テーブル関数の呼び出し。契約が、引数の値を表の 1 行として受け取る（`rowContract?`）なら、値の引数を、その 1 行の表で書く。 -/
def plainTvf (E : List Extern) (h : Head) (n a : String) (rs : List Kept) (out : List (String × Ty)) (as : List TvfArg) (is : List Nat) (sig : Sig) : Scan :=
  let es := as.filterMap (·.value?)
  match (if es ≠ [] ∧ es.all (·.type.sql?.isSome) = true then rowContract? E n sig else none) with
  | some c => .tvf h n a (withRow c rs) out (as.filter (·.value?.isNone) ++ [.relation (argScan es) (argCols es)]) is sig.withoutValues
  | none => .tvf h n a rs out as is sig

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
  | .recursive h b st => .recursive h (Inputs.plain E b) (Inputs.plain E st)
  | .recursiveRef h => .recursiveRef h
  | .tvf h n a rs out as is sig => plainTvf E h n a rs out (TvfArgs.plain E as) is sig
  | .pivot h i ks calls t vs cs => plainPivot E h (i.plain E) (Computed.plain E ks) (Calls.plain E calls) (t.plain E) (Exprs.plain E vs) cs
  | .unpivot h i vs c ls as ps n => plainUnpivot E h (i.plain E) vs c ls as (Computed.plain E ps) n
  | .sample h i m z u => plainSample E h (i.plain E) m z u
  | .orderBy h i is => .orderBy h (i.plain E) is
  | .limit h i c d => .limit h (i.plain E) c d
end

/-- 意味: 文を、変換が持つ走査だけで書き直したもの。出力の列は変わらない。 -/
def Stmt.plain (E : List Extern) (s : Stmt) : Stmt := { s with scan := s.scan.plain E }

/-- 意味: 問い合わせ文の変換。大きすぎる文（`spanLimit`）は断る。そうでなければ、まず文を書き直し（`Stmt.plain`）、それを変換する。結果は、出力の列の名前と、
出力の列の順に並べた実行計画。 -/
def Stmt.conv (D : Decls) (s : Stmt) : V (List (String × SqlType) × Core.Rel) :=
  if spanLimit < s.span then refuse (.tooLarge s.span spanLimit) else (s.plain D.externs).convPlain D

theorem Stmt.conv_ok {D : Decls} {s : Stmt} {r : List (String × SqlType) × Core.Rel} (h : s.conv D = .ok r) :
    (s.plain D.externs).convPlain D = .ok r := by
  unfold Stmt.conv at h
  split at h
  · cases h
  · exact h

end Flowtract.GoogleSql.Tree
