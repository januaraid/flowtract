import Flowtract.GoogleSql.Tree.Again

/-!
# Flowtract.GoogleSql.Tree.WrittenForm — what the written form of a statement says about two behaviours that no document settles

Two printed premises exclude something an engine might do and the documentation does not settle: that a row whose values can differ is computed again for every row that reads it (`WrittenForm.again`), and that a function reports an error that comes only from rows the query leaves out
(`WrittenForm.folds`). Whether they concern a statement is said here **of the statement as it is written**, over the resolved tree and with a reason for every constructor. The product has finer computations of its own over the plan it makes (`Core.Rel.placesIn`, `Core.Rel.folded`); nothing of them is used, so a
mistake there or in the conversion does not stand on both sides. The premise is printed where either says so (`Translate.assembled`), and `Whole/Said.lean` proves it of this one.

What is unknown counts as concerned: a function without a fixed value, a name nobody defined.
-/

namespace Flowtract.GoogleSql.Tree

/-- **The facts of a scan.**

意味: 走査の書き方から分かること。

* `drops` — 走査か、その下のどこかに、行か行の組を除きうるもの、または、サブクエリの値を足すものがあること
* `folds` — 走査の中のどこかで、失敗しうる集約関数か窓関数か外部の表関数が、そのような走査の上に立つか、一部の行だけを使うこと。グループ、区画、外側の行ごとの計算も、一部の行だけを使う
* `single` — 行が高々 1 つであること
* `rows` — 計算し直すと、行の数か、行の組み合わせが変わりうること
* `cols` — 計算し直すと、値が変わりうる列の番号
* `again` — 走査の中のどこかで、計算し直すと変わりうる 1 つの行を、いくつもの行が読むこと -/
structure WrittenForm where
  drops : Bool := false
  folds : Bool := false
  single : Bool := false
  rows : Bool := false
  cols : List ColId := []
  again : Bool := false

/-- 意味: 分からない走査。どれも当てはまるものとする。 -/
def WrittenForm.unknown (h : Head) : WrittenForm := ⟨true, true, false, true, h.all.map (·.id), true⟩

/-- 意味: 計算し直すと、列 `ids` で見て変わりうること。 -/
def WrittenForm.loose (f : WrittenForm) (ids : List ColId) : Bool := f.rows || ids.any f.cols.contains

/-- 意味: 名前の付いた問い合わせ（`WITH` の名前か、ビュー）の書き方。`places` は、変わりうる列の位置。 -/
structure NamedForm where
  form : WrittenForm
  places : List Nat

/-- 意味: 出力の列が `cols` である問い合わせの書き方を、名前で読むときのもの。 -/
def WrittenForm.named (f : WrittenForm) (cols : List Col) : NamedForm := ⟨f, (cols.zipIdx.filter fun c => f.cols.contains c.1.id).map (·.2)⟩

/-- 意味: 名前 `n` の問い合わせを、位置 `is` の列を `cs` として読む走査の書き方。どこかの中のこと（`folds`、`again`）は、その問い合わせの所で数えてあるが、ここでも数える。 -/
def NamedForm.read (n : NamedForm) (cs : List Col) (is : List Nat) : WrittenForm :=
  { n.form with cols := ((cs.zip is).filter fun c => n.places.contains c.2).map (·.1.id) }

/-- **The facts of an expression in a row.** Subqueries are computed one after the other, each beside the row with the values so far: `row` says whether that row can differ.

意味: 行の上の式の書き方から分かること。`loose` は、その行のまま計算し直すと値が変わりうること。`row` は、サブクエリや外部の処理の値まで足した行が、計算し直すと変わりうること。`adds` は、サブクエリの値を足すこと。 -/
structure ExprForm where
  loose : Bool := false
  row : Bool := false
  adds : Bool := false
  folds : Bool := false
  again : Bool := false

def ExprForm.or (a b : ExprForm) : ExprForm := ⟨a.loose || b.loose, b.row, a.adds || b.adds, a.folds || b.folds, a.again || b.again⟩

/-! ## The functions, by the documentation -/

/-- 意味: 名前が `names` のどれかである、組み込みの関数。 -/
def Fn.among (f : Fn) (names : List String) : Bool := names.any fun n => f.name == "GoogleSQL:" ++ n

/-- Counting and comparing do not fail. A sum can overflow, and no page lists the errors of the others, so they count as failing.

意味: 集約関数が、ある行の並びの上で失敗しうること。 -/
def Fn.aggFails (f : Fn) : Bool :=
  !f.among ["$count_star", "count", "countif", "min", "max", "max_by", "min_by", "any_value", "array_agg", "array_concat_agg", "logical_and", "logical_or", "approx_count_distinct"]

/-- The value of these functions rests on the values alone, not on the order in which an engine meets the rows. Among equal values of FLOAT64 (0 and -0) and of INTERVAL (a month and 30 days) MIN and MAX may give either, and a sum of FLOAT64 depends on the order.

意味: 集約関数 `f` の、型 `t` の結果が、行を見る順序によらないこと。 -/
def Fn.aggSettled (f : Fn) (t : Ty) : Bool :=
  f.among ["$count_star", "count", "countif", "logical_and", "logical_or"] || (f.among ["min", "max"] && !(t == .simple "DOUBLE" || t == .simple "INTERVAL")) ||
    (f.among ["sum"] && !(t == .simple "DOUBLE")) || (f.among ["avg"] && (t == .simple "NUMERIC" || t == .simple "BIGNUMERIC"))

/-- The rank of a row and the two distributions rest on the values of the ORDER BY alone; ROW_NUMBER, LAG and the like are free among ties.

意味: 番号付けの関数の結果が、同順位の行の並びによらないこと。 -/
def Fn.rankSettled (f : Fn) : Bool := f.among ["rank", "dense_rank", "percent_rank", "cume_dist"]

/-- 意味: 位置で決まる窓関数。集約関数でも外部の関数でもない。 -/
def Fn.placed (f : Fn) : Bool :=
  f.rankSettled || f.among ["row_number", "ntile", "lag", "lead", "first_value", "last_value", "nth_value", "percentile_cont", "percentile_disc"]

def Expr.isLit : Expr → Bool
  | .lit .. => true
  | _ => false

/-- NTILE, LAG, LEAD, NTH_VALUE and the percentiles refuse some numbers. A number that is written is refused on every row or on none.

意味: 位置で決まる窓関数が、ある行の上で失敗しうること。 -/
def Fn.placeFails (f : Fn) (as : List Expr) : Bool :=
  (f.among ["ntile"] && !as.all (·.isLit)) || (f.among ["lag", "lead", "nth_value", "percentile_cont", "percentile_disc"] && !(as.drop 1).all (·.isLit))

/-- 意味: 窓の範囲が、区画の全体であること。 -/
def wholeFrame : Option (String × Bound × Bound) → Bool
  | none => true
  | some (_, .mk a _, .mk b _) => a == "UNBOUNDED_PRECEDING" && b == "UNBOUNDED_FOLLOWING"

/-- A running total reads every row of its partition on the last row of it, so what it fails on is seen there.

意味: 窓の範囲が、区画の先頭から、少なくとも現在の行までか、少なくとも現在の行から、区画の末尾まであること。区画のどこかの行で、区画の行のすべてを使う。 -/
def reachingFrame : Option (String × Bound × Bound) → Bool
  | none => true
  | some (_, .mk a _, .mk b _) =>
    (a == "UNBOUNDED_PRECEDING" && (b == "CURRENT_ROW" || b == "OFFSET_FOLLOWING" || b == "UNBOUNDED_FOLLOWING")) || (b == "UNBOUNDED_FOLLOWING" && (a == "CURRENT_ROW" || a == "OFFSET_PRECEDING"))

/-! ## The traversal -/

/-- 意味: 走査の外にあって、その書き方を決めるもの。`names` は `WITH` の名前、`views` はビューの名前、`vol` は、同じ引数に違う値を返しうる関数。`same` は、同じ引数に同じ結果を返すと契約が約束する外部の関数。 -/
structure FormEnv where
  vol : Fn → Bool
  same : Fn → Bool
  views : String → Option NamedForm
  names : List (String × NamedForm) := []
  /-- 意味: 外側の行ごとに計算する問い合わせの中であること。 -/
  perRow : Bool := false

/-- 意味: スクリプトの変数を読む走査。値が 1 つに決まっているので、サブクエリとして数えない。 -/
def Scan.isVariable : Scan → Bool
  | .table _ n .. => Core.isVariable n
  | .keyed _ _ b | .project _ [] b => b.isVariable
  | _ => false

mutual
/-- 意味: 列 `L` の値が変わりうる行の上の式の書き方。`row` は、その行が、計算し直すと変わりうること。 -/
def Expr.form (E : FormEnv) (L : List ColId) (row : Bool) : Expr → ExprForm
  | .lit .. => { row := row }
  | .col c _ => { loose := L.contains c.id, row := row }
  | .call f _ as => let x := Exprs.form E L row as; if E.vol f then { x with loose := true, row := true } else x
  | .cast _ a _ | .getField _ a _ => a.form E L row
  | .makeStruct _ as => Exprs.form E L row as
  | .withExpr _ _ _ b => b.form E L row
  -- `x IN (…)`: the subquery reads `x`, a column of the row around it
  | .subquery _ _ _ (some a) s =>
    let x := a.form E L row; let y := s.form { E with perRow := true } L
    ⟨x.loose || y.rows || !y.cols.isEmpty, x.row || y.rows || !y.cols.isEmpty, true, x.folds || y.folds, x.again || y.again || x.row || x.loose⟩
  | .subquery _ kind ps none s =>
    if s.isVariable then { row := row } else
    let y := s.form { E with perRow := E.perRow || !ps.isEmpty } L
    -- the elements of an array may come in any order
    let l := y.rows || (kind != "EXISTS" && !y.cols.isEmpty) || kind == "ARRAY"
    ⟨l, row || l, true, y.folds, y.again || (row && !ps.isEmpty)⟩
/-- 意味: 順に計算する式の並びの書き方。 -/
def Exprs.form (E : FormEnv) (L : List ColId) (row : Bool) : List Expr → ExprForm
  | [] => { row := row }
  | a :: as => let x := a.form E L row; x.or (Exprs.form E L x.row as)
def Expr.form? (E : FormEnv) (L : List ColId) (row : Bool) : Option Expr → ExprForm
  | none => { row := row }
  | some a => a.form E L row
/-- 意味: 計算した列の並びの書き方と、その中の、値が変わりうる列の番号。 -/
def Computed.form (E : FormEnv) (L : List ColId) (row : Bool) : List (Col × Expr) → ExprForm × List ColId
  | [] => ({ row := row }, [])
  | (c, a) :: as => let x := a.form E L row; let y := Computed.form E L x.row as; (x.or y.1, if x.loose then c.id :: y.2 else y.2)
/-- 意味: 集計の呼び出しの並びの書き方。`drops` は、下の走査が行を除きうること。答えは、式の書き方、値が変わりうる列、行を除く指定があること。 -/
def Aggs.form (E : FormEnv) (L : List ColId) (row drops : Bool) : List (Col × Agg) → ExprForm × List ColId × Bool
  | [] => ({ row := row }, [], false)
  | (c, .mk f t as d nulls having _ limit) :: rest =>
    let x := Exprs.form E L row as
    let y := Aggs.form E L x.row drops rest
    let part := d || nulls == "IGNORE_NULLS" || having.isSome || limit.isSome
    let l := x.loose || E.vol f || limit.isSome || (d && !f.among ["count"]) || !(f.aggSettled t || E.same f)
    ({ x.or y.1 with folds := x.folds || y.1.folds || (f.aggFails && (part || drops || x.adds)) }, if l then c.id :: y.2.1 else y.2.1, part || y.2.2)
/-- 意味: `PIVOT` の集計の呼び出しの並びの書き方。答えは、式の書き方と、どれかの値が変わりうること。どの呼び出しも、`FOR` の値の合う行だけを使う。 -/
def Calls.form (E : FormEnv) (L : List ColId) (row : Bool) : List Agg → ExprForm × Bool
  | [] => ({ row := row }, false)
  | .mk f t as d _ _ _ limit :: rest =>
    let x := Exprs.form E L row as
    let y := Calls.form E L x.row rest
    let l := x.loose || E.vol f || limit.isSome || (d && !f.among ["count"]) || !(f.aggSettled t || E.same f)
    ({ x.or y.1 with folds := x.folds || y.1.folds || f.aggFails }, l || y.2)
/-- 意味: 同じ区画と順序を使う窓関数の並びの書き方。`keys` は、区画か順序の列の値が変わりうること。 -/
def Wins.form (E : FormEnv) (L : List ColId) (row drops keys : Bool) : List (Col × Win) → ExprForm × List ColId × Bool
  | [] => ({ row := row }, [], false)
  | (c, .mk f t as d nulls frame) :: rest =>
    let x := Exprs.form E L row as
    let y := Wins.form E L x.row drops keys rest
    let part := if f.placed then frame.isSome else d || nulls == "IGNORE_NULLS" || !wholeFrame frame
    let settled := if f.placed then f.rankSettled else (f.aggSettled t && !d && (wholeFrame frame || frame.any (·.1 == "RANGE"))) || E.same f
    let fails := if f.placed then f.placeFails as else f.aggFails
    let out := if f.placed then frame.isSome else d || nulls == "IGNORE_NULLS" || !reachingFrame frame
    ({ x.or y.1 with folds := x.folds || y.1.folds || (fails && (out || drops || x.adds)) }, if x.loose || keys || !settled then c.id :: y.2.1 else y.2.1, part || y.2.2)
def Groups.form (E : FormEnv) (L : List ColId) (row drops : Bool) : List WinGroup → ExprForm × List ColId × Bool
  | [] => ({ row := row }, [], false)
  | .mk p o fs :: rest =>
    let keys := (p.getD []).any (fun c => L.contains c.1.id) || (o.getD []).any fun i => L.contains i.col.id
    -- an engine that adds up the rows of two partitions fails on rows the function is not given
    let x := Wins.form E L row (drops || !(p.getD []).isEmpty || E.perRow) keys fs
    let y := Groups.form E L x.1.row drops rest
    (x.1.or y.1, x.2.1 ++ y.2.1, x.2.2 || y.2.2)
/-- 意味: テーブル関数の引数の書き方。渡すテーブルのどの列も読む。 -/
def TvfArgs.form (E : FormEnv) (L : List ColId) : List TvfArg → WrittenForm
  | [] => {}
  | .scalar e :: as => let x := e.form E L false; let y := TvfArgs.form E L as; { y with drops := y.drops || x.adds, folds := y.folds || x.folds, rows := y.rows || x.loose, again := y.again || x.again }
  | .relation s cs :: as =>
    let x := s.form E L; let y := TvfArgs.form E L as
    { drops := x.drops || y.drops, folds := x.folds || y.folds, rows := x.loose (cs.map (·.id)) || y.rows, again := x.again || y.again }
  | .model .. :: as => TvfArgs.form E L as
/-- 意味: `WITH` の名前を、前から順に足す。 -/
def Entries.form (E : FormEnv) : List (String × Scan) → List (String × NamedForm)
  | [] => E.names
  | (n, s) :: es => Entries.form { E with names := (n, (s.form E []).named s.head.cols) :: E.names } es
/-- 意味: 集合演算の入力の書き方。変わりうる列は、結果の列 `cols` の番号で答える。 -/
def Inputs.form (E : FormEnv) (L : List ColId) (cols : List Col) : List (Scan × List Col) → WrittenForm
  | [] => {}
  | (s, cs) :: is =>
    let x := s.form E L; let y := Inputs.form E L cols is
    { drops := x.drops || y.drops, folds := x.folds || y.folds, rows := x.rows || y.rows, again := x.again || y.again
      cols := ((cols.zip cs).filter fun c => x.cols.contains c.2.id).map (·.1.id) ++ y.cols }
def Input.form (E : FormEnv) (L : List ColId) : Option Scan → WrittenForm
  | none => { single := true }
  | some i => i.form E L
/-- **The form of a scan.** `L`: the columns of the rows around it whose values can differ.

意味: 走査の書き方。`L` は、外側の行の、値が変わりうる列。 -/
def Scan.form (E : FormEnv) (L : List ColId) : Scan → WrittenForm
  | .singleRow _ => { single := true }
  | .table h n _ is => ((E.views n).map fun v => v.read h.all is).getD {}
  | .recursiveRef _ => {}
  | .withRef h n => ((E.names.lookup n).map fun v => v.read h.cols (List.range h.cols.length)).getD (.unknown h)
  -- a condition leaves out rows; the row beside a subquery that reads it is read by all the rows of the subquery
  | .filter _ i p =>
    let x := i.form E L; let e := p.form E (x.cols ++ L) (x.loose i.head.ids)
    { x with drops := true, folds := x.folds || e.folds, rows := x.rows || e.loose, again := x.again || e.again }
  | .project _ cs i =>
    let x := i.form E L; let e := Computed.form E (x.cols ++ L) (x.loose i.head.ids) cs
    { x with drops := x.drops || e.1.adds, folds := x.folds || e.1.folds, cols := e.2 ++ x.cols, again := x.again || e.1.again }
  -- one row of a side stands beside every partner
  | .join h _ l r on _ =>
    let x := l.form E L; let y := r.form E L
    let e := Expr.form? E (x.cols ++ y.cols ++ L) (x.loose l.head.ids || y.loose r.head.ids) on
    let read := h.ids ++ (on.map fun p => p.around.map (·.1.id)).getD []
    { drops := true, folds := x.folds || y.folds || e.folds, single := x.single && y.single, rows := x.rows || y.rows || e.loose, cols := x.cols ++ y.cols,
      again := x.again || y.again || e.again || (!y.single && x.loose read) || (!x.single && y.loose read) }
  | .aggregate _ i ks as =>
    let x := i.form E L; let k := Computed.form E (x.cols ++ L) (x.loose i.head.ids) ks
    let drops := x.drops || k.1.adds
    -- so does one that adds up the rows of two groups, or of two rows around the subquery
    let a := Aggs.form E (x.cols ++ L) k.1.row (drops || !ks.isEmpty || E.perRow) as
    { drops := drops || a.1.adds || a.2.2, folds := x.folds || k.1.folds || a.1.folds, single := ks.isEmpty, rows := x.rows || k.1.loose, cols := k.2 ++ a.2.1, again := x.again || k.1.again || a.1.again }
  | .analytic _ i gs =>
    let x := i.form E L; let g := Groups.form E (x.cols ++ L) (x.loose i.head.ids) x.drops gs
    { x with drops := x.drops || g.1.adds || g.2.2, folds := x.folds || g.1.folds, cols := g.2.1 ++ (if x.rows then gs.flatMap (fun | .mk _ _ fs => fs.map (·.1.id)) else []) ++ x.cols, again := x.again || g.1.again }
  -- which rows are left of equal ones depends on every column
  | .setOp h kind is =>
    let x := Inputs.form E L h.cols is
    if kind == "UNION_ALL" then x else { x with drops := true, rows := x.rows || !x.cols.isEmpty }
  -- one row stands beside every element
  | .array h i as es off on outer =>
    let x := Input.form E L i
    let a := Exprs.form E (x.cols ++ L) (x.loose ((i.map (·.head.ids)).getD [])) as
    let own := if a.loose then es.map (·.id) ++ (off.toList.map (·.id)) else []
    let e := Expr.form? E (own ++ x.cols ++ L) (a.row || a.loose) on
    { drops := x.drops || outer || i.isSome || on.isSome || a.adds || e.adds, folds := x.folds || a.folds || e.folds, rows := x.rows || a.loose || e.loose, cols := own ++ x.cols
      again := x.again || a.again || e.again || (i.isSome && x.loose (h.ids ++ (on.map fun p => p.around.map (·.1.id)).getD [])) }
  | .grouping _ _ _ _ _ _ b | .keyed _ _ b => b.form E L
  | .withs _ es q => q.form { E with names := Entries.form E es } L
  | .recursive h b st =>
    let x := Inputs.form E L h.cols b; let y := Inputs.form E L h.cols st
    { drops := x.drops || y.drops, folds := x.folds || y.folds, rows := x.rows || y.rows || !x.cols.isEmpty || !y.cols.isEmpty, again := x.again || y.again }
  -- a table function reads whole tables, or one row at a time and answers with several rows
  | .tvf h n _ _ _ as _ sig =>
    let x := TvfArgs.form E L as
    let l := x.rows || E.vol ⟨n, sig, false⟩
    { drops := true, folds := x.folds || x.drops, rows := l, cols := if l then h.ids else [], again := x.again || x.rows }
  | .orderBy _ i _ => i.form E L
  | .limit _ i _ _ => let x := i.form E L; { x with drops := true, rows := true }
  -- an aggregation; every call reads the rows of one value
  | .pivot h i ks calls t vs _ =>
    let x := i.form E L; let k := Computed.form E (x.cols ++ L) (x.loose i.head.ids) ks
    let f := t.form E (x.cols ++ L) k.1.row
    let v := Exprs.form E (x.cols ++ L) f.row vs
    let c := Calls.form E (x.cols ++ L) v.row calls
    let l := f.loose || v.loose
    { drops := true, folds := x.folds || k.1.folds || f.folds || v.folds || c.1.folds, rows := x.rows || k.1.loose, cols := k.2 ++ (if l || c.2 then h.ids else [])
      again := x.again || k.1.again || f.again || v.again || c.1.again || l }
  -- one row of the input becomes several
  | .unpivot h i _ _ _ _ ps _ =>
    let x := i.form E L; let p := Computed.form E (x.cols ++ L) (x.loose i.head.ids) ps
    let l := x.rows || !x.cols.isEmpty || p.1.loose
    { drops := true, folds := x.folds || p.1.folds, rows := l, cols := if l then h.ids else [], again := x.again || p.1.again || l }
  -- some rows, others at every computation
  | .sample _ i .. => let x := i.form E L; { x with drops := true, single := false, rows := true }
end

end Flowtract.GoogleSql.Tree
