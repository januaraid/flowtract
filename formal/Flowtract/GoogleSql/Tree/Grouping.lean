import Flowtract.GoogleSql.Tree.ArrayOn

/-!
# Flowtract.GoogleSql.Tree.Grouping — GROUPING SETS, ROLLUP, CUBE and GROUPING as a union

`GROUP BY GROUPING SETS`, `ROLLUP` and `CUBE` "take a grouping list, generate grouping sets from it, and then produce a table as a union
of queries grouped by each grouping set"; keys outside the set are NULL (query-syntax, "Group rows by GROUPING SETS"), and `GROUPING(k)`
is 0 where `k` is in the set, else 1 (aggregate_functions, `GROUPING`). `groupingBody` writes this union down.

Two points are left open on the safe side:

* The analyzer says that the input is computed once for all sets. Here every query of the union computes it anew, which permits that
  and more (a difference only where the input has several permitted results).
* **The grand total of no row.** The documentation calls the empty set "equivalent to no `GROUP BY`", which gives a row also for an empty
  input; the reference implementation gives none when there are keys besides, and BigQuery gave none in the cases tried, `GROUPING SETS (())`
  among them. Both are permitted: the row stays if there was an input row, and otherwise by a condition with an open value
  (`RAND() < 0.5`).
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 組の並びから、いくつかを選んだ並びのすべて。 -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: as => (subsets as).map (a :: ·) ++ subsets as

mutual
/-- 意味: 1 つの項目が表す、グループ化の集合の数。 -/
def GroupingSet.count : GroupingSet → Nat
  | .set _ => 1
  | .rollup ps => ps.length + 1
  | .cube ps => 2 ^ ps.length
  | .list gs => GroupingSet.countAll gs
  | .product gs => GroupingSet.countProduct gs
def GroupingSet.countAll : List GroupingSet → Nat
  | [] => 0
  | g :: gs => g.count + GroupingSet.countAll gs
def GroupingSet.countProduct : List GroupingSet → Nat
  | [] => 1
  | g :: gs => g.count * GroupingSet.countProduct gs
end

mutual
/-- 意味: 1 つの項目が表す、グループ化の集合の並び。同じ集合が 2 度現れれば、行も 2 度現れる。

例: `ROLLUP(a, b)` は `()`・`(a)`・`(a, b)`、`CUBE(a, b)` は `(a, b)`・`(a)`・`(b)`・`()`、`a, ROLLUP(b)` は `(a)`・`(a, b)`。 -/
def GroupingSet.expand : GroupingSet → List (List Col)
  | .set cs => [cs]
  | .rollup ps => (List.range (ps.length + 1)).map fun n => (ps.take n).flatten
  | .cube ps => (subsets ps).map List.flatten
  | .list gs => GroupingSet.expandAll gs
  | .product gs => GroupingSet.expandProduct gs
/-- 意味: 項目の並びが表す集合の、すべての並び。 -/
def GroupingSet.expandAll : List GroupingSet → List (List Col)
  | [] => []
  | g :: gs => g.expand ++ GroupingSet.expandAll gs
/-- 意味: 項目ごとに 1 つずつ集合を選んで合わせたもの、のすべて。 -/
def GroupingSet.expandProduct : List GroupingSet → List (List Col)
  | [] => [[]]
  | g :: gs => g.expand.flatMap fun s => (GroupingSet.expandProduct gs).map (s ++ ·)
end

/-- 意味: `MIN(1)`。行の無いグループでは NULL、行のあるグループでは 1 である（`totalMark_iff`）。作成者の書いていない行数を数えないので、行数が INT64 に
収まるという前提を加えない。 -/
def totalMark : Agg := .mk (builtin "min") (.simple "INT64") [.lit (.simple "INT64") (.int 1) false 0] false "" none [] none

/-- 意味: `c > 0 OR RAND() < 0.5`。列 `c` が 1 なら TRUE、NULL なら TRUE か NULL（`openKeep_iff`）。 -/
def openKeep (c : Col) : Expr :=
  let bool : Ty := .simple "BOOL"
  let double : Ty := .simple "DOUBLE"
  .call (builtin "$or") bool
    [.call (builtin "$greater") bool [.col c false, .lit (.simple "INT64") (.int 0) false 0],
      .call (builtin "$less") bool [.call (builtin "rand") double [], .lit double (.double 0x3FE0000000000000) false 0]]

/-- 意味: キーの無い集約の 1 行。ただし、入力に行が無いときは、行があることも無いことも許す（公式文書と参照実装が一致しない）。 -/
def openTotal (cols : List Col) (input : Scan) (aggs : List (Col × Agg)) : Scan :=
  let some_ : Col := ⟨(aggs.map (·.1.id)).foldl max 0 + 1, "$grouping", "$some", .simple "INT64"⟩
  .filter ⟨cols, false, []⟩ (.aggregate ⟨cols ++ [some_], false, []⟩ input [] (aggs ++ [(some_, totalMark)])) (openKeep some_)

/-- 意味: 集合 `set` による集約で、集約の入力から計算しない列と、その値。集合に無いキーは NULL、`GROUPING(k)` は `k` が集合にあれば 0、無ければ 1。 -/
def outsideSet (h : Head) (keys : List (Col × Expr)) (calls : List (Col × Col)) (set : List Col) : List (Col × Option Int) :=
  h.all.filterMap fun c => match calls.find? (·.2 = c) with
    | some k => some (c, some (if set.contains k.1 then 0 else 1))
    | none => if (keys.map (·.1)).contains c && !set.contains c then some (c, none) else none

/-- 意味: `outsideSet` の 1 つの列を、定数の式として書いたもの。 -/
def outsideExpr : Col × Option Int → Expr
  | (_, some n) => .lit (.simple "INT64") (.int n) false 0
  | (c, none) => .lit c.type .null false 0

/-- 意味: 1 つの集合 `set` による集約。集合に無いキーは NULL、`GROUPING(k)` は `k` が集合にあれば 0、無ければ 1。 -/
def groupedBy (h : Head) (input : Scan) (keys : List (Col × Expr)) (aggs : List (Col × Agg)) (calls : List (Col × Col))
    (set : List Col) : Scan :=
  let here := keys.filter (set.contains ·.1)
  let cols := h.all.filter (here.map (·.1) ++ aggs.map (·.1)).contains
  .project ⟨h.all, false, []⟩ ((outsideSet h keys calls set).map fun c => (c.1, outsideExpr c))
    (if here.isEmpty then openTotal cols input aggs else keyedAggregate ⟨cols, false, []⟩ input here aggs)

/-- 意味: `GROUPING SETS`・`ROLLUP`・`CUBE` の付いた集約を、集合ごとの集約の `UNION ALL` として書いたもの。 -/
def groupingBody (h : Head) (input : Scan) (keys : List (Col × Expr)) (aggs : List (Col × Agg)) (sets : List GroupingSet)
    (calls : List (Col × Col)) : Scan :=
  .setOp h "UNION_ALL" ((GroupingSet.expandAll sets).map fun s => (groupedBy h input keys aggs calls s, h.all))

mutual
/-- The columns an item names. -/
def GroupingSet.cols : GroupingSet → List Col
  | .set cs => cs
  | .rollup ps | .cube ps => ps.flatten
  | .list gs | .product gs => GroupingSet.colsAll gs
def GroupingSet.colsAll : List GroupingSet → List Col
  | [] => []
  | g :: gs => g.cols ++ GroupingSet.colsAll gs
end

/-- 意味: 1 つの集約に許すグループ化の集合の数の上限。解析器の参照実装の上限（`AggregateOp::kMaxGroupingSets`）と同じ。 -/
def maxGroupingSets : Nat := 4096

/-- The expressions an aggregate computes for each row. -/
def Agg.args : Agg → List Expr
  | .mk _ _ as .. => as

/-- 意味: キーの式と集約の引数が、入力の行から読む列の番号。 -/
def readHere (keys : List (Col × Expr)) (aggs : List (Col × Agg)) : List ColId :=
  ((Exprs.around (keys.map (·.2) ++ aggs.flatMap (·.2.args))).filter fun k => !k.2).map (·.1.id)

/-- **When the keys may be computed beforehand** (`keyInput`).

意味: 列そのものでないキーを先に計算しても、式の値が変わらないこと。計算した列には値の意味があり、キーの式と集約の引数が読む列は、入力の列で、計算した列ではない。 -/
def onceApart (i : Head) (keys : List (Col × Expr)) (aggs : List (Col × Agg)) : Bool :=
  let once := keys.filter fun k => !k.2.isCol
  once.all (·.1.type.sql?.isSome) && (readHere keys aggs).all fun c => i.ids.contains c && !(once.map (·.1.id)).contains c

/-- 意味: 集約の列の番号がすべて違い、組を表す文字列をキーにするときには、キーを先に計算しても式の値が変わらないこと。 -/
def keysApart (i : Head) (keys : List (Col × Expr)) (aggs : List (Col × Agg)) : Bool :=
  distinctIds (keys.map (·.1) ++ aggs.map (·.1)) && (!keys.any (·.1.inexact) || keys.all (·.2.isCol) || onceApart i keys aggs)

/-- 意味: `GROUP BY` の記述を断る理由。番号を見分けられない列、キーでない列を指すもの、集合の無い `GROUPING`、集合を表さない項目、多すぎる集合。 -/
def groupingReasons (i : Head) (keys : List (Col × Expr)) (aggs : List (Col × Agg)) (sets : List GroupingSet) (calls : List (Col × Col)) : List ReadRefusal :=
  (if keysApart i keys aggs then []
    else [.value "ResolvedAggregateScan" "group_by_list" "columns that cannot be told apart by their numbers" "columns with numbers of their own"]) ++
  (if (GroupingSet.colsAll sets ++ calls.map (·.1)).all (keys.map (·.1)).contains then []
    else [.inconsistent "ResolvedAggregateScan" "a grouping set with a column that is no key"]) ++
  (if sets.isEmpty && !calls.isEmpty then [.value "ResolvedAggregateScan" "grouping_call_list" "GROUPING without grouping sets" "none"] else []) ++
  (if !sets.isEmpty && GroupingSet.countAll sets == 0 then [.value "ResolvedAggregateScan" "grouping_set_list" "items without a grouping set" "at least one grouping set"] else []) ++
  (if GroupingSet.countAll sets ≤ maxGroupingSets then []
    else [.value "ResolvedAggregateScan" "grouping_set_list" "more than 4096 grouping sets" "at most 4096"])

/-- 意味: `PIVOT` の列の番号を見分けられること。組を表す文字列でまとめる場合だけ確かめる。 -/
def pivotApart (i : Head) (keys : List (Col × Expr)) (calls : List Agg) (target : Expr) (values : List Expr) (cols : List (Col × Int × Int)) : Bool :=
  match pivotAggs calls target values cols with
  | some as => !keys.any (·.1.inexact) || keysApart i keys (as.map fun a => (a.1, a.2.marked))
  | none => true

/-- 意味: 窓関数の組が、入力の行から読む列の番号。区画の列、並べ替えの列、引数の式の列。外側の問い合わせの列は除く。 -/
def WinGroup.reads : WinGroup → List ColId
  | .mk p is fs => ((p.getD []).filter (!·.2)).map (·.1.id) ++ ((is.getD []).filter (!·.correlated)).map (·.col.id) ++
      ((Exprs.around (fs.flatMap (·.2.args))).filter (!·.2)).map (·.1.id)

/-- 意味: 窓関数の値を入れる列。 -/
def WinGroup.made : WinGroup → List Col
  | .mk _ _ fs => fs.map (·.1)

/-- 意味: 窓関数の走査の列の番号を見分けられること。組を表す文字列で区画に分ける場合だけ確かめる。読む列はどれも入力の列で、窓関数の列は入力の列でなく、渡す列は、そのどちらかである。 -/
def windowsApart (h i : Head) (gs : List WinGroup) : Bool :=
  gs.all (·.inexact.isEmpty) ||
    ((gs.flatMap WinGroup.reads).all i.ids.contains && (gs.flatMap WinGroup.made).all (fun c => !i.ids.contains c.id) &&
      h.ids.all fun c => i.ids.contains c || ((gs.flatMap WinGroup.made).map (·.id)).contains c)

/-- 意味: 組を表す文字列でまとめる走査で、列の番号を見分けられない（`ok` が偽）ときの、断る理由。 -/
def apartReasons (message field : String) (ok : Bool) : List ReadRefusal :=
  if ok then [] else [.value message field "columns that cannot be told apart by their numbers" "columns with numbers of their own"]

theorem apartReasons_none {message field : String} {ok : Bool} (h : apartReasons message field ok = []) : ok = true := by
  unfold apartReasons at h; split at h
  · assumption
  · cases h

section
private def a : Col := ⟨1, "", "a", .simple "INT64"⟩
private def b : Col := ⟨2, "", "b", .simple "INT64"⟩
private def c : Col := ⟨3, "", "c", .simple "INT64"⟩

/-- `ROLLUP(a, b)` -/
example : (GroupingSet.rollup [[a], [b]]).expand = [[], [a], [a, b]] := by rfl
/-- `CUBE(a, b)` -/
example : (GroupingSet.cube [[a], [b]]).expand = [[a, b], [a], [b], []] := by rfl
/-- `GROUPING SETS (a, ROLLUP(b, c))` -/
example : (GroupingSet.list [.set [a], .rollup [[b], [c]]]).expand = [[a], [], [b], [b, c]] := by rfl
/-- `GROUP BY a, ROLLUP(b)` -/
example : (GroupingSet.product [.set [a], .rollup [[b]]]).expand = [[a], [a, b]] := by rfl
end

end Flowtract.GoogleSql.Tree
