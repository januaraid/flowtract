import Flowtract.GoogleSql.Tree.Sem
import Flowtract.GoogleSql.Core.Agg.Basic

/-!
# Flowtract.GoogleSql.Tree.Keys — groups of equal values that are not the same

GROUP BY, SELECT DISTINCT, the set operations with DISTINCT, PIVOT and PARTITION BY put equal values into one group. Of FLOAT64 (`0` and `-0`, NaN and NaN) and INTERVAL
(1 month and 30 days) equal values may be different ones, and so may arrays and STRUCT values that hold them ("Groupable data types", data-types). The scans
of the tree group by the value itself. For such a column the reader writes the same table with a key of another kind: the text all the values of
a group share (`Core.Value.groupText`, `Core.groupText_sameGroup`).

**Which value of the group is shown** the documentation does not say. The body shows ANY_VALUE of the column: each value of the group is
permitted, for every column by itself. That it is one of the values of the group, and not another value equal to them (`0` for a group of `-0`), is an
assumption that rests on observations of BigQuery, not on the documentation, and is stated in the trust statements (`Translate.trustStatements`).

PARTITION BY is written in the same way. It takes no FLOAT64, ARRAY or STRUCT ("Groupable data types", data-types), so on BigQuery only INTERVAL is concerned.
-/

namespace Flowtract.GoogleSql.Tree

/-- A function of the analyzer, for the parts the reader adds. -/
def addedFn (n : String) : Fn := ⟨n, ⟨[], ⟨"", none, 0, none⟩, 0, none⟩, false⟩

/-- 意味: 列の型が、`GROUP BY` で同じ組に入る値が 1 つとは限らない型であること。FLOAT64、INTERVAL と、それらを含む配列と STRUCT。まとめられない型では、偽。 -/
def Col.inexact (c : Col) : Bool := match c.type.sql? with
  | some t => t.canGroup && !t.keyed
  | none => false

/-- The column with the text of the group. -/
def keyCol (id : ColId) (c : Col) : Col := ⟨id, "$group", c.name, .simple "STRING"⟩

/-- 意味: 式 `e` の値の組を表す文字列を計算する式。 -/
def groupKey (e : Expr) : Expr := .call (addedFn groupKeyName) (.simple "STRING") [e]

def maxId (cs : List Col) : Nat := (cs.map (·.id)).foldl max 0

def Expr.isCol : Expr → Bool
  | .col _ false => true
  | _ => false

/-- 意味: 値の等しさで組にできない型のキーを、その値の組を表す文字列に置き換えた集約。そのキーの列には ANY_VALUE で組のどれかの値を入れる。 -/
def textAggregate (h : Head) (i : Scan) (keys : List (Col × Expr)) (aggs : List (Col × Agg)) : Scan :=
  let first := maxId (h.all ++ i.head.all ++ keys.map (·.1) ++ aggs.map (·.1)) + 1
  .aggregate h i (keys.zipIdx.map fun k => if k.1.1.inexact then (keyCol (first + k.2) k.1.1, groupKey k.1.2) else k.1)
    ((keys.filter (·.1.inexact)).map (fun k => (k.1, .mk (addedFn "GoogleSQL:any_value") k.1.type [k.2] false "" none [] none)) ++ aggs)

/-- The key as it is read from the rows on which it is computed already. -/
def keyRead (k : Col × Expr) : Col × Expr := if k.2.isCol then k else (k.1, .col k.1 false)

/-- 意味: 入力の行に、列そのものでないキーの式の値の列を足したもの。 -/
def keyInput (i : Scan) (keys : List (Col × Expr)) : Scan :=
  let once := keys.filter fun k => !k.2.isCol
  .project ⟨i.head.all ++ once.map (·.1), false, []⟩ once i

/-- 意味: `GROUP BY` の集約。値の等しさで組にできない型のキーがあれば、その値の組を表す文字列をキーにし、列には ANY_VALUE で組のどれかの値を入れる。
キーの式は、行ごとに 1 度だけ、先に計算する。

例: `SELECT x, SUM(y) FROM t GROUP BY x`（`x` は FLOAT64）は、`SELECT ANY_VALUE(x), SUM(y) FROM t GROUP BY 「x の組を表す文字列」`。 -/
def keyedAggregate (h : Head) (i : Scan) (keys : List (Col × Expr)) (aggs : List (Col × Agg)) : Scan :=
  if (keys.filter (·.1.inexact)).isEmpty then .aggregate h i keys aggs
  else if keys.all (·.2.isCol) then textAggregate h i keys aggs
  else textAggregate h (keyInput i keys) (keys.map keyRead) aggs

/-- 意味: `UNION DISTINCT` を、`UNION ALL` の行の、すべての列での `GROUP BY` として書いたもの。 -/
def keyedUnion (h : Head) (is : List (Scan × List Col)) : Scan :=
  keyedAggregate h (.setOp ⟨h.all, false, []⟩ "UNION_ALL" is) (h.all.map fun c => (c, .col c false)) []

/-- 意味: `PARTITION BY` の列のうち、組を表す文字列に置き換えるもの。 -/
def WinGroup.inexact : WinGroup → List Col
  | .mk p _ _ => (p.getD []).filterMap fun c => if c.1.inexact = true ∧ c.2 = false then some c.1 else none

/-- 意味: `PARTITION BY` の列を `new` で置き換えたもの。 -/
def WinGroup.keyed (new : List (Col × Col)) : WinGroup → WinGroup
  | .mk p o fs => .mk (p.map (·.map fun c => if c.2 then c else ((new.lookup c.1).getD c.1, false))) o fs

/-- 意味: ウィンドウ関数の走査。`PARTITION BY` に、値の等しさで組にできない型の列があれば、その値の組を表す文字列の列を足し、それで区画に分ける。 -/
def keyedAnalytic (h : Head) (i : Scan) (gs : List WinGroup) : Scan :=
  let cs := (gs.flatMap WinGroup.inexact).eraseDups
  if cs.isEmpty then .analytic h i gs else
  let first := maxId (h.all ++ i.head.all ++ gs.flatMap fun | .mk _ _ fs => fs.map (·.1)) + 1
  let new := cs.zipIdx.map fun c => (c.1, keyCol (first + c.2) c.1)
  .analytic h (.project ⟨i.head.all ++ new.map (·.2), false, []⟩ (new.map fun c => (c.2, groupKey (.col c.1 false))) i) (gs.map (·.keyed new))

/-! ## The parts of INTERSECT DISTINCT, EXCEPT DISTINCT and PIVOT as a grouping -/

def distinctIds (cs : List Col) : Bool := decide (cs.map (·.id)).Nodup

/-- 意味: 列の並びのどれよりも大きい識別番号。 -/
def freshId (cs : List Col) : ColId := (cs.map (·.id)).foldr max 0 + 1

/-- A function of GoogleSQL, for the calls written here. -/
def builtin (n : String) : Fn := ⟨"GoogleSQL:" ++ n, ⟨[], ⟨"", none, 0, none⟩, 0, none⟩, false⟩

def boolTy : Ty := .simple "BOOL"

/-- A constant BOOL. -/
def boolLit (b : Bool) : Expr := .lit boolTy (.bool b) false 0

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
TRUE である組だけを残したもの。`agg` は、グループ化の走査の書き方。 -/
def bySource (h : Head) (f : Fn) (fcs : List Col) (is : List (Scan × List Col)) (flags : List (List Bool))
    (agg : Head → Scan → List (Col × Expr) → List (Col × Agg) → Scan := Scan.aggregate) : Scan :=
  let wide : Head := ⟨h.all ++ fcs, false, []⟩
  .project h [] (allOf wide fcs (agg wide (.setOp wide "UNION_ALL" (is.zipWith (flagged fcs) flags))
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

/-- 意味: 入力を見分ける真偽値の列。`INTERSECT DISTINCT` では入力ごとに 1 列、`EXCEPT DISTINCT` では 1 列。 -/
def sourceCols (h : Head) (kind : String) (is : List (Scan × List Col)) : List Col :=
  (List.range (if kind = "INTERSECT_DISTINCT" then is.length else 1)).map fun j => ⟨freshId (h.all ++ is.flatMap (·.2)) + j, "$set", s!"in_{j}", boolTy⟩

/-- 意味: `INTERSECT DISTINCT` と `EXCEPT DISTINCT` を、すべての列での `GROUP BY` として書いたもの。値の等しさで組にできない型の列は、組を表す文字列でまとめる。

例: FLOAT64 の列では、`0` と `-0` は同じ行であり、`SELECT 0.0 EXCEPT DISTINCT SELECT -0.0` の結果に行は無い。 -/
def keyedSources (h : Head) (kind : String) (is : List (Scan × List Col)) : Scan :=
  bySource h (sourceFn kind) (sourceCols h kind is) is (sourceFlags kind is.length) keyedAggregate

/-- 意味: 条件が TRUE なら TRUE、ほかは NULL。 -/
def mark (p : Expr) : Expr := .call (builtin "if") boolTy [p, boolLit true, .lit boolTy .null false 0]

/-- **The rows where a condition holds are those with the greatest mark.**

意味: 条件が TRUE の行だけを読む集約を、`HAVING MAX` で書いたもの。印は TRUE か NULL なので、最大の印を持つ行は、条件が TRUE の行である。 -/
def Agg.marked : Agg → Agg
  | .mk f t as d n h is l =>
    if h = some "WHERE" then .mk f t (as.modify (as.length - is.length - 1) mark) d n (some "MAX") is l else .mk f t as d n h is l

/-! ## What the reader writes -/

/-- 意味: 解析器の答えの `GROUP BY` の走査を、木にしたもの。書かれたとおりの走査に、必要なら、組を表す文字列をキーにした走査を添える。 -/
def readAggregate (h : Head) (i : Scan) (keys : List (Col × Expr)) (aggs : List (Col × Agg)) : Scan :=
  if keys.any (·.1.inexact) then .keyed h (.aggregate h i keys aggs) (keyedAggregate h i keys aggs) else .aggregate h i keys aggs

/-- 意味: 重複する行を 1 つにする集合演算の種類。 -/
def setKinds : List String := ["UNION_DISTINCT", "INTERSECT_DISTINCT", "EXCEPT_DISTINCT"]

/-- 意味: 集合演算を読み取れること。重複する行を 1 つにする演算で、値の等しさで組にできない型の列があれば、書き直してよい入力であること（`setFits`）。 -/
def setApart (h : Head) (kind : String) (is : List (Scan × List Col)) : Bool := !(setKinds.contains kind && h.all.any Col.inexact) || setFits h is

/-- 意味: 集合演算の走査についての、同じもの。 -/
def readSetOp (h : Head) (kind : String) (is : List (Scan × List Col)) : Scan :=
  if kind = "UNION_DISTINCT" ∧ h.all.any Col.inexact = true then .keyed h (.setOp h kind is) (keyedUnion h is)
  else if (kind = "INTERSECT_DISTINCT" ∨ kind = "EXCEPT_DISTINCT") ∧ h.all.any Col.inexact = true ∧ setFits h is = true then
    .keyed h (.setOp h kind is) (keyedSources h kind is)
  else .setOp h kind is

/-- 意味: `PIVOT` の走査についての、同じもの。キーは、`PIVOT` が使わない列のすべて。 -/
def readPivot (h : Head) (i : Scan) (ks : List (Col × Expr)) (calls : List Agg) (t : Expr) (vs : List Expr) (cs : List (Col × Int × Int)) : Scan :=
  match pivotAggs calls t vs cs with
  | some as =>
    if ks.any (·.1.inexact) then .keyed h (.pivot h i ks calls t vs cs) (keyedAggregate h i ks (as.map fun a => (a.1, a.2.marked)))
    else .pivot h i ks calls t vs cs
  | none => .pivot h i ks calls t vs cs

/-- 意味: ウィンドウ関数の走査についての、同じもの。 -/
def readAnalytic (h : Head) (i : Scan) (gs : List WinGroup) : Scan :=
  if gs.any (!·.inexact.isEmpty) then .keyed h (.analytic h i gs) (keyedAnalytic h i gs) else .analytic h i gs

end Flowtract.GoogleSql.Tree
