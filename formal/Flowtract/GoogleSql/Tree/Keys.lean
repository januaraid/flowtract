import Flowtract.GoogleSql.Tree.Syntax
import Flowtract.GoogleSql.Core.Agg.Basic

/-!
# Flowtract.GoogleSql.Tree.Keys — groups of equal values that are not the same

GROUP BY, SELECT DISTINCT, UNION DISTINCT and PARTITION BY put equal values into one group. Of FLOAT64 (`0` and `-0`, NaN and NaN) and INTERVAL
(1 month and 30 days) equal values may be different ones, and so may arrays and STRUCT values that hold them ("Groupable data types", data-types). The scans
of the tree group by the value itself. For such a column the reader writes the same table with a key of another kind: the text all the values of
a group share (`Core.Value.groupText`, `Core.groupText_sameGroup`).

**Which value of the group is shown** the documentation does not say. The body shows ANY_VALUE of the column: each value of the group is
permitted, for every column by itself.

PARTITION BY takes no FLOAT64, ARRAY or STRUCT ("Groupable data types", data-types): there only INTERVAL is written so.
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

/-- 意味: `GROUP BY` の集約。値の等しさで組にできない型のキーがあれば、その値の組を表す文字列をキーにし、列には ANY_VALUE で組のどれかの値を入れる。
キーの式は、行ごとに 1 度だけ計算する。

例: `SELECT x, SUM(y) FROM t GROUP BY x`（`x` は FLOAT64）は、`SELECT ANY_VALUE(x), SUM(y) FROM t GROUP BY 「x の組を表す文字列」`。 -/
def keyedAggregate (h : Head) (i : Scan) (keys : List (Col × Expr)) (aggs : List (Col × Agg)) : Scan :=
  let inexact := keys.filter (·.1.inexact)
  if inexact.isEmpty then .aggregate h i keys aggs else
  let first := maxId (h.all ++ i.head.all ++ keys.map (·.1) ++ aggs.map (·.1)) + 1
  let once := inexact.filter fun k => !k.2.isCol
  let arg (k : Col × Expr) : Expr := if k.2.isCol then k.2 else .col k.1 false
  .aggregate h (if once.isEmpty then i else .project ⟨i.head.all ++ once.map (·.1), false, false⟩ once i)
    (keys.zipIdx.map fun k => if k.1.1.inexact then (keyCol (first + k.2) k.1.1, groupKey (arg k.1)) else k.1)
    (inexact.map (fun k => (k.1, .mk (addedFn "GoogleSQL:any_value") k.1.type [arg k] false "" none [] none)) ++ aggs)

/-- 意味: `UNION DISTINCT` を、`UNION ALL` の行の、すべての列での `GROUP BY` として書いたもの。 -/
def keyedUnion (h : Head) (is : List (Scan × List Col)) : Scan :=
  keyedAggregate h (.setOp ⟨h.all, false, false⟩ "UNION_ALL" is) (h.all.map fun c => (c, .col c false)) []

/-- 意味: `PARTITION BY` の列のうち、組を表す文字列に置き換えるもの。 -/
def WinGroup.inexact : WinGroup → List Col
  | .mk p _ _ => (p.getD []).filterMap fun c => if c.1.type.sql? = some .interval ∧ c.2 = false then some c.1 else none

/-- 意味: `PARTITION BY` の列を `new` で置き換えたもの。 -/
def WinGroup.keyed (new : List (Col × Col)) : WinGroup → WinGroup
  | .mk p o fs => .mk (p.map (·.map fun c => if c.2 then c else ((new.lookup c.1).getD c.1, false))) o fs

/-- 意味: ウィンドウ関数の走査。`PARTITION BY` に INTERVAL の列があれば、その値の組を表す文字列の列を足し、それで区画に分ける。 -/
def keyedAnalytic (h : Head) (i : Scan) (gs : List WinGroup) : Scan :=
  let cs := (gs.flatMap WinGroup.inexact).eraseDups
  if cs.isEmpty then .analytic h i gs else
  let first := maxId (h.all ++ i.head.all ++ gs.flatMap fun | .mk _ _ fs => fs.map (·.1)) + 1
  let new := cs.zipIdx.map fun c => (c.1, keyCol (first + c.2) c.1)
  .analytic h (.project ⟨i.head.all ++ new.map (·.2), false, false⟩ (new.map fun c => (c.2, groupKey (.col c.1 false))) i) (gs.map (·.keyed new))

/-- 意味: 解析器の答えの `GROUP BY` の走査を、木にしたもの。書かれたとおりの走査に、必要なら、組を表す文字列をキーにした走査を添える。 -/
def readAggregate (h : Head) (i : Scan) (keys : List (Col × Expr)) (aggs : List (Col × Agg)) : Scan :=
  if keys.any (·.1.inexact) then .keyed h (.aggregate h i keys aggs) (keyedAggregate h i keys aggs) else .aggregate h i keys aggs

/-- 意味: 集合演算の走査についての、同じもの。 -/
def readSetOp (h : Head) (kind : String) (is : List (Scan × List Col)) : Scan :=
  if kind = "UNION_DISTINCT" ∧ h.all.any Col.inexact = true then .keyed h (.setOp h kind is) (keyedUnion h is) else .setOp h kind is

/-- 意味: ウィンドウ関数の走査についての、同じもの。 -/
def readAnalytic (h : Head) (i : Scan) (gs : List WinGroup) : Scan :=
  if gs.any (!·.inexact.isEmpty) then .keyed h (.analytic h i gs) (keyedAnalytic h i gs) else .analytic h i gs

end Flowtract.GoogleSql.Tree
