import Flowtract.GoogleSql.Tree.Script.Sem
import Flowtract.GoogleSql.Tree.Script.Local

/-!
# Flowtract.GoogleSql.Tree.Script.Translate — a statement that changes rows, as queries

`Dml.nodes` writes a statement as nodes of a pipeline: queries that compute the new rows of the table from the rows before. What
is proved about them is in `Tree.Script.Equiv`.

* INSERT is the union of the table and the new rows; DELETE keeps the rows for which the condition is not TRUE; UPDATE computes
  the condition once per row and then every column.
* MERGE has three nodes. `#old` numbers the rows of the table, `#acts` is the join with the source: for every row of it the
  number of the clause that applies and the new values. The last one takes the rows of the table that no clause changes, and the
  rows the clauses write. The error of a target row with several source rows is a scalar subquery with two rows. It is certain where
  the row is written and a clause applies to a second row of the join (`severalActs`, in the branch of an IF that is taken), and
  possible where a clause applies and the row has a second row in the join (`severalRows`, in a branch that is never taken: an engine
  may evaluate a subquery there, `Expr.Ev.early`).
* A value that does not fit its column makes a call of `ERROR` fail (`Scan.limited`). The limits are applied to the rows that are written and to no
  other (`Scan.settled`).

The queries use only forms whose meaning is fixed (IF, CASE, subqueries), and ROW_NUMBER, IS NULL, LENGTH and `>` (`Plain`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value)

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

open Build

/-- 意味: 走査の行に、計算した列を足す走査。 -/
def Scan.plus (s : Scan) (cs : List (Col × Expr)) : Scan := .project (hd (s.head.all ++ cs.map (·.1))) cs s

/-- 意味: 走査の行をつなげたもの。 -/
def unionOf (cs : List Col) (is : List (Scan × List Col)) : Scan := .setOp ⟨cs, false, []⟩ "UNION_ALL" is

/-- 意味: `ERROR` に渡す、列の制限に合わない値についての文。 -/
abbrev unfitText : String := "a value does not fit the column it is written to: NULL where NOT NULL is demanded, or a value that is too long"

/-- 意味: その文を値とする式。 -/
def unfit : Expr := .lit (.simple "STRING") (.string unfitText) false 0

/-- **A value that fails exactly where `bad` is TRUE**: a call of `ERROR`, and no subquery. Such a row is certain to fail, and a failure inside a subquery
would be one that is only possible.

意味: 列 `bad` が TRUE の行で実行時エラーになり、そのほかの行で NULL になる式。 -/
def failIf (bad : Col) : Expr := ifE intT (at_ bad) (.call (fn "GoogleSQL:error") intT [unfit]) (nullOf (new bad.id "guard" intT))

/-- 意味: 列の値が長さの制限より長ければ TRUE、そうでなければ `rest`。 -/
def tooLong (c : Col) (rest : Expr) : Option Nat → Expr
  | some n => ifE boolT (.call (fn "GoogleSQL:$greater") boolT [.call (fn "GoogleSQL:length") intT [at_ c], num n]) yes rest
  | none => rest

/-- 意味: 列の値のどれかが、制限に合わないこと。 -/
def misfit : List (Col × Limit) → Expr
  | [] => no
  | (c, l) :: cs =>
    let rest := tooLong c (misfit cs) l.length
    if l.required then ifE boolT (.call (fn "GoogleSQL:$is_null") boolT [at_ c]) yes rest else rest

/-! ### Rows that are there -/

/-- The columns that every row of the result has, as far as the form of the scan says so. `W`: the names of WITH, each with the number of
its columns. A scan the analyzer writes gives all its columns; a tree that does not may give fewer.

意味: 走査の結果のどの行にも値があると、走査の形から分かる列の番号。`W` は、見えている WITH の名前と、その列の数。 -/
def Scan.gives (W : List (String × Nat)) : Scan → List ColId
  | .singleRow _ | .pivot .. | .unpivot .. => []
  | .table h _ _ is => if (h.at is).length = h.ids.length then h.ids else []
  | .filter h i _ | .orderBy h i _ | .limit h i _ _ | .sample h i _ _ _ => h.ids.filter (· ∈ i.gives W)
  | .project h cs i => h.ids.filter (· ∈ cs.map (·.1.id) ++ i.gives W)
  | .join h _ l r _ _ => h.ids.filter (· ∈ l.gives W ++ r.gives W)
  | .aggregate h _ ks as => h.ids.filter (· ∈ ks.map (·.1.id) ++ as.map (·.1.id))
  | .grouping h _ _ _ _ _ b => h.ids.filter (· ∈ b.gives W)
  | .keyed h _ b => h.ids.filter (· ∈ b.gives W)
  | .analytic h i _ => h.ids.filter (· ∈ i.gives W)
  | .setOp h _ is => if is.all fun i => (Tree.kept i.2).length = h.ids.length then h.ids else []
  | .array h (some i) _ _ _ _ _ => h.ids.filter (· ∈ i.gives W)
  | .array _ none .. => []
  | .withs h es q => h.ids.filter (· ∈ q.gives (es.foldl (fun W e => (e.1, e.2.head.ids.length) :: W) W))
  | .withRef h n => if W.lookup n = some h.ids.length then h.ids else []
  | .recursive h b st => if (b ++ st).all fun i => (Tree.kept i.2).length = h.ids.length then h.ids else []
  | .recursiveRef h => if (h.at (List.range h.all.length)).length = h.ids.length then h.ids else []
  | .tvf h _ _ _ _ _ is _ => if is.length = h.ids.length then h.ids else []

/-- 意味: 列の並びから、前に同じ番号のある列を除いたもの。 -/
def singled : List Col → List Col
  | [] => []
  | c :: cs => c :: (singled cs).filter (·.id ≠ c.id)

/-- 意味: 行の無い走査。 -/
def noRows (cs : List Col) : Scan :=
  .filter (hd cs) (.project (hd cs) (cs.map fun c => (c, nullOf c)) (.singleRow (hd []))) no

/-- **Expressions above this scan meet the rows of its result only.** A limit of a column speaks about the rows that are written, and a row the query
does not yield is never written. An engine may compute an expression of a query on a row that a condition drops later; what is written to a table
is no such expression. The form for this is one that exists: a recursion whose recursive part yields nothing. It gives the rows of its base, and
the results of a recursion are computed as they stand (`Core.Rel.passes`).

意味: 走査 `s` の結果の行を、列 `is` だけ持つものにして渡す走査。上の式は、結果に無い行（後の条件が落とす行など）では計算されない。
`s` のどの行にも `is` の値があると分からなければ、`s` のまま。 -/
def Scan.settled (s : Scan) (is : List ColId) : Scan :=
  let cs := singled (s.head.cols.filter (·.id ∈ is))
  if cs ≠ [] ∧ ∀ i ∈ is, i ∈ s.gives [] then .recursive ⟨cs, false, []⟩ [(s, cs)] [(noRows cs, cs)] else s

/-- 意味: 走査を、そのまま使うこと。`Scan.settled` を使わない形を述べるための名前。 -/
def Scan.asIs (s : Scan) (_ : List ColId) : Scan := s

/-- 意味: 走査 `s` の行のうち、`when_` が TRUE で、列 `vs` の値が制限に合わないものがあれば、実行時エラーになる走査。行は変えない。
制限が無ければ、`s` のまま。`f` は、`s` の結果の行だけを調べるようにする形（`Scan.settled`）か、`s` をそのまま使う形（`Scan.asIs`）。 -/
def Scan.limited (f : Scan → List ColId → Scan) (s : Scan) (b : ColId) (when_ : Expr) (vs : List Col) (ls : List Limit) : Scan :=
  if ls.all (· = {}) then s else
    let bad := new b "bad" boolT
    let e := ifE boolT when_ (misfit (vs.zip ls)) no
    ((f s (e.reads ++ s.head.ids)).plus [(bad, e)]).plus [(new (b + 1) "guard" intT, failIf bad)]

/-- 意味: 列の並びと同じ名前と型の、新しい列。 -/
def fresh (b : ColId) (cs : List Col) : List Col := cs.zipIdx.map fun c => new (b + c.2) c.1.name c.1.type

/-- 意味: 列を、その名前で出力する問い合わせ文。 -/
def stmtOf (cs : List Col) (s : Scan) : Stmt := { output := cs.map fun c => (c.name, c), scan := s }

/-! ## The statements -/

/-- 意味: 式が、いまの行の列か定数であること。 -/
def Expr.asRead : Expr → Bool
  | .col .. | .lit .. => true
  | _ => false

/-- **Only the store computes something.** The digits of a column and the limits inside of it are applied by a function in the expression that is
written (`Limit.rounded`). Where its argument is a column or a constant, that function is all there is to compute, and it belongs to the
store. Where the author computes the value, the expression is one of the query.

意味: 制限 `l` の列に書く式 `e` が、列か定数、または、それに制限を当てはめたものであること。 -/
def Limit.direct (l : Limit) (e : Expr) : Bool :=
  e.asRead || (l.inside.isSome || l.digits.isSome) && match e with
    | .call _ _ (a :: ps) => ps.all (·.asRead) && (a.asRead || l.inside.isNone && l.even = some true && match a with
      | .call _ _ as => as.all (·.asRead)
      | _ => false)
    | _ => false

/-- 意味: 列に書く式の並び `es` のうち、計算するのは列の桁数か、列の中の制限を当てはめることだけで、それをする列があること。 -/
def Target.stores (t : Target) (es : List Expr) : Bool :=
  t.limits.any (fun l => l.inside.isSome || l.digits.isSome) && es.zipIdx.all fun e => ((t.limits[e.2]?).getD {}).direct e.1

/-- 意味: INSERT の後の行を計算する走査。`f` は、列の制限を、書く行だけに当てはめる形（`Scan.settled`）か、そうしない形。 -/
def insertScan (f : Scan → List ColId → Scan) (b : ColId) (t : Target) (src : List (Scan × List Expr)) : Scan :=
  let vs := fresh b t.cols
  unionOf t.cols [(t.scan, t.cols),
    ((unionOf vs (src.map fun s => (.project (hd vs) (vs.zip s.2) (if t.stores s.2 then f s.1 (Expr.readsAll s.2) else s.1), vs))).limited f (b + vs.length) yes vs t.limits, vs)]

/-- 意味: UPDATE の後の、列の値の式。`v` は条件の値の列。 -/
def setExpr (v : Col) (c : Col × Option Expr) : Expr := match c.2 with
  | some e => ifE c.1.type (at_ v) e (at_ c.1)
  | none => at_ c.1

/-- 意味: UPDATE の後の行を計算する走査。 -/
def updateScan (f : Scan → List ColId → Scan) (b : ColId) (t : Target) (c : Expr) (sets : List (Option Expr)) : Scan :=
  let v := new b "holds" boolT
  let vs := fresh (b + 1) t.cols
  (Scan.project (hd (v :: vs)) (vs.zip ((t.cols.zip sets).map (setExpr v))) (t.scan.plus [(v, c)])).limited f (b + 1 + vs.length) (at_ v) vs t.limits

/-- 意味: DELETE の後の行を計算する走査。 -/
def deleteScan (b : ColId) (t : Target) (c : Expr) : Scan :=
  let v := new b "holds" boolT
  .filter (hd t.cols) (t.scan.plus [(v, c)]) (ifE boolT (at_ v) no yes)

/-! ### MERGE -/

/-- 意味: 当てはまる最初の句の番号を求める式。無ければ 0。 -/
def chain : List (Nat × Clause) → Expr
  | [] => num 0
  | (n, c) :: cs => ifE intT c.cond (num n) (chain cs)

/-- 意味: 書く句の番号と、その式の並び。 -/
def writers (cs : List Clause) : List (Nat × List Expr) := (numbered cs).filterMap fun c => c.2.act.map (c.1, ·)

/-- 意味: MERGE の翻訳が加える列。 -/
structure MergeCols where
  row : Col
  inTable : Col
  inSource : Col
  act : Col
  vals : List Col
  other : Col
  otherAct : Col
  flag : Col
  next : ColId

def mergeCols (b : ColId) (t : Target) : MergeCols where
  row := new b "#row" intT
  inTable := new (b + 1) "in_table" boolT
  inSource := new (b + 2) "in_source" boolT
  act := new (b + 3) "#act" intT
  other := new (b + 4) "#row" intT
  otherAct := new (b + 5) "#act" intT
  flag := new (b + 6) "flag" boolT
  vals := fresh (b + 7) t.cols
  next := b + 7 + t.cols.length

/-- 意味: 番号を付けたテーブルの行を読む走査。 -/
def oldRows (k : MergeCols) (t : Target) (old : String) : Scan :=
  .table ⟨t.cols ++ [k.row], false, []⟩ old "" (List.range (t.cols.length + 1))

/-- 意味: テーブルの行に、1 からの番号を付ける走査。 -/
def numberScan (k : MergeCols) (t : Target) : Scan :=
  .analytic (hd (t.cols ++ [k.row])) t.scan [.mk none none [(k.row, .mk (fn "GoogleSQL:row_number") intT [] false "" none)]]

/-- 意味: 書く句が当てはまる行での、列 1 つの新しい値。 -/
def valueExpr (k : MergeCols) (cs : List Clause) (c : Col × Nat) : Expr :=
  caseE c.1.type (at_ k.act) ((writers cs).map fun w => (num w.1, (w.2[c.2]?).getD (nullOf c.1))) (nullOf c.1)

/-- 意味: テーブルとソースの、対応する行と、相手の無い行。 -/
def joinScan (k : MergeCols) (t : Target) (old : String) (src : Scan) (on : Expr) : Scan :=
  let l := (oldRows k t old).plus [(k.inTable, yes)]
  let r := src.plus [(k.inSource, yes)]
  .join (hd (l.head.all ++ r.head.all)) "FULL" l r (some on) false

/-- 意味: 結合の結果の行に当てはまる句の番号を求める式。無ければ 0。 -/
def actExpr (k : MergeCols) (cs : List Clause) : Expr :=
  ifE intT (at_ k.inTable) (ifE intT (at_ k.inSource) (chain (clausesFor .both cs)) (chain (clausesFor .target cs))) (chain (clausesFor .source cs))

/-- 意味: 当てはまる句が、行を書く句であること。 -/
def writesExpr (k : MergeCols) (cs : List Clause) : Expr := caseE boolT (at_ k.act) ((writers cs).map fun w => (num w.1, yes)) no

/-- 意味: 結合の結果の行ごとの、当てはまる句の番号と、新しい値。書く値が列の制限に合わなければ、実行時エラー。 -/
def actScan (f : Scan → List ColId → Scan) (k : MergeCols) (t : Target) (old : String) (src : Scan) (on : Expr) (cs : List Clause) : Scan :=
  let vs := t.cols.zipIdx.map (valueExpr k cs)
  let j := (joinScan k t old src on).plus [(k.act, actExpr k cs)]
  Scan.limited f (.project (hd (k.row :: k.act :: k.vals)) (k.vals.zip vs)
    (if (writers cs).all (t.stores ·.2) then f j (k.row.id :: k.act.id :: Expr.readsAll vs) else j)) k.next (writesExpr k cs) k.vals t.limits

/-- 意味: どの句も変えないテーブルの行。 -/
def keptScan (k : MergeCols) (t : Target) (old acts : String) : Scan :=
  .filter (hd t.cols) ((oldRows k t old).plus [(k.flag, .subquery boolT "EXISTS" [(k.row, false)] none
    (.filter (hd [k.other]) (.table ⟨[k.other, k.otherAct], false, []⟩ acts "" [0, 1])
      (caseE boolT (at_ k.other) [(out k.row, caseE boolT (at_ k.otherAct) [(num 0, no)] yes)] no)))])
    (ifE boolT (at_ k.flag) no yes)

/-- 意味: いまの行に句が当てはまり、そのテーブルの行に結合の結果の行が複数あれば、実行時エラーになる式。 -/
def severalRows (k : MergeCols) (acts : String) : Expr :=
  .subquery intT "SCALAR" [(k.row, false), (k.act, false)] none
    (.filter (hd [k.other]) (.table ⟨[k.other], false, []⟩ acts "" [0])
      (caseE boolT (out k.act) [(num 0, no)] (caseE boolT (at_ k.other) [(out k.row, yes)] no)))

/-- 意味: いまの行のテーブルの行に、句が当てはまる結合の結果の行が複数あれば、実行時エラーになる式。 -/
def severalActs (k : MergeCols) (acts : String) : Expr :=
  .subquery intT "SCALAR" [(k.row, false)] none
    (.filter (hd [k.other]) (.table ⟨[k.other, k.otherAct], false, []⟩ acts "" [0, 1])
      (caseE boolT (at_ k.other) [(out k.row, caseE boolT (at_ k.otherAct) [(num 0, no)] yes)] no))

/-- 意味: 句が書く行。列 `guard` は、句が当てはまるテーブルの行に組が複数あるときの、起こりうるエラー。列 `clash` は、更新する行に、
句が当てはまる組が複数あるときの、必ず起こるエラー。式 1 つにサブクエリは 1 つなので、列を分ける。 -/
def writtenScan (k : MergeCols) (t : Target) (acts : String) (cs : List Clause) : Scan :=
  .filter (hd k.vals) (Scan.plus (Scan.plus (.table ⟨k.row :: k.act :: k.vals, false, []⟩ acts "" (List.range (t.cols.length + 2)))
    [(new (k.next + 1) "guard" intT, ifE intT no (severalRows k acts) (num 0))])
    [(new (k.next + 2) "clash" intT, ifE intT (writesExpr k cs) (severalActs k acts) (num 0))])
    (writesExpr k cs)

/-- 意味: MERGE の後の行を計算する走査。 -/
def mergeScan (k : MergeCols) (t : Target) (old acts : String) (cs : List Clause) : Scan :=
  unionOf t.cols [(keptScan k t old acts, t.cols), (writtenScan k t acts cs, k.vals)]

/-! ### What is checked before -/

/-- 意味: どの番号より大きい番号。 -/
def above (is : List ColId) : ColId := is.foldl max 0 + 1

/-- 意味: 文が使う列の番号のすべて。 -/
def Dml.ids (t : Target) : Dml → List ColId
  | .insert src => t.ids ++ src.flatMap fun s => s.1.head.all.map (·.id)
  | .update .. | .delete _ | .truncate => t.ids
  | .merge s _ _ => t.ids ++ s.head.all.map (·.id)

/-- 意味: 式が、`is` の列だけを読むこと。 -/
def Expr.within (is : List ColId) (e : Expr) : Bool := e.reads.all (· ∈ is)

/-- 意味: テーブルの列が、どれも値の意味を持つ型で、違う番号を持つこと。長さの制限は INT64 に収まる。 -/
def Target.sound (t : Target) : Bool :=
  t.cols.all (·.type.sql?.isSome) && decide t.ids.Nodup && t.limits.all fun l => decide ((l.length.getD 0 : Int) ≤ Core.int64Max)

/-- **What a statement has to satisfy to be translated.** The analyzer's answers do; a tree that does not is refused.

意味: 文が翻訳できる形であること。列ごとに式が 1 つあり、式は文の列だけを読む。MERGE では、テーブルとソースの列の番号が
重ならず、相手の無いソースの行に DELETE を行わない。 -/
def Dml.sound (t : Target) : Dml → Bool
  | .insert src => src.all fun s => s.2.length == t.cols.length
  | .update c sets => c.within t.ids && sets.length == t.cols.length && sets.any (·.isSome) && sets.all fun e => (e.map (·.within t.ids)).getD true
  | .delete c => c.within t.ids
  | .truncate => true
  | .merge s on cs =>
    let is := t.ids ++ s.head.ids
    s.head.ids.all (· ∉ t.ids) && on.within is && cs.all fun c => c.cond.within is &&
      (c.act.map fun es => es.length == t.cols.length && es.all (·.within is)).getD (c.side != .source)

/-- **The nodes of a statement.** `t.name` is the name of the version before, `next` that of the version after.

意味: 文を、パイプラインのノードにしたもの。最後のノード `next` が、文の後のテーブルの行を持つ。 -/
def Dml.nodes (next : String) (t : Target) (d : Dml) : List Node :=
  let b := above (d.ids t)
  match d with
  | .insert src => [⟨next, false, stmtOf t.cols (insertScan Scan.settled b t src), none⟩]
  | .update c sets => [⟨next, false, ⟨(t.cols.zip (fresh (b + 1) t.cols)).map fun c => (c.1.name, c.2), updateScan Scan.settled b t c sets, false⟩, none⟩]
  | .delete c => [⟨next, false, stmtOf t.cols (deleteScan b t c), none⟩]
  | .truncate => [⟨next, false, stmtOf t.cols (noRows t.cols), none⟩]
  | .merge s on cs =>
    let k := mergeCols b t
    let old := next ++ "#old"
    let acts := next ++ "#acts"
    [⟨old, false, stmtOf (t.cols ++ [k.row]) (numberScan k t), none⟩,
      ⟨acts, false, stmtOf (k.row :: k.act :: k.vals) (actScan Scan.settled k t old s on cs), none⟩,
      ⟨next, false, stmtOf t.cols (mergeScan k t old acts cs), none⟩]

end Flowtract.GoogleSql.Tree
