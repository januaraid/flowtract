import Flowtract.Ask
import Flowtract.GoogleSql.Core.PlacesFast
import Flowtract.GoogleSql.Core.Tables
import Flowtract.GoogleSql.Tree.Fault
import Flowtract.Translate.Delivered

/-!
# Flowtract.Translate.Evaluations — one evaluation of a query of which several rows read one row is a premise

The model computes each side of a join once, and so every query of which several rows can read one row (`GoogleSql.Core.Rel.placesIn`). The page on subqueries lets a volatile
subquery be evaluated again for every row of the query around it. The two agree where an evaluation gives the same values in the columns that are read
(`GoogleSql.Core.Rel.steady_seen`); where this is not known from the plan (`GoogleSql.Core.Rel.loose`), the premise is stated for the node and names every such place.

A side that calls a function with a new value at every call needs the premise only where the reading did not write it as computed again (`Tree.againJoin`).

A subquery in an expression that reads nothing of the row needs no premise for itself: the model gives it other choices for every row (`GoogleSql.Core.Rel.den`, `.apply`).
Where several rows then read the value it gave for one row, that place is counted like any other.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Core (Rel ViewMarks Views Stages Stage freeze thaw thaw_freeze Beside Marks Columns Place Callee AggFn)

/-- 意味: 集計関数の、SQL での名前。PIVOT や修飾の付いた集計は、もとの関数の名前で示す。 -/
def aggName : AggFn → String
  | .of _ a => aggName a
  | a => GoogleSql.Tree.aggText a

/-- 意味: ウィンドウ関数の、SQL での名前。モデルは、TABLESAMPLE を、行ごとの RAND の値による絞り込みで書くので、RAND は、そのどちらかである。 -/
def winName : GoogleSql.Core.WinFn → String
  | .pos (.fresh .rand) _ _ _ => "RAND or TABLESAMPLE"
  | f => GoogleSql.Tree.winText f

/-- 意味: モデルの中のテーブルの名前 `n` を、SQL に書かれた名前で示したもの。スクリプトの文の後の版と、MERGE や UPDATE の途中の表の印は付けない。スクリプトの一時テーブルは、その名前だけを示す。 -/
def plainTable (n : String) : String :=
  let written := fun c : Char => c != '@' && c != '#'
  let whole := n.toList.takeWhile written
  let last := ((n.toList.reverse.takeWhile (· != '/')).reverse).takeWhile written
  String.ofList (if last.isEmpty then whole else last)

/-- The columns `S` that are read of the query `q`, each asked for once (`thaw_freeze`: they are the same columns). -/
local macro "kept " q:term:max S:term:max : term => `(thaw (freeze (Rel.asks $q) $S) $S)

/-- 意味: 問い合わせの、読まれる列 `R` の行を、計算し直すと別になりうるものにする、演算と関数とビューの名前と、それが読むテーブル。`m` は、ビューと契約についての答え。 -/
def unfixed (m : Marks) (R : Columns) : Rel → List (String × List String)
  | .scan n => if m.view n then [("the view " ++ plainTable n, [])] else []
  | .values .. => []
  | .filter p q => unfixed m (kept q (fun i => R i || p.sees i)) q
  | .project es q => unfixed m (kept q (GoogleSql.Core.readBy es R)) q
  | .join _ wl _ on l r => unfixed m (kept l (fun i => R i || on.sees i)) l ++ unfixed m (kept r (fun i => R (wl + i) || on.sees (wl + i))) r
  | .agg keys aggs q => ((aggs.zipIdx.filter fun a => R (keys.length + a.2) && !a.1.fn.steady m.same).map fun a => (aggName a.1.fn, q.tables)) ++
      unfixed m (kept q (GoogleSql.Core.readInGroups keys aggs R)) q
  | .window part order f args q => (if f.steady m.same then [] else [(winName f, q.tables)]) ++
      unfixed m (kept q (fun i => R i || (GoogleSql.Core.Expr.seesAny i part ||
        (GoogleSql.Core.Expr.seesAny i args || GoogleSql.Core.Expr.seesAny i (GoogleSql.Core.unsure (order.map (·.1))))))) q
  | .unnest e _ q => unfixed m (kept q (fun i => R i || e.sees i)) q
  | .union l r => unfixed m R l ++ unfixed m R r
  | .distinct q => unfixed m .all q
  | .limit _ _ q => [("LIMIT", q.tables)]
  | .apply k _ sub q => unfixed m k.reads sub ++ unfixed m (kept q (fun i => R i || sub.looks i)) q
  | .call f _ args q => (if m.same f then [] else [(f.fn, q.tables)]) ++ unfixed m (kept q (fun i => R i || GoogleSql.Core.Expr.seesAny i args)) q
  | .rowwise f _ is _ q => (if m.same f then [] else [(f.fn, q.tables)]) ++ unfixed m (kept q (fun i => R i || is.contains i)) q
  | .table f _ q => (if m.same f then [] else [(f.fn, q.tables)]) ++ unfixed m .all q
  | .recur _ b st => unfixed m .all b ++ unfixed m.working .all st

/-- 題名: 計算し直すと別の行になりうる問い合わせには、そうするものの名前が 1 つはある

変数:
* `m` — ビューと契約についての答え
* `R` — 読まれる列
* `q` — 問い合わせ -/
theorem unfixed_named : ∀ {q : Rel} {m : Marks} {R : Columns}, q.loose m R = true → unfixed m R q ≠ []
  | .scan n, _, _, h => by simp only [Rel.loose] at h; simp [unfixed, h]
  | .values .., _, _, h => by simp [Rel.loose] at h
  | .distinct q, _, _, h => unfixed_named (q := q) h
  | .filter _ q, _, _, h | .project _ q, _, _, h | .unnest _ _ q, _, _, h => by simp only [unfixed, thaw_freeze]; exact unfixed_named (q := q) h
  | .join _ _ _ _ l r, _, _, h | .union l r, _, _, h | .recur _ l r, _, _, h => by
    simp only [Rel.loose] at h
    simp only [unfixed, thaw_freeze, ne_eq, List.append_eq_nil_iff, Classical.not_and_iff_not_or_not]
    exact (Bool.or_eq_true_iff.1 h).imp unfixed_named unfixed_named
  | .agg keys aggs q, _, _, h => by
    simp only [Rel.loose, Bool.or_eq_true (a := List.any _ _), List.any_eq_true] at h
    simp only [unfixed, thaw_freeze, ne_eq, List.append_eq_nil_iff, Classical.not_and_iff_not_or_not]
    refine h.imp (fun ⟨a, ha, hs⟩ e => ?_) unfixed_named
    exact List.not_mem_nil (List.map_eq_nil_iff.1 e ▸ List.mem_filter.2 ⟨ha, hs⟩)
  | .window _ _ f _ q, m, _, h => by
    simp only [Rel.loose] at h
    simp only [unfixed, thaw_freeze, ne_eq, List.append_eq_nil_iff, Classical.not_and_iff_not_or_not]
    exact (Bool.or_eq_true_iff.1 h).imp (fun h => by simp only [Bool.not_eq_true'] at h; simp [h]) unfixed_named
  | .limit .., _, _, _ => List.cons_ne_nil _ _
  | .call f _ _ q, m, _, h | .rowwise f _ _ _ q, m, _, h | .table f _ q, m, _, h => by
    simp only [Rel.loose] at h
    simp only [unfixed, thaw_freeze, ne_eq, List.append_eq_nil_iff, Classical.not_and_iff_not_or_not]
    exact (Bool.or_eq_true_iff.1 h).imp (fun h => by simp only [Bool.not_eq_true'] at h; simp [h]) unfixed_named
  | .apply k n sub q, _, _, h => by
    simp only [Rel.loose] at h
    simp only [unfixed, thaw_freeze, ne_eq, List.append_eq_nil_iff, Classical.not_and_iff_not_or_not]
    exact (Bool.or_eq_true_iff.1 h).imp unfixed_named unfixed_named

/-- 意味: `tables` のうち、読む人に示すもの。再帰の作業テーブルと、スクリプトの変数の値を持つテーブルは示さない。 -/
def tablesText (word : String) (tables : List String) : String :=
  match ((tables.filter fun n => n ≠ GoogleSql.Core.workName && !GoogleSql.Core.isVariable n).map plainTable).eraseDups with
  | [] => ""
  | ts => word ++ ", ".intercalate ts

/-- 意味: 1 つの行をいくつもの行が読む所の種類の、SQL での名前。並べて読むものが読むテーブルも示す。 -/
def besideText (tables : List String) : Beside → String
  | .join => "JOIN" ++ tablesText " with " tables
  | .unnest => "UNNEST"
  | .subquery => "subquery in an expression" ++ tablesText " FROM " tables
  | .rows f => f.fn

/-- 意味: 1 つの行をいくつもの行が読む所 `y` を示す文。所の種類の後に、読まれる行を変わりうるものにするものを、読むテーブルとともに挙げる。
例: `JOIN with p.d.customers, of rows made by ANY_VALUE FROM p.d.orders` -/
def placeText (m : Marks) (y : Place) : String :=
  besideText y.beside y.how ++ ", of rows made by " ++ " and by ".intercalate ((unfixed m y.reads y.query).map fun x => x.1 ++ tablesText " FROM " x.2).eraseDups

/-- 意味: `evaluationsPremise` が、外部で確認するよう求めること。`places` は、番号を付けた所の一覧の文。 -/
def evaluationsAsks (places : String) : List Ask :=
  [ { en := "In this node, wherever several rows read one row whose values can differ when it is computed again, BigQuery computes that row once, and not again for each row that reads it. Such a row was found here: " ++ places ++ ". If you know of another such place in this node, it counts, too."
      ja := "このノードで、計算し直すと値の変わりうる 1 つの行をいくつもの行が読む所では、どこでも、BigQuery は、その行を 1 回だけ計算し、それを読む行ごとに計算し直すことはない。見つけた所：" ++ places ++ "。ほかにもそういう所があれば、そこも含む。"
      more := "How to be free of it: store the rows in a table first and read that table, or use a function whose result is fixed (MIN or MAX in place of ANY_VALUE, NUMERIC in place of FLOAT64); then this premise is no longer stated. How to confirm it: show that the values cannot differ (for example an ORDER BY without ties for ROW_NUMBER, LIMIT or an array), or look at the query plan of the job (the execution details in the console, or job_stages in INFORMATION_SCHEMA.JOBS), whether one stage computes the rows and hands them on; such a plan speaks for that run only. How a case is written: first how the row is read (JOIN with the tables of the other side, also for a MERGE or UPDATE with its source; UNNEST; a subquery in an expression that reads a column of the row around it; or the table function that is called for each row), then what can make its values differ, with the tables that this reads. A join of which one side calls RAND or the like is read as computing that side for each row of the other one; there the other side appears under UNNEST, and under a subquery in an expression that nobody wrote. ANY_VALUE also stands for a key of GROUP BY or DISTINCT of a type such as FLOAT64, where equal values can look different, and ARRAY_AGG for ARRAY(SELECT ...). Only columns that the statement reads count; what an expression reads that can fail counts, also where nobody uses its value. For a subquery in an expression that reads a column of the row around it, every column of that row counts, also one that nobody reads: remove such a column, or compute its value in a table of its own first. Ground: the page Subqueries (https://docs.cloud.google.com/bigquery/docs/reference/standard-sql/subqueries) says \"A non-correlated, volatile subquery may be re-evaluated once per row, depending on your query plan.\" It does not say which subqueries are volatile; that these are among them is a reading of the page. The premise is stated by the form of the query, also where the values cannot differ."
      moreJa := "この前提を無くす方法：行をいったんテーブルに保存して、そのテーブルを読む。または、結果が 1 つに決まる関数を使う（ANY_VALUE の代わりに MIN か MAX、FLOAT64 の代わりに NUMERIC）。そうすれば、この前提は示されなくなる。確認する方法：値が変わりえないこと（例えば、ROW_NUMBER、LIMIT、配列の ORDER BY に同順位が無いこと）を示す。または、ジョブのクエリの計画（コンソールの実行の詳細か、INFORMATION_SCHEMA.JOBS の job_stages）で、1 つのステージが行を計算して渡しているかを見る。計画から分かるのは、その実行のことだけである。書き方：初めに、行の読まれ方（JOIN と相手のテーブル。MERGE や UPDATE の元の表との結合も含む。UNNEST。外側の行の列を読む、式の中のサブクエリ。行ごとに呼ぶ表関数の名前）、次に、値を変わりうるものにするものと、それが読むテーブルを書く。片方の側が RAND などを呼ぶ結合は、その側をもう片方の行ごとに計算するものとして読む。そのとき、もう片方の側は、UNNEST と、SQL には書かれていない、式の中のサブクエリとの所に現れる。ANY_VALUE は、等しい値の見え方が違いうる FLOAT64 などの、GROUP BY や DISTINCT のキーのことでもあり、ARRAY_AGG は、ARRAY(SELECT ...) のことでもある。文が読む列だけを数える。値が使われなくても、失敗しうる式が読む列は、読まれる列に数える。外側の行の列を読む、式の中のサブクエリでは、外側の行のすべての列を、読まれないものも含めて数える。読まない列なら、消すか、先に別のテーブルで計算しておけばよい。根拠：サブクエリのページ（https://docs.cloud.google.com/bigquery/docs/reference/standard-sql/subqueries）は、外側の行に依らない volatile なサブクエリは、クエリの計画によって、行ごとに計算し直されうると述べている。どのサブクエリが volatile かは述べていない。上のものがそれに入るというのは、このページの読み方の 1 つである。この前提は、問い合わせの形だけから示すので、値が変わりえないときにも示される。" } ]

/-- 意味: 所の一覧に、初めから順に番号を付けた文。同じ文の所は 1 つにまとめ、2 つ以上あれば、その数を添える。例: `(1) UNNEST, of rows made by LIMIT (2 places)` -/
def numbered (places : List String) : String := "; ".intercalate (places.eraseDups.zipIdx.map fun x =>
  "(" ++ toString (x.2 + 1) ++ ") " ++ x.1 ++ if places.count x.1 = 1 then "" else " (" ++ toString (places.count x.1) ++ " places)")

/-- 意味: いくつもの行が読む行が、計算し直すと別のものになりうるノードについての、外部で確認する前提の文。`places` は、その所（`placeText`）。 -/
def evaluationsPremise (places : List String) : String := Ask.full (evaluationsAsks (numbered places))

/-- 意味: ビューごとの答え `us` のうち、`n` についてのもの。ビューでなければ「いいえ」。 -/
def markOf (us : ViewMarks) (n : String) : Bool := (us.lookup n).getD false

/-- 意味: 問い合わせ `q` に書かれた、計算し直すと別になりうる行をいくつもの行が読む所のすべて。 -/
def _root_.Flowtract.GoogleSql.Core.Rel.metBy (m : Marks) (q : Rel) : List Place := (q.placesIn .all).filter fun y => y.query.loose m y.reads

/-- 意味: ノードの処理 `x` の文の中の、`Rel.metBy` の所を示す文のすべて。同じ所の並びを持つ文が 2 つ以上あれば、1 回だけ挙げる。`us` は、前のビューごとの、計算し直すと別の行になりうるかどうか。
`same` は、契約が、同じ引数に同じ結果を約束する相手。 -/
def placesOf (same : Callee → Bool) (us : ViewMarks) (x : Stage) : List String :=
  ((runsOf x).flatten.map fun q => (q.metBy ⟨markOf us, same⟩).map (placeText ⟨markOf us, same⟩)).eraseDups.flatten

/-- 意味: ノード `n` の処理 `x` の後の、ビューごとの答え。どのビューも、1 回だけ調べる。 -/
def marked (same : Callee → Bool) (us : ViewMarks) (n : String) : Stage → ViewMarks
  | .view q _ | .cached q _ => (n, q.loose ⟨markOf us, same⟩ .all) :: us
  | _ => us

/-- 意味: 計算し直すと別になりうる行をいくつもの行が読む文のあるノードの名前と、その所の一覧。`us` は、前のビューごとの、計算し直すと別の行になりうるかどうか。 -/
def crossedIn (same : Callee → Bool) : ViewMarks → Stages → List (String × List String)
  | _, [] => []
  | us, (n, x) :: es => (if (placesOf same us x).isEmpty then [] else [(n, placesOf same us x)]) ++ crossedIn same (marked same us n x) es

/-- 意味: 契約 `cs` の中に、相手 `f` のもので、同じ引数に同じ結果を約束するものがあること。 -/
def promises (cs : List ContractDecl) (f : Callee) : Bool := (cs.find? fun c => c.callee = f).any (·.same.isSome)

/-- 意味: 変換したノード `es` のうち、`crossedIn` のものについての前提。ノードごとに 1 つ。`cs` は、閉包が呼ぶ相手の契約。 -/
def evaluationPremises (cs : List ContractDecl) (es : Stages) : List (String × String) := (crossedIn (promises cs) [] es).map fun x => (x.1, evaluationsPremise x.2)

end Flowtract.Translate
