import Flowtract.Ask
import Flowtract.GoogleSql.Core.Evaluations
import Flowtract.GoogleSql.Core.Tables
import Flowtract.GoogleSql.Tree.Fault
import Flowtract.Translate.Delivered

/-!
# Flowtract.Translate.Evaluations — one evaluation of a query of which several rows read one row is a premise

The model computes each side of a join once, and so every query of which several rows can read one row (`GoogleSql.Core.Rel.shared`). The page on subqueries lets a volatile
subquery be evaluated again for every row of the query around it. The two agree where an evaluation gives the same rows as another (`GoogleSql.Core.Rel.steady_rows`); where this is
not known from the plan (`GoogleSql.Core.Rel.met`), the premise is stated for the node and names every such place.

A side that calls a function with a new value at every call needs the premise only where the reading did not write it as computed again (`Tree.againJoin`).

A subquery in an expression that reads nothing of the row needs no premise: the model gives it other choices for every row (`GoogleSql.Core.Rel.den`, `.apply`).
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Core (Rel ViewMarks Views Stages Stage Beside)

/-- 意味: 問い合わせの行を、計算し直すと別の行になりうるものにする、演算と関数とビューの名前。`v` は、そうであるビューの名前。 -/
def unfixed (v : String → Bool) : Rel → List String
  | .scan n => if v n then ["VIEW " ++ n] else []
  | .values .. => []
  | .filter _ q | .project _ q | .distinct q | .unnest _ _ q => unfixed v q
  | .join _ _ _ _ l r | .union l r | .apply _ _ l r => unfixed v l ++ unfixed v r
  | .agg _ aggs q => (aggs.filter (!·.fn.steady)).map (GoogleSql.Tree.aggText ·.fn) ++ unfixed v q
  | .window _ _ f _ q => GoogleSql.Tree.winText f :: unfixed v q
  | .limit _ _ q => "LIMIT" :: unfixed v q
  | .call f _ _ q | .rowwise f _ _ _ q | .table f _ q => f.fn :: unfixed v q
  | .recur _ b st => "WITH RECURSIVE" :: (unfixed v b ++ unfixed v st)

/-- 題名: 計算し直すと別の行になりうる問い合わせには、そうするものの名前が 1 つはある

変数:
* `v` — そうであるビューの名前
* `q` — 問い合わせ -/
theorem unfixed_named {v : String → Bool} : ∀ {q : Rel}, q.loose v = true → unfixed v q ≠ []
  | .scan n, h => by simp only [Rel.loose] at h; simp [unfixed, h]
  | .values .., h => by simp [Rel.loose] at h
  | .filter _ q, h | .project _ q, h | .distinct q, h | .unnest _ _ q, h => unfixed_named (q := q) h
  | .join _ _ _ _ l r, h | .union l r, h | .apply _ _ l r, h => by
    simp only [Rel.loose, Bool.or_eq_true] at h
    simp only [unfixed, ne_eq, List.append_eq_nil_iff, Classical.not_and_iff_not_or_not]
    exact h.imp unfixed_named unfixed_named
  | .agg _ aggs q, h => by
    simp only [Rel.loose, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false] at h
    simp only [unfixed, ne_eq, List.append_eq_nil_iff, Classical.not_and_iff_not_or_not]
    refine h.imp (fun ⟨a, ha, hs⟩ e => ?_) unfixed_named
    exact List.not_mem_nil (List.map_eq_nil_iff.1 e ▸ List.mem_filter.2 ⟨ha, by simpa using hs⟩)
  | .window .., _ | .limit .., _ | .call .., _ | .rowwise .., _ | .table .., _ | .recur .., _ => List.cons_ne_nil _ _

/-- 意味: 1 つの行をいくつもの行が読む所の種類の、SQL での名前。 -/
def besideText : Beside → String
  | .join => "JOIN"
  | .unnest => "UNNEST"
  | .subquery => "SELECT"
  | .rows f => f.fn

/-- 意味: 1 つの行をいくつもの行が読む所 `x` を示す文。所の種類と、括弧の中に、行を変わりうるものにするものと、`FROM` の後に、読むテーブルと、そのほかのビュー。例: `JOIN (ANY_VALUE FROM p.d.t)` -/
def placeText (v : String → Bool) (x : Beside × Rel) : String :=
  let ts := (x.2.tables.filter fun n => n ≠ GoogleSql.Core.workName && !v n).eraseDups
  besideText x.1 ++ " (" ++ ", ".intercalate (unfixed v x.2).eraseDups ++ (if ts.isEmpty then "" else " FROM " ++ ", ".intercalate ts) ++ ")"

/-- 意味: `evaluationsPremise` が、外部で確認するよう求めること。`places` は、所の一覧の文。 -/
def evaluationsAsks (places : String) : List Ask :=
  [ { en := "BigQuery evaluates the queries at these places of this node once, and not again for each row that reads them: " ++ places ++ ". At each place several rows read one row of a query whose rows can differ at another evaluation."
      ja := "BigQuery は、このノードの次の所の問い合わせを、それぞれ 1 回だけ計算し、それを読む行ごとに計算し直すことはない：" ++ places ++ "。どの所でも、計算し直すと別の行になりうる問い合わせの 1 つの行を、いくつもの行が読む。"
      more := "A place is written as how the row is read (JOIN, also that of a MERGE or UPDATE with its source; UNNEST, also a join of two queries that both call RAND or the like, one of which is computed again for each row of the other; SELECT, a subquery in an expression that reads a column of the row around it; or a table function called for each row) and, in brackets, what makes the rows differ, and after FROM the tables and the other views read. Such rows come from what the documentation does not fix: ANY_VALUE, an array or a text built from rows, a window function such as ROW_NUMBER, a sum or an average of FLOAT64, an approximate aggregate, LIMIT, a function with a new value at every call, an external function. The page Subqueries (https://docs.cloud.google.com/bigquery/docs/reference/standard-sql/subqueries) says: \"A non-correlated, volatile subquery may be re-evaluated once per row, depending on your query plan.\" It does not say which subqueries are volatile; that these are among them is a reading of the page. The premise is stated by the form of the query, also where the rows are in fact the same. It is not needed if the rows are first stored in a table, and that table is read at the place."
      moreJa := "所は、行の読まれ方（JOIN。MERGE や UPDATE の元の表との結合も。UNNEST。RAND などを呼ぶ問い合わせどうしの結合も、片方をもう片方の行ごとに計算し直すので、こう示す。SELECT は、外側の行の列を読む、式の中のサブクエリ。そのほかは、行ごとに呼ぶ表関数の名前）と、括弧の中に、行を変わりうるものにするものと、FROM の後に、読むテーブルとそのほかのビューで示す。そのような行は、文書が 1 つに決めていないものから生じる。ANY_VALUE、行から作る配列や文字列、ROW_NUMBER などのウィンドウ関数、FLOAT64 の合計と平均、近似の集計、LIMIT、呼ぶたびに新しい値を返す関数、外部の関数である。サブクエリのページ（https://docs.cloud.google.com/bigquery/docs/reference/standard-sql/subqueries）は、外側の行に依らない volatile なサブクエリは、クエリの計画によって、行ごとに計算し直されうると述べている。どのサブクエリが volatile かは述べていない。上のものがそれに入るというのは、このページの読み方の 1 つである。この前提は、問い合わせの形だけから示すので、実際には同じ行になるときにも示される。行をいったんテーブルに保存し、その所でそのテーブルを読めば、この前提は要らない。" } ]

/-- 意味: いくつもの行が読む問い合わせが、計算し直すと別の行になりうるノードについての、外部で確認する前提の文。`places` は、その所（`placeText`）。 -/
def evaluationsPremise (places : List String) : String := Ask.full (evaluationsAsks ("; ".intercalate places))

/-- 意味: ビューごとの答え `us` のうち、`n` についてのもの。ビューでなければ「いいえ」。 -/
def markOf (us : ViewMarks) (n : String) : Bool := (us.lookup n).getD false

/-- 意味: ノードの処理 `x` の文の中の、`Rel.met` の所を示す文のすべて。`us` は、前のビューごとの、計算し直すと別の行になりうるかどうか。 -/
def placesOf (us : ViewMarks) (x : Stage) : List String := ((runsOf x).flatten.flatMap fun q => (q.met (markOf us)).map (placeText (markOf us))).eraseDups

/-- 意味: ノード `n` の処理 `x` の後の、ビューごとの答え。どのビューも、1 回だけ調べる。 -/
def marked (us : ViewMarks) (n : String) : Stage → ViewMarks
  | .view q _ | .cached q _ => (n, q.loose (markOf us)) :: us
  | _ => us

/-- 意味: いくつもの行が読む問い合わせが、計算し直すと別の行になりうる文のあるノードの名前と、その所の一覧。`us` は、前のビューごとの、計算し直すと別の行になりうるかどうか。 -/
def crossedIn : ViewMarks → Stages → List (String × List String)
  | _, [] => []
  | us, (n, x) :: es => (if (placesOf us x).isEmpty then [] else [(n, placesOf us x)]) ++ crossedIn (marked us n x) es

/-- 意味: 変換したノード `es` のうち、`crossedIn` のものについての前提。ノードごとに 1 つ。 -/
def evaluationPremises (es : Stages) : List (String × String) := (crossedIn [] es).map fun x => (x.1, evaluationsPremise x.2)

end Flowtract.Translate
