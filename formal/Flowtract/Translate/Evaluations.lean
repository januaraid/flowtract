import Flowtract.Ask
import Flowtract.GoogleSql.Core.Evaluations
import Flowtract.Translate.Delivered

/-!
# Flowtract.Translate.Evaluations — one evaluation of an item of a join is a premise

The model computes each side of a join once. The page on subqueries lets a volatile subquery be evaluated again for every row of the query around it. The two agree where
an evaluation gives the same rows as another (`GoogleSql.Core.Rel.steady_rows`); where this is not known from the plan, the premise is stated for the node.

A side that calls a function with a new value at every call needs the premise only where the reading did not write it as computed again (`Tree.againJoin`).

A subquery in an expression needs no premise: the model gives it other choices for every row (`GoogleSql.Core.Rel.den`, `.apply`).
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Core (Rel ViewMarks Views Stages Stage)

/-- 意味: `evaluationsPremise` が、外部で確認するよう求めること。 -/
def evaluationsAsks : List Ask :=
  [ { en := "BigQuery evaluates each side of a join of this node once, and does not evaluate it again for the rows of the other side. The query joins a subquery, a WITH name, a view or the source of a MERGE or UPDATE whose rows can differ at another evaluation, or puts an UNNEST beside it."
      ja := "BigQuery は、このノードの結合の両側を、それぞれ 1 回だけ計算し、相手の行ごとに計算し直すことはない。問い合わせは、計算し直すと別の行になりうる副問い合わせか、WITH の名前か、ビューか、MERGE や UPDATE の元の表を、結合しているか、UNNEST と並べている。"
      more := "Such rows come from what the documentation does not fix: ANY_VALUE, an array or a text built from rows, a window function such as ROW_NUMBER, a sum or an average of FLOAT64, an approximate aggregate, LIMIT, a function with a new value at every call, an external function. The page Subqueries (https://docs.cloud.google.com/bigquery/docs/reference/standard-sql/subqueries) says: \"A non-correlated, volatile subquery may be re-evaluated once per row, depending on your query plan.\" It does not say which subqueries are volatile; that these are among them is a reading of the page. The premise is stated by the form of the query, also where the rows are in fact the same. It is not needed if the rows are first stored in a table, and that table is joined."
      moreJa := "そのような行は、文書が 1 つに決めていないものから生じる。ANY_VALUE、行から作る配列や文字列、ROW_NUMBER などのウィンドウ関数、FLOAT64 の合計と平均、近似の集計、LIMIT、呼ぶたびに新しい値を返す関数、外部の関数である。サブクエリのページ（https://docs.cloud.google.com/bigquery/docs/reference/standard-sql/subqueries）は、外側の行に依らない volatile なサブクエリは、クエリの計画によって、行ごとに計算し直されうると述べている。どのサブクエリが volatile かは述べていない。上のものがそれに入るというのは、このページの読み方の 1 つである。この前提は、問い合わせの形だけから示すので、実際には同じ行になるときにも示される。行をいったんテーブルに保存し、そのテーブルを結合すれば、この前提は要らない。" } ]

/-- 意味: 結合の片側が、計算し直すと別の行になりうるノードについての、外部で確認する前提の文。 -/
def evaluationsPremise : String := Ask.full evaluationsAsks

/-- 意味: ビューごとの答え `us` のうち、`n` についてのもの。ビューでなければ「いいえ」。 -/
def markOf (us : ViewMarks) (n : String) : Bool := (us.lookup n).getD false

/-- 意味: 結合の片側が、計算し直すと別の行になりうる文のある、ノードの名前。`us` は、前のビューごとの、計算し直すと別の行になりうるかどうか。どのビューも、1 回だけ調べる。 -/
def crossedIn : ViewMarks → Stages → List String
  | _, [] => []
  | us, (n, x) :: es => (if (runsOf x).flatten.any (·.crossed (markOf us)) then [n] else []) ++ match x with
    | .view q _ | .cached q _ => crossedIn ((n, q.loose (markOf us)) :: us) es
    | _ => crossedIn us es

/-- 意味: 変換したノード `es` のうち、`crossedIn` のものについての前提。ノードごとに 1 つ。 -/
def evaluationPremises (es : Stages) : List (String × String) := (crossedIn [] es).map (·, evaluationsPremise)

end Flowtract.Translate
