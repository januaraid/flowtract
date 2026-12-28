import Flowtract.Translate.Delivered
import Flowtract.GoogleSql.Core.Dropped

/-!
# Flowtract.Translate.Dropped — the premise about aggregates and the rows a query drops

A proof of normal execution covers a failure of an aggregate over the rows it is written over. That BigQuery meets no other one, on rows a condition or a join drops, was observed and is not documented (`Core.uncountedErrors`).
Every translation in which it can matter says so, with the nodes (`droppedNodes`).
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Core (Rel ViewFolds)

/-- 意味: `droppedPremise` が、外部で確認するよう求めること。 -/
def droppedAsks : List Ask :=
  [
    { en := "BigQuery reports no error of an aggregate or window function that comes only from rows, or pairs of rows, that a condition, a join or a LIMIT of the statement drops, or from a NULL that an outer join puts beside a row that has a partner."
      ja := "BigQuery は、集約関数や窓関数の失敗のうち、文の条件や結合や LIMIT が落とす行（か行の組）だけから生じるものと、外部結合が、相手のある行に NULL を補ったときだけに生じるものを、報告しない。"
      more := "An example is a sum that overflows only if dropped rows are added too. The documentation of BigQuery does not say that this cannot happen; it was observed: 15 statements with SUM over INT64, five runs each, on 2026-12-28, none of which failed. This is no proof. The formal model does not count such an error, so a proof of normal execution does not exclude it. A sum of numbers far from the limits of its type cannot fail in this way."
      moreJa := "例えば、落とす行も足したときだけあふれる合計。起こらないと述べる BigQuery の文書は無く、観察である（2026-12-28 に、INT64 の SUM を使う 15 の文を 5 回ずつ実行し、失敗は無かった）。証明ではない。形式モデルは、この失敗を数えないので、正常な実行の証明は、これを除いていない。型の限界からずっと離れた数の合計では、起こりえない。" } ]

/-- 意味: 失敗しうる集約関数か窓関数が、行を落としうる計画の上に立つときの、外部で確認する前提の文。 -/
def droppedPremise : String := Ask.full droppedAsks

/-- 意味: 失敗しうる集約関数か窓関数が、行を落としうる計画の上に立つノードの名前。`ms` は、前のビューについて分かっていること。ビューは、どれも 1 回だけ見る。 -/
def droppedNodes : ViewFolds → GoogleSql.Core.Stages → List String
  | _, [] => []
  | ms, (n, x) :: es => (if (Delivered.plansOf x).any fun q => (q.foldedBy ms).folds then [n] else []) ++ match x with
    | .view q _ | .cached q _ => droppedNodes ((n, q.foldedBy ms) :: ms) es
    | _ => droppedNodes ms es

end Flowtract.Translate
