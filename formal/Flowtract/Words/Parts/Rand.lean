import Flowtract.Translate.EvaluationsSound
import Flowtract.Words.Core
import Flowtract.Words.Parts.Meta

/-! # Flowtract.Words.Parts.Rand — words for items of a query that may be computed again -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

namespace Flowtract.Words

reading_phrase raSteady (a : AggFn) : "集計関数{a}の値が、計算し直しても変わらないと分かっているかどうか" := AggFn.steady a
reading_phrase raLoose (v : String → Bool) (q : Rel) : "{q}が、計算し直すと別の行になりうるかどうか（ビューについては{v}による）" := Rel.loose v q
reading_phrase raCrossed (v : String → Bool) (q : Rel) : "{q}の中のどこかの結合の片側が、計算し直すと別の行になりうるかどうか（ビューについては{v}による）" := Rel.crossed v q
reading_phrase raSides (q : Rel) : "{q}の中の、結合の両側の問い合わせのすべて" := Rel.sides q
reading_noun raPremise : "結合の両側を 1 回ずつ計算するという前提の文" := Translate.evaluationsPremise
reading_noun raAsks : "結合の両側を 1 回ずつ計算することについて、確認すること" := Translate.evaluationsAsks
reading_phrase raMark (us : ViewMarks) (n : String) : "ビューごとの答え{us}のうち、{n}についてのもの" := Translate.markOf us n
reading_phrase raCrossedIn (us : ViewMarks) (es : Stages) : "処理の並び{es}のうち、結合の片側が計算し直すと別の行になりうるノードの名前の一覧（前のビューについては{us}による）" := Translate.crossedIn us es
reading_phrase raPremises (es : Stages) : "処理の並び{es}についての、結合の両側を 1 回ずつ計算するという前提と、ノードの名前の一覧" := Translate.evaluationPremises es

end Flowtract.Words
