import Flowtract.GoogleSql.Tree.AgainOnce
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
reading_phrase raBase (q : Rel) : "{q}から、条件と、行ごとに計算したサブクエリの列を除いた、もとの問い合わせ" := Rel.base q
reading_phrase raAlone (e : GoogleSql.Core.Expr) : "{e}が、いまの行の列を読まないかどうか" := GoogleSql.Core.Expr.standsAlone e
reading_phrase raJoin (vb : Bool) (h : Tree.Head) (k : String) (a b : Tree.Scan) (on : Option Tree.Expr) (u : Bool) :
  "{a}と{b}の結合を、片方の項目を相手の行ごとに計算し直す形に書き直した走査（列は{h}、種類は{k}、条件は{on}、右の項目を計算し直すかは{vb}、USING かは{u}）" := Tree.againJoin vb h k a b on u
reading_phrase raFits (h : Tree.Head) (a b : Tree.Scan) (on : Tree.Expr) : "条件{on}による{a}と{b}の結合（列は{h}）を、計算し直す形に書き直してよいかどうか" := Tree.againFits h a b on
reading_phrase raEv (M : Tree.Meaning) (x : Tree.Ctx) (o : Tree.Asn) (h : Tree.Head) (a b : Tree.Scan) (on : Tree.Expr) (ka kb : Bool) (res : Except Err (List Tree.Asn)) :
  "{a}の行ごとに{b}を計算し直す、条件{on}による結合の結果として、{res}が許される（意味は{M}、場所は{x}、外側の行は{o}、列は{h}、相手の無い行を残すかは{ka}と{kb}）" := Tree.Again.Ev M x o h a b on ka kb res
reading_phrase raExact (M : Tree.Meaning) (x : Tree.Ctx) (o : Tree.Asn) (s : Tree.Scan) : "{s}の結果の行が、どれも、渡す列だけの値を持つ（意味は{M}、場所は{x}、外側の行は{o}）" := Tree.Exact M x o s
reading_noun raPremise : "結合の両側を 1 回ずつ計算するという前提の文" := Translate.evaluationsPremise
reading_noun raAsks : "結合の両側を 1 回ずつ計算することについて、確認すること" := Translate.evaluationsAsks
reading_phrase raMark (us : ViewMarks) (n : String) : "ビューごとの答え{us}のうち、{n}についてのもの" := Translate.markOf us n
reading_phrase raCrossedIn (us : ViewMarks) (es : Stages) : "処理の並び{es}のうち、結合の片側が計算し直すと別の行になりうるノードの名前の一覧（前のビューについては{us}による）" := Translate.crossedIn us es
reading_phrase raPremises (es : Stages) : "処理の並び{es}についての、結合の両側を 1 回ずつ計算するという前提と、ノードの名前の一覧" := Translate.evaluationPremises es

end Flowtract.Words
