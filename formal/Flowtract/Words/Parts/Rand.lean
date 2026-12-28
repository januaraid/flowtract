import Flowtract.GoogleSql.Tree.AgainOnce
import Flowtract.Translate.EvaluationsSound
import Flowtract.Words.Core
import Flowtract.Words.Parts.Meta

/-! # Flowtract.Words.Parts.Rand — words for items of a query that may be computed again -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

namespace Flowtract.Words

reading_phrase raSteady (a : AggFn) : "集計関数{a}の値が、計算し直しても変わらないと分かっているかどうか" := AggFn.steady a
reading_phrase raLoose (v : String → Bool) (q : Rel) : "{q}が、計算し直すと別の行になりうるかどうか（ビューについては{v}による）" := Rel.loose v q
reading_phrase raCrossed (v : String → Bool) (q : Rel) : "{q}の中のどこかに、計算し直すと別の行になりうる問い合わせの 1 つの行をいくつもの行が読む所があるかどうか（ビューについては{v}による）" := Rel.crossed v q
reading_phrase raShared (q : Rel) : "演算{q}の入力のうち、その 1 つの行をいくつもの行が読みうるものと、読まれ方の一覧" := Rel.shared q
reading_phrase raMet (v : String → Bool) (q : Rel) : "{q}の中の、計算し直すと別の行になりうる問い合わせの 1 つの行をいくつもの行が読む所と、その問い合わせの一覧（ビューについては{v}による）" := Rel.met v q
reading_phrase raParts (q : Rel) : "計画{q}の中の演算のすべて" := Rel.parts q
reading_phrase raOnce (w : World) (db : Database) (ch : Choice) (s : Site) (out : Cells) (q : Rel) :
  "演算{q}の入力の行を、いくつもの行が別のものと並べて読むことはない（環境は{w}、内容は{db}、選択は{ch}、場所は{s}、外側の行は{out}）" := Rel.Once w db ch s out q
reading_phrase raMade (w : World) (db : Database) (o : Row) (q : Rel) (ch : Choice) (s : Site) (b r : Row) :
  "{q}の行{r}は、もとの問い合わせの行{b}の後ろに、その行だけのために計算したサブクエリの値を足したものである（環境は{w}、内容は{db}、外側の行は{o}、選択は{ch}、場所は{s}）" := Rel.Made w db o q ch s b r
reading_phrase raBase (q : Rel) : "{q}から、条件と、行ごとに計算したサブクエリの列を除いた、もとの問い合わせ" := Rel.base q
reading_phrase raAlone (q : Rel) : "{q}が、外側の行の列を読まないかどうか" := Rel.closed q
reading_phrase raJoin (va vb : Bool) (h : Tree.Head) (k : String) (a b : Tree.Scan) (on : Option Tree.Expr) (u : Bool) :
  "{a}と{b}の結合を、片方の項目を相手の行ごとに計算し直す形に書き直した走査（列は{h}、種類は{k}、条件は{on}、計算し直すと違う結果になりうるかは、左が{va}、右が{vb}、USING かは{u}）" := Tree.againJoin va vb h k a b on u
reading_phrase raFits (h : Tree.Head) (a b : Tree.Scan) (on : Tree.Expr) : "条件{on}による{a}と{b}の結合（列は{h}）を、2 番目の項目を計算し直す形に書き直してよいかどうか" := Tree.againFits h a b on
reading_phrase raEv (M : Tree.Meaning) (x : Tree.Ctx) (o : Tree.Asn) (h : Tree.Head) (a b : Tree.Scan) (on : Tree.Expr) (keep : Bool) (res : Except Err (List Tree.Asn)) :
  "{a}の行ごとに{b}を計算し直す、条件{on}による結合の結果として、{res}が許される（意味は{M}、場所は{x}、外側の行は{o}、列は{h}、相手の無い行を残すかは{keep}）" := Tree.Again.Ev M x o h a b on keep res
reading_phrase raExact (M : Tree.Meaning) (x : Tree.Ctx) (o : Tree.Asn) (s : Tree.Scan) : "{s}の結果の行が、どれも、渡す列だけの値を持つ（意味は{M}、場所は{x}、外側の行は{o}）" := Tree.Exact M x o s
reading_phrase raPremise (ps : List String) : "所の一覧{ps}の問い合わせを 1 回だけ計算するという前提の文" := Translate.evaluationsPremise ps
reading_phrase raAsks (p : String) : "所{p}の問い合わせを 1 回だけ計算することについて、確認すること" := Translate.evaluationsAsks p
reading_phrase raPlace (v : String → Bool) (x : Beside × Rel) : "いくつもの行が読む所{x}を示す文（ビューについては{v}による）" := Translate.placeText v x
reading_phrase raMarksAfter (us : ViewMarks) (es : Stages) : "処理の並び{es}の後の、ビューごとの、計算し直すと別の行になりうるかどうか（前のビューについては{us}による）" := Translate.marksAfter us es
reading_phrase raMark (us : ViewMarks) (n : String) : "ビューごとの答え{us}のうち、{n}についてのもの" := Translate.markOf us n
reading_phrase raCrossedIn (us : ViewMarks) (es : Stages) : "処理の並び{es}のうち、いくつもの行が読む問い合わせが計算し直すと別の行になりうるノードの名前と、その所の一覧（前のビューについては{us}による）" := Translate.crossedIn us es
reading_phrase raPremises (es : Stages) : "処理の並び{es}についての、問い合わせを 1 回だけ計算するという前提と、ノードの名前の一覧" := Translate.evaluationPremises es

end Flowtract.Words
