import Flowtract.Words.Parts.Added
import Flowtract.GoogleSql.Tree.ArrayOnMean

/-!
# Flowtract.Words.Parts.Syntax — words for the parts of the reader that widen the accepted SQL

UNNEST joined under a condition, and the time zones a constant may name.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_phrase sxAround (e : Tree.Expr) : "{e}が、まわりの行から読む列の一覧（外側の問い合わせの列かどうかの印つき）" := Tree.Expr.around e
reading_phrase sxArounds (es : List Tree.Expr) : "式の並び{es}が、まわりの行から読む列の一覧（外側の問い合わせの列かどうかの印つき）" := Tree.Exprs.around es
reading_phrase sxQueries (e : Tree.Expr) : "{e}に副問い合わせがあるかどうか" := Tree.Expr.queries e
reading_phrase sxQueriesAll (es : List Tree.Expr) : "式の並び{es}に副問い合わせがあるかどうか" := Tree.Exprs.queries es
reading_phrase sxOutside (here : List Tree.ColId) (c : Tree.Col × Bool) : "列の出現{c}が、番号{here}の列を行に持つ副問い合わせの中から見て、外側の列かどうか" := Tree.outside here c
reading_phrase sxInside (here : List Tree.ColId) (e : Tree.Expr) : "{e}を副問い合わせの中に移した式（番号が{here}に無い列は、外側の問い合わせの列になる）" := Tree.Expr.inside here e
reading_phrase sxInsides (here : List Tree.ColId) (es : List Tree.Expr) :
    "式の並び{es}を副問い合わせの中に移したもの（番号が{here}に無い列は、外側の問い合わせの列になる）" := Tree.Exprs.inside here es
reading_phrase sxArrayReads (here : List Tree.ColId) (a p : Tree.Expr) : "配列の式{a}と条件{p}が、まわりの行から読む列の一覧（要素と位置の列の番号：{here}）" := Tree.arrayReads here a p
reading_phrase sxElementRow (cs : List Tree.Col) : "列{cs}の値を欄に持つ、欄に名前の無い STRUCT の型" := Tree.elementRow cs
reading_phrase sxElementCol (h : Tree.Head) (i : Option Tree.Scan) (new : List Tree.Col) (ps : List (Tree.Col × Bool)) :
    "要素と位置の列{new}を 1 つの STRUCT にした列（列番号は、{h}、入力{i}、副問い合わせに渡す列{ps}のどれとも重ならない）" := Tree.elementCol h i new ps
reading_phrase sxElementsOn (a : Tree.Expr) (c : Tree.Col) (off : Option Tree.Col) (p : Tree.Expr) (v : Tree.Col) :
    "配列{a}の要素のうち条件{p}に合うものを、位置と一緒に集めた配列を求める副問い合わせ（要素の列：{c}、位置の列：{off}、集める STRUCT の列：{v}）" := Tree.elementsOn a c off p v
reading_phrase sxArrayOn (h : Tree.Head) (i : Option Tree.Scan) (a : Tree.Expr) (c : Tree.Col) (off : Option Tree.Col) (p : Tree.Expr) (o : Bool) :
    "入力{i}の行ごとに、条件{p}に合う要素だけの配列を作ってから展開する走査（配列：{a}、要素の列：{c}、位置の列：{off}、渡す列：{h}、要素の無い行も残すか：{o}）" := Tree.arrayOn h i a c off p o
reading_phrase sxIsTrue (e : Tree.Expr) : "{e}が、定数の TRUE かどうか" := Tree.Expr.isTrue e
reading_phrase sxArrayFits (h : Tree.Head) (i : Option Tree.Scan) (a : Tree.Expr) (c : Tree.Col) (off : Option Tree.Col) (p : Tree.Expr) (o : Bool) :
    "条件{p}で結合する UNNEST を、条件に合う要素の配列の展開に書き直すかどうか（入力：{i}、配列：{a}、要素の列：{c}、位置の列：{off}、渡す列：{h}、外部結合か：{o}）"
  note "書き直すのは、外部結合の、定数の TRUE でない条件か、副問い合わせのある条件である。" := Tree.arrayFits h i a c off p o
reading_phrase sxReadArray (h : Tree.Head) (i : Option Tree.Scan) (as : List Tree.Expr) (es : List Tree.Col) (off : Option Tree.Col) (on : Option Tree.Expr) (o : Bool) :
    "解析器の答えの UNNEST の走査を木にしたもの（入力：{i}、配列：{as}、要素の列：{es}、位置の列：{off}、条件：{on}、渡す列：{h}、外部結合か：{o}）"
  note "書かれたとおりの走査。必要なら、条件に合う要素の配列を展開する走査を添える。" := Tree.readArray h i as es off on o
reading_phrase sxWithoutTokyo (b : List Char) : "文字の並び{b}から、終わりの Asia/Tokyo を除いたもの" note "除くのは、1952 年以後の 4 桁の年で始まるときだけ。" := Tree.withoutTokyo b
reading_phrase sxWithoutZone (b : List Char) : "文字の並び{b}から、終わりの時間帯の名前を 1 つ除いたもの" note "除く名前は、Etc/UTC と、1952 年以後の年に付いた Asia/Tokyo。" := Tree.withoutZone b
reading_phrase sxRounded (l : Tree.Limit) (t : Tree.Ty) (e : Tree.Expr) : "型が{t}で制限が{l}の列に書く、{e}の値を求める式"
  note "NUMERIC(P, S) と BIGNUMERIC(P, S) の列では、桁数に合わせて丸め、収まらなければエラーになる。丸め方が ROUND_HALF_EVEN と書かれた列では、先に偶数の側へ丸める。" := Tree.Limit.rounded l t e
reading_phrase sxLimitOf (t : Tree.Target) (c : Tree.Col) : "{t}の列{c}の制限" := Tree.Target.limitOf t c
reading_phrase sxLimitInitial (l : Tree.Limit) (d : Tree.Default) : "制限が{l}の列の、既定の値について分かっていること（書かれた既定の値：{d}）" := Tree.Limit.initial l d
reading_phrase sxRoundingNotes (n : String) (cs : List (String × Tree.Limit)) : "テーブル{n}に列{cs}（名前と制限）を作るときに、丸め方について外で確かめること"
  note "桁数の指定があり、丸め方が列にもテーブルにも書かれていない列についてだけ、確認を求める。" := Tree.roundingNotes n cs

reading_noun sxJaRounding : "桁数の指定がある列の丸め方についての、日英の定型文" := Verify.ReportJa.roundingTemplate

end Flowtract.Words
