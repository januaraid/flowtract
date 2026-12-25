import Flowtract.Words.Viewer
import Flowtract.Words.Setup

/-! # Flowtract.Words.Parts.ViewDiff — words for the comparison of readings and for the narrowed list -/

open Flowtract Flowtract.Viewer
namespace Flowtract.Words

/-! ## Two lists beside each other -/

reading_phrase vdStep (α : Type) : "{α}の比較の 1 行" note "両方のもの、比較対象だけのもの、現在だけのもののどれか。" := Step α
reading_phrase vdBoth {α : Type} (a b : α) : "前の{a}と後の{b}を並べた行" := Step.both a b
reading_phrase vdStepOld {α : Type} (s : Step α) : "{s}の、比較対象の側" := s.old?
reading_phrase vdStepNew {α : Type} (s : Step α) : "{s}の、現在の側" := s.new?
reading_phrase vdOlds {α : Type} (ss : List (Step α)) : "{ss}から、比較対象の側だけを順に取り出したもの" := olds ss
reading_phrase vdNews {α : Type} (ss : List (Step α)) : "{ss}から、現在の側だけを順に取り出したもの" := news ss

/-! ## Lines and their marks -/

reading_noun vdLine : "読み下しの行の文" note "行の頭と、行の中の区切りごとの文。" := Line
reading_phrase vdLineText (l : Line) : "{l}の文字" := l.text
reading_phrase vdLineParts (l : Line) : "{l}の、区切りごとの文" := l.parts
reading_phrase vdRowsOf (a b : List Line) : "比較対象の行{a}と現在の行{b}の比較" := rowsOf a b
reading_phrase vdOldParts (a b : Line) : "{b}と並べた、比較対象の行{a}の区切りと、違いの印の有無" := oldParts a b
reading_phrase vdNewParts (a b : Line) : "比較対象の行{a}と並べた、{b}の区切りと、違いの印の有無" := newParts a b
reading_phrase vdUnmarked (xs : List (Bool × String)) : "{xs}のうち、印の無い区切り" := unmarked xs
reading_phrase vdRowEl (s : Step Line) : "{s}を示す部分" := rowEl s
reading_phrase vdReadingDiff (a b : List Line) : "比較対象の行{a}と現在の行{b}を並べた、読み下しの比較" := readingDiff a b
reading_phrase vdClear (n : Node) : "{n}の、違いの印の無い文字" note "消えた所と加わった所の要素の中を除いて、順につないだもの。" := n.clear
reading_noun vdOldSign : "比較対象の側の文を示す符号" note "負号。" := OLDSIGN
reading_noun vdNewSign : "現在の側の文を示す符号" note "正号。" := NEWSIGN

/-! ## What the comparison tells -/

reading_noun vdTold : "読み下しの比較の結果" note "違う、同じ、比べられない、のどれか。" := Told
reading_phrase vdDiffer (a b : List Line) : "前{a}と後{b}が違うという結果" := Told.differ a b
reading_phrase vdTell (D : Delta) (n : String) (r : Option Viewer.Reading) : "{D}にある宣言{n}の前の読み下しと、現在の読み下し{r}との、比較の結果" := readingsTell D n r
reading_noun vdUnseen : "変更が読み下しに現れないことの注意" note "「この変更は、読み下しには現れません。」という文。" := UNSEEN
reading_noun vdWording : "言い回しだけの違いであることの注意" note "「Lean の文は同じで、読み下しの言い回しだけが違います。」という文。" := WORDING
reading_phrase vdLarge (a b : List String) : "{a}と{b}の、両端の同じ所を除いた残りが、最小の印を探すには大きすぎることの印" := large a b
reading_phrase vdFitLine (a b : Line) : "行{a}と行{b}の似ている度合い" note "0 のとき、変わった行としては並べず、消えた行と加わった行として示す。" := fitLine a b
reading_noun vdCoarse : "範囲をまとめて示したことの注意" note "「長い行では、違いのある範囲をまとめて示しています。その範囲には、変わっていない所も含まれます。」という文。" := COARSE
reading_noun vdSourceDiff : "原文の違いの見出し" note "「Lean の原文の違い」という文。" := SOURCEDIFF
reading_phrase vdReworded (D : Delta) (n : String) : "{D}で、命題{n}が、項は同じで読み下しだけが違うことの印" := D.reworded n
reading_phrase vdDeclMark (D : Delta) : "{D}の、宣言ごとの変更の印の表" := D.declMark
reading_phrase vdDeltaText (D : Delta) : "{D}の、宣言ごとの原文の違いの行の表" := D.text
reading_phrase vdOldDecl (D : Delta) : "{D}の、比較対象の宣言の表" := D.oldDecl
reading_phrase vdStatementBlock (c : Ctx) (D : Delta) (n : String) (b : Bool) : "{c}と{D}で作った、命題{n}の違いの塊（初めの開閉：{b}）" := statementBlock c D n b
reading_phrase vdReady (c : Ctx) (n : String) (pl : Option Nat) (d : Option Adapter.Json) (nt : H) (r : Option Viewer.Reading) :
  "{c}に宣言{n}のデータが届いている（宣言の場所：{pl}、宣言：{d}、注意：{nt}、読み下し：{r}）" := Ready c n pl d nt r
reading_phrase vdMarkSpan (m : String) : "変更の印{m}を、記号と言葉で示す部分" := markSpan m
reading_phrase vdDiffWord (m : String) : "変更の印{m}の言葉" := diffWord m
reading_phrase vdReqStatements (r : Req) : "{r}の命題の並び" := r.statements
reading_phrase vdJsonNull (j : Adapter.Json) : "{j}が JSON の null であることの印" := j.isNull

/-! ## The narrowed list -/

reading_noun vdOnly : "差分の印がある要件だけに絞る設定" := ONLY
reading_phrase vdListed (P : Project) (b : Bool) : "{P}の要件一覧に並ぶ要件（絞るか：{b}）" := P.listed b
reading_phrase vdMark (P : Project) (x : Adapter.Json) : "{P}で、要件{x}に付く差分の印" := P.mark? x

reading_names Flowtract.Viewer.changed_compared : rows => "違いの行", new => "宣言の内容", first => "初めの開閉", pl => "宣言の場所", d => "宣言", nt => "注意", rd => "現在の読み下し"
reading_names Flowtract.Viewer.differences_marked : o => "前の側の部分", n => "後の側の部分", t => "共通の文字"
reading_names Flowtract.Viewer.row_whole : e => "行の部分"
reading_names Flowtract.Viewer.unseen_said : rows => "違いの行", new => "宣言の内容"

end Flowtract.Words
