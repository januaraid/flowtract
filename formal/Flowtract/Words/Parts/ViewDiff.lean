import Flowtract.Words.Viewer
import Flowtract.Words.Review
import Flowtract.ReadingBasis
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
reading_phrase vdLineText (l : Line) : "{l}の行の文字" := l.text
reading_phrase vdLineParts (l : Line) : "{l}の、区切りごとの文" := l.parts
reading_phrase vdRowsOf (a b : List Line) : "比較対象の行{a}と現在の行{b}の比較" := rowsOf a b
reading_phrase vdOldParts (f : Bool) (a b : Line) : "{b}と並べた、比較対象の行{a}の区切りと、違いの印の有無（細かく探すか：{f}）" := oldParts f a b
reading_phrase vdNewParts (f : Bool) (a b : Line) : "比較対象の行{a}と並べた、{b}の区切りと、違いの印の有無（細かく探すか：{f}）" := newParts f a b
reading_phrase vdFine (a b : List Line) : "比較対象の行{a}と現在の行{b}の違いが、細かく探せる量であることの印" note "変わった行を、区切りごとに総当たりで比べる回数が、上限を超えないこと。" := fine a b
reading_phrase vdUnmarked (xs : List (Bool × String)) : "{xs}のうち、印の無い区切り" := unmarked xs
reading_phrase vdRowEl (f : Bool) (s : Step Line) : "{s}を示す部分（細かく探すか：{f}）" := rowEl f s
reading_phrase vdLineHead (l : Line) : "{l}の頭" note "字下げと、行頭の点。" := l.head
reading_noun vdLevel : "段だけの違いであることの注意" note "「文は同じですが、段（どこに掛かるか）が違います。」という文。" := LEVEL
reading_phrase vdReadingDiff (a b : List Line) : "比較対象の行{a}と現在の行{b}を並べた、読み下しの比較" := readingDiff a b
reading_phrase vdClear (n : Node) : "{n}の、違いの印の無い文字" note "消えた所と加わった所の要素の中を除いて、順につないだもの。" := n.clear
reading_noun vdOldSign : "比較対象の側の文を示す符号" note "負号。" := OLDSIGN
reading_noun vdNewSign : "現在の側の文を示す符号" note "正号。" := NEWSIGN

/-! ## What the comparison tells -/

reading_noun vdTold : "読み下しの比較の結果" note "違う、同じ、比べられない、のどれか。" := Told
reading_phrase vdDiffer (a b : List Line) : "前{a}と後{b}が違うという結果" := Told.differ a b
reading_noun vdToldSame : "同じ文であるという結果" := Told.same
reading_phrase vdUncompared (a b : Bool) : "比べていないという結果（比較対象の読み下しが無い：{a}、現在の読み下しが無い：{b}）" := Told.uncompared a b
reading_phrase vdTell (D : Delta) (n : String) (r : Option Viewer.Reading) : "{D}にある宣言{n}の前の読み下しと、現在の読み下し{r}との、比較の結果" := readingsTell D n r
reading_noun vdUnseen : "変更が読み下しに現れないことの注意" note "「この変更は、読み下しには現れません。」という文。" := UNSEEN
reading_noun vdWording : "言い回しだけの違いであることの注意" note "「Lean の文も、それが拠るもの（参照している定義、宣言された列、契約）も同じで、読み下しの言い回しだけが違います。」という文。" := WORDING
reading_noun vdWordingNote : "言い回しだけの違いであることを、その印とともに示す部分" := wordingNote
reading_noun vdReread : "言い回しだけの違いとは言えないことの注意" note "「Lean の文は同じですが、読み下しが違います。言い回しだけの違いとは言えず、命題の言っていることが変わっている可能性があります。」という文。" := REREAD
reading_noun vdRereads : "読み下しが違う命題の見出し" note "「Lean の文は同じで、読み下しが違う命題」という文。" := REREADS
reading_noun vdAssumed : "仮定した答えの上に書く文" note "「観測した値ではありません。契約が許す答えの 1 つとして仮定したもので、実際の処理がこう答えるとは限りません。」という文。" := ASSUMED
reading_noun vdDeclared : "宣言した契約の一覧の上に書く文" note "「これらの処理を呼び出す検証対象の前提です。…」という文。実際の処理が契約を満たすことを、外部で確認すると述べる。" := DECLARED
reading_noun vdOneSidedText : "片方の版にしか読み下しが無いことの注意" note "「次の命題は、Lean の文は同じですが、読み下しがどちらかの版に無いため、比べていません。」という文。" := ONESIDED
reading_phrase vdUnderText (u : Option (List Adapter.Json)) : "命題が拠るもののうち、違うか比べられないもの{u}を述べる文" note "データが無ければ、同じかどうかが分からないと述べる。" := underText u
reading_phrase vdUnderOf (D : Delta) (n : String) : "{D}が、命題{n}の拠るもののうち、違うか比べられないものとして挙げる一覧（データが無ければ値なし）" := D.under n
reading_phrase vdBasis (D : Delta) : "{D}の、読み下しが拠るもののうち違うか比べられないものの表" := D.basis
reading_phrase vdToldView (b : Bool) (u : Option (List Adapter.Json)) (t : Told) : "比較の結果{t}を示す部分（内容が変わったか：{b}、拠るものの違い：{u}）" := toldView b u t
reading_phrase vdToldOf (a b : Option Viewer.Reading) : "前の読み下し{a}と後の読み下し{b}の比較の結果" := told a b
reading_phrase vdRead (r : Viewer.Reading) : "{r}に、読み下しの行があることの印" := r.read
reading_phrase vdText (r : Viewer.Reading) : "{r}の行の並び" := r.text
reading_phrase vdOneSided (D : Delta) : "{D}の、変わっていない命題のうち、読み下しが片方の版にしか無いものと、無い側の表" := D.oneSided
reading_phrase vdTitleEl (c : Ctx) (n : String) : "{c}での、宣言{n}の題名の部分" := c.titleEl n
reading_noun vdUncomparedText : "読み下しで比べていないことの注意" note "「読み下しでは比べていません。この変更が読み下しに現れるかどうかは、分かりません。Lean の原文で確かめてください。」という文。" := UNCOMPARED
reading_phrase vdMissingWhy (a b : Bool) : "比べていない理由の文（比較対象の読み下しが無い：{a}、現在の読み下しが無い：{b}）" := missingWhy a b
reading_noun vdMaybeUnseen : "現れない違いがほかにもあり得ることの注意" note "「読み下しに現れない違いが、ほかにもあり得ます。確かめるには、Lean の原文の違いも見てください。」という文。" := MAYBEUNSEEN
reading_noun vdCoarse : "範囲をまとめて示したことの注意" note "「違いが多いため、変わった行は順に並べ、違いのある範囲をまとめて示しています。変わっていない所が範囲に含まれることや、対応しない行が並ぶことがあります。」という文。" := COARSE
reading_phrase vdUnmade (D : Delta) : "{D}で、読み下しを作れなかった側の名前の並び" := D.unmade
reading_phrase vdUnmadeText (D : Delta) : "{D}で、どの読み下しも比べていないことの注意の文" := unmadeText D
reading_noun vdSourceDiff : "原文の違いの見出し" note "「Lean の原文の違い」という文。" := SOURCEDIFF
reading_phrase vdReworded (D : Delta) (n : String) : "{D}で、命題{n}が、項も、それが拠るものも同じで、読み下しだけが違うことの印" := D.reworded n
reading_phrase vdRereadMark (D : Delta) (n : String) : "{D}で、命題{n}が、項は同じで読み下しが違い、拠るものも違うか比べられないことの印" := D.reread n
reading_phrase vdRereadOf (D : Delta) (r : Req) : "{r}の命題のうち、{D}で、項は同じで読み下しが違い、拠るものも違うか比べられないもの" := rereadOf D r
reading_noun vdFew : "初めから開いておく塊の数の上限" note "3。" := FEW
reading_phrase vdTextChange (D : Delta) : "{D}の、題名か説明文が変わった宣言の表" := D.textChange
reading_phrase vdWordsOnly (D : Delta) (ns : List String) : "命題{ns}について、{D}で、表示の文の変更の見出しに書く、変わったものの一覧" := wordsOnly D ns
reading_phrase vdDeclMark (D : Delta) : "{D}の、宣言ごとの変更の印の表" := D.declMark
reading_phrase vdDeltaText (D : Delta) : "{D}の、宣言ごとの原文の違いの行の表" := D.text
reading_phrase vdOldDecl (D : Delta) : "{D}の、比較対象の宣言の表" := D.oldDecl
reading_phrase vdStatementBlock (c : Ctx) (D : Delta) (n : String) (b w : Bool) : "{c}と{D}で作った、命題{n}の違いの塊（初めの開閉：{b}、前提の注意がページの頭にあるか：{w}）" := statementBlock c D n b w
reading_phrase vdFewChanged (D : Delta) (r : Req) : "{D}で、{r}の変わった命題が 3 つ以下であることの印" := fewChanged D r
reading_phrase vdPremiseOf (D : Delta) (k : String) : "{D}が、要件{k}について前提の変更を挙げていることの印" := premiseOf D k
reading_phrase vdReady (c : Ctx) (n : String) (pl : Option Nat) (d : Option Adapter.Json) (nt : H) (r : Option Viewer.Reading) :
  "{c}に宣言{n}のデータが届いている（宣言の場所：{pl}、宣言：{d}、注意：{nt}、読み下し：{r}）" := Ready c n pl d nt r
reading_phrase vdMarkSpan (m : String) : "変更の印{m}を、記号と言葉で示す部分" := markSpan m
reading_phrase vdDiffWord (m : String) : "変更の印{m}の言葉" := diffWord m
reading_phrase vdReqStatements (r : Req) : "{r}の命題の並び" := r.statements
reading_phrase vdJsonNull (j : Adapter.Json) : "{j}が JSON の null であることの印" := j.isNull

/-! ## The narrowed list -/

reading_noun vdOnly : "差分の印がある要件だけに絞る設定" := ONLY
reading_phrase vdListed (P : Project) (b : Bool) : "{P}の要件一覧に並ぶ要件（絞るか：{b}）" := P.listed b
reading_phrase vdQuiet (P : Project) (D : Delta) : "{P}の要件のうち、差分の印が無く、{D}で、命題の題名・説明文か読み下しの言い回しだけが違うもの" := P.quiet D
reading_phrase vdUnsettled (P : Project) (D : Delta) : "{P}の要件のうち、差分の印が無く、{D}で、読み下しの違いを言い回しだけの違いとは言えない命題か、読み下しを比べていない命題のあるもの" := P.unsettled D
reading_phrase vdUnsettledText (n : Nat) : "印の無い要件のうち{n}件に、読み下しの違いが言い回しだけとは言えない命題か、読み下しを比べていない命題があるという文" := unsettledText n
reading_noun vdUnsettledHead : "そのような要件の一覧の見出し" note "「条件・命題・前提の書かれ方は同じで、言い回しだけの違いと言えない命題か、読み下しを比べていない命題のある要件」という文。" := UNSETTLED
reading_phrase vdQuietText (n : Nat) : "印の無い要件のうち{n}件で、題名・説明文や読み下しの言い回しだけが違うという文" := quietText n
reading_phrase vdGoneText (n : Nat) : "削除された要件{n}件が一覧に無いという文" := goneText n
reading_phrase vdMark (P : Project) (x : Adapter.Json) : "{P}で、要件{x}に付く差分の印" := P.mark? x

/-! ## What a reading rests on -/

reading_noun vbUnder : "読み下しが拠るもので、違うか比べられないもの" note "種類（定義、入力テーブルの宣言、出力の列、契約）と、その名前。" := ReadingBasis.Under
reading_noun vbNames : "読み下しが列の名前と契約に使うもの" note "宣言された入力テーブル、要件が述べる最終テーブルの出力の列、宣言された外部の処理の契約。" := ReadingBasis.Names
reading_phrase vbInputs (n : ReadingBasis.Names) : "{n}の、宣言された入力テーブル" := n.inputs
reading_phrase vbOutputs (n : ReadingBasis.Names) : "{n}の、出力の列が述べられた最終テーブル" := n.outputs
reading_phrase vbContracts (n : ReadingBasis.Names) : "{n}の、外部の処理の契約" := n.contracts
reading_phrase vbOf (l : Nat) (po pn : Catalog.Project) (a b : Digest) (o n : ReadingBasis.Names) :
  "命題{a}（{po}と{o}）と命題{b}（{pn}と{n}）の読み下しが拠るもののうち、違うか比べられないもの（依存をたどる歩数の上限は{l}）" := ReadingBasis.under l po pn a b o n
reading_phrase vbJson (us : List ReadingBasis.Under) : "{us}を書いたカタログのデータ" := ReadingBasis.json us
reading_phrase vbSame (po pn : Catalog.Project) (a b : Digest) (o n : ReadingBasis.Names) :
  "命題{a}（{po}と{o}）と命題{b}（{pn}と{n}）は同じで、そこからたどる定義、入力テーブルの宣言、出力の列、外部の処理の契約も同じである" := ReadingBasis.Same po pn a b o n
reading_phrase vbColumns (ts : List Schema.Table) (t : String) : "{ts}の宣言が与える、テーブル{t}の列の名前（宣言が無いか食い違えば値なし）" := Reading.columnsFor? ts t

reading_names Flowtract.Viewer.told_differ : o => "前の読み下しの中身", n => "後の読み下しの中身"
reading_names Flowtract.Viewer.told_same : o => "前の読み下しの中身", n => "後の読み下しの中身"
reading_names Flowtract.Viewer.changed_compared : rows => "違いの行", new => "新しい内容", pl => "見出しの場所", d => "宣言", nt => "注意", rd => "現在の読み下し", B => "命題の塊"
reading_names Flowtract.Viewer.differences_marked : o => "前の側の部分", n => "後の側の部分", t => "共通の文字"
reading_names Flowtract.Viewer.row_whole : e => "行の部分"
reading_names Flowtract.Viewer.unseen_said : rows => "違いの行", new => "宣言の内容", o => "比較対象の側の欠け", n => "現在の側の欠け", B => "命題の塊"
reading_names Flowtract.Viewer.declaration_told : o => "比較対象の側", n => "現在の側"

end Flowtract.Words
