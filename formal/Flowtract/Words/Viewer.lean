import Flowtract.Traceability

/-! # Flowtract.Words.Viewer — words for the page of the catalog

Each entry is written after reading its definition in `formal/Flowtract/Viewer`. -/

namespace Flowtract.Words
open Flowtract Flowtract.Viewer

/-! ## The state and what happens -/

reading_noun vwApp : "ページの状態" note "カタログのページのすべての状態。開いているアドレス、塊の開閉、一覧の幅、読み込んだデータ、いま画面に出ているページを持つ。" := App
reading_noun vwMsg : "ブラウザーの出来事" note "ブラウザーから届く出来事。要素が選ばれた、キーが押された、アドレスが変わった、データが届いた、など。" := Msg
reading_noun vwRest : "ページが落ち着いたという出来事" note "塊を開閉するかページを動かしてから、少しのあいだ何も起きていないこと。" := Msg.rest
reading_phrase vwMove (x : Int) : "ポインターが横の位置{x}へ動いたという出来事" := Msg.move x
reading_noun vwAnswer : "出来事への答え" note "画面の差し替えの指示と、ブラウザーに頼むこと（位置を動かす、記録を残す、など）。" := Answer
reading_noun vwCmd : "ブラウザーへの依頼" := Cmd
reading_phrase vwRemember (h : String) (os : List (String × Bool)) : "アドレス{h}と塊の開閉{os}を履歴に残す依頼" := Cmd.remember h os
reading_phrase vwUpdate (a : App) (m : Msg) : "{a}で{m}が起きたときの、新しい状態と答えの組" := update a m
reading_phrase vwPatch (r : Answer) : "{r}の差し替えの指示" := r.patch
reading_phrase vwCmds (r : Answer) : "{r}の依頼の並び" := r.cmds
reading_phrase vwAppShown (a : App) : "{a}の画面" note "ブラウザーの画面に出ているはずのページ。" := a.shown
reading_phrase vwAppBase (a : App) : "{a}の、印を付ける前のページ" := a.base
reading_phrase vwAppUi (a : App) : "{a}の設定" := a.ui
reading_phrase vwAppHash (a : App) : "{a}のアドレスの文字" := a.hash
reading_phrase vwAppAim (a : App) : "{a}の、これから見せる場所" := a.aim
reading_phrase vwAppDrawn (a : App) : "{a}の、データがすべてそろったかの印" := a.drawn
reading_phrase vwApply (p : Patch) (s : Shown) : "{s}に{p}を当てたもの" := p.apply s
reading_phrase vwNodeShown (n : Node) : "{n}の、要素と属性と文字" note "操作を除いた、画面に現れるもの。" := n.shown
reading_noun vwNode : "ページの部分" note "ページを作る部品。文字、または、種類と属性と操作と中身を持つ要素。データを待つ場所のこともある。" := Node
reading_phrase vwRunning (a : App) : "{a}は、ページを開いてから出来事を何回か受けた後の状態である" := Running a
reading_phrase vwScreen (a : App) (c : Ctx) (v : View) : "{a}の画面には、{c}と{v}から作った画面のすべてがある" := a.Screen c v
reading_phrase vwAct (a : App) (f : From) (x : Act) : "{a}で、{f}で{x}を行ったあとの状態と依頼の組" := a.act f x
reading_phrase vwGo (a : App) (h : String) (s : Adapter.Json) : "{a}から、履歴の記録が{s}であるアドレス{h}へ移った状態" := a.go h s
reading_phrase vwPress (a : App) (p : Viewer.Path) (k : String) (b : Bool) : "{a}で、場所{p}の要素でキー{k}を押したあとの状態と答えの組（ほかのキーを一緒に押していないか：{b}）" := a.press p k b
reading_phrase vwProjectId (a : App) : "{a}で開いているプロジェクト" := a.projectId
reading_noun vwFrom : "選ばれた要素" note "操作が選ばれた要素の場所と、用語の説明の中にあるか。" := From
reading_phrase vwInPanel (f : From) : "{f}が用語の説明の中にあるかの印" := f.inPanel
reading_noun vwAim : "見せる場所" := Aim
reading_phrase vwAimY (y : Nat) : "縦の位置{y}" := Aim.y y
reading_phrase vwAimId (s : String) (b : Bool) : "目印{s}の要素（キーボードもそこへ移すか：{b}）" := Aim.id s b

/-! ## What the reader chose -/

reading_noun vwUi : "読む人の設定" note "開いているアドレスと、読む人が選んだこと。塊の開閉、一覧の幅、開いた説明など。" := Ui
reading_phrase vwUiRoute (u : Ui) : "{u}のアドレス" := u.route
reading_phrase vwUiSide (u : Ui) : "{u}の一覧の幅" := u.side
reading_phrase vwUiWidth (u : Ui) : "{u}で実際に見えている一覧の幅" := u.width
reading_phrase vwUiWindow (u : Ui) : "{u}の窓の幅" := u.window
reading_phrase vwUiDrag (u : Ui) : "{u}の、境目をつかんでいる間の記録" note "つかんだときの横の位置、つかんだときの幅、動かしたか。つかんでいなければ無い。" := u.drag
reading_phrase vwUiDrawer (u : Ui) : "{u}の、狭い画面で一覧が開いているかの印" := u.drawer
reading_phrase vwUiOpens (u : Ui) : "{u}の、塊の開閉の記録" := u.opens
reading_phrase vwUiKeeps (u : Ui) : "{u}の、概要で開いた枝の記録" := u.keeps
reading_phrase vwUiPanel (u : Ui) : "{u}の、開いている説明の並び" note "いま見えている説明が先頭で、その後に、戻ると現れる説明が続く。" := u.panel
reading_phrase vwUiSplit (u : Ui) : "{u}の、原文の違いを左右に並べるかの印" := u.split
reading_phrase vwClamp (w : Int) (n : Nat) (b : Bool) : "幅{w}を限度に収めた幅（窓の幅：{n}、説明が開いているか：{b}）" := Side.clamp w n b
reading_phrase vwLimit (n : Nat) (b : Bool) : "窓の幅{n}で一覧に許す最大の幅（説明が開いているか：{b}）" := Side.limit n b
reading_noun vwLeast : "一覧の幅の下限" note "200 ピクセル。" := Side.least
reading_noun vwMost : "一覧の幅の上限" note "640 ピクセル。" := Side.most
reading_noun vwStep : "矢印キー 1 回で変わる幅" note "16 ピクセル。" := Side.step
reading_phrase vwStateOf (h : String) (s : Adapter.Json) : "履歴の記録{s}がアドレス{h}のものなら、その縦の位置と塊の開閉" := stateOf h s

/-! ## Operations and addresses -/

reading_noun vwActT : "画面の操作" := Act
reading_phrase vwPut (ks : List String) (b : Bool) : "塊の並び{ks}を開閉する操作（開くか：{b}）" := Act.put ks b
reading_phrase vwKeep (k : String) (b : Bool) : "概要の塊や絞り込み{k}を切り替える操作（開くか、絞るか：{b}）" := Act.keep k b
reading_phrase vwLevelAct (l : Level) : "目的ツリーを段{l}まで開く操作" := Act.level l
reading_phrase vwTermAct (t : Viewer.Term) : "{t}の説明を開く操作" := Act.term t
reading_noun vwBack : "前の説明に戻る操作" := Act.back
reading_noun vwDrawer : "狭い画面で一覧を開閉する操作" := Act.drawer
reading_noun vwShut : "狭い画面で一覧を閉じる操作" := Act.shut
reading_phrase vwSides (b : Bool) : "原文の並べ方を選ぶ操作（左右に並べるか：{b}）" := Act.sides b
reading_phrase vwChange (k : String) (n : Nat) (b : Bool) : "{n}か所の違いを持つ表{k}で隣の違いへ移る操作（次へか：{b}）" := Act.change k n b
reading_noun vwLevel : "目的ツリーの段" := Level
reading_noun vwTermT : "説明つき語句" := Viewer.Term
reading_noun vwHelp : "画面の見方" note "「このページについて」で開く説明。" := Viewer.Term.help
reading_noun vwRoute : "ページのアドレス" := Route
reading_noun vwHome : "プロジェクトの一覧のアドレス" := Route.home
reading_phrase vwRouteProject (i : String) (p : Viewer.Page) : "プロジェクト{i}の{p}のアドレス" := Route.project i p
reading_phrase vwParse (s : String) : "文字{s}から読み取ったアドレス" := Route.parse s
reading_noun vwPage : "プロジェクトの中のページ" := Viewer.Page
reading_phrase vwOverview (s : Spot) : "概要のページ（読み始め：{s}）" := Viewer.Page.overview s
reading_noun vwSpotTop : "先頭" := Spot.top
reading_noun vwReqs : "要件一覧のページ" := Viewer.Page.reqs
reading_noun vwRef : "リファレンスのページ" := Viewer.Page.words
reading_noun vwDiffPage : "比較対象との差分のページ" := Viewer.Page.diff
reading_phrase vwReqPage (n : Nat) (c : Option Nat) : "並び順で{n}番の要件のページ（指した条件：{c}）" := Viewer.Page.req n c
reading_phrase vwNamedPage (n : String) (c : Option Nat) : "識別子{n}の要件のページ（指した条件：{c}）" := Viewer.Page.named n c

/-! ## Pages -/

reading_noun vwView : "表示するもの" note "アドレスが指すページ、プロジェクトの一覧、読み込み中、読めない理由のどれか。" := View
reading_phrase vwViewPage (p : Viewer.Page) : "{p}の表示" := View.page p
reading_noun vwCtx : "ページの素材" note "読む人の設定、プロジェクトの一覧、開いているプロジェクト、読み込んだ定義。" := Ctx
reading_phrase vwCtxP (c : Ctx) : "{c}のプロジェクト" := c.P
reading_phrase vwHas (n x : Node) : "{n}の中に{x}がある" note "その部分そのものであることも含む。" := Has n x
reading_phrase vwOffers (n : Node) (x : Act) : "{n}に、{x}を選べる要素がある" := Offers n x
reading_phrase vwLinks (n : Node) (r : Route) : "{n}に、{r}へのリンクがある" := Links n r
reading_phrase vwSays (n : Node) (s : String) : "{n}に、文字{s}がある" := Says n s
reading_phrase vwChoice (hs : List Hit) : "内側から順に並べた要素{hs}で選ばれたときに行うこと" := choice hs
reading_phrase vwChoiceActs (c : Choice) : "{c}の操作の並び" := c.acts
reading_noun vwChoiceT : "選んだときに行うこと" := Choice
reading_phrase vwHits (n : Node) (p : Viewer.Path) : "{n}の中で場所{p}にある要素と、それを囲む要素の並び" := hits n p
reading_noun vwHit : "場所の分かった要素" := Hit
reading_phrase vwHitNode (h : Hit) : "{h}の要素" := h.node
reading_phrase vwNodeAt (n : Node) (p : Viewer.Path) : "{n}の中で場所{p}にある部分" := n.at' p
reading_noun vwOn : "要素が出来事に答える仕方" := On
reading_phrase vwNodeOn (n : Node) : "{n}が出来事に答える仕方" := n.on
reading_phrase vwOnEdge (o : On) : "{o}が、一覧の幅を変える境目のものかの印" := o.edge
reading_phrase vwNodeAttrs (n : Node) : "{n}の属性の並び" := n.attrs
reading_phrase vwNodeChars (n : Node) : "{n}に見える文字を順につないだもの" := n.chars
reading_phrase vwBlock (k : String) (o p : Bool) (s : H) (f : Unit → H) (c : String) (as : List Attr) (w : Bool) :
  "名前{k}、見出し{s}、中身{f}の塊（開いているか：{o}、概要の塊か：{p}、見た目：{c}、属性：{as}、中身をいつも置くか：{w}）" := block k o p s f c as w
reading_phrase vwH5 (s : String) : "小見出し{s}" := h5 s
reading_noun vwTag : "要素の種類" := Tag
reading_phrase vwTagName (t : Tag) : "{t}を HTML で書く名前" := t.name
reading_noun vwAttr : "要素の属性" := Attr
reading_phrase vwAttrPair (a : Attr) : "{a}の名前と値の組" := a.pair
reading_noun vwAttrOpened : "開いていることを示す属性" := Attr.opened
reading_phrase vwAttrMark (m : Viewer.Mark) (s : String) : "{m}の値が{s}の属性" := Attr.mark m s
reading_phrase vwAttrBinder (n : Nat) : "変数を束縛する所の番号{n}を持つ属性" := Attr.binder n
reading_phrase vwAttrCls (s : String) (a b : Bool) : "見た目{s}の属性（場所の印が付くか：{a}、選んだ変数の印が付くか：{b}）" := Attr.cls s a b
reading_noun vwMarkT : "検査のための目印の種類" := Viewer.Mark
reading_noun vwMarkLine : "読み下しの行の番号" := Viewer.Mark.line
reading_noun vwAttributes : "ページの属性の名前の一覧" note "クリックで動く属性や、読み込む先を書く属性は含まれない。" := ATTRIBUTES

/-! ## Contents of a page -/

reading_noun vwProject : "カタログのプロジェクト" := Project
reading_phrase vwProjectIdF (P : Project) : "{P}の識別に使う文字" := P.id
reading_phrase vwProjectCat (P : Project) : "{P}のカタログのデータ" := P.cat
reading_phrase vwProjectReqs (P : Project) : "{P}の要件の並び" := P.reqs
reading_phrase vwProjectDelta (P : Project) : "{P}の比較対象との差分" := P.delta
reading_noun vwReq : "ページに並ぶ要件" := Req
reading_phrase vwReqN (r : Req) : "{r}の並び順の番号" := r.n
reading_phrase vwReqItem (r : Req) : "{r}のデータ" := r.item
reading_phrase vwParts (r : Req) : "{r}の条件の並び" := parts r
reading_noun vwMany : "条件を畳んで並べ始める数" note "条件がこの数より多い要件では、条件を閉じて並べる。3。" := MANY
reading_phrase vwCondKey (n : Nat) : "位置{n}の条件の塊の名前" := condKey n
reading_noun vwCondKeyF : "条件の塊の名前の付け方" := condKey
reading_phrase vwFormal (x : Adapter.Json) : "条件{x}に命題があるかの印" := formal? x
reading_phrase vwCondStatus (P : Project) (r : Req) (i : Nat) (b : Bool) : "{P}の{r}の、位置{i}の条件の状況（記録だけのものを見るか：{b}）" := condStatus P r i b
reading_phrase vwStWord (s : Sign) (o : String) (b : Bool) : "{s}を、対象{o}のものとして示す部分（記録か：{b}）" := stWord s o b
reading_phrase vwFactMark (b : Bool) : "命題が無いことを示す部分（言葉も添えるか：{b}）" := factMark b
reading_phrase vwSignOf (x : Adapter.Json) : "状況のデータ{x}の印" := signOf x
reading_phrase vwOfCond (x : Adapter.Json) (i : Nat) : "要件{x}の位置{i}の条件を指す文字" := ofCond x i
reading_phrase vwTx (s : String) : "文{s}を示す部分の並び" note "文の中の用語や記号の印を、見た目に変えたもの。" := tx s
reading_phrase vwSection (P : Project) (s : Adapter.Json) (as : List Attr) : "{P}の説明の 1 区分{s}を示す部分（属性：{as}）" := section' P s as
reading_phrase vwReqPageOf (c : Ctx) (r : Req) (n : Option Nat) : "{c}で作った、{r}のページ（指した条件：{n}）" := c.reqPage r n
reading_phrase vwContent (c : Ctx) (p : Viewer.Page) : "{c}で作った{p}と、一覧での印の組" := c.content p
reading_phrase vwProjectPage (c : Ctx) : "{c}で作った概要のページ" := c.projectPage
reading_phrase vwHomePage (l : List Adapter.Json) : "プロジェクト{l}を並べたページ" := homePage l
reading_phrase vwReqsPage (P : Project) (b : Bool) : "{P}の要件一覧のページの内容（差分の印がある要件だけに絞るか：{b}）" := reqsPage P b
reading_phrase vwUnformalized (P : Project) : "{P}の、命題の無い条件の並び" := unformalized P
reading_phrase vwUnformalizedView (c : Ctx) (l : List (Req × Nat × Adapter.Json)) : "{c}で、命題の無い条件{l}を並べた欄" := c.unformalizedView l
reading_phrase vwPremiseRows (c : Ctx) : "{c}の、外部で確認する前提の行と使われていない前提の行の組" := c.premiseRows
reading_phrase vwPremiseTable (l : List PremiseRow) : "前提の行{l}の表" := premiseTable l
reading_phrase vwDiffTable (c : Ctx) (k : String) (l : List Adapter.Json) (a b : String) : "{c}で作った、原文の違い{l}の表（名前：{k}、比較対象の原文：{a}、現在の原文：{b}）" := c.diffTable k l a b
reading_phrase vwChangeStarts (l : List Adapter.Json) : "違いの行{l}の、違いが始まる位置の並び" := changeStarts l
reading_phrase vwNextChange (n : Nat) (i : Option Nat) (b : Bool) : "{n}か所の違いのうち、位置{i}の隣の違いの位置（次へか：{b}）" := nextChange n i b

/-! ## States -/

reading_noun vwSign : "証明の状況の印" := Sign
reading_phrase vwSignNamed (s : String) : "名前{s}の状況の印" := Sign.of s
reading_phrase vwSignState (s : Verify.Status.State) : "{s}の印" := Sign.state s
reading_phrase vwSignWord (s : Sign) : "{s}の言葉" := s.word
reading_phrase vwSignGlyph (s : Sign) : "{s}として描く文字" := s.glyph
reading_phrase vwIsPresent (x : Option Adapter.Json) : "結果のまとめ{x}を、現在の状況として扱うかの印" := isPresent x

/-! ## A proposition in its displays -/

reading_noun vwOf : "表示する読み下し" := Of
reading_phrase vwOfR (o : Of) : "{o}のデータ" := o.R
reading_noun vwReading : "読み下しのデータ" := Viewer.Reading
reading_phrase vwLines (r : Viewer.Reading) : "{r}の行の並び" := r.lines
reading_phrase vwNodes (r : Viewer.Reading) : "{r}の部分の並び" := r.nodes
reading_noun vwRNode : "読み下しの部分" := RNode
reading_phrase vwNameOf (r : Viewer.Reading) (n : RNode) : "{r}で{n}が表す変数の、番号と説明の組" note "変数を表さない部分では無い。" := r.nameOf n
reading_phrase vwReadingView (c : Ctx) (k : String) (o : Of) : "{c}で作った、{o}の表示（名前：{k}）" := c.readingView k o
reading_phrase vwSegEl (P : Project) (o : Of) (s : String × Nat) (d : Option String) (p : Option Nat) (m : Bool) :
  "{P}の{o}の断片{s}を示す要素（表示：{d}、選んだ変数：{p}、語句の見た目にするか：{m}）" := segEl P o s d p m
reading_phrase vwTermOf (P : Project) (o : Of) (n : Nat) : "{P}の{o}の、番号{n}の部分が表す語句" := termOf P o n
reading_noun vwDisp : "命題の表示の種類" note "読み下し、構造の表、数式、Lean の表記のどれか。" := Disp
reading_noun vwDispReading : "読み下しの表示" := Disp.reading
reading_noun vwDispTable : "構造の表の表示" := Disp.table
reading_noun vwSpotted : "場所つき部分" := Spotted
reading_phrase vwSpottedDisp (s : Spotted) : "{s}を載せている表示の種類" := s.disp
reading_phrase vwSpottedPlace (s : Spotted) : "{s}の、命題の中での位置" note "命題の中の位置を表す文字。「=」で始まるものは、行の上の、式に無い部分を指す。" := s.place
reading_phrase vwSpottedWithin (s : Spotted) : "{s}を囲む別名の場所" := s.within
reading_phrase vwMarked (l : List Spotted) (p : String) (n : Option Nat) (d : Disp) (q : String) (a : Option String) :
  "場所{p}を選んだとき、部分{l}のうち、{d}の場所{q}に印が付くかの印（選んだ別名：{n}、囲む別名：{a}）" := marked l p n d q a
reading_noun vwStop : "キーで止まれる部分" := Stop
reading_noun vwKey : "動くためのキー" := Key
reading_noun vwKeyRight : "右の矢印キー" := Key.right
reading_noun vwKeyLeft : "左の矢印キー" := Key.left
reading_phrase vwWalk (l : Array Stop) (b : Bool) (i : Nat) (k : Key) : "部分の並び{l}の位置{i}から{k}で着く位置（上下のキーが行ごとに動くか：{b}）" := walkTo l b i k

/-! ## What the parts of a page are made from -/

reading_phrase vwIsCommon (x : Adapter.Json) : "要件{x}が、Flowtract が加えた要件かの印" := isCommon x
reading_phrase vwPropStatus (P : Project) (r : Req) (i j : Nat) (b : Bool) : "{P}の{r}の、位置{i}の条件の位置{j}の命題の状況（記録だけのものを見るか：{b}）" := propStatus P r i j b
reading_phrase vwPropOf (x : Adapter.Json) (j : Nat) : "条件{x}の、位置{j}の命題のデータ" := propOf x j
reading_phrase vwStKey (x : Adapter.Json) : "要件{x}の状況を引く名前" note "検証対象と識別子をつないだもの。" := stKey x
reading_phrase vwJoined (x : Adapter.Json) : "文字の並び{x}をつないだ名前" := joined x
reading_phrase vwProjectOf (i : String) (c : Adapter.Json) (r s d : Option Adapter.Json) : "識別子{i}のプロジェクトを、データから作ったもの（目録：{c}、読み下し：{r}、保存した結果：{s}、差分：{d}）" := Project.of i c r s d
reading_phrase vwReqStatus (P : Project) : "{P}の、要件ごとの状況の表" note "現在の対象と一致する保存した結果だけから作る。" := P.reqStatus
reading_phrase vwTargetStatus (P : Project) : "{P}の、検証対象ごとの状況の表" := P.targetStatus
reading_phrase vwResults (P : Project) : "{P}の保存した検証結果の並び" := P.results
reading_phrase vwDecl (c : Ctx) (n : String) : "{c}で読む、宣言{n}のデータ" := c.decl n
reading_phrase vwReadingOf (c : Ctx) (n : String) : "{c}で読む、宣言{n}の読み下し" := c.reading n
reading_phrase vwLeanSegs (c : Ctx) (x : Adapter.Json) : "{c}で作った、Lean の表記{x}を示す部分の並び" := c.leanSegs x
reading_phrase vwCondStatements (r : Req) (x : Adapter.Json) : "{r}の条件{x}が挙げる命題の並び" note "識別に使う文字と、あれば命題のデータの組。" := condStatements r x
reading_phrase vwStIcon (s : Sign) (o : String) : "{s}を、対象{o}のものとして記号だけで示す部分" := stIcon s o
reading_phrase vwOfReq (x : Adapter.Json) : "要件{x}を指す文字" := ofReq x
reading_phrase vwOfProp (x : Adapter.Json) (i j : Nat) : "要件{x}の位置{i}の条件の、位置{j}の命題を指す文字" := ofProp x i j
reading_phrase vwPropKey (i j : Nat) : "位置{i}の条件の、位置{j}の命題の塊の名前" := propKey i j
reading_noun vwPropOfT : "命題を示すための情報" := PropOf
reading_phrase vwPropOfProp (q : PropOf) : "{q}の、要件体系の中の命題" := q.prop
reading_phrase vwPropOfState (q : PropOf) : "{q}の、命題の状況と、それが指すものの組" := q.state
reading_phrase vwPropOfResult (q : PropOf) : "{q}の検証結果" := q.result
reading_phrase vwPropOfCommon (q : PropOf) : "{q}の、全命題に共通の前提の並び" := q.common
reading_phrase vwResultFor (P : Project) (t : String) : "{P}の、検証対象{t}の保存した結果" := resultFor P t
reading_phrase vwResOf (x : Adapter.Json) : "保存した結果{x}の内容" := resOf x
reading_phrase vwPropBlock (c : Ctx) (k n : String) (q : PropOf) : "{c}で作った、宣言{n}の命題の本体（名前：{k}、情報：{q}）" := c.propBlock k n q
reading_phrase vwIsOpen (c : Ctx) (k : String) (b : Bool) : "{c}で、塊{k}が開いているかの印（選ばれる前：{b}）" := c.isOpen k b
reading_phrase vwKept (c : Ctx) (k : String) (b : Bool) : "{c}で、概要の塊や絞り込み{k}が選ばれているかの印（選ばれる前：{b}）" := c.kept k b
reading_phrase vwDeclPage (c : Ctx) (n : String) : "{c}で作った、宣言{n}のページ" := c.declPage n
reading_noun vwDelta : "比較対象との差分のデータ" := Delta
reading_phrase vwDeltaDf (D : Delta) : "{D}の、変更の記録" := D.df
reading_phrase vwDiffPageOf (c : Ctx) (D : Delta) : "{c}と{D}で作った差分のページ" := diffPage c D
reading_phrase vwContractLine (c : Ctx) (D : Delta) (x : Adapter.Json) : "{c}と{D}で作った、契約の違い{x}の行" := contractLine c D x
reading_phrase vwContractCallee (x : Adapter.Json) : "契約の違い{x}の、処理の名前" := contractCallee x
reading_phrase vwReqDiffPage (c : Ctx) (D : Delta) (r : Req) : "{c}と{D}で作った、{r}の変更のページ" := reqDiffPage c D r
reading_phrase vwDeclPageAt (n : String) : "宣言{n}のページ" := Viewer.Page.decl n
reading_phrase vwChangePage (n : Nat) : "並び順で{n}番の要件の変更のページ" := Viewer.Page.change n
reading_noun vwListed : "差分のページに並べる要件" := Listed
reading_phrase vwListedOf (x : Adapter.Json) (b : H) : "要件{x}を、下に{b}を添えて並べるもの" := Listed.mk x b
reading_phrase vwReqLine (c : Ctx) (m : String) (x : Listed) : "{c}で作った、{x}の行（変更の種類：{m}）" := reqLine c m x
reading_phrase vwScreenOf (c : Ctx) (v : View) : "{c}と{v}から作った画面の全体" := c.screen v

/-! ## States on the overview and in the tree -/

reading_phrase vwHeadlineName (h : Verify.Status.Headline) : "結論{h}をデータに書く名前" := h.name
reading_phrase vwRequirementJson (t : String) (n : Option Verify.Status.Verdict) (u : Spec.Proposition → Adapter.Json) (r : Verify.Status.RequirementState) :
    "検証対象{t}の{r}を、正常実行の結果{n}と前提の分類{u}とともにカタログに書くデータ" := Verify.Status.requirementJson t n u r
reading_phrase vwHeadlineSign (ts : Adapter.Json) : "検証対象の状況{ts}の、結論に付ける状況の印" := headlineSign ts
reading_phrase vwSignContracted (s : Verify.Status.State) : "外部の処理の契約を前提とする{s}の印" := Sign.contracted s
reading_phrase vwCountedIn (b : Adapter.Json) : "件数のデータ{b}から示す、印と件数の一覧" := countedIn b
reading_phrase vwHeadSign (n : String) : "名前{n}の結論に付ける状況の印" := headSign n
reading_phrase vwIcon (s : Sign) : "{s}を記号だけで示す部分" := icon s
reading_phrase vwCounts (x : Adapter.Json) (o : String) : "条件の件数{x}を状況ごとに示す部分の並び（対象：{o}）" := counts x o
reading_phrase vwGoalCounts (P : Project) (g : String) : "{P}の{g}の下にある条件の件数" := goalCounts P g
reading_phrase vwReqCounts (P : Project) (r : Req) : "{P}の{r}の条件の件数" := reqCounts P r
reading_phrase vwGoalRow (c : Ctx) (n : Nat) (g : Adapter.Json) : "{c}で作った、目的ツリーの{g}の行（示す段の限り：{n}）" := c.goalRow n g
reading_phrase vwReqRow (c : Ctx) (g : String) (r : Req) : "{c}で作った、目的ツリーの{g}の下の{r}の行" := c.reqRow g r
reading_phrase vwCondRow (c : Ctx) (g : String) (r : Req) (x : Adapter.Json) (i : Nat) : "{c}で作った、目的ツリーの{g}の下の{r}の、位置{i}の条件{x}の行" := c.condRow g r x i
reading_phrase vwGoalKey (g : String) : "目的・目標・手段{g}の行の名前" := goalKey g
reading_phrase vwReqsBelow (P : Project) (g : String) : "{P}で、{g}が挙げる要件の並び" := reqsBelow P g
reading_phrase vwTreeRows (P : Project) : "{P}の目的ツリーの、行の名前と深さの並び" := treeRows P
reading_phrase vwLevelDepth (l : Level) : "段{l}までに開く行の深さの数" := l.depth

/-! ## Counterexamples and premises -/

reading_phrase vwCxView (c : Ctx) (k : String) (v : Node) (x r : Adapter.Json) (i : Nat) : "{c}で作った、反例{x}の表示（名前：{k}、違反した条件の文：{v}、検証結果：{r}、位置：{i}）" := c.cxView k v x r i
reading_phrase vwCauseView (x : Adapter.Json) (e : Bool) : "反例の内容{x}の、確認されたことの部分（早い評価に頼るか：{e}）" := causeView x e
reading_phrase vwMayFail (x : Adapter.Json) : "反例の内容{x}のエラーが、早い評価に頼りうるか、公式の文書からは決まらないものであることの印" := mayFail x
reading_phrase vwIsMerge (x : Adapter.Json) : "原因{x}が、複数の行が対応する MERGE の失敗であることの印" := isMerge x
reading_phrase vwAssumedFailure (x : Adapter.Json) : "原因{x}が、仮定した外部の処理の失敗であることの印" := assumedFailure x
reading_phrase vwAssumesRun (x : Adapter.Json) : "反例の内容{x}が、外部の処理の答え、実行日、時刻、関数の値のどれかを仮定していることの印" := assumesRun x
reading_phrase vwCaseTables (x : Adapter.Json) : "反例の内容{x}の、実行をまたいで内容を保つテーブルの記録の並び" := caseTables x
reading_phrase vwIsBefore (x t : Adapter.Json) : "反例の内容{x}で、テーブル{t}の行が実行の前の内容であることの印" := isBefore x t
reading_phrase vwCaseWord (s : Adapter.Json) : "場合の記録{s}について、作成、更新、全件更新のどれかと、実行の前のテーブルの有無を述べる文" := caseWord s
reading_phrase vwCaseView (x : Adapter.Json) : "反例の内容{x}の、実行の種類と、仮定した時刻と関数の値の部分" := caseView x
reading_phrase vwChangeView (r x : Adapter.Json) : "検証結果{r}の反例の出力{x}の、この実行で変わった行の部分" := changeView r x
reading_names Flowtract.Viewer.case_said : v => "条件の文", sr => "検証結果", x => "反例のデータ", s => "場合の記録", k => "塊の名前"
reading_names Flowtract.Viewer.before_said : v => "条件の文", sr => "検証結果", x => "反例のデータ", t => "テーブルのデータ", k => "塊の名前"
reading_phrase vwCorresponds (x : Adapter.Json) : "検証対象の状況の記録{x}が、現在の対象と一致する結果のものであることの印" := corresponds x
reading_phrase vwRecStatus (P : Project) : "{P}の、一致しない結果の要件ごとの記録の表" := P.recStatus
reading_phrase vwKeyOf (x : Adapter.Json) : "要件のデータ{x}の索引名" := keyOf x
reading_phrase vwNoneListed (x : Adapter.Json) : "違いのある要件が無いときに、比較の記録{x}について述べる文" := noneListed x
reading_phrase vwSubstanceOf (D : Delta) (k : String) : "{D}の、索引名{k}の要件の、保証に関わる変更の種類の並び" := substanceOf D k
reading_phrase vwMarkedRow (r : Adapter.Json) (n : Nat) : "位置{n}（先頭が位置 0）の行{r}を、行番号の横に印を付けて示した表の行" := markedRow r n
reading_phrase vwRowMarked (x y : Adapter.Json) : "反例の内容{x}の入力に、原因{y}の行として印の付く行があることの印" := rowMarked x y
reading_phrase vwBrokenKeyCode : "宣言されたキーを破ることをデータに書く名前" := Verify.brokenKeyCode
reading_phrase vwErrorCode (e : GoogleSql.Core.Err) : "エラー{e}をデータに書く名前" := Verify.errorCode e
reading_phrase vwProvedAny (r : Adapter.Json) : "検証結果{r}に、証明済みの命題か正常実行があることの印" := provedAny r
reading_phrase vwPropCondition (q : PropOf) : "{q}の属する条件の文" := q.condition
reading_phrase vwRowsTable (cs ts rs : List Adapter.Json) (m : Option String) : "行{rs}の表（カラム：{cs}、型：{ts}、印を付ける行：{m}）" := rowsTable cs ts rs m
reading_phrase vwValText (v : Adapter.Json) : "値{v}を示す文字" := valText v
reading_phrase vwRowKey (r : Adapter.Json) : "行{r}を引く名前" := rowKey r
reading_phrase vwUseName (u : Verify.Status.Use) : "使われ方{u}をデータに書く名前" := u.name
reading_phrase vwUseWord (n : String) : "名前{n}の使われ方を示す言葉" := useWord n
reading_phrase vwPremisesOf (c : Ctx) (k : String) (q : PropOf) : "{c}で作った、{q}の前提の欄（名前：{k}）" := c.premisesOf k q
reading_noun vwPremiseRowT : "前提の表の行" := PremiseRow
reading_phrase vwPremisePlaces (r : PremiseRow) : "{r}の、テーブルとカラム" := r.places
reading_phrase vwPremiseWhat (r : PremiseRow) : "{r}の、確認すること" := r.what
reading_phrase vwOriginWord (n : String) : "名前{n}の出どころを示す言葉" := originWord n
reading_phrase vwContractRow (c : Ctx) (r x : Adapter.Json) : "{c}で作った、検証結果{r}の契約{x}の行" := c.contractRow r x
reading_phrase vwSchemaRow (c : Ctx) (r x : Adapter.Json) : "{c}で作った、検証結果{r}のスキーマの宣言{x}の行" := c.schemaRow r x
reading_phrase vwCapacityRow (r x : Adapter.Json) : "検証結果{r}の、実行環境の容量についての前提{x}の行" := capacityRow r x
reading_phrase vwClockRow (r x : Adapter.Json) : "検証結果{r}の、実行の時点についての前提{x}の行" := clockRow r x
reading_phrase vwRefPage (c : Ctx) (p : Page) : "{c}で作った、{p}の内容" := c.refPage p
reading_noun vwFunctionsKey : "対応する関数の一覧の塊の名前" := functionsKey
reading_phrase vwStrong (t : String) : "文{t}の、強調を含む表示" := strong t
reading_phrase vwSignatureText (s : Adapter.Json) : "型の組{s}を示す文字" := signatureText s
reading_phrase vwFunctionRow (f : Adapter.Json) : "関数と使い方の組{f}の行" := functionRow f
reading_phrase vwNormalOf (P : Project) (t : String) : "{P}の、検証対象{t}の正常実行の要件" := normalOf P t
reading_phrase vwJaInline (r : Adapter.Json) (t : String) : "検証結果{r}の文{t}を示す部分" := jaInline r t
reading_phrase vwCode (t c : String) : "文字{t}を識別子の書体で示す部分（見た目の名前：{c}）" := code t c
reading_phrase vwTechnical (R : Viewer.Reading) : "{R}の、対象テーブルと列を示すだけの行の番号の並び" := R.technical
reading_phrase vwFolds (R : Viewer.Reading) : "{R}の、畳める行と、その下の行の番号の並び" := R.folds
reading_phrase vwTechKey (k : String) : "読み下し{k}の、対象テーブルと列の行の塊の名前" := techKey k
reading_phrase vwLineKey (k : String) (i : Nat) : "読み下し{k}の、行{i}の下の入れ子の塊の名前" := lineKey k i
reading_phrase vwContractsOf (r : Adapter.Json) : "検証結果{r}が頼る契約の名前の並び" := contractsOf r
reading_phrase vwCalleeText (x : Adapter.Json) : "外部の処理{x}の名前を示す文字" := calleeText x
reading_phrase vwCauseRow (x : Adapter.Json) : "原因{x}の行" := causeRow x
reading_phrase vwTextWith (h : Verify.Status.Headline) (l : List String) : "結論{h}に契約{l}を添えた文" := h.textWith l
reading_phrase vwHeadlineText (h : Verify.Status.Headline) : "結論{h}の文" := h.textJa
reading_phrase vwPlacesOf (P : Project) (x : Adapter.Json) : "{P}で、前提{x}が述べるテーブルとカラム" := placesOf P x
reading_phrase vwPremiseTitle (c : Ctx) (n : String) : "{c}で、前提{n}の題名を示す部分" := c.premiseTitle n
reading_phrase vwTextOf (x : Adapter.Json) : "前提{x}の名前" := textOf x

/-! ## Marks and keys -/

reading_phrase vwPicks (u : Ui) : "{u}の、読み下しごとに選んだ変数の記録" := u.picks
reading_phrase vwSticks (u : Ui) : "{u}の、命題ごとに選んだ部分の記録" := u.sticks
reading_phrase vwUiChanges (u : Ui) : "{u}の、原文の違いごとに最後に移った違いの位置の記録" := u.changes
reading_phrase vwPick (d : String) (n : Nat) : "読み下し{d}で、番号{n}の束縛の変数を選ぶ操作" := Act.pick d n
reading_phrase vwStick (g p : String) (a : Option Nat) : "{g}の表示で、場所{p}を選ぶ操作（別名：{a}）" := Act.stick g p a
reading_phrase vwHiddenLines (c : Ctx) (k : String) (r : Viewer.Reading) : "{c}で、{r}の、畳まれて見えない行の番号（名前：{k}）" := c.hiddenLines k r
reading_phrase vwOnClick (o : On) : "{o}の、選ばれたときの操作の並び" := o.click
reading_phrase vwWalkBy (l : Array Stop) (b : Bool) (i : Nat) (k : String) : "部分の並び{l}の位置{i}から、キー{k}を押して着く位置（上下のキーが行ごとに動くか：{b}）" := walkBy l b i k
reading_phrase vwStopLine (s : Stop) : "{s}のある行の番号" := s.line

/-! ## Opening, loading and what the browser keeps -/

reading_phrase vwRefresh (a : App) : "{a}で、読めるデータを読んで作り直した状態と、依頼の並びの組" := a.refresh
reading_phrase vwSettle (n : Nat) (a : App) : "{a}で、読めるデータを{n}回まで続けて読んだ状態と、まだ要るもの" := App.settle n a
reading_phrase vwAppView (a : App) : "{a}の、表示するものと素材" := a.view
reading_noun vwComing : "読み込み中の表示" := View.coming
reading_phrase vwAppStore (a : App) : "{a}の、届いたデータ" := a.store
reading_phrase vwAppAsked (a : App) : "{a}の、頼んだ部品の記録" := a.asked
reading_phrase vwWaiting (a : App) : "{a}のページのどこかに、読み込み中の表示がある" := a.Waiting
reading_noun vwStore : "届いたデータ" := Store
reading_phrase vwDue (s : Store) (p : String) : "{s}に、部品{p}がまだ届いていない" := s.Due p
reading_phrase vwStoreBytes (s : Store) : "{s}の、部品ごとの中身" := s.bytes
reading_phrase vwStoreFailed (s : Store) : "{s}の、読めない部品と理由" := s.failed
reading_phrase vwStoreProjects (s : Store) : "{s}の、読んだプロジェクト" := s.projects
reading_phrase vwUnread (p : String) : "部品{p}を読めない理由の文" := Store.unread p
reading_noun vwAgain : "続きを読むために、もう一度呼ぶ依頼" := Cmd.again
reading_phrase vwLoad (p : String) : "部品{p}を届ける依頼" := Cmd.load p
reading_phrase vwInto (p : Viewer.Path) (b : Bool) : "場所{p}の要素が見える所まで画面を動かす依頼（窓の中ほどに出すか：{b}）" := Cmd.into p b
reading_phrase vwFocus (p : Viewer.Path) : "キーボードを場所{p}の要素へ移す依頼" := Cmd.focus p
reading_noun vwNeed : "ページが待つデータ" := Need
reading_phrase vwWait (l : List Need) : "データ{l}を待つ所" := Node.wait l
reading_phrase vwFill (n : Node) (b : List (Need × String)) : "{n}の、読めないデータを待つ所に理由を書いたもの（理由：{b}）" := n.fill b
reading_phrase vwStart (l : List String) (h : String) (s : Adapter.Json) (w : Nat) (k : List (String × String)) :
  "ページを開いたという出来事（部品：{l}、アドレス：{h}、履歴の記録：{s}、窓の幅：{w}、覚えていたこと：{k}）" := Msg.start l h s w k
reading_phrase vwPartMsg (p : String) (b : ByteArray) : "部品{p}の中身{b}が届いたという出来事" := Msg.part p b
reading_phrase vwFailMsg (p : String) : "部品{p}を読めなかったという出来事" := Msg.fail p
reading_phrase vwKeptTrees (k : List (String × String)) : "覚えていた記録{k}の中の、プロジェクトごとの目的ツリーの開閉" := keptTrees k
reading_phrase vwFrame (a : App) : "{a}の、ページの外に出すもの" note "ページ全体の見た目の名前、横の一覧の幅、窓の題名の組。" := a.frame
reading_phrase vwProjectName (P : Project) : "{P}の名前" := projectName P
reading_phrase vwGoalSpot (g : String) : "目的ツリーの{g}の行" := Spot.goal g

/-! ## The rows of a source difference -/

reading_phrase vwSameRow (s : Bool) (a b : Array String) (r : Adapter.Json) : "変わっていない行{r}（左右に並べるか：{s}、比較対象の行：{a}、現在の行：{b}）" := sameRow s a b r
reading_phrase vwChangedRow (s : Bool) (a b : Array String) (r : Adapter.Json) (as : List Attr) : "変わった行{r}（左右に並べるか：{s}、比較対象の行：{a}、現在の行：{b}、属性：{as}）" := changedRow s a b r as
reading_phrase vwSameKey (k : String) (n : Nat) : "表{k}で、位置{n}から始まる、まとめた行の名前" := Viewer.sameKey k n
reading_phrase vwChangeId (k : String) (n : Nat) : "表{k}の、位置{n}の違いの目印" := changeId k n
reading_phrase vwOldSide (a : Array String) (r : Adapter.Json) : "行{r}の、比較対象の側の文（比較対象の行：{a}）" := oldSide a r
reading_phrase vwNewSide (b : Array String) (r : Adapter.Json) : "行{r}の、現在の側の文（現在の行：{b}）" := newSide b r
reading_phrase vwAttrId (s : String) : "目印{s}の属性" := Attr.id s
reading_phrase vwHides (n : Node) : "{n}が見えないようにされているかの印" := n.hides
reading_phrase vwIsHide (a : Attr) : "{a}が、見えないようにする属性かの印" := a.isHide

/-! ## Texts that are JSON -/

reading_phrase vwAnswerJson (a : App) (r : Answer) : "{a}での{r}が伝える内容の値" := Answer.json a r
reading_phrase vwAnswerEncode (a : App) (r : Answer) : "{a}での{r}を書いた文字" := Answer.encode a r
reading_phrase vwIsString (w : List Char) (s : String) : "文字の並び{w}は、文字列{s}を表す JSON である" := Adapter.JsonText.IsString w s
reading_phrase vwJsonText (j : Adapter.Json) (w : List Char) : "文字の並び{w}は、値{j}を表す JSON である" := Adapter.JsonText.Text j w
reading_phrase vwWhole (j : Adapter.Json) : "{j}の中の数は、どれも整数である" := Adapter.JsonText.Whole j
reading_phrase vwQuote (s : String) : "文字列{s}を JSON で書いた文字" := Adapter.Json.quote s

/-! ## Data and general operations -/

reading_noun vwPath : "要素の場所" note "画面の一番外から、何番目の子へ進むかを並べたもの。" := Viewer.Path
reading_noun vwH : "ページの部分の並び" := H
reading_phrase vwArrayT (α : Type) : "{α}の配列" := Array α
reading_phrase vwArraySize {α : Type} (xs : Array α) : "{xs}の長さ" := xs.size
reading_phrase vwArrayList {α : Type} (xs : Array α) : "{xs}に並ぶもの" := xs.toList
reading_phrase vwTextText (s : String) : "文字{s}のまま" := toString s
reading_phrase vwNatText (n : Nat) : "数{n}を書いた文字" := toString n
reading_phrase vwJoin (l : List String) : "文字の並び{l}をつないだもの" := String.join l
reading_phrase vwStartsWith (s t : String) : "{s}が{t}で始まるかの印" := s.startsWith t
reading_phrase vwLookup {α : Type} (l : List (String × α)) (k : String) : "記録{l}で名前{k}に対応する値" := l.lookup k
reading_phrase vwRange (n : Nat) : "0 から順に並べた{n}個の数" := List.range n
reading_phrase vwOptionAny {α : Type} (x : Option α) (f : α → Bool) : "{x}に値があり、それが条件{f}を満たすかの印" := x.any f
reading_phrase vwJGet (j : Adapter.Json) (k : String) : "{j}の項目{k}" note "無ければ、JSON の null。" := J.get j k
reading_phrase vwJText (j : Adapter.Json) : "{j}が文字ならその文字、違えば空の文字" := J.text j
reading_phrase vwJS (j : Adapter.Json) (k : String) : "{j}の項目{k}の文字" := J.s j k
reading_phrase vwJAts (j : Adapter.Json) (n : Nat) : "{j}の位置{n}の文字" := J.ats j n
reading_phrase vwJN (j : Adapter.Json) (k : String) : "{j}の項目{k}の数" := J.n j k
reading_phrase vwJStrs (j : Adapter.Json) : "{j}に並ぶ文字" := J.strs j
reading_phrase vwJList (j : Adapter.Json) : "{j}が配列ならその要素、違えば空の並び" := J.list j
reading_phrase vwJL (j : Adapter.Json) (k : String) : "{j}の、項目{k}の要素の並び" := J.l j k
reading_phrase vwJSome (j : Adapter.Json) : "{j}に中身があるかの印" note "null、false、空の文字などは、中身が無いとする。" := J.some? j
reading_phrase vwJHas (j : Adapter.Json) (k : String) : "{j}の、項目{k}の中身の有無の印" := J.has j k
reading_noun vwSignProved : "証明済みの印" := Sign.proved
reading_noun vwSignFormalized : "形式化済みの印" note "検証結果が無いときに、命題のある条件に付く。" := Sign.formalized
reading_phrase vwSignOther (s : String) : "この画面の知らない状況{s}の印" := Sign.other s
reading_phrase vwStateName (s : Verify.Status.State) : "証明の状況{s}をデータに書く名前" := s.name
reading_phrase vwRunKindName (k : Verify.Status.RunKind) : "実行の終わり方{k}をデータに書く名前" := k.name
reading_phrase vwCorrName (c : Verify.Saved.Correspondence) : "照合{c}をデータに書く名前" := c.name
reading_noun vwRunUnsupported : "対応範囲の外による終わり方" note "終了コード 4。" := Verify.Status.RunKind.unsupported
reading_noun vwRunUsage : "使い方の誤りによる終わり方" note "終了コード 2。" := Verify.Status.RunKind.usage
reading_noun vwRunUnknown : "知らない終了コードによる終わり方" := Verify.Status.RunKind.unknownExit
reading_phrase vwDrawn (a : App) : "{a}の画面は、印を付ける前のページに、選択などの印を付けたものである" := a.Drawn
reading_phrase vwSound (a : App) (r : App × Answer) :
  "{r}は、{a}の画面を新しい状態の画面に変え、印の付いた画面であることを保つ" := Sound a r

/-! ## The kinds of elements: their names in HTML and MathML -/

reading_noun vwTag_div : "div 要素" := Tag.div
reading_noun vwTag_span : "span 要素" := Tag.span
reading_noun vwTag_p : "p 要素" := Tag.p
reading_noun vwTag_a : "a 要素" := Tag.a
reading_noun vwTag_b : "b 要素" := Tag.b
reading_noun vwTag_button : "button 要素" := Tag.button
reading_noun vwTag_details : "details 要素" := Tag.details
reading_noun vwTag_summary : "summary 要素" := Tag.summary
reading_noun vwTag_h1 : "h1 要素" := Tag.h1
reading_noun vwTag_h2 : "h2 要素" := Tag.h2
reading_noun vwTag_h3 : "h3 要素" := Tag.h3
reading_noun vwTag_h4 : "h4 要素" := Tag.h4
reading_noun vwTag_h5 : "h5 要素" := Tag.h5
reading_noun vwTag_ul : "ul 要素" := Tag.ul
reading_noun vwTag_ol : "ol 要素" := Tag.ol
reading_noun vwTag_li : "li 要素" := Tag.li
reading_noun vwTag_dl : "dl 要素" := Tag.dl
reading_noun vwTag_dt : "dt 要素" := Tag.dt
reading_noun vwTag_dd : "dd 要素" := Tag.dd
reading_noun vwTag_pre : "pre 要素" := Tag.pre
reading_noun vwTag_code : "code 要素" := Tag.code
reading_noun vwTag_table : "table 要素" := Tag.table
reading_noun vwTag_caption : "caption 要素" := Tag.caption
reading_noun vwTag_tr : "tr 要素" := Tag.tr
reading_noun vwTag_th : "th 要素" := Tag.th
reading_noun vwTag_td : "td 要素" := Tag.td
reading_noun vwTag_section : "section 要素" := Tag.section
reading_noun vwTag_article : "article 要素" := Tag.article
reading_noun vwTag_nav : "nav 要素" := Tag.nav
reading_noun vwTag_aside : "aside 要素" := Tag.aside
reading_noun vwTag_main : "main 要素" := Tag.main
reading_noun vwTag_header : "header 要素" := Tag.header
reading_noun vwTag_br : "br 要素" := Tag.br
reading_noun vwTag_ins : "ins 要素" := Tag.ins
reading_noun vwTag_del : "del 要素" := Tag.del
reading_noun vwTag_math : "math 要素" := Tag.math
reading_noun vwTag_mrow : "mrow 要素" := Tag.mrow
reading_noun vwTag_mi : "mi 要素" := Tag.mi
reading_noun vwTag_mo : "mo 要素" := Tag.mo
reading_noun vwTag_mn : "mn 要素" := Tag.mn
reading_noun vwTag_mtext : "mtext 要素" := Tag.mtext
reading_noun vwTag_msub : "msub 要素" := Tag.msub

/-! ## Names of variables -/

reading_names Flowtract.Viewer.edge_key : right => "右向きの指定"
reading_names Flowtract.Viewer.edge_drag : moved => "移動の有無"
reading_names Flowtract.Viewer.side_limits : window => "窓の幅", panel => "説明の表示の有無"
reading_names Flowtract.Viewer.navigation_there : pg => "開いているページ"
reading_names Flowtract.Viewer.blocks_turn : keys => "開閉する塊の名前", first => "初めの開閉"
reading_names Flowtract.Viewer.heading_turns : key => "塊の名前", keep => "概要の塊の指定", always => "中身の常置の指定", sum => "見出し", cls => "見た目", as => "付け足す属性"
reading_names Flowtract.Viewer.all_open : chosen => "指した条件"
reading_names Flowtract.Viewer.reading_characters : ln => "読み下しの行"
reading_names Flowtract.Viewer.variable_marked : disp => "表示の種類", picked => "選んだ変数", mark => "語句の見た目の指定", cls => "見た目", more => "残りの属性"
reading_names Flowtract.Viewer.term_there : disp => "表示の種類", picked => "選んだ変数", mark => "語句の見た目の指定"
reading_names Flowtract.Viewer.same_place_marked : xs => "表示中の部分一覧"
reading_names Flowtract.Viewer.keys_step : stops => "止まれる部分の並び", byLine => "行単位の移動の指定"
reading_names Flowtract.Viewer.keys_inside : stops => "止まれる部分の並び", byLine => "行単位の移動の指定"
reading_names Flowtract.Viewer.escape_ends : plain => "単独のキーの指定"
reading_names Flowtract.Viewer.forms_there : rows => "違いの行", old => "比較対象の原文", new => "現在の原文"
reading_names Flowtract.Viewer.changes_there : rows => "違いの行", old => "比較対象の原文", new => "現在の原文", fwd => "順送りの指定"
/-! ## The rest of what the statements and definitions above name -/

reading_phrase vwAppReveal (a : App) : "{a}の、アドレスが指す目的ツリーの項目" := a.reveal
reading_phrase vwAppFresh (a : App) : "{a}で、新しいアドレスのページをまだ出していないかの印" := a.fresh
reading_phrase vwAppTold (a : App) : "{a}で、用語の説明を先頭から見せ終えたかの印" := a.told
reading_phrase vwAppNames (a : App) : "{a}で、宣言の名前の一覧を作ってよいかの印" := a.names
reading_phrase vwAppYs (a : App) : "{a}の、プロジェクトごとの概要の縦の位置の記録" := a.ys
reading_phrase vwLeave (s : Store) (i : String) : "{s}から、プロジェクト{i}のものだけを残したデータ" := s.leave i
reading_phrase vwKnownOf (s : Store) (i : String) : "{s}の、プロジェクト{i}で読んだ定義" := s.knownOf i
reading_phrase vwKnownNames (k : Known) : "{k}の、宣言の名前の一覧" := k.names
reading_phrase vwAimOf (r : Route) (ys : List (String × Nat)) : "{r}のページで最初に見せる場所（概要の位置の記録：{ys}）" := aimOf r ys
reading_phrase vwPatchEncode (s : String) (p : Patch) : "{s}の後ろに{p}を書いた文字" := Patch.encode s p
reading_phrase vwAnswerRest (r : Answer) (c : String) (w : Nat) (t : String) : "{r}の、差し替え以外の内容の値（全体の見た目：{c}、一覧の幅：{w}、題名：{t}）" := r.rest c w t
reading_noun vwHNot : "証明できていない条件があるという文" := Verify.Status.Headline.notProved
reading_noun vwHCounter : "反例があるという文" := Verify.Status.Headline.counterexample
reading_noun vwHNothing : "形式化された条件が一つも無いという文" := Verify.Status.Headline.nothingFormalized
reading_noun vwIsHideF : "見えなくする属性かの判定" := Attr.isHide
reading_noun vwClose : "用語の説明を閉じる操作" := Act.close
reading_noun vwSpot : "概要の読み始め" := Spot
reading_noun vwSilent : "読み上げの対象から外す属性" := Attr.silent
reading_noun vwHide : "見えなくする属性" := Attr.hide
reading_phrase vwJAt (j : Adapter.Json) (n : Nat) : "{j}の位置{n}の要素" note "無ければ、JSON の null。" := J.at' j n
reading_phrase vwJNull (j : Adapter.Json) (k : String) : "{j}の項目{k}が無いか null かの印" := J.null? j k
reading_phrase vwNodeEl (t : Tag) (as : List Attr) (o : On) (ks : List Node) : "中身が{ks}である{t}の要素（属性：{as}、答え方：{o}）" := Node.el t as o ks
reading_phrase vwNodeText (s : String) : "文字{s}だけの部分" := Node.text s
reading_phrase vwNodeKids (n : Node) : "{n}の中身の並び" := n.kids
reading_phrase vwEl (t : Tag) (ks : H) (c : String) (as : List Attr) (o : On) : "見た目{c}の、中身が{ks}である{t}の要素（属性：{as}、答え方：{o}）" := el t ks c as o
reading_phrase vwOnStop (o : On) : "{o}が、囲む要素に出来事を渡さないかの印" := o.stop
reading_phrase vwOnOwn (o : On) : "{o}が、ブラウザーにアドレスを開かせないかの印" := o.own
reading_phrase vwOnBlock (o : On) : "{o}の、開閉する塊の名前と概要の塊かの印" := o.block
reading_phrase vwOnWalk (o : On) : "{o}の、矢印キーで動く表示の名前と上下で行を移るかの印" := o.walk
reading_phrase vwOnGroup (o : On) : "{o}の、一緒に印を付ける組の名前" := o.group
reading_phrase vwOnSpan (o : On) : "{o}の、見ている間に印を付ける行の番号" := o.span
reading_phrase vwRUp (n : RNode) : "{n}の、一つ上の部分の番号" := n.up
reading_phrase vwRKind (n : RNode) : "{n}の種類" := n.kind
reading_phrase vwRPlace (n : RNode) : "{n}の、命題の中の場所" := n.place
reading_phrase vwRRef (n : RNode) : "{n}が指すもの" := n.ref
reading_phrase vwCtxUi (c : Ctx) : "{c}の、読む人の設定" := c.ui
reading_phrase vwUiLook (u : Ui) : "{u}の、いま見ている部分の記録" := u.look
reading_phrase vwUiWalks (u : Ui) : "{u}の、キーで止まっている部分の記録" := u.walks
reading_phrase vwFindSome {α β : Type} (f : α → Option β) (l : List α) : "{l}に{f}を先頭から使い、最初に得られた値" note "どれからも得られなければ値なし。" := l.findSome? f
reading_phrase vwToArray {α : Type} (l : List α) : "{l}を配列にしたもの" := l.toArray
reading_phrase vwPush (s : String) (c : Char) : "{s}の後ろに文字{c}を足したもの" := s.push c
reading_phrase vwChars (s : String) : "{s}の文字の並び" := s.toList
reading_phrase vwMapHas {α : Type} (m : Std.HashMap String α) (k : String) : "{m}に名前{k}の値があるかの印" := m.contains k
reading_phrase vwMapPut {α : Type} (m : Std.HashMap String α) (k : String) (v : α) : "{m}の名前{k}の値を{v}にしたもの" := m.insert k v
reading_noun vwOnNone : "出来事に答えない指定" := ({} : On)
reading_noun vwRNone : "何も表さない部分" := ({ up := none, kind := "", place := "", ref := .null } : RNode)
reading_phrase vwNeedLookup (n : Need) (l : List (Need × String)) : "{l}で{n}に対応する理由" note "無ければ値なし。" := l.lookup n

reading_names Flowtract.Viewer.moving_keeps : hash => "アドレスの文字", state => "履歴の記録"
reading_names Flowtract.Viewer.back_restores : hash => "アドレスの文字", os => "塊の開閉の記録", state => "履歴の記録"
reading_names Flowtract.Viewer.address_leads : hash => "アドレスの文字", id => "プロジェクトの識別子", name => "要件の識別子", state => "履歴の記録"
reading_names Flowtract.Viewer.stick_turns : g => "命題名", p => "部分の場所", al => "選んだ別名"
reading_names Flowtract.Viewer.changes_marked : split => "左右表示の指定", a => "比較対象の行", b => "現在の行", r => "違いの行", «as» => "付け足す属性"
reading_names Flowtract.Viewer.rows_whole : rows => "違いの行一覧", old => "比較対象の原文", new => "現在の原文", r => "違いの行", «as» => "付け足す属性", s => "畳んだ先頭の番号", n => "畳んだ行数", k => "表の名前"
reading_names Flowtract.Viewer.change_reached : br => "失敗理由の一覧", rows => "違いの行一覧", old => "比較対象の原文", new => "現在の原文", count => "違いの数", fwd => "順送りの指定", k => "表の名前"
reading_names Flowtract.Viewer.parts_taken : path => "部品の名前", bytes => "部品の中身"
reading_names Flowtract.Viewer.requirements_numbered : id => "プロジェクトの識別子", cat => "目録", readings => "読み下しの部品", results => "結果の部品", diff => "差分の部品"
reading_names Flowtract.Viewer.states_present : id => "プロジェクトの識別子", cat => "目録", readings => "読み下しの部品", results => "結果の部品", diff => "差分の部品", k => "要件の索引名", s => "要件の状況", t => "検証対象の状況"
reading_names Flowtract.Viewer.condition_named : chosen => "指した条件", x => "条件のデータ"
reading_names Flowtract.Viewer.conditions_there : chosen => "指した条件", x => "条件のデータ", n => "条件の部分"
reading_names Flowtract.Viewer.contracts_said : chosen => "指した条件", n => "契約の名前", p => "命題の結果", x => "契約の注意書き"
reading_names Flowtract.Viewer.own_title : chosen => "指した条件", ks => "見出しの中身", y => "題名の一部"
reading_names Flowtract.Viewer.early_said : sr => "検証結果", v => "条件の文"
reading_names Flowtract.Viewer.also_said : sr => "検証結果", v => "条件の文"
reading_names Flowtract.Viewer.cause_said : ct => "反例の内容", early => "早い評価の指定", cause => "原因の記録"
reading_names Flowtract.Viewer.broken_key_said : ct => "反例の内容", early => "早い評価の指定", cause => "原因の記録"
reading_names Flowtract.Viewer.confirmed_heading : ct => "反例の内容", early => "早い評価の指定", cause => "原因の記録"
reading_names Flowtract.Viewer.violated_condition : chosen => "指した条件", x => "条件のデータ", dg => "宣言識別子", s => "命題項目", d => "宣言のデータ", p => "命題記録", st => "状況記録", e => "命題の結果", y => "反例のデータ", m => "反例の番号", n => "反例の表示"
reading_names Flowtract.Viewer.contracts_declared : list => "契約の一覧", x => "宣言した契約", t => "検証対象の項目"
reading_names Flowtract.Viewer.contract_change_said : x => "違いのある契約"
reading_names Flowtract.Viewer.unconfirmed_said : sr => "検証結果", v => "条件の文"
reading_names Flowtract.Viewer.marked_there : sr => "検証結果", v => "条件の文", cause => "原因の記録", t => "入力テーブルのデータ", p => "位置つきの行", T => "テーブルの表"
reading_names Flowtract.Viewer.past_condition : chosen => "指した条件", ts => "検証対象の状況", rec => "要件の記録", x => "反例のデータ", m => "反例の番号", sr => "検証結果", n => "反例の表示"
reading_names Flowtract.Viewer.premise_warned : s => "変更の種類"
reading_names Flowtract.Viewer.premises_counted : key => "要件の鍵", y => "任意の要件の項目", ch => "変更の記録", im => "影響の記録", z => "違いのある宣言", s => "変更の種類", x => "要件の項目", related => "前提の変わった要件"
reading_names Flowtract.Viewer.rows_said : facts => "事実の一覧", name => "検証対象の名前", title => "検証対象の題名", ts => "検証対象の状況", ids => "命題の識別子一覧", q => "命題の結果", e => "証明の記録", sr => "検証結果"
reading_names Flowtract.Viewer.normal_said : chosen => "指した条件", ts => "検証対象の状況", x => "正常実行の注意書き"
reading_names Flowtract.Viewer.unproved_why : name => "命題名", st => "状況記録"
reading_names Flowtract.Viewer.reasons_a_step_away : chosen => "指した条件"
reading_names Flowtract.Viewer.propositions_open : chosen => "指した条件", keys => "開く塊の名前", dg => "宣言識別子"
reading_names Flowtract.Viewer.hidden_opens : ln => "読み下しの行"
reading_names Flowtract.Viewer.proposition_state : chosen => "指した条件", dg => "宣言識別子", x => "条件のデータ", s => "命題項目", st => "状況記録", d => "宣言のデータ"
reading_names Flowtract.Viewer.proposition_there : chosen => "指した条件", dg => "宣言識別子", x => "条件のデータ", s => "命題項目"
reading_names Flowtract.Viewer.rows_there : cols => "カラムの一覧", types => "型の一覧", rows => "表の行一覧", m => "強調行の番号", r => "表の行", v => "表示する値"
reading_names Flowtract.Viewer.address_shows : cond => "指した条件", name => "宣言の名前", s => "読み始め"
reading_names Flowtract.Viewer.never_unconditional : cs => "契約の一覧"
reading_names Flowtract.Viewer.states_own : cs => "条件の状況"
reading_names Flowtract.Viewer.requirement_counts : gid => "目的ツリーの項目"
reading_names Flowtract.Viewer.tree_condition : gid => "目的ツリーの項目", x => "条件のデータ", s => "条件の状況"
reading_names Flowtract.Viewer.reload_keeps : hash => "アドレスの文字", kept => "覚えていた記録", parts => "部品の名前一覧", window => "窓の幅", state => "履歴の記録", id => "プロジェクトの識別子", g => "目的ツリーの項目"
reading_names Flowtract.Viewer.keys_lead : stops => "止まれる部分の並び", line => "行番号の関数"
reading_names Flowtract.Viewer.variable_there : ln => "読み下しの行", s => "行の断片", v => "変数の番号", x => "変数の説明", cls => "見た目"
reading_names Flowtract.Viewer.counterexample_there : name => "宣言の名前", st => "状況記録", d => "宣言のデータ", p => "命題項目", e => "命題の結果", x => "反例のデータ"
reading_names Flowtract.Viewer.headline_there : name => "検証対象の名前", title => "検証対象の題名", ts => "検証対象の状況"
reading_names Flowtract.Viewer.reason_said : ns => "待つデータの一覧", b => "失敗理由の一覧", why => "失敗理由"
reading_names Flowtract.Viewer.use_said : name => "前提の名前", shared => "共通の指定", u => "使われ方の記録", k => "塊の名前"
reading_names Flowtract.Viewer.assumed_said : answers => "仮定した答えの全部", v => "条件の文", sr => "検証結果", x => "反例のデータ", a => "仮定した答え", k => "塊の名前", n => "表示の部分"
reading_names Flowtract.Viewer.counterexample_input : v => "条件の文", sr => "検証結果", x => "反例のデータ", t => "入力テーブルのデータ", k => "塊の名前", rows => "行の表"
reading_names Flowtract.Viewer.premise_there : sr => "検証結果", p => "前提のデータ"
reading_names Flowtract.Viewer.unused_apart : sr => "検証結果", p => "前提のデータ"
reading_names Flowtract.Viewer.shown_as_present : ts => "検証対象の状況"
reading_names Flowtract.Viewer.reasons_there : chosen => "指した条件", x => "条件のデータ", s => "説明の区分"
reading_names Flowtract.Viewer.projects_there : list => "プロジェクトの並び", p => "プロジェクトの項目"
reading_names Flowtract.Viewer.tree_children : g => "目的ツリーの項目", x => "下の項目"
reading_names Flowtract.Viewer.goal_counts : g => "目的ツリーの項目"
reading_names Flowtract.Viewer.removed_there : x => "削除された要件", n => "要件の一覧", line => "要件の行"
reading_names Flowtract.Viewer.contract_sign : x => "状況の記録", o => "印の対象"
reading_names Flowtract.Viewer.operand_said : v => "条件の文", k => "塊の名前", x => "反例のデータ", sr => "検証結果", i => "番号", a => "原因の記録", o => "オペランドの記録", n => "原因の部分", ks => "文の中身"
reading_names Flowtract.Viewer.contract_headline : ts => "検証対象の状況", s => "結論の印"
reading_names Flowtract.Viewer.contract_counts : b => "件数のデータ", n => "無条件の印の件数"
reading_names Flowtract.Viewer.contracts_carried : target => "検証対象の名前", n => "正常実行の結果", uses => "前提の分類の求め方", x => "要件のデータ", c => "条件のデータ", p => "命題の行"
reading_names Flowtract.Viewer.requirement_state : s => "要件の状況"

end Flowtract.Words
