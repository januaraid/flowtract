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
reading_phrase vwKeep (k : String) (b : Bool) : "概要の塊{k}を開閉する操作（開くか：{b}）" := Act.keep k b
reading_phrase vwLevelAct (l : Level) : "目的ツリーを段{l}まで開く操作" := Act.level l
reading_phrase vwTermAct (t : Viewer.Term) : "{t}の説明を開く操作" := Act.term t
reading_noun vwBack : "前の説明に戻る操作" := Act.back
reading_noun vwDrawer : "狭い画面で一覧を開閉する操作" := Act.drawer
reading_noun vwShut : "狭い画面で一覧を閉じる操作" := Act.shut
reading_phrase vwSides (b : Bool) : "原文の並べ方を選ぶ操作（左右に並べるか：{b}）" := Act.sides b
reading_phrase vwChange (k : String) (n : Nat) (b : Bool) : "{n}か所の違いを持つ表{k}で隣の違いへ移る操作（次へか：{b}）" := Act.change k n b
reading_noun vwLevel : "目的ツリーの段" := Level
reading_noun vwTermT : "説明を開ける語句" := Viewer.Term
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
reading_noun vwCtx : "ページを作る内容" note "読む人の設定、プロジェクトの一覧、開いているプロジェクト、読み込んだ定義。" := Ctx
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
reading_noun vwTag : "要素の種類" := Tag
reading_phrase vwTagName (t : Tag) : "{t}の名前" := t.name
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
reading_phrase vwProjectIdF (P : Project) : "{P}の名前" := P.id
reading_phrase vwProjectCat (P : Project) : "{P}のカタログのデータ" := P.cat
reading_phrase vwProjectReqs (P : Project) : "{P}の要件の並び" := P.reqs
reading_phrase vwProjectDelta (P : Project) : "{P}の比較対象との差分" := P.delta
reading_noun vwReq : "カタログの要件" := Req
reading_phrase vwReqN (r : Req) : "{r}の並び順の番号" := r.n
reading_phrase vwReqItem (r : Req) : "{r}のデータ" := r.item
reading_phrase vwParts (r : Req) : "{r}の条件の並び" := parts r
reading_noun vwMany : "条件を畳んで並べ始める数" note "条件がこの数より多い要件では、条件を閉じて並べる。3。" := MANY
reading_phrase vwCondKey (n : Nat) : "位置{n}の条件の塊の名前" := condKey n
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
reading_phrase vwReqsPage (P : Project) : "{P}の要件一覧のページの内容" := reqsPage P
reading_phrase vwUnformalized (P : Project) : "{P}の、命題の無い条件の並び" := unformalized P
reading_phrase vwUnformalizedView (c : Ctx) (l : List (Req × Nat × Adapter.Json)) : "{c}で、命題の無い条件{l}を並べた欄" := c.unformalizedView l
reading_phrase vwPremiseRows (c : Ctx) : "{c}の、外部で確認する前提の行と使われていない前提の行の組" := c.premiseRows
reading_phrase vwPremiseTable (l : List PremiseRow) : "前提の行{l}の表" := premiseTable l
reading_phrase vwDiffTable (c : Ctx) (k : String) (l : List Adapter.Json) (a b : String) : "{c}で作った、原文の違い{l}の表（名前：{k}、比較対象の見出し：{a}、現在の見出し：{b}）" := c.diffTable k l a b
reading_phrase vwChangeStarts (l : List Adapter.Json) : "違いの行{l}の、違いが始まる位置の並び" := changeStarts l
reading_phrase vwNextChange (n : Nat) (i : Option Nat) (b : Bool) : "{n}か所の違いのうち、位置{i}の隣の違いの位置（次へか：{b}）" := nextChange n i b

/-! ## States -/

reading_noun vwSign : "証明の状況の印" := Sign
reading_phrase vwSignNamed (s : String) : "名前{s}の状況の印" := Sign.of s
reading_phrase vwSignState (s : Verify.Status.State) : "{s}の印" := Sign.state s
reading_phrase vwSignWord (s : Sign) : "{s}の言葉" := s.word
reading_phrase vwSignGlyph (s : Sign) : "{s}の形" := s.glyph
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
reading_noun vwSpotted : "場所を持つ部分" := Spotted
reading_phrase vwSpottedDisp (s : Spotted) : "{s}を載せている表示の種類" := s.disp
reading_phrase vwSpottedPlace (s : Spotted) : "{s}の場所" note "命題の中の位置を表す文字。「=」で始まるものは、行の上の、式に無い部分を指す。" := s.place
reading_phrase vwSpottedWithin (s : Spotted) : "{s}を囲む別名の場所" := s.within
reading_phrase vwMarked (l : List Spotted) (p : String) (n : Option Nat) (d : Disp) (q : String) (a : Option String) :
  "場所{p}を選んだとき、部分{l}のうち、{d}の場所{q}に印が付くかの印（選んだ別名：{n}、囲む別名：{a}）" := marked l p n d q a
reading_noun vwStop : "キーで止まれる部分" := Stop
reading_noun vwKey : "動くためのキー" := Key
reading_noun vwKeyRight : "右の矢印キー" := Key.right
reading_noun vwKeyLeft : "左の矢印キー" := Key.left
reading_phrase vwWalk (l : Array Stop) (b : Bool) (i : Nat) (k : Key) : "部分の並び{l}の位置{i}から{k}で着く位置（上下のキーが行ごとに動くか：{b}）" := walkTo l b i k

end Flowtract.Words
