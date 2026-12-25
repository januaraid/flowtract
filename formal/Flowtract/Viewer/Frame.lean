import Flowtract.Viewer.Reference
import Flowtract.Viewer.Toc

/-!
# Flowtract.Viewer.Frame — the whole screen: head, navigation, the page of the address, the explanation of a term
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

/-! ## The width of the navigation -/

namespace Side
def least : Nat := 200
def most : Nat := 640
def usual : Nat := 280
def step : Nat := 16
/-- The most the navigation may take of this window: two fifths, less beside the explanation of a term. -/
def limit (window : Nat) (panel : Bool) : Nat :=
  max least (min most (window * (if panel && window ≥ 1180 then 3 else 4) / 10))
/-- A width within the limits. -/
def clamp (w : Int) (window : Nat) (panel : Bool) : Nat := max least (min (limit window panel) w.toNat)
end Side

def Ui.limit (u : Ui) : Nat := Side.limit u.window (!u.panel.isEmpty)
/-- The width the navigation has on the screen: a width chosen in a wider window is there again when the window is wide. -/
def Ui.width (u : Ui) : Nat := max Side.least (min u.limit u.side)

/-- The edge of the navigation, moved with the pointer or with the arrow keys. -/
def edge (u : Ui) : Node :=
  .el .div ((if u.drag.isSome then [.cls "on" false false] else []) ++ [.id "grip", .role "separator", .tab true, .vertical, .controls "side", .label "横の一覧の幅",
    .least Side.least, .most u.limit, .now u.width, .title "ドラッグか、左右の矢印キーで、一覧の幅を変える"]) { edge := true } []

/-! ## The navigation -/

/-- The main pages of a project, and a requirement. -/
inductive Tab where
  | overview | reqs | diff | words | req (n : Nat) | none
  deriving DecidableEq, Repr

/-- A link of the navigation: on a narrow screen it also closes the drawer. -/
def navLink (r : Route) (kids : H) (cls : String := "") : Node :=
  .el .a (if cls = "" then [.href r] else [.cls cls false false, .href r]) { click := [.shut] } kids

def projectLinks (list : List Json) : Node :=
  el .div (list.map fun p => navLink (.project (J.s p "id") (.overview .top)) [if J.has p "title" then J.s p "title" else J.s p "id"]) "sn"

/-- A requirement in the navigation: its identifier, its title, its state, its difference. -/
def sideReq (P : Project) (here : Tab) (r : Req) : Node :=
  let it := r.item
  let m := P.mark? it
  el .li [navLink (.project P.id (.req r.n Option.none)) ([el .span [if isCommon it then "共通" else J.s it "id"] "rid",
      el .span (if J.has it "title" then tx (J.s it "title") else ["（題名なし）"]) "rt"]
    ++ (match P.reqStatus[stKey it]? with | some s => [stIcon (signOf s) (ofReq it)] | Option.none => staleMark P it)
    ++ (match m.bind diffGlyph with | some g => [el .span [g] "dm" [.title (diffWord (m.getD ""))]] | Option.none => []))
    (if here == .req r.n then "cur" else "")]

/-- What the signs beside the requirements mean: those that stand there, once, below the list. -/
def sideLegend (P : Project) : H :=
  let rs := P.reqs.toList
  let states := (rs.filterMap fun r => P.reqStatus[stKey r.item]?.map signOf).eraseDups
  let stale := rs.any fun r => !P.reqStatus.contains (stKey r.item) && !(staleMark P r.item).isEmpty
  let marks := rs.filterMap fun r => P.mark? r.item
  let old : List H := if stale then [["⚠ 検証結果が現在の対象と一致しない"]] else []
  let xs : List H := states.map (fun s => [icon s, tn (" " ++ s.word)]) ++ old
    ++ ["added", "removed", "changed", "affected", "unconfirmed"].filterMap fun m =>
      if marks.contains m then (diffGlyph m).map fun g => [el .span [g] "dm", tn (" " ++ if m == "changed" then "保証に関わる変更" else diffWord m)] else Option.none
  when (!xs.isEmpty) [el .div (xs.map (el .div ·)) "slegend"]

def sideOf (P : Project) (here : Tab) : H :=
  let item (t : Tab) (p : Page) (w : String) (n : H := []) : Node := navLink (.project P.id p) (tn w :: n) (if here == t then "on" else "")
  let targets := (P.reqs.toList.map fun r => J.s r.item "target").eraseDups
  [el .div ([item .overview (.overview .top) (if (J.l P.cat "goals").isEmpty then "概要" else "概要と目的ツリー"),
      item .reqs .reqs "要件一覧" [el .span [toString P.reqs.size] "n"]]
    ++ when P.delta.isSome [item .diff .diff "比較対象との差分"] ++ [item .words .words "リファレンス"]) "sn"]
  ++ targets.flatMap (fun t =>
    let title := J.s (targetOf P t) "title"
    when (t != "" || targets.length > 1) [el .h4 [tn (if t = "" then "対象を持たない要件" else if title = "" then t else title)]]
    ++ [el .ul ((P.reqs.toList.filter fun r => J.s r.item "target" == t).map (sideReq P here)) "rq"])
  ++ sideLegend P

/-! ## The page of an address -/

def nowhere : Node := warn ["このアドレスに当たるページは無い。"]

/-- The page of an address in a project, and its place in the navigation. -/
def Ctx.content (c : Ctx) (pg : Page) : Tab × Node :=
  let P := c.P
  match pg with
  | .overview _ => (.overview, c.projectPage)
  | .reqs => (.reqs, reqsPage P (c.kept ONLY))
  | .req n cond => match P.reqs[n]? with
    | some r => (.req n, c.reqPage r cond)
    | none => (.none, nowhere)
  | .named id cond => match P.reqs.toList.filter fun r => J.s r.item "id" == id with
    | [] => (.none, nowhere)
    | [r] => (.req r.n, c.reqPage r cond)
    | rs => (.none, el .article [el .h1 [.text id], el .p ["この識別子の要件は複数ある（検証対象が違う）。"],
        el .ul (rs.map fun r => el .li [link (.project P.id (.req r.n none))
          [tn ((if J.has r.item "target" then J.s r.item "target" else "対象なし") ++ " — " ++ J.s r.item "title")]])])
  | .change n => match P.reqs[n]?, P.delta with
    | some r, some D => (.req n, reqDiffPage c D r)
    | some r, none => (.req n, c.reqPage r none)
    | none, _ => (.none, nowhere)
  | .diff => match P.delta with
    | some D => (.diff, diffPage c D)
    | none => (.none, nowhere)
  | .words | .symbols | .modules => (.words, c.refPage pg)
  | .decl name => (.words, c.declPage name)
  | .unknown => (.none, nowhere)

/-! ## The explanation of a term -/

/-- Beside the text on a wide screen, at the bottom on a narrow one (the style decides which). -/
def Ctx.panel (c : Ctx) : Node :=
  let stack := c.ui.panel
  let body : H × H := match stack with
    | [] => ([], [])
    | (_, t) :: _ => match c.termView "t" t with
      | .ok v => v
      | .error needs => (["…"], [.wait needs])
  el .aside [el .div [button [.back] ["← 戻る"] "pbtn" (.label "前の項目に戻る" :: if stack.length < 2 then [.hide] else []),
      el .h2 body.1 "" [.tab false], button [.close] ["閉じる"] "pbtn" [.label "閉じる（Escape）"]] "phead",
    .el .div [.cls "pbody" false false] { group := some "panel" } body.2] ""
    (.id "panel" :: (if stack.isEmpty then [.hide] else []) ++ [.label "用語の説明"])

/-! ## The screen -/

/-- What the screen shows of the address: a page, or that its data is still coming, or why it cannot be read. -/
inductive View where
  | list
  | nowhere
  | coming
  | broken (why : String)
  | page (p : Page)

def projectName (P : Project) : String := let t := J.s (J.get P.cat "project") "title"; if t = "" then P.id else t

/-- The head, the navigation with its edge, a page and the explanation of a term. `inside`: a page of a project. -/
def Ctx.around (c : Ctx) (inside : Bool) (tab : Tab) (main : Node) : Node :=
  el .div [el .header [button [.drawer] ["☰ 一覧"] "menu" [.expanded c.ui.drawer, .controls "side"],
      button [.fold] ["☰ 一覧"] "foldside" [.expanded (!c.ui.folded), .controls "side", .title (if c.ui.folded then "横の一覧を開く" else "横の一覧を畳む")],
      link .home ["Flowtract"] "brand",
      el .span (when inside (el .b [tn (projectName c.P)] :: when (c.list.length > 1) [link .home ["プロジェクト一覧"] "other"])) "proj",
      el .span [] "sp", button [.term .help] ["このページについて"] "help"] "top",
    el .div [el .nav (if inside then sideOf c.P tab else [projectLinks c.list]) "" [.id "side", .label "ナビゲーション"],
      edge c.ui, el .main [c.toc main, main] "" [.id "main", .tab false], c.panel] "body"] "" [.id "app"]

def Ctx.screen (c : Ctx) : View → Node
  | .list => c.around false .none (homePage c.list)
  | .nowhere => c.around false .none Viewer.nowhere
  | .coming => c.around false .none (el .p ["読み込み中…"] "meta wait")
  | .broken why => c.around false .none (warn [.text why])
  | .page p => let (tab, main) := c.content p; c.around true tab main

end Flowtract.Viewer
