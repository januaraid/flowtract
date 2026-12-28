import Flowtract.Viewer.Contents

/-!
# Flowtract.Viewer.Screen — what the conditions of the catalog page say, about the functions the module runs

Every theorem here is about `update`, the function the module answers every event of the browser with, or about the pages it
makes. What the browser does with an answer — applying the patch, styles, focus, scrolling, its history — is not in here.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

/-! ## The state after an event -/

/-- Making the page of a state changes nothing the reader chose, but the branches that open for an address. -/
theorem settleProject_ui (a : App) : ∃ ks, a.settleProject.ui = { a.ui with keeps := ks } := by
  unfold App.settleProject; dsimp only
  repeat' split
  all_goals first | exact ⟨_, rfl⟩ | (cases a.reveal <;> exact ⟨_, rfl⟩)

theorem settle_ui : ∀ (n : Nat) (a : App), ∃ ks, (App.settle n a).1.ui = { a.ui with keeps := ks }
  | 0, a => settleProject_ui a
  | n + 1, a => by
    obtain ⟨ks, h⟩ := settleProject_ui a
    unfold App.settle; simp only; split
    · obtain ⟨ks', h'⟩ := settle_ui n { a.settleProject with store := a.settleProject.seek.store }
      exact ⟨ks', by rw [h']; simp only [h]⟩
    · exact ⟨ks, h⟩

theorem answer_ui (a : App) (st : Stir) (cmds : List Cmd) (pr : Bool) (h : Option Path) :
    ∃ ks, (a.answer st cmds pr h).1.ui = { a.ui with keeps := ks } := by
  cases st
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact settle_ui 64 a

/-! ## The page in the browser is the page of the state -/

/-- 題名: 画面に出ているページに差し替えの指示を当てると、どの出来事のあとでも、その状態から作ったページになる

意味: 画面は、出来事のたびに、変わった所だけの差し替えの指示で書き換わる。その指示を正しく当てれば、画面は、新しい状態から Lean が作った
ページと同じ形になる。前の画面の内容が残ることも、一部だけが古いままになることもない。

変数:
* `a` — 出来事の前のページの状態
* `m` — ブラウザーから届いた出来事。例: 要素が選ばれた -/
theorem screen_follows (a : App) (m : Msg) :
    (update a m).2.patch.apply a.shown.shown = (update a m).1.shown.shown := (update_sound a m).1

/-- 題名: ページを開いてからのどの状態でも、画面には、いまのアドレスといまのデータから作った操作・リンク・印・文字のすべてがある

意味: データの部品が届いたあとや、別のアドレスへ移ったあとに、画面が前のままになることはない。画面に載るはずのものが、差し替えや印付けや、
読めないデータの置き換えで落ちることもない。

変数:
* `a` — ページの状態。開いてから、どんな出来事の並びのあとでもよい
* `c` — その状態の内容 -/
theorem screen_whole (a : App) (h : Running a) : ∃ c, a.Screen c a.view.1 := running_screen a h

/-- 題名: 画面に出ている操作は、どれも選ぶことができ、選ぶとその操作が行われる

変数:
* `n` — ページ
* `x` — そのページに出ている操作。例: 用語の説明を開く -/
theorem operation_runs (n : Node) (x : Act) (h : Offers n x) : ∃ p, x ∈ (choice (hits n p)).acts := offered_runs n x h

/-- 題名: ページに現れる要素の種類に、コードを実行するもの、外から読み込むもの、送信するものは無い

変数:
* `t` — ページの要素の種類。例: 段落 -/
theorem no_active_element (t : Tag) :
    t.name ∉ ["script", "style", "iframe", "object", "embed", "img", "link", "form", "input", "meta", "base"] := tag_safe t

/-- 題名: ページの要素が持つ属性の名前は決まった一覧の中にあり、リンク先はどれもこのページの中を指す

意味: 一覧に、コードを実行する属性（onclick など）や、外から読み込む属性（src など）は無い。リンク先の文字は、いつも「#/」で始まる。

変数:
* `a` — 要素の属性
* `t` — リンク先の「#/」に続く文字 -/
theorem links_inside (a : Attr) : a.pair.1 ∈ ATTRIBUTES ∧ (a.pair.1 = "href" → ∃ t, a.pair.2 = "#/" ++ t) := attr_safe a

/-! ## The width of the navigation -/

/-- 題名: どの画面にも、横の一覧の幅を変える境目がある

変数:
* `a` — ページの状態
* `e` — 境目の要素 -/
theorem edge_there (a : App) (h : Running a) : ∃ e, Has a.shown e ∧ e.on.edge = true := by
  obtain ⟨c, hs⟩ := running_screen a h
  obtain ⟨y, hy, he, _⟩ := hs.parts _ (screen_edge c _)
  exact ⟨y, hy, by rw [he]; simp [edge, Node.on]⟩

/-- 題名: 境目で左右の矢印キーを押すと、一覧の幅が 1 段ずつ、限度の中で変わる

変数:
* `a` — ページの状態
* `p` — 境目の場所
* `right` — 右の矢印キーか -/
theorem edge_key (a : App) (p : Path) (right : Bool) (h : (hits a.base p).any (·.node.on.edge) = true) :
    (a.press p (if right then "ArrowRight" else "ArrowLeft") true).1.ui.side =
      Side.clamp (a.ui.width + if right then (Side.step : Int) else -Side.step) a.ui.window (!a.ui.panel.isEmpty) := by
  cases right
  all_goals
    unfold App.press; simp [h]
    obtain ⟨ks, hk⟩ := answer_ui (a.setSide _) .page [(a.setSide _).sideCmd] true none
    rw [hk]; rfl

/-- 題名: 境目をつかんで動かすと、一覧の幅は、つかんだときの幅から動かした分だけ、限度の中で変わる

変数:
* `a` — ページの状態
* `x0` — つかんだときの横の位置
* `w` — つかんだときの幅
* `x` — いまの横の位置 -/
theorem edge_drag (a : App) (x0 : Int) (w : Nat) (moved : Bool) (x : Int) (h : a.ui.drag = some (x0, w, moved)) (hx : x ≠ x0) :
    (update a (.move x)).1.ui.side = Side.clamp (w + x - x0) a.ui.window (!a.ui.panel.isEmpty) := by
  simp only [update, h]
  have : (moved || x != x0) = true := by simp [hx]
  simp only [this, ite_true]
  obtain ⟨ks, hk⟩ := answer_ui { a.setSide (w + x - x0) with ui.drag := some (x0, w, true) } .page [] false none
  rw [hk]; rfl

/-- 題名: 一覧の幅は、いつも下限と上限の間にあり、窓の幅で決まる上限も超えない

変数:
* `w` — 求めた幅
* `window` — 窓の幅
* `panel` — 用語の説明が開いているか -/
theorem side_limits (w : Int) (window : Nat) (panel : Bool) :
    Side.least ≤ Side.clamp w window panel ∧ Side.clamp w window panel ≤ Side.most ∧
      Side.clamp w window panel ≤ Side.limit window panel := clamp_limits w window panel

/-! ## Moving between pages -/

/-- 題名: 別のアドレスへ移っても、一覧の幅、開いた枝、原文の並べ方は変わらない

変数:
* `a` — 移る前のページの状態
* `hash` — 移る先のアドレス
* `state` — ブラウザーの履歴に残した、そのページの記録 -/
theorem moving_keeps (a : App) (hash : String) (state : Json) :
    (a.go hash state).ui.side = a.ui.side ∧ (a.go hash state).ui.keeps = a.ui.keeps ∧ (a.go hash state).ui.split = a.ui.split :=
  ⟨rfl, rfl, rfl⟩

/-- 題名: 履歴のページへ戻ると、記録した位置から始まり、記録したとおりの塊が開いている

変数:
* `a` — 戻る前のページの状態
* `hash` — 戻る先のアドレス
* `state` — 履歴に残した記録
* `y` — 記録した縦の位置
* `os` — 記録した、塊の開閉 -/
theorem back_restores (a : App) (hash : String) (state : Json) (y : Nat) (os : List (String × Bool))
    (h : stateOf hash state = some (y, os)) : (a.go hash state).aim = some (.y y) ∧ (a.go hash state).ui.opens = os :=
  go_back a hash state y os h

/-- 題名: 塊を開閉してページが落ち着くと、そのアドレスと開閉の記録が、履歴に残される

変数:
* `a` — データがそろったページの状態 -/
theorem rest_remembers (a : App) (h : a.drawn = true) : (update a .rest).2.cmds = [.remember a.hash a.ui.opens] := by
  simp [update, App.answer, App.rememberCmd, h]

/-- 題名: プロジェクトのどのページの画面にも、主な画面とすべての要件へのリンクがあり、比較対象があるときは差分へのリンクもある

変数:
* `a` — ページの状態
* `c` — 画面を作った内容
* `pg` — 表示しているページ
* `p` — 主な画面。概要、要件一覧、リファレンスのどれか
* `r` — プロジェクトの要件 -/
theorem navigation_there (a : App) (c : Ctx) (pg : Page) (h : a.Screen c (.page pg)) :
    (∀ p ∈ [Page.overview .top, .reqs, .words], Links a.shown (.project c.P.id p)) ∧
    (c.P.delta.isSome → Links a.shown (.project c.P.id .diff)) ∧
    ∀ r ∈ c.P.reqs.toList, Links a.shown (.project c.P.id (.req r.n none)) := by
  obtain ⟨h1, h2, h3⟩ := navigation c pg
  exact ⟨fun p hp => h.links _ (h1 p hp), fun hd => h.links _ (h2 hd), fun r hr => h.links _ (h3 r hr)⟩

/-- 題名: どの画面にも、一覧を開くボタン、画面の説明を開くボタン、プロジェクトの一覧へ戻るリンクがある

変数:
* `a` — ページの状態 -/
theorem frame_there (a : App) (h : Running a) : Offers a.shown .drawer ∧ Offers a.shown (.term .help) ∧ Links a.shown .home := by
  obtain ⟨c, hs⟩ := running_screen a h
  exact ⟨hs.offers _ (screen_drawer c _), hs.offers _ (screen_help c _), hs.links _ (screen_home c _)⟩

/-- 題名: 一覧を開くボタンは、狭い画面の一覧の開閉を切り替え、一覧のリンクを選ぶと一覧が閉じる

変数:
* `a` — ページの状態
* `f` — 選ばれた要素 -/
theorem drawer_turns (a : App) (f : From) :
    (a.act f .drawer).1.ui.drawer = !a.ui.drawer ∧ (a.act f .shut).1.ui.drawer = false := ⟨rfl, rfl⟩

/-- 題名: プロジェクトの一覧には、まとめたカタログのどのプロジェクトへのリンクもある

変数:
* `list` — まとめたプロジェクトの並び
* `p` — その中の 1 つ -/
theorem projects_there (list : List Json) (p : Json) (h : p ∈ list) :
    Links (homePage list) (.project (J.s p "id") (.overview .top)) := home_projects list p h

/-! ## Blocks -/

/-- 題名: 塊を開く操作と閉じる操作は、名指しした塊だけを変え、ほかの塊は開閉がそのままである

変数:
* `a` — ページの状態
* `f` — 選ばれた要素
* `keys` — 名指しした塊
* `o` — 開くか
* `k` — どれかの塊
* `first` — その塊が、初めに開いているか -/
theorem blocks_turn (a : App) (f : From) (keys : List String) (o : Bool) (k : String) (first : Bool) :
    (((a.act f (.put keys o)).1.ui.opens.lookup k).getD first) = if k ∈ keys then o else (a.ui.opens.lookup k).getD first :=
  put_opens a f keys o k first

/-- 題名: 塊の見出しを選ぶと、その塊が開いていれば閉じ、閉じていれば開く

変数:
* `n` — ページ
* `p` — 塊の場所
* `key` — 塊の名前
* `o` — いま開いているか
* `keep` — 概要のページの塊か
* `always` — 閉じていても中身をページに置くか
* `sum` — 見出し
* `f` — 中身
* `cls` — 見た目の名前
* `as` — 塊の属性 -/
theorem heading_turns (n : Node) (p : Path) (key : String) (o keep always : Bool) (sum : H) (f : Unit → H) (cls : String)
    (as : List Attr) (ha : .opened ∉ as) (h : n.at' p = some (block key o keep sum f cls as always)) :
    (if keep then Act.keep key (!o) else .put [key] (!o)) ∈ (choice (hits n (p ++ [0]))).acts :=
  block_turns n p key o keep always sum f cls as ha h

/-- 題名: 条件の多い要件のページには、すべての条件を一度に開く操作がある

変数:
* `c` — ページを作る内容
* `r` — 要件
* `chosen` — アドレスが指す条件の番号 -/
theorem all_open (c : Ctx) (r : Req) (chosen : Option Nat) (h : (parts r).length > MANY) :
    Offers (c.reqPage r chosen) (.put ((List.range (parts r).length).map condKey) true) := requirement_open_all c r chosen h

/-! ## The overview and the list -/

/-- 題名: 目的のあるプロジェクトの概要には、目的ツリーを段ごとに開く操作が、すべての段についてある

変数:
* `c` — ページを作る内容
* `l` — 開く段。例: 要件まで -/
theorem levels_there (c : Ctx) (h : J.l c.P.cat "goals" ≠ []) (l : Level) : Offers c.projectPage (.level l) := by
  obtain ⟨n, hn, ho⟩ := tree_levels c l
  exact .of (overview_tree c h n hn) ho

/-- 題名: 命題の無い条件があれば、概要に、その件数の見出しと、条件を並べた欄がある

変数:
* `c` — ページを作る内容 -/
theorem unformalized_there (c : Ctx) (h : unformalized c.P ≠ []) :
    Has c.projectPage (c.unformalizedView (unformalized c.P)) ∧
      Says c.projectPage s!"形式化していない条件（{(unformalized c.P).length} 件）" := overview_unformalized c h

/-- 題名: 外部で確認する前提があれば、概要に、その表がある

変数:
* `c` — ページを作る内容 -/
theorem premises_there (c : Ctx) (h : c.premiseRows.1 ≠ []) : Has c.projectPage (premiseTable c.premiseRows.1) :=
  overview_premises c h

/-- 題名: 差分だけに絞っていない要件一覧には、プロジェクトのどの要件のページへのリンクもある

変数:
* `P` — プロジェクト
* `r` — その要件 -/
theorem list_whole (P : Project) (r : Req) (h : r ∈ P.reqs.toList) : Links (reqsPage P) (.project P.id (.req r.n none)) :=
  list_requirements P r h

/-! ## The page of a requirement -/

/-- 題名: 要件のページには、要件のすべての条件の文があり、開閉にかかわらず、命題の無い条件にはその印が、ある条件には状況が付いている

変数:
* `c` — ページを作る内容
* `r` — 要件
* `chosen` — アドレスが指す条件の番号
* `i` — 条件の位置
* `x` — 条件
* `n` — ページの中の、その条件の部分
* `y` — 条件の文の一部
* `s` — 条件の証明状況 -/
theorem conditions_there (c : Ctx) (r : Req) (chosen : Option Nat) (i : Nat) (x : Json) (h : (parts r)[i]? = some x) :
    let n := c.conditionAt r chosen i x
    Has (c.reqPage r chosen) n ∧ (∀ y ∈ tx (J.s x "title"), Has n y) ∧ (formal? x = false → Has n (factMark true)) ∧
      ∀ s, formal? x = true → condStatus c.P r i = some s → Has n (stWord (signOf s) (ofCond r.item i)) :=
  ⟨condition_part c r chosen i x h, condition_shown c r i x _ chosen _ _ _⟩

/-- 題名: 命題の無い条件について、その理由が書かれていれば、要件のページの、開いているその条件の中に理由がある

意味: 条件の少ない要件では、条件はいつも開いている。条件の多い要件では、条件を開くと理由が見える。

変数:
* `c` — ページを作る内容
* `r` — 要件
* `chosen` — アドレスが指す条件の番号
* `i` — 条件の位置
* `x` — 条件
* `s` — 条件の説明のうち、形式化しない理由 -/
theorem reasons_there (c : Ctx) (r : Req) (chosen : Option Nat) (i : Nat) (x : Json) (h : (parts r)[i]? = some x)
    (hf : formal? x = false) (s : Json) (hs : s ∈ J.l x "description") (hr : J.s s "role" = "notFormal")
    (ho : (parts r).length ≤ MANY ∨ c.isOpen (condKey i) (chosen == some (i + 1)) = true) :
    Has (c.reqPage r chosen) (c.conditionAt r chosen i x) ∧ Has (c.conditionAt r chosen i x) (section' c.P s) :=
  ⟨condition_part c r chosen i x h, reason_shown c r i x _ chosen _ _ _ hf s hs hr (ho.imp (by simp) id)⟩

/-- 題名: 条件の多い要件のページでは、「すべて開く」を 1 回選ぶと、命題の無いどの条件についても、書かれた理由が見える

変数:
* `a` — ページの状態
* `f` — 選ばれた要素
* `c` — ページを作る内容
* `c'` — 選んだあとの、ページを作る内容
* `r` — 要件
* `chosen` — アドレスが指す条件の番号
* `i` — 条件の位置
* `x` — 条件
* `s` — 条件の説明のうち、形式化しない理由 -/
theorem reasons_a_step_away (a : App) (f : From) (c c' : Ctx) (r : Req) (chosen : Option Nat) (hm : (parts r).length > MANY)
    (hu : c'.ui.opens = (a.act f (.put ((List.range (parts r).length).map condKey) true)).1.ui.opens)
    (i : Nat) (x : Json) (h : (parts r)[i]? = some x) (hf : formal? x = false) (s : Json) (hs : s ∈ J.l x "description")
    (hr : J.s s "role" = "notFormal") :
    Offers (c.reqPage r chosen) (.put ((List.range (parts r).length).map condKey) true) ∧
      Has (c'.reqPage r chosen) (c'.conditionAt r chosen i x) ∧ Has (c'.conditionAt r chosen i x) (section' c'.P s) := by
  refine ⟨all_open c r chosen hm, reasons_there c' r chosen i x h hf s hs hr (.inr ?_)⟩
  have hk : condKey i ∈ (List.range (parts r).length).map condKey :=
    List.mem_map_of_mem (List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).1)
  unfold Ctx.isOpen; rw [hu, blocks_turn, ite_eq_left hk]

/-- 題名: 命題が 3 つ以上ある条件を開くと、一覧にあるどの命題も一度に開く操作がある

変数:
* `c` — ページを作る内容
* `r` — 要件
* `chosen` — アドレスが指す条件の番号
* `i` — 条件の位置
* `x` — 条件
* `keys` — その操作が開く塊の名前
* `j` — 条件の中での命題の位置
* `dg` — 命題の識別子
* `s` — 命題の宣言の項目 -/
theorem propositions_open (c : Ctx) (r : Req) (chosen : Option Nat) (i : Nat) (x : Json) (h : (parts r)[i]? = some x)
    (ho : (parts r).length ≤ MANY ∨ c.isOpen (condKey i) (chosen == some (i + 1)) = true) (h2 : 2 < (condStatements r x).length) :
    ∃ keys, Offers (c.reqPage r chosen) (.put keys true) ∧
      ∀ j dg s, (condStatements r x)[j]? = some (dg, some s) → J.has s "available" = true → propKey i j ∈ keys := by
  obtain ⟨common, hp⟩ := condition_open c r chosen i x h ho
  let known := (condStatements r x).zipIdx.filterMap fun ((_, s), j) => s.bind fun s => if J.has s "available" then some (j, J.s s "name") else none
  let b : Node := button [.put (known.map fun (j, _) => propKey i j) true] ["すべて開く"] "pbtn"
  refine ⟨known.map fun (j, _) => propKey i j, ⟨b, ?_, by simp [b, button, el, Node.on]⟩, fun j dg s hj ha => ?_⟩
  · have hg : ∃ u v, el .div [u, v, b] "pindex" ∈
        c.propositions r i x (decide ((parts r).length > MANY)) true common (resultFor c.P (J.s r.item "target")) := by
      unfold Ctx.propositions; dsimp only
      have : decide ((condStatements r x).length > 2) = true := by simpa using h2
      simp only [this, when, ite_true]
      exact ⟨_, _, List.mem_append_left _ (.head _)⟩
    obtain ⟨u, v, hg⟩ := hg
    exact hp _ hg b (has_el (.tail _ (.tail _ (.head _))) has_self)
  · exact List.mem_map.mpr ⟨(j, J.s s "name"), List.mem_filterMap.mpr ⟨((dg, some s), j), List.mem_zipIdx_iff_getElem?.mpr hj, by simp [ha]⟩, rfl⟩

/-! ## Addresses -/

/-- 題名: 識別子と条件の番号を書いたアドレスを開くと、その識別子の要件のページになり、その条件へ移る

変数:
* `a` — 開く前のページの状態
* `hash` — アドレス
* `id` — プロジェクト
* `name` — 要件の識別子
* `n` — 条件の番号
* `state` — 履歴の記録。新しく開いたときは無い
* `c` — ページを作る内容
* `r` — その識別子を持つただ 1 つの要件 -/
theorem address_leads (a : App) (hash id name : String) (n : Nat) (state : Json) (c : Ctx) (r : Req)
    (h : Route.parse hash = .project id (.named name (some n))) (hs : stateOf hash state = none)
    (hr : c.P.reqs.toList.filter (fun r => J.s r.item "id" == name) = [r]) :
    (a.go hash state).ui.route = .project id (.named name (some n)) ∧ (a.go hash state).aim = some (.id s!"c{n}" true) ∧
      (c.content (.named name (some n))).2 = c.reqPage r (some n) :=
  ⟨(condition_address a hash id name n state h hs).1, (condition_address a hash id name n state h hs).2,
    by rw [condition_page c name _ r hr]⟩

/-! ## States -/

/-- 題名: 証明の状況の印は、データにある状況の名前から、その状況の印に決まる

変数:
* `s` — 証明の状況。例: 証明済み -/
theorem sign_named (s : Verify.Status.State) : Sign.of s.name = .state s := sign_state s

/-- 題名: 違う状況の印は、言葉も形も違う

変数:
* `s` — 証明の状況
* `t` — 別の証明の状況 -/
theorem signs_differ (s t : Verify.Status.State) (h : s ≠ t) :
    (Sign.state s).word ≠ (Sign.state t).word ∧ (Sign.state s).glyph ≠ (Sign.state t).glyph :=
  ⟨(sign_distinct s t h).1, (sign_distinct s t h).2.1⟩

/-- 題名: 保存した検証結果を現在の状況として扱うのは、現在の対象と一致し、正常に終わり、欠けた情報が無いとき、かつそのときに限る

変数:
* `ts` — 検証対象についての、保存した検証結果のまとめ -/
theorem shown_as_present (ts : Json) : isPresent (some ts) = true ↔
    J.s ts "correspondence" = Verify.Saved.Correspondence.corresponds.name ∧ J.s ts "run" = Verify.Status.RunKind.normal.name ∧
      J.has ts "incomplete" = false := present_iff ts

/-! ## Reading a proposition -/

mutual
/-- 意味: 要素の中に見える文字を、並んでいる順につないだもの。 -/
def Node.chars : Node → String
  | .text s => s
  | .el _ _ _ ks => Node.charss ks
  | .wait _ => ""
/-- 意味: 並んだ要素の文字を、順につないだもの。 -/
def Node.charss : List Node → String
  | [] => ""
  | k :: ks => k.chars ++ Node.charss ks
end

theorem charss_append (xs ys : List Node) : Node.charss (xs ++ ys) = Node.charss xs ++ Node.charss ys := by
  induction xs with
  | nil => simp [Node.charss]
  | cons x xs ih => simp [Node.charss, ih, String.append_assoc]

theorem headEl_chars (s : String) : (headEl s).chars = s := by
  have out (acc : String) (rest : H) : Node.charss (headEl.out acc rest) = acc ++ Node.charss rest := by
    unfold headEl.out; split
    · next h => simp [h]
    · simp [Node.charss, Node.chars]
  have go : ∀ (cs : List Char) (acc : String), Node.charss (headEl.go cs acc) = acc ++ String.ofList cs := by
    intro cs
    induction cs with
    | nil => intro acc; simp [headEl.go, out, Node.charss]
    | cons c cs ih =>
      intro acc
      have e : acc ++ String.ofList (c :: cs) = acc ++ String.singleton c ++ String.ofList cs := by
        apply String.toList_inj.mp; simp
      unfold headEl.go; split
      · next h => subst h; rw [out, e]; simp [Node.charss, Node.chars, el, ih, String.append_assoc]
      · split
        · next h => subst h; rw [out, e]; simp [Node.charss, Node.chars, el, ih, String.append_assoc]
        · rw [ih, e]; congr 1
  simp only [headEl, el, Node.chars, go]; simp

theorem segs_chars (P : Project) (o : Of) (d : Option String) (picked : Option Nat) (mark : Bool) (ss : List (String × Nat)) :
    Node.charss (ss.map fun s => segEl P o s d picked mark) = String.join (ss.map (·.1)) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, Node.charss, ih, String.join_cons]; congr 1
    simp [segEl, Node.chars, Node.charss]

/-- 題名: 読み下しの表示には、渡されたどの行にも 1 つの要素があり、その文字は、行の頭と断片をつないだものと 1 文字も違わず、隠した行のほかは見えている

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この読み下しの名前
* `o` — 読み下し
* `i` — 行の位置
* `ln` — 行。頭（字下げと「・」）と、断片の並び
* `e` — その行の要素 -/
theorem reading_characters (c : Ctx) (k : String) (o : Of) (i : Nat) (ln : String × List (String × Nat)) (h : o.R.lines[i]? = some ln) :
    ∃ e ∈ (c.readingView k o).kids, .mark .line (toString i) ∈ e.attrs ∧ e.chars = ln.1 ++ String.join (ln.2.map (·.1)) ∧
      ((c.hiddenLines k o.R).contains i = false → Has (c.readingView k o) e) := by
  have hm : (ln, i) ∈ o.R.lines.toList.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simpa using h)
  have hk : c.readingLine k o i ln (o.R.folds.find? (·.1 == i)) ((c.hiddenLines k o.R).contains i) ∈ (c.readingView k o).kids := by
    unfold Ctx.readingView; dsimp only [Node.kids]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(ln, i), hm, ?_⟩)
    dsimp only; split
    · exact List.mem_append_right _ (.head _)
    · exact .head _
  refine ⟨_, hk, ?_, ?_, fun hh => ?_⟩
  · simp [Ctx.readingLine, el, Node.attrs]
  · simp only [Ctx.readingLine, el, Node.chars, charss_append, Node.charss, headEl_chars, segs_chars, String.append_empty]
    split <;> simp [Node.charss, Node.chars]
  · exact .kid (t := .div) hk (.here _ (line_seen c k o i ln _ _ hh))

/-- 題名: 読み下しの隠れている行は、初めから畳んでいるテーブルの識別の行か、利用者が畳んだ行の下の行だけである

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この読み下しの名前
* `R` — 読み下し
* `i` — 行の位置
* `f` — 畳める行と、その下の行 -/
theorem hidden_lines (c : Ctx) (k : String) (R : Reading) (i : Nat) (h : i ∈ c.hiddenLines k R) :
    (i ∈ R.technical ∧ c.isOpen (techKey k) = false) ∨ ∃ f ∈ R.folds, i ∈ f.2 ∧ c.ui.opens.lookup (lineKey k f.1) = some false := by
  unfold Ctx.hiddenLines at h
  rcases List.mem_append.mp h with h | h
  · split at h
    · simp at h
    · rename_i ho; exact .inl ⟨h, by simpa using ho⟩
  · obtain ⟨f, hf, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨hf, ho⟩ := List.mem_filter.mp hf
    refine .inr ⟨f, hf, hi, ?_⟩
    unfold Ctx.isOpen at ho
    cases hl : c.ui.opens.lookup (lineKey k f.1) with
    | none => simp [hl] at ho
    | some b => cases b <;> simp_all

/-- 題名: 読み下しの隠れた行は、見えている所のボタンで開く。対象テーブルと列の行には 1 つのボタンがあり、畳まれた入れ子には、その上の行にボタンがある

意味: 入れ子の中の入れ子が畳まれているときは、外側から順に開く。

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この読み下しの名前
* `o` — 読み下し
* `t` — 対象テーブルと列の行のうち、最初の行
* `ln` — 行
* `g` — 畳める行と、その下の行 -/
theorem hidden_opens (c : Ctx) (k : String) (o : Of) :
    (∀ t ln, o.R.technical.head? = some t → o.R.lines[t]? = some ln → c.isOpen (techKey k) = false →
      Offers (c.readingView k o) (.put [techKey k] true)) ∧
    ∀ g ∈ o.R.folds, ∀ ln, o.R.lines[g.1]? = some ln → (c.hiddenLines k o.R).contains g.1 = false → c.isOpen (lineKey k g.1) true = false →
      Offers (c.readingView k o) (.put [lineKey k g.1] true) := by
  refine ⟨fun t ln ht hl ho => ?_, fun g hg ln hl hh ho => ?_⟩
  · have hm : (ln, t) ∈ o.R.lines.toList.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simpa using hl)
    let b : Node := button [.put [techKey k] (!c.isOpen (techKey k))] [techLabel o.R] "techb" [.expanded (c.isOpen (techKey k))]
    refine ⟨b, ?_, by simp [b, button, el, Node.on, ho]⟩
    let u : H := when (J.has (J.get o.R.raw "target") "columns")
      [columnsTable ((cols (J.get (J.get o.R.raw "target") "columns")).map fun x => (x.1, x.2.1, "")) (J.s (J.get o.R.raw "target") "table")
        (!c.isOpen (techKey k))]
    have hb : Has (el .div ([b] ++ u) "tech") b := has_el (.head _) has_self
    unfold Ctx.readingView; dsimp only
    refine has_kid (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(ln, t), hm, ?_⟩)) hb
    simp only [ht, beq_self_eq_true, ite_true]; exact List.mem_append_left _ (.head _)
  · have hm : (ln, g.1) ∈ o.R.lines.toList.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simpa using hl)
    obtain ⟨g', hf⟩ : ∃ g', o.R.folds.find? (·.1 == g.1) = some g' :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨g, hg, by simp⟩)
    have he : g'.1 = g.1 := by simpa using List.find?_some hf
    obtain ⟨l, ls⟩ := g'; dsimp only at he; subst he
    have hr : Offers (c.readingLine k o g.1 ln (some (g.1, ls)) false) (.put [lineKey k g.1] true) := by
      unfold Ctx.readingLine; dsimp only
      exact ⟨_, has_el (.head _) (.here _ rfl) (by simp [ho]; rfl), by simp [ho, Node.on]⟩
    refine .of ?_ hr
    unfold Ctx.readingView; dsimp only
    refine has_kid (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(ln, g.1), hm, ?_⟩)) (.here _ ?_)
    · rw [hf, hh]; split
      · exact List.mem_append_right _ (.head _)
      · exact .head _
    · unfold Ctx.readingLine; simp [ho]; rfl

/-- 題名: 読み下しの中で変数を表す部分は、その変数を束縛する所の番号を持ち、選んだ変数の印は、番号が同じ部分にだけ付く

意味: 印は、名前の文字の一致では付かない。同じ名前でも、別の所で束縛された変数には付かない。

変数:
* `P` — プロジェクト
* `o` — 読み下し
* `s` — 読み下しの断片
* `disp` — 断片を選べる表示の名前
* `picked` — 選ばれている変数の番号
* `mark` — 語句を選べる見た目にするか
* `nd` — 断片が表す部分
* `cls` — 見た目の名前
* `more` — 残りの属性
* `i` — 変数を束縛する所の番号
* `x` — 変数の名前と説明 -/
theorem variable_marked (P : Project) (o : Of) (s : String × Nat) (disp : Option String) (picked : Option Nat) (mark : Bool)
    (nd : RNode) (hn : o.R.nodes[s.2]? = some nd) :
    ∃ cls more, (segEl P o s disp picked mark).attrs = .cls cls false ((o.R.nameOf nd).any fun x => picked == some x.1) :: more ∧
      ∀ i x, o.R.nameOf nd = some (i, x) → .binder i ∈ more := segment_binder P o s disp picked mark nd hn

/-- 題名: 命題のある部分が選ばれたとき、その部分を載せている表示では、どの表示でもその部分に印が付く

変数:
* `xs` — 開いている表示の、場所を持つ部分の一覧
* `s` — 選ばれた場所を載せている部分 -/
theorem same_place_marked (xs : List Spotted) (s : Spotted) (h : s ∈ xs) (ha : s.within = none)
    (hd : s.place.startsWith "=" = false ∨ s.disp = .reading ∨ s.disp = .table) :
    marked xs s.place none s.disp s.place none = true := place_marked xs s h ha hd

/-- 題名: 読み下しの中で語句を表す部分を選ぶと、その語句の説明を開く操作が行われる

変数:
* `P` — プロジェクト
* `o` — 読み下し
* `s` — 読み下しの断片
* `disp` — 断片を選べる表示の名前
* `picked` — 選ばれている変数の番号
* `mark` — 語句を選べる見た目にするか
* `t` — 断片が表す語句 -/
theorem term_there (P : Project) (o : Of) (s : String × Nat) (disp : String) (picked : Option Nat) (mark : Bool) (t : Term)
    (h : termOf P o s.2 = some t) : Offers (segEl P o s (some disp) picked mark) (.term t) := segment_term P o s disp picked mark t h

/-- 題名: 対応する関数の一覧を開くと、カタログのデータにあるどの関数のどの型の組も並び、載らないものがあることの注意が、その上にある

意味: 一覧は閉じて示し、見出しはいつもある。注意は一覧と一緒に見える。

変数:
* `c` — ページを作る内容
* `f` — 関数と使い方の組
* `s` — 引数と結果の型の組 -/
theorem functions_there (c : Ctx) (h : J.l (J.get c.P.cat "supportedFunctions") "table" ≠ []) (ho : c.isOpen functionsKey = true) :
    Has (c.refPage .words) (el .p (strong (J.s (J.get c.P.cat "supportedFunctions") "note"))) ∧
      ∀ f ∈ J.l (J.get c.P.cat "supportedFunctions") "table", Has (c.refPage .words) (functionRow f) ∧ Says (functionRow f) (J.s f "name") ∧
        Says (functionRow f) (J.s f "useJa") ∧ ∀ s ∈ J.l f "signatures", Says (functionRow f) (signatureText s) := by
  have hv : ∀ x, (∃ n ∈ c.functionsView, Has n x) → Has (c.refPage .words) x := by
    rintro x ⟨n, hn, hx⟩
    unfold Ctx.refPage; dsimp only
    refine has_el (List.mem_append_right _ ?_) hx
    split
    · exact absurd ‹_› (by simp)
    · exact absurd ‹_› (by simp)
    · exact List.mem_append_left _ hn
    · exact List.mem_append_left _ hn
  have he : (J.l (J.get c.P.cat "supportedFunctions") "table").isEmpty = false := by simpa using h
  unfold Ctx.functionsView Ctx.fold at hv; simp only [he, when, Bool.not_false, ite_true] at hv
  refine ⟨hv _ ⟨_, .head _, block_body ho (.head _) (.here _ rfl)⟩, fun f hf => ⟨hv _ ⟨_, .head _, block_body ho (.tail _ (.head _)) ?_⟩, ?_, ?_, fun s hs => ?_⟩⟩
  · unfold table'
    exact has_el (.head _) (has_el (.tail _ (List.mem_map_of_mem hf)) (.here _ rfl))
  · exact has_el (.head _) (has_el (.head _) (has_el (.head _) (has_text _)))
  · exact has_el (.tail _ (.head _)) (has_el (.head _) (has_text _))
  · exact has_el (.tail _ (.tail _ (.head _))) (has_el (List.mem_map_of_mem hs) (has_el (.head _) (has_text _)))

/-- 題名: 本文の語句の説明を開いても、アドレス、開いた枝、本文の塊の開閉は変わらない

変数:
* `a` — ページの状態
* `f` — 選ばれた要素
* `t` — 語句
* `k` — 本文の塊の名前 -/
theorem term_stays (a : App) (f : From) (t : Term) (hf : f.inPanel = false) :
    (a.act f (.term t)).1.ui.panel = [(a.projectId, t)] ∧ (a.act f (.term t)).1.ui.route = a.ui.route ∧
      (a.act f (.term t)).1.ui.keeps = a.ui.keeps ∧
      ∀ k, k.startsWith "t/" = false → k ≠ "t" → (a.act f (.term t)).1.ui.opens.lookup k = a.ui.opens.lookup k :=
  let h := term_keeps a f t hf; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- 題名: 説明の中から別の語の説明へ進んだあと「戻る」を選ぶと、元の説明に戻る

変数:
* `a` — 説明を開いているページの状態
* `f` — 説明の中で選ばれた要素
* `t` — 進んだ先の語 -/
theorem term_returns (a : App) (f : From) (t : Term) (hf : f.inPanel = true) (hp : a.ui.panel ≠ []) :
    (((a.act f (.term t)).1.act f .back).1).ui.panel = a.ui.panel := term_back a f t hf hp

/-- 題名: 説明が開いているとき、どこで Escape を押しても説明が閉じる

変数:
* `a` — ページの状態
* `p` — キーが押された要素の場所
* `plain` — ほかのキーを一緒に押していないか -/
theorem escape_ends (a : App) (p : Path) (plain : Bool) (h : a.ui.panel ≠ []) : (a.press p "Escape" plain).1.ui.panel = [] :=
  escape_closes a p plain h

/-- 題名: 表示の中で、右の矢印キーは次の部分へ、左の矢印キーは 1 つ前の部分へ移る

意味: 端から端まで、どの部分にも矢印キーで着け、来た道を戻れる。

変数:
* `stops` — 表示の中の、キーで止まれる部分の並び
* `byLine` — 上下の矢印キーが行ごとに動くか
* `i` — いまの部分の位置 -/
theorem keys_step (stops : Array Stop) (byLine : Bool) (i : Nat) (h : i + 1 < stops.size) :
    walkTo stops byLine i .right = some (i + 1) ∧ walkTo stops byLine (i + 1) .left = some i := walk_along stops byLine i h

/-- 題名: どのキーで動いても、着くのは、その表示の中の部分である

変数:
* `stops` — 表示の中の、キーで止まれる部分の並び
* `byLine` — 上下の矢印キーが行ごとに動くか
* `i` — いまの部分の位置
* `j` — 着いた部分の位置
* `k` — 押したキー -/
theorem keys_inside (stops : Array Stop) (byLine : Bool) (i j : Nat) (k : Key) (h : walkTo stops byLine i k = some j) :
    j < stops.size := walk_inside stops byLine i j k h

/-! ## Two sources beside each other -/

/-- 題名: 原文の違いの表には、左右に並べる操作と 1 列にする操作がいつもあり、選んだ並べ方になる

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この違いの名前
* `rows` — 違いの行
* `old` — 比較対象の見出し
* `new` — 現在の見出し
* `s` — 左右に並べるか
* `a` — ページの状態
* `f` — 選ばれた要素 -/
theorem forms_there (c : Ctx) (k : String) (rows : List Json) (old new : String) (s : Bool) :
    Offers (c.diffTable k rows old new) (.sides s) ∧ ∀ (a : App) (f : From), (a.act f (.sides s)).1.ui.split = s :=
  ⟨diff_forms c k rows old new s, fun _ _ => rfl⟩

/-- 題名: 違いが 2 か所以上ある原文では、どちらの並べ方でも、次の違いへ移る操作と前の違いへ移る操作がある

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この違いの名前
* `rows` — 違いの行
* `old` — 比較対象の見出し
* `new` — 現在の見出し
* `fwd` — 次へか -/
theorem changes_there (c : Ctx) (k : String) (rows : List Json) (old new : String) (h : (changeStarts rows).length > 1) (fwd : Bool) :
    Offers (c.diffTable k rows old new) (.change k (changeStarts rows).length fwd) := diff_offers c k rows old new h fwd

/-- 題名: 次の違いへの操作は、違いを順に 1 つずつ進み、最後の次は最初に戻り、前の違いへの操作は来た道を戻る

変数:
* `n` — 違いの数
* `i` — いまの違いの位置 -/
theorem changes_cycle (n i : Nat) (h : i < n) :
    (i + 1 < n → nextChange n (some i) true = i + 1) ∧ (i + 1 = n → nextChange n (some i) true = 0) ∧
      nextChange n (nextChange n (some i) true) false = i := by
  have := nextChange_cycle n i h
  exact ⟨this.2.2.2, fun h' => by simp [nextChange, h'], this.2.1⟩

end Flowtract.Viewer
