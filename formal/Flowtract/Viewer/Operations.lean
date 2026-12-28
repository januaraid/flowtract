import Flowtract.Viewer.Contents
import Flowtract.Viewer.Loading

/-!
# Flowtract.Viewer.Operations — what the operations of a page lead to

The place an address or a change leads to, the keys, the marks, what is kept between visits, the rows of a difference of source
texts.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)
open Std (HashMap)

/-! ## Finding an element -/

mutual
theorem find_spec (f : List Attr → Bool) : ∀ (n : Node) (at' p : Path), n.find f at' = some p →
    ∃ q x, p = at'.reverse ++ q ∧ n.at' q = some x ∧ f x.attrs = true
  | .text _, _, _, h => by simp [Node.find] at h
  | .wait _, _, _, h => by simp [Node.find] at h
  | .el t as on ks, at', p, h => by
    unfold Node.find at h
    split at h
    · rename_i hf; cases h; exact ⟨[], .el t as on ks, by simp, rfl, hf⟩
    · obtain ⟨j, q, k, x, hp, hk, hx, hf⟩ := finds_spec f ks at' 0 p h
      exact ⟨j :: q, x, by simpa using hp, by simpa [Node.at', Node.kids, hk] using hx, hf⟩
theorem finds_spec (f : List Attr → Bool) : ∀ (ks : List Node) (at' : Path) (i : Nat) (p : Path), Node.finds f at' i ks = some p →
    ∃ j q k x, p = at'.reverse ++ (i + j) :: q ∧ ks[j]? = some k ∧ k.at' q = some x ∧ f x.attrs = true
  | [], _, _, _, h => by simp [Node.finds] at h
  | k :: ks, at', i, p, h => by
    unfold Node.finds at h
    split at h
    · rename_i hf; cases h
      obtain ⟨q, x, hp, hx, hf⟩ := find_spec f k (i :: at') _ hf
      exact ⟨0, q, k, x, by simpa using hp, rfl, hx, hf⟩
    · obtain ⟨j, q, k', x, hp, hk, hx, hf⟩ := finds_spec f ks at' (i + 1) p h
      exact ⟨j + 1, q, k', x, by rw [hp, show i + (j + 1) = i + 1 + j from by omega], by simpa using hk, hx, hf⟩
end

theorem finds_some (f : List Attr → Bool) (k : Node) (hk : ∀ at', (k.find f at').isSome = true) : ∀ (ks : List Node) (at' : Path) (i : Nat),
    k ∈ ks → (Node.finds f at' i ks).isSome = true
  | j :: ks, at', i, h => by
    unfold Node.finds
    split
    · rfl
    · rename_i hn
      rcases List.mem_cons.mp h with rfl | h
      · have := hk (i :: at'); simp [hn] at this
      · exact finds_some f k hk ks at' (i + 1) h

theorem find_some (f : List Attr → Bool) (hf : f [] = false) {n x : Node} (h : Has n x) (hx : f x.attrs = true) :
    ∀ at', (n.find f at').isSome = true := by
  induction h with
  | here n _ =>
    intro at'
    cases n with
    | el t as on ks => simp only [Node.attrs] at hx; simp [Node.find, hx]
    | _ => simp [Node.attrs, hf] at hx
  | kid hk _ ih =>
    intro at'; unfold Node.find; split
    · rfl
    · exact finds_some f _ (ih hx) _ _ _ (seen_sub hk)

/-- An element with an identifier that is in sight is found, and what is found has the identifier. -/
theorem id_found {n x : Node} (s : String) (h : Has n x) (hx : .id s ∈ x.attrs) :
    ∃ p y, n.find (hasId s) [] = some p ∧ n.at' p = some y ∧ .id s ∈ y.attrs := by
  have := find_some (hasId s) rfl h (List.any_eq_true.mpr ⟨_, hx, by simp⟩) []
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp this
  obtain ⟨q, y, rfl, hy, hf⟩ := find_spec _ _ _ _ hp
  refine ⟨_, y, hp, by simpa using hy, ?_⟩
  obtain ⟨z, hz, he⟩ := List.any_eq_true.mp hf
  cases z <;> simp at he
  subst he; exact hz

/-! ## The place an address leads to -/

theorem settleProject_aim (a : App) : a.settleProject.aim = a.aim := by
  unfold App.settleProject; repeat' split
  all_goals first | rfl | (dsimp only; split <;> rfl)

theorem settle_aim : ∀ (n : Nat) (a : App), (App.settle n a).1.aim = a.aim
  | 0, a => settleProject_aim a
  | n + 1, a => by
    unfold App.settle; dsimp only; split
    · exact (settle_aim n _).trans (settleProject_aim a)
    · exact settleProject_aim a

/-- 題名: 条件を指すアドレスを開き、ページができると、その条件の要素が見える所へ移り、その要素にキーボードの位置が移る

変数:
* `a` — ページの状態。アドレスを開いてから、ページがまだできていない間も
* `s` — アドレスが指す要素の名前。条件なら「c」と番号
* `x` — その要素 -/
theorem aim_reached (a : App) (s : String) (ha : a.aim = some (.id s true)) (hv : (App.settle 64 a).1.view.1 ≠ .coming)
    (x : Node) (hx : Has (App.settle 64 a).1.base x) (hi : .id s ∈ x.attrs) :
    ∃ p y, .into p false ∈ a.refresh.2 ∧ .focus p ∈ a.refresh.2 ∧ a.refresh.1.base.at' p = some y ∧ .id s ∈ y.attrs := by
  obtain ⟨p, y, hp, hy, hs⟩ := id_found s hx hi
  have hm : (App.settle 64 a).1.aim = some (.id s true) := by rw [settle_aim]; exact ha
  refine ⟨p, y, ?_, ?_, hy, hs⟩
  all_goals
    unfold App.refresh; dsimp only
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    rw [hm]
    split
    · rename_i h; exact absurd h hv
    · simp [Aim.cmds, hp]

/-- 題名: 要件のページのどの条件の要素にも、アドレスが指す名前がある

変数:
* `c` — ページを作る内容
* `r` — 要件
* `chosen` — アドレスが指す条件の番号
* `i` — 条件の位置
* `x` — 条件 -/
theorem condition_named (c : Ctx) (r : Req) (chosen : Option Nat) (i : Nat) (x : Json) (h : (parts r)[i]? = some x) :
    ∃ e, Has (c.reqPage r chosen) e ∧ .id s!"c{i + 1}" ∈ e.attrs ∧ ∀ y ∈ tx (J.s x "title"), Has e y := by
  obtain ⟨common, sr, ts, hc⟩ := requirement_conditions c r chosen i x h
  refine ⟨_, hc, ?_, (condition_shown c r i x _ chosen common sr ts).1⟩
  unfold Ctx.condition; dsimp only; split <;> simp [el, Node.attrs]

/-! ## The marks -/

theorem lookup_drop {β : Type} (d : String) (xs : List (String × β)) : (xs.filter (·.1 != d)).lookup d = none := by
  rw [List.lookup_eq_none_iff]; intro x hx
  have := (List.mem_filter.mp hx).2
  simp only [bne_iff_ne, ne_eq] at this
  simpa using fun h => this h.symm

/-- 題名: 読み下しの変数を選ぶと、その読み下しでその変数が選ばれた状態になり、もう一度選ぶと元に戻る

変数:
* `a` — ページの状態
* `f` — 操作を選んだ所
* `d` — 読み下しの名前
* `v` — 変数を束縛する所の番号 -/
theorem pick_turns (a : App) (f : From) (d : String) (v : Nat) :
    (a.act f (.pick d v)).1.ui.picks.lookup d = if a.ui.picks.lookup d = some v then none else some v := by
  simp only [App.act]; split <;> rename_i h
  · simp only [beq_iff_eq] at h; rw [ite_eq_left h]; exact lookup_drop _ _
  · simp only [beq_iff_eq] at h; rw [ite_eq_right h]; simp

/-- 題名: 読み下しの見えている行の、変数を表すどの部分も、選ぶとその変数を選ぶ操作になり、選ばれている変数の部分には印が付く

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この読み下しの名前
* `o` — 読み下し
* `i` — 行の位置
* `ln` — 行
* `s` — 行の断片
* `v` — 断片が表す変数を束縛する所の番号
* `x` — その変数の名前の記録 -/
theorem variable_there (c : Ctx) (k : String) (o : Of) (i : Nat) (ln : String × List (String × Nat)) (h : o.R.lines[i]? = some ln)
    (hh : (c.hiddenLines k o.R).contains i = false) (s : String × Nat) (hs : s ∈ ln.2) (v : Nat) (x : Json)
    (hv : o.R.nameOf ((o.R.nodes[s.2]?).getD { up := none, kind := "", place := "", ref := .null }) = some (v, x)) :
    ∃ e, Has (c.readingView k o) e ∧ .pick k v ∈ e.on.click ∧ .binder v ∈ e.attrs ∧
      ∃ cls, .cls cls false (c.ui.picks.lookup k == some v) ∈ e.attrs := by
  have hm : (ln, i) ∈ o.R.lines.toList.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simpa using h)
  have hl : Has (c.readingView k o) (c.readingLine k o i ln (o.R.folds.find? (·.1 == i)) ((c.hiddenLines k o.R).contains i)) := by
    unfold Ctx.readingView; dsimp only
    refine .kid (t := .div) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(ln, i), hm, ?_⟩)) (.here _ (line_seen c k o i ln _ _ hh))
    dsimp only; split
    · exact List.mem_append_right _ (.head _)
    · exact .head _
  refine ⟨segEl c.P o s (some k) (c.ui.picks.lookup k) true, hl.trans ?_, ?_, ?_, ?_⟩
  · unfold Ctx.readingLine
    refine has_kid (k := el .span (ln.2.map fun s => segEl c.P o s (some k) (c.ui.picks.lookup k) true) "rb") (List.mem_append_right _ (.tail _ (.head _)))
      (has_el (List.mem_map_of_mem hs) (segment_seen ..)) ?_
    simpa [Ctx.readingLine, el, Node.hides, shut] using line_seen c k o i ln (o.R.folds.find? (·.1 == i)) _ hh
  · simp [segEl, Node.on, hv]
  · simp [segEl, Node.attrs, hv]
  · simp only [segEl, Node.attrs, hv, Option.any_some]
    exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.head _))))⟩

/-- 題名: 命題の部分を選ぶと、その命題のどの表示でもその部分に印が付いたままになり、もう一度選ぶと印が消える

変数:
* `a` — ページの状態
* `f` — 操作を選んだ所
* `g` — 命題の表示のまとまりの名前
* `p` — 命題の部分
* `al` — 別名を選んだときの、別名の番号 -/
theorem stick_turns (a : App) (f : From) (g p : String) (al : Option Nat) :
    (a.act f (.stick g p al)).1.ui.sticks.lookup g = if (a.ui.sticks.lookup g).any (·.1 == p) then none else some (p, al) := by
  simp only [App.act]; split
  · exact lookup_drop _ _
  · simp

/-! ## The keys -/

/-- 題名: 読み下しで下の矢印キーを押すと次の行の最初の部分へ、上の矢印キーを押すと前の行の最初の部分へ、左右の矢印キーで隣の部分へ、Home と End で両端へ移る

変数:
* `stops` — 表示の中の、キーで止まれる部分の並び
* `i` — いまの部分の位置
* `j` — 着いた部分の位置 -/
theorem keys_lead (stops : Array Stop) (i j : Nat) :
    let line (m : Nat) : Option Nat := (stops[m]?).bind (·.line)
    (walkBy stops true i "ArrowDown" = some j → i < j ∧ line j ≠ line i ∧ ∀ m, i < m → m < j → line m = line i) ∧
    (walkBy stops true i "ArrowUp" = some j → ∃ e, j ≤ e ∧ e < i ∧ line j = line e ∧ line e ≠ line i ∧
      (∀ m, e < m → m < i → line m = line i) ∧ ∀ m, m < j → line m ≠ line e) ∧
    (∀ b, i + 1 < stops.size → walkBy stops b i "ArrowRight" = some (i + 1) ∧ walkBy stops b (i + 1) "ArrowLeft" = some i) ∧
    ∀ b, 0 < stops.size → walkBy stops b i "Home" = some 0 ∧ walkBy stops b i "End" = some (stops.size - 1) := by
  intro line
  refine ⟨fun h => ?_, fun h => ?_, fun b h => walk_along stops b i h, fun b h => ?_⟩
  · simp only [walkBy, keyOf?, Option.bind_some, walkTo, Bool.not_true, Bool.false_eq_true, ite_false] at h
    obtain ⟨h, _⟩ := Option.filter_eq_some_iff.mp h
    rw [List.find?_range_eq_some] at h
    obtain ⟨h1, _, h2⟩ := h
    simp only [gt_iff_lt, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h1
    refine ⟨h1.1, h1.2, fun m hm hj => ?_⟩
    have := h2 m hj
    simpa [hm] using this
  · simp only [walkBy, keyOf?, Option.bind_some, walkTo, Bool.not_true, Bool.false_eq_true, ite_false] at h
    obtain ⟨h, _⟩ := Option.filter_eq_some_iff.mp h
    split at h
    · simp at h
    · rename_i e he
      rw [List.find?_range_eq_some] at h
      obtain ⟨h1, h3, h2⟩ := h
      obtain ⟨hp, as, bs, hl, ha⟩ := List.find?_eq_some_iff_append.mp he
      have hm : e ∈ (List.range i).reverse := by rw [hl]; simp
      have ho : (List.range i).reverse.Pairwise (· > ·) := by rw [List.pairwise_reverse]; exact List.pairwise_lt_range
      rw [hl, List.pairwise_append] at ho
      refine ⟨e, by simp at h3; omega, by simpa using hm, by simpa using h1, by simpa using hp, fun m hem hmi => ?_, fun m hmj => by simpa using h2 m hmj⟩
      have hmm : m ∈ as ++ e :: bs := by rw [← hl]; simpa using hmi
      rcases List.mem_append.mp hmm with hm | hm
      · simpa using ha m hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · omega
        · have := (List.pairwise_cons.mp ho.2.1).1 m hm; omega
  · have : stops.size - 1 < stops.size := by omega
    simp [walkBy, keyOf?, walkTo, h, this]

/-! ## What is kept between visits, and what stands beside the page -/

theorem settle_keeps : ∀ (n : Nat) (a : App), a.reveal = none → (App.settle n a).1.ui.keeps = a.ui.keeps
  | 0, a, h => settle_one a h
  | n + 1, a, h => by
    unfold App.settle; dsimp only; split
    · refine (settle_keeps n _ ?_).trans (settle_one a h)
      exact settle_reveal a h
    · exact settle_one a h
where
  settle_one (a : App) (h : a.reveal = none) : a.settleProject.ui.keeps = a.ui.keeps := by
    unfold App.settleProject; repeat' split
    all_goals first | rfl | (dsimp only; split <;> simp_all)
  settle_reveal (a : App) (h : a.reveal = none) : a.settleProject.reveal = none := by
    unfold App.settleProject; repeat' split
    all_goals first | exact h | (dsimp only; split <;> simp_all)

/-- 題名: ページを読み込み直すと、目的ツリーは、ブラウザがこのタブについて覚えている開閉のとおりになる

意味: 目的・目標・手段の行を名指しするアドレスで開いたときは、その行が見えるように、その行より上の行も開く。

変数:
* `a` — ページの状態
* `parts` — ページが持つデータの部品
* `hash` — アドレス
* `state` — 履歴の記録
* `window` — 窓の幅
* `kept` — ブラウザが覚えている、名前と値の並び
* `id` — プロジェクト -/
theorem reload_keeps (a : App) (parts : List String) (hash : String) (state : Json) (window : Nat) (kept : List (String × String))
    (h : ∀ id g, Route.parse hash ≠ .project id (.overview (.goal g))) :
    (update a (.start parts hash state window kept)).1.ui.keeps = (keptTrees kept).map fun t => (t.1, t.2.1) := by
  unfold update App.answer App.refresh; dsimp only
  simp only [reduceCtorEq, ite_false]
  refine (settle_keeps 64 _ ?_).trans rfl
  unfold App.go; dsimp only
  split
  · rename_i id g he; exact absurd he (h id g)
  · rfl

/-- 題名: 窓の題名は開いているプロジェクトの名前で、横の一覧の幅は利用者が選んだ幅である

変数:
* `a` — ページの状態
* `P` — 開いているプロジェクト -/
theorem window_title (a : App) (P : Project) (h : a.store.projects[a.projectId]? = some P) :
    a.frame.2.2 = projectName P ++ " — Flowtract" ∧ a.frame.2.1 = a.ui.side := by simp [App.frame, h]

/-- 題名: 届いた部品はそのまま使われ、読めない部品は読めないものとして扱われる

変数:
* `a` — ページの状態
* `path` — 部品
* `bytes` — 部品の中身 -/
theorem parts_taken (a : App) (path : String) (bytes : ByteArray) :
    (update a (.part path bytes)).1.store.bytes = a.store.bytes.insert path bytes ∧
      (update a (.fail path)).1.store.failed = a.store.failed.insert path (Store.unread path) := by
  have one : ∀ a : App, a.store.Alike a.settleProject.store := by
    intro a; unfold App.settleProject; repeat' split
    all_goals first | exact ⟨rfl, rfl, rfl⟩ | (dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩)
  have all : ∀ (n : Nat) (a : App), a.store.Alike (App.settle n a).1.store := by
    intro n; induction n with
    | zero => exact fun a => one a
    | succ n ih =>
      intro a; unfold App.settle; dsimp only; split
      · exact ((one a).trans (seek_good _).1.alike).trans (ih { a.settleProject with store := a.settleProject.seek.store })
      · exact one a
  exact ⟨(all 64 _).2.1.symm.trans (by dsimp only; split <;> rfl), (all 64 _).2.2.symm⟩

/-- 題名: 読めない部品を待つ所には、待っている印ではなく、読めない理由が出る

変数:
* `n` — ページ
* `ns` — その所が待つデータ
* `b` — 読めないデータと理由
* `why` — その所の理由 -/
theorem reason_said (n : Node) (ns : List Need) (h : Has n (.wait ns)) (b : List (Need × String)) (why : String) (hw : ns.findSome? (b.lookup ·) = some why) :
    Says (n.fill b) why := by
  have := has_fill b h
  simp only [Node.fill, hw] at this
  exact Has.trans this (has_el (.head _) (has_text _))

/-! ## The explanation of a term -/

/-- 題名: 説明を開いている間、画面には、説明を閉じるボタンがあり、別の説明から進んだときは戻るボタンもある

変数:
* `a` — ページの状態。開いてから、どんな出来事の並びのあとでもよい -/
theorem panel_there (a : App) (h : Running a) (hp : a.ui.panel ≠ []) :
    Offers a.shown .close ∧ (a.ui.panel.length ≥ 2 → Offers a.shown .back) := by
  obtain ⟨c, hs⟩ := running_screen a h
  rw [← hs.panel] at hp ⊢
  have := panel_close c hp
  have hh := screen_panel c a.view.1 hp
  exact ⟨hs.offers _ (.of hh this.1), fun h2 => hs.offers _ (.of hh (this.2 h2))⟩

/-! ## The rows of a difference of source texts -/

def isSame (r : Json) : Bool := J.ats r 0 == "="

theorem unchangedFrom_spec (all : List Json) : ∀ (rows : List Json) (at' run : Nat), rows = all.drop at' → at' ≤ all.length → run ≤ at' →
    (∀ j, at' - run ≤ j → j < at' → ∃ r, all[j]? = some r ∧ isSame r = true) →
    (∀ x ∈ unchangedFrom rows at' run, at' - run ≤ x.1 ∧ 0 < x.2 ∧ ∀ j, x.1 ≤ j → j < x.1 + x.2 → ∃ r, all[j]? = some r ∧ isSame r = true) ∧
      ∀ x ∈ unchangedFrom rows at' run, ∀ y ∈ unchangedFrom rows at' run, x.1 = y.1 → x = y
  | [], at', run, _, _, hr, hs => by
    unfold unchangedFrom; dsimp only
    generalize (if run = at' then 0 else NEAR) = head
    split
    · refine ⟨fun x hx => ?_, fun x hx y hy _ => by simp at hx hy; rw [hx, hy]⟩
      simp only [List.mem_singleton] at hx; subst hx
      refine ⟨by dsimp only; omega, by dsimp only; omega, fun j h1 h2 => hs j ?_ ?_⟩ <;> dsimp only at h1 h2 <;> omega
    · simp
  | r :: rs, at', run, he, hl, hr, hs => by
    have hlt : at' < all.length := by
      rcases Nat.lt_or_ge at' all.length with h | h
      · exact h
      · rw [List.drop_eq_nil_of_le h] at he; simp at he
    have hd := List.drop_eq_getElem_cons hlt
    rw [← he] at hd
    obtain ⟨rfl, he'⟩ := List.cons.inj hd
    unfold unchangedFrom; dsimp only
    split
    · rename_i hq
      have := unchangedFrom_spec all rs (at' + 1) (run + 1) he' (by omega) (by omega) (fun j h1 h2 => by
        by_cases h : j = at'
        · subst h; exact ⟨_, List.getElem?_eq_getElem hlt, hq⟩
        · exact hs j (by omega) (by omega))
      rwa [show at' + 1 - (run + 1) = at' - run from by omega] at this
    · obtain ⟨i1, i2⟩ := unchangedFrom_spec all rs (at' + 1) 0 he' (by omega) (by omega) (fun j h1 h2 => by omega)
      generalize (if run = at' then 0 else NEAR) = head
      split
      · refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
        · rcases List.mem_append.mp hx with hx | hx
          · simp only [List.mem_singleton] at hx; subst hx
            refine ⟨by dsimp only; omega, by dsimp only; omega, fun j h1 h2 => hs j ?_ ?_⟩ <;> dsimp only at h1 h2 <;> omega
          · have := i1 x hx; exact ⟨by omega, this.2⟩
        · rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
          · simp only [List.mem_singleton] at hx hy; rw [hx, hy]
          · simp only [List.mem_singleton] at hx; subst hx; have := (i1 y hy).1; dsimp only at hxy; omega
          · simp only [List.mem_singleton] at hy; subst hy; have := (i1 x hx).1; dsimp only at hxy; omega
          · exact i2 x hx y hy hxy
      · refine ⟨fun x hx => ?_, fun x hx y hy hxy => i2 x (by simpa using hx) y (by simpa using hy) hxy⟩
        have := i1 x (by simpa using hx); exact ⟨by omega, this.2⟩

theorem unchanged_spec (rows : List Json) :
    (∀ x ∈ unchanged rows, 0 < x.2 ∧ ∀ j, x.1 ≤ j → j < x.1 + x.2 → ∃ r, rows[j]? = some r ∧ isSame r = true) ∧
      ∀ x ∈ unchanged rows, ∀ y ∈ unchanged rows, x.1 = y.1 → x = y := by
  have := unchangedFrom_spec rows rows 0 0 rfl (Nat.zero_le _) (Nat.le_refl _) (fun j h1 h2 => by omega)
  exact ⟨fun x hx => (this.1 x hx).2, this.2⟩

/-- What the table has for the row at a place is in sight. -/
theorem table_row (c : Ctx) (k : String) (rows : List Json) (old new : String) (i : Nat) (r : Json) (h : rows[i]? = some r) (n : Node)
    (hn : n ∈ diffRow c.ui.split k (old.splitOn "\n").toArray (new.splitOn "\n").toArray (changeStarts rows) (c.shutRuns k rows) r i)
    (hs : n.hides = false) : Has (c.diffTable k rows old new) n := by
  unfold Ctx.diffTable; dsimp only
  exact has_el (.tail _ (.head _)) (has_el (.tail _ (.head _)) (has_el (.head _)
    (has_el (List.mem_flatMap.mpr ⟨(r, i), List.mem_zipIdx_iff_getElem?.mpr h, hn⟩) (.here _ hs))))

/-- A row in no run that is folded stands in the table itself. -/
theorem row_open (c : Ctx) (k : String) (rows : List Json) (r : Json) (i : Nat) (split : Bool) (a b : Array String) (starts : List Nat)
    (h : ∀ x ∈ c.shutRuns k rows, ¬ (x.1 ≤ i ∧ i < x.1 + x.2)) :
    diffRow split k a b starts (c.shutRuns k rows) r i = if J.ats r 0 == "=" then [sameRow split a b r] else
      changedRow split a b r (match starts.idxOf? i with | some n => [.id (changeId k n)] | none => []) := by
  have h1 : (c.shutRuns k rows).find? (·.1 == i) = none := by
    rw [List.find?_eq_none]; intro x hx he
    have := ((unchanged_spec rows).1 x (List.mem_filter.mp hx).1).1
    have he : x.1 = i := by simpa using he
    exact h x hx ⟨by omega, by omega⟩
  have h2 : ((c.shutRuns k rows).any fun x => x.1 ≤ i && i < x.1 + x.2) = false := by
    rw [List.any_eq_false]; intro x hx; simpa using h x hx
  unfold diffRow; rw [h1]; dsimp only; rw [h2]; rfl

theorem changed_seen (split : Bool) (a b : Array String) (r : Json) (as : List Attr) (ha : as.any Attr.isHide = false) :
    ∀ n ∈ changedRow split a b r as, n.hides = false := by
  have key : ∀ (kids : H) (cls : String) (xs : List Attr), xs.any Attr.isHide = false → (el .tr kids cls xs).hides = false := by
    intro kids cls xs h; unfold el; split <;> simpa [Node.hides, Attr.isHide] using h
  unfold changedRow; dsimp only
  generalize J.ats r 0 = kind
  cases split
  · intro n hn
    simp only [Bool.false_eq_true, ite_false] at hn
    rcases List.mem_append.mp hn with hn | hn <;> (unfold when at hn; split at hn) <;> simp only [List.mem_singleton, List.not_mem_nil] at hn <;> subst hn
    · exact key _ _ _ ha
    · exact key _ _ _ (by split <;> first | exact ha | rfl)
  · intro n hn
    simp only [ite_true, List.mem_singleton] at hn; subst hn
    repeat' split
    all_goals exact key _ _ _ ha

/-- 題名: 原文の違いの表では、変わったどの行も見えていて、変わっていない行は、見えているか、「変更のない N 行を表示」の行にまとまっている

意味: まとまっている行は、どれも変わっていない行である。まとまりの行を選ぶと、そのまとまりが開く。

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この違いの名前
* `rows` — 違いの行
* `old` — 比較対象の原文
* `new` — 現在の原文
* `i` — 行の位置
* `r` — その行 -/
theorem rows_whole (c : Ctx) (k : String) (rows : List Json) (old new : String) (i : Nat) (r : Json) (h : rows[i]? = some r) :
    (J.ats r 0 = "=" ∧ Has (c.diffTable k rows old new) (sameRow c.ui.split (old.splitOn "\n").toArray (new.splitOn "\n").toArray r)) ∨
    (J.ats r 0 ≠ "=" ∧ ∃ as, ∀ n ∈ changedRow c.ui.split (old.splitOn "\n").toArray (new.splitOn "\n").toArray r as, Has (c.diffTable k rows old new) n) ∨
    (J.ats r 0 = "=" ∧ ∃ s n, s ≤ i ∧ i < s + n ∧ (∀ j, s ≤ j → j < s + n → ∃ q, rows[j]? = some q ∧ J.ats q 0 = "=") ∧
      Has (c.diffTable k rows old new) (foldRow k s n) ∧ Offers (foldRow k s n) (.put [sameKey k s] true) ∧ Says (foldRow k s n) s!"変更のない {n} 行を表示") := by
  by_cases hx : ∃ x ∈ c.shutRuns k rows, x.1 ≤ i ∧ i < x.1 + x.2
  · obtain ⟨⟨s, n⟩, hx, h1, h2⟩ := hx
    have hu := (List.mem_filter.mp hx).1
    obtain ⟨h0, hall⟩ := (unchanged_spec rows).1 _ hu
    have hq : ∀ j, s ≤ j → j < s + n → ∃ q, rows[j]? = some q ∧ J.ats q 0 = "=" := fun j a b => by
      obtain ⟨q, hq, he⟩ := hall j a b; exact ⟨q, hq, by simpa [isSame] using he⟩
    obtain ⟨q, hq1, hq2⟩ := hq i h1 h2
    rw [h] at hq1; cases hq1
    obtain ⟨q, hq3, _⟩ := hq s (Nat.le_refl _) (by dsimp only at h0; omega)
    have hf : (c.shutRuns k rows).find? (·.1 == s) = some (s, n) := by
      cases hc : (c.shutRuns k rows).find? (·.1 == s) with
      | none => have := List.find?_eq_none.mp hc _ hx; simp at this
      | some y =>
        obtain ⟨hy, he⟩ := find_of hc
        rw [(unchanged_spec rows).2 y (List.mem_filter.mp hy).1 (s, n) hu (by simpa using he)]
    have ht : Has (c.diffTable k rows old new) (foldRow k s n) :=
      table_row c k rows old new s q hq3 _ (by unfold diffRow; rw [hf]; exact .head _) rfl
    refine .inr (.inr ⟨hq2, s, n, h1, h2, hq, ht, ⟨_, has_el (.head _) (has_el (.head _) has_self), by simp [el, Node.on]⟩,
      has_el (.head _) (has_el (.head _) (has_el (.head _) (has_text _)))⟩)
  · have ho := row_open c k rows r i c.ui.split (old.splitOn "\n").toArray (new.splitOn "\n").toArray (changeStarts rows)
      (fun x hx' hc => hx ⟨x, hx', hc⟩)
    by_cases he : J.ats r 0 = "="
    · refine .inl ⟨he, table_row c k rows old new i r h _ (by rw [ho]; simp [he]) ?_⟩
      unfold sameRow; split <;> rfl
    · refine .inr (.inl ⟨he, (match (changeStarts rows).idxOf? i with | some n => [.id (changeId k n)] | none => []), fun n hn => table_row c k rows old new i r h _ (by rw [ho]; simpa [he] using hn) ?_⟩)
      exact changed_seen _ _ _ _ _ (by split <;> rfl) n hn

/-- 題名: 変わった行では、消えた文が消えた側の印の付いた所に、加わった文が加わった側の印の付いた所にある

意味: 1 列にまとめる表では、消えた文の行に「−」、加わった文の行に「＋」が付く。

変数:
* `split` — 左右に並べるか
* `a` — 比較対象の原文の行
* `b` — 現在の原文の行
* `r` — 変わった行
* `as` — 違いの場所の名前 -/
theorem changes_marked (split : Bool) (a b : Array String) (r : Json) (as : List Attr) (ha : as.any Attr.isHide = false) :
    (J.ats r 0 ≠ "+" → ∃ n ∈ changedRow split a b r as, ∃ e, Has n e ∧ .cls "r" false false ∈ e.attrs ∧
      (split = false → Says n "−") ∧ ∀ y ∈ oldSide a r, y.hides = false → Has e y) ∧
    (J.ats r 0 ≠ "-" → ∃ n ∈ changedRow split a b r as, ∃ e, Has n e ∧ .cls "a" false false ∈ e.attrs ∧
      (split = false → Says n "＋") ∧ ∀ y ∈ newSide b r, y.hides = false → Has e y) := by
  have hs : ∀ xs : List Attr, xs.any Attr.isHide = false → shut .tr xs = false := fun xs h => by simp [shut, h]
  unfold changedRow; dsimp only
  generalize J.ats r 0 = kind
  cases split
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · refine ⟨_, List.mem_append_left _ (by simp only [when, bne_iff_ne, ne_eq, h, not_false_eq_true, ite_true]; exact .head _), _, has_self ha, .head _,
        fun _ => has_el (.tail _ (.tail _ (.head _))) (has_el (.head _) (has_text _)) (hs _ ha), fun y hy hv => ?_⟩
      exact has_el (.tail _ (.tail _ (.tail _ (.head _)))) (has_el hy (.here _ hv)) (hs _ ha)
    · have hb : (if (kind == "+") = true then as else []).any Attr.isHide = false := by split <;> first | exact ha | rfl
      refine ⟨_, List.mem_append_right _ (by simp only [when, bne_iff_ne, ne_eq, h, not_false_eq_true, ite_true]; exact .head _), _, has_self hb, .head _,
        fun _ => has_el (.tail _ (.tail _ (.head _))) (has_el (.head _) (has_text _)) (hs _ hb), fun y hy hv => ?_⟩
      exact has_el (.tail _ (.tail _ (.tail _ (.head _)))) (has_el hy (.here _ hv)) (hs _ hb)
  · simp only [ite_true]
    refine ⟨fun h => ⟨_, .head _, el .td (oldSide a r) "r", ?_, .head _, by simp, fun y hy hv => has_el hy (.here _ hv)⟩,
      fun h => ⟨_, .head _, el .td (newSide b r) "a", ?_, .head _, by simp, fun y hy hv => has_el hy (.here _ hv)⟩⟩
    · split
      · exact has_el (.tail _ (.head _)) has_self (hs _ ha)
      · split
        · rename_i hk; exact absurd (by simpa using hk) h
        · exact has_el (.tail _ (.head _)) has_self (hs _ ha)
    · split
      · rename_i hk; exact absurd (by simpa using hk) h
      · split
        · exact has_el (.tail _ (.tail _ (.tail _ (.head _)))) has_self (hs _ ha)
        · exact has_el (.tail _ (.tail _ (.tail _ (.head _)))) has_self (hs _ ha)

/-! ### From change to change -/

theorem starts_spec (rows : List Json) (i : Nat) (n : Nat) (h : (changeStarts rows)[n]? = some i) :
    (∃ r, rows[i]? = some r ∧ J.ats r 0 ≠ "=") ∧ (changeStarts rows).idxOf? i = some n := by
  have hm : i ∈ changeStarts rows := List.mem_of_getElem? h
  constructor
  · unfold changeStarts at hm
    obtain ⟨⟨⟨r, b⟩, j⟩, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hx, hp⟩ := List.mem_filter.mp hx
    have hz := List.mem_zipIdx_iff_getElem?.mp hx
    obtain ⟨hr, _⟩ := List.getElem?_zip_eq_some.mp hz
    simp only [Bool.and_eq_true, bne_iff_ne] at hp
    exact ⟨r, hr, hp.1⟩
  · have hn : (changeStarts rows).Nodup := by
      unfold changeStarts
      refine List.Pairwise.sublist (List.Sublist.map _ List.filter_sublist) ?_
      rw [List.zipIdx_map_snd]; exact List.nodup_range'
    obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.idxOf?_eq_some_iff]
    refine ⟨hl, by simpa using he, fun j hj hq => ?_⟩
    exact List.pairwise_iff_getElem.mp hn j n (by omega) hl hj ((by simpa using hq : (changeStarts rows)[j] = i).trans he.symm)

/-- 題名: 原文の違いの表の「次の変更」「前の変更」を選ぶと、畳んだ行があっても、その変更の行が窓の中ほどに見える所へ移る

変数:
* `a` — ページの状態
* `f` — 操作を選んだ所
* `c` — ページを作る内容
* `n` — ページ
* `br` — 読めないデータと理由
* `k` — ページの中での、この違いの名前
* `rows` — 違いの行
* `old` — 比較対象の原文
* `new` — 現在の原文
* `count` — 変更の数
* `fwd` — 次へか、前へか -/
theorem change_reached (a : App) (f : From) (c : Ctx) (n : Node) (br : List (Need × String)) (k : String) (rows : List Json) (old new : String)
    (count : Nat) (fwd : Bool) (h : Has n (c.diffTable k rows old new)) (hb : a.base = n.fill br)
    (hi : nextChange count (a.ui.changes.lookup k) fwd < (changeStarts rows).length) :
    ∃ p y, (a.act f (.change k count fwd)).2 = [.into p true] ∧ a.base.at' p = some y ∧
      .id (changeId k (nextChange count (a.ui.changes.lookup k) fwd)) ∈ y.attrs ∧
      (a.act f (.change k count fwd)).1.ui.changes.lookup k = some (nextChange count (a.ui.changes.lookup k) fwd) := by
  have hl := List.getElem?_eq_getElem hi
  simp only [App.act]
  generalize nextChange count (a.ui.changes.lookup k) fwd = m at hi hl
  generalize (changeStarts rows)[m] = i at hl
  obtain ⟨⟨r, hr, hq⟩, hx⟩ := starts_spec rows i m hl
  have ho := row_open c k rows r i c.ui.split (old.splitOn "\n").toArray (new.splitOn "\n").toArray (changeStarts rows) (fun x hx' hc => by
    obtain ⟨q, hq1, hq2⟩ := ((unchanged_spec rows).1 x (List.mem_filter.mp hx').1).2 i hc.1 hc.2
    rw [hr] at hq1; cases hq1; exact hq (by simpa [isSame] using hq2))
  rw [hx] at ho
  have hw : ∃ e ∈ changedRow c.ui.split (old.splitOn "\n").toArray (new.splitOn "\n").toArray r [.id (changeId k m)], .id (changeId k m) ∈ e.attrs := by
    unfold changedRow; dsimp only
    generalize J.ats r 0 = kind
    cases c.ui.split
    · by_cases hk : kind = "+"
      · subst hk; exact ⟨_, List.mem_append_right _ (.head _), by simp [el, Node.attrs]⟩
      · exact ⟨_, List.mem_append_left _ (by simp only [when, bne_iff_ne, ne_eq, hk, not_false_eq_true, ite_true]; exact .head _), by simp [el, Node.attrs]⟩
    · exact ⟨_, .head _, by repeat' split
                            all_goals simp [el, Node.attrs]⟩
  obtain ⟨e, he, hid⟩ := hw
  have ht := table_row c k rows old new i r hr e (by rw [ho]; simpa [hq] using he) (changed_seen _ _ _ _ _ rfl e he)
  obtain ⟨p, y, hp, hy, hs⟩ := id_found (changeId k m) (has_fill br (h.trans ht)) ((on_fill br e).2 _ hid)
  rw [← hb] at hp hy
  exact ⟨p, y, by rw [hp], hy, hs, by simp⟩

end Flowtract.Viewer
