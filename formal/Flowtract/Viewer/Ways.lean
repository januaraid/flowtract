import Flowtract.Viewer.Screen
import Flowtract.Viewer.Operations
import Flowtract.Viewer.Results

/-!
# Flowtract.Viewer.Ways — finding one's way

The identifiers in the purpose tree, the navigation folded away and opened again, the table of contents of a page, and the
version of Lean a catalog was made with.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

/-! ## Identifiers in the purpose tree -/

/-- 題名: 目的ツリーの目標と手段の行には、その目標や手段のデータにある識別子が、そのままある

意味: 行が開いていても閉じていてもよい。識別子は、並び順からも、行の位置からも作らない。

変数:
* `c` — ページを作る内容
* `n` — 示す段の数の限り
* `g` — 目標、手段 -/
theorem goal_identifier (c : Ctx) (n : Nat) (g : Json) (h : goalDepth g ≠ 0) : Says (c.goalRow (n + 1) g) (J.s g "id") := by
  unfold Ctx.goalRow; dsimp only; unfold row
  refine block_head (k := el .span [.text (J.s g "id")] "gid") ?_ (has_el (.head _) (has_text _))
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp [when, h]))))

/-! ## The navigation folded away -/

theorem screen_fold (c : Ctx) (v : View) : Offers (c.screen v) .fold := by
  obtain ⟨i, t, m, h⟩ := screen_around c v; rw [h]
  exact ⟨_, has_el (.head _) (has_el (.tail _ (.head _)) has_self), by simp [el, Node.on]⟩

/-- 題名: 横の一覧を畳むボタンと開くボタンは同じもので、畳んでいる間も、どの画面にもある

変数:
* `a` — ページの状態 -/
theorem fold_there (a : App) (h : Running a) : Offers a.shown .fold := by
  obtain ⟨c, hs⟩ := running_screen a h; exact hs.offers _ (screen_fold c _)

/-- 題名: 一覧の開閉のボタンが変えるのは、一覧を畳んでいるかどうかだけで、もう一度選ぶと元の状態に戻る

意味: 開いているページ、塊の開閉、一覧の幅、用語の説明は変わらない。

変数:
* `a` — ページの状態
* `f` — 選ばれた要素 -/
theorem fold_turns (a : App) (f : From) :
    (a.act f .fold).1 = { a with ui.folded := !a.ui.folded } ∧ ((a.act f .fold).1.act f .fold).1 = a := by
  refine ⟨rfl, ?_⟩; simp [App.act]

theorem settleProject_folded (a : App) : a.settleProject.ui.folded = a.ui.folded := by
  unfold App.settleProject; dsimp only
  repeat' split
  all_goals rfl

theorem settle_folded : ∀ (n : Nat) (a : App), (App.settle n a).1.ui.folded = a.ui.folded
  | 0, a => settleProject_folded a
  | n + 1, a => by
    have h := settleProject_folded a
    unfold App.settle; simp only; split
    · rw [settle_folded n]; exact h
    · exact h

/-- 題名: 一覧を畳んだことは、別のページへ移っても、カタログを開き直しても保たれる

意味: 畳むか開くと、そのことをブラウザーに残し、開き直したときは、残っているものに従う。何も残っていなければ、開いている。

変数:
* `a` — ページの状態
* `f` — 選ばれた要素
* `hash` — アドレス
* `state` — 履歴に残した記録
* `parts` — ページが持つデータの部品
* `window` — 窓の幅
* `kept` — ブラウザーに残っている、名前と値の並び -/
theorem fold_stays (a : App) (f : From) (hash : String) (state : Json) (parts : List String) (window : Nat) (kept : List (String × String)) :
    (a.go hash state).ui.folded = a.ui.folded ∧
      (a.act f .fold).2 = [.store false "flowtract.side.folded" (if (a.act f .fold).1.ui.folded then "1" else "0")] ∧
      (update a (.start parts hash state window kept)).1.ui.folded = (kept.lookup "flowtract.side.folded" == some "1") := by
  refine ⟨rfl, by cases hf : a.ui.folded <;> simp [App.act, hf], ?_⟩
  unfold update App.answer App.refresh; dsimp only
  simp only [reduceCtorEq, ite_false]
  exact (settle_folded 64 _).trans rfl

/-- 題名: 一覧を畳むか開くと、読んでいた所の画面の中での高さが前後で測られ、ずれた分だけページが動く

意味: ページの状態は、ずれを直すときには変わらない。測るのはブラウザーで、読んでいた所は、本文の見えている部分で最初に始まる要素である。

変数:
* `a` — ページの状態
* `p` — 選ばれた場所。一覧を畳むか開くボタン
* `before` — 前の高さ
* `top` — 後の高さ -/
theorem fold_position (a : App) (p : Path) (before top : Int) (h : .fold ∈ (choice (hits a.base p)).acts) :
    (update a (.click p)).2.reading = some contentPath ∧
      (update a (.moved before top)).2.cmds = (if top = before then [] else [.shift (top - before)]) ∧
      (update a (.moved before top)).1 = a := by
  refine ⟨?_, rfl, rfl⟩
  simp only [update]; unfold App.choose; dsimp only
  have he : (choice (hits a.base p)).acts.isEmpty = false := by
    cases hc : (choice (hits a.base p)).acts with
    | nil => simp [hc] at h
    | cons => rfl
  rw [he]; simp [h]

/-! ## The table of contents -/

/-- 意味: ページの中の場所にある、見えている要素。隠れた要素の中と、閉じた塊の見出しのほかには、見えている要素は無い。

What stands at a place of a page, if it is in sight there. -/
def Node.sees : Node → List Nat → Option Node
  | n, [] => if n.hides then none else some n
  | .el t as _ ks, i :: p => (seen t as ks)[i]?.bind (·.sees p)
  | _, _ :: _ => none

/-- What stands at a place in sight is on the page, at that place; and whatever is on the page stands at one. -/
theorem sees_has : ∀ (p : List Nat) (n x : Node), n.sees p = some x → Has n x ∧ n.at' p = some x
  | [], n, x, h => by
    unfold Node.sees at h; split at h
    · simp at h
    · rename_i hh; cases h; exact ⟨.here _ (by simpa using hh), rfl⟩
  | i :: p, .el t as on ks, x, h => by
    simp only [Node.sees, Option.bind_eq_some_iff] at h
    obtain ⟨k, hk, hx⟩ := h
    obtain ⟨h1, h2⟩ := sees_has p k x hx
    refine ⟨.kid (List.mem_of_getElem? hk) h1, ?_⟩
    have : ks[i]? = some k := by
      unfold seen at hk; split at hk
      · simp at hk
      · split at hk
        · rw [List.getElem?_take] at hk; split at hk
          · exact hk
          · simp at hk
        · exact hk
    simp [Node.at', Node.kids, this, h2]
  | _ :: _, .text _, _, h => by simp [Node.sees] at h
  | _ :: _, .wait _, _, h => by simp [Node.sees] at h

theorem has_sees {n x : Node} (h : Has n x) : ∃ p, n.sees p = some x := by
  induction h with
  | here n h => exact ⟨[], by simp [Node.sees, h]⟩
  | kid hk _ ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hk
    exact ⟨i :: p, by simp [Node.sees, hi, hp]⟩

/-- A heading of a section in sight, at a place of a page. -/
def IsHeading (n : Node) (h : Heading) : Prop := ∃ as on, n.sees h.1 = some (.el .h2 as on h.2)

theorem sees_nil (n : Node) (x : Node) : n.sees [] = some x ↔ n.hides = false ∧ n = x := by
  cases n <;> simp [Node.sees]

/-- The way in a list of elements that begins at another place. -/
def moveBy (i : Nat) : List Nat → List Nat
  | [] => []
  | j :: q => (i + j) :: q

mutual
theorem heads_spec : ∀ n : Node, ∃ hs : List Heading,
    (∀ at' acc, n.heads at' acc = (hs.map fun h => (at'.reverse ++ h.1, h.2)).reverse ++ acc) ∧
      (∀ h, h ∈ hs ↔ IsHeading n h) ∧ hs.Pairwise (·.1 < ·.1)
  | .text _ => ⟨[], by simp [Node.heads], by
      rintro ⟨p, ks⟩; cases p <;> simp [IsHeading, Node.sees], .nil⟩
  | .wait _ => ⟨[], by simp [Node.heads], by
      rintro ⟨p, ks⟩; cases p <;> simp [IsHeading, Node.sees], .nil⟩
  | .el t as on ks => by
    by_cases hh : as.any Attr.isHide = true
    · refine ⟨[], by simp [Node.heads, hh], ?_, .nil⟩
      rintro ⟨p, ls⟩
      cases p <;> simp [IsHeading, Node.sees, Node.hides, seen, hh]
    · have hh' : as.any Attr.isHide = false := by simpa using hh
      obtain ⟨gs, h1, h2, h3⟩ : ∃ gs : List Heading,
          (∀ at' acc, (if (t == .details && !as.any Attr.isOpened) = true then Node.headsFirst at' ks acc else Node.headss at' 0 ks acc)
            = (gs.map fun h => (at'.reverse ++ h.1, h.2)).reverse ++ acc) ∧
          (∀ h, h ∈ gs ↔ ∃ j q k, h.1 = j :: q ∧ (seen t as ks)[j]? = some k ∧ IsHeading k (q, h.2)) ∧ gs.Pairwise (·.1 < ·.1) := by
        by_cases hd : (t == .details && !as.any Attr.isOpened) = true
        · simp only [hd, ite_true]
          obtain ⟨gs, h1, h2, h3⟩ := headsFirst_spec ks
          exact ⟨gs, h1, by simpa [seen, hh', hd] using h2, h3⟩
        · simp only [hd]
          obtain ⟨gs, h1, h2, h3⟩ := headss_spec ks
          refine ⟨gs, fun at' acc => ?_, by simpa [seen, hh', hd] using h2, h3⟩
          have e := h1 at' 0 acc
          simp only [Bool.false_eq_true, ite_false]; rw [e]; congr 2
          refine List.map_congr_left fun h hm => ?_
          obtain ⟨j, q, _, he, _⟩ := (h2 h).mp hm
          simp [he, moveBy]
      by_cases ht : t = .h2
      · refine ⟨([], ks) :: gs, fun at' acc => ?_, ?_, ?_⟩
        · unfold Node.heads; simp only [hh', ht, ite_true, Bool.false_eq_true, ite_false]
          have := h1 at' ((at'.reverse, ks) :: acc)
          simp only [ht] at this; rw [this]; simp
        · rintro ⟨p, ls⟩
          cases p with
          | nil =>
            have : ([], ls) ∉ gs := fun hm => by obtain ⟨j, q, k, he, _⟩ := (h2 _).mp hm; simp at he
            simp only [List.mem_cons, this, or_false, Prod.mk.injEq, true_and, IsHeading, sees_nil, Node.hides, hh', ht, Node.el.injEq]
            exact ⟨fun h => ⟨as, on, by simp [h]⟩, fun ⟨_, _, h⟩ => h.2.2.symm⟩
          | cons i p =>
            simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or, h2]
            simp [IsHeading, Node.sees, Option.bind_eq_some_iff]
            constructor
            · rintro ⟨_, _, ⟨rfl, rfl⟩, k, hk, as, on, hx⟩; exact ⟨as, on, k, hk, hx⟩
            · rintro ⟨as, on, k, hk, hx⟩; exact ⟨_, _, ⟨rfl, rfl⟩, k, hk, as, on, hx⟩
        · refine .cons (fun h hm => ?_) h3
          obtain ⟨j, q, k, he, _⟩ := (h2 _).mp hm
          rw [he]; exact List.nil_lt_cons _ _
      · refine ⟨gs, fun at' acc => ?_, ?_, h3⟩
        · unfold Node.heads; simp only [hh', ht, Bool.false_eq_true, ite_false]; exact h1 at' acc
        · rintro ⟨p, ls⟩
          cases p with
          | nil =>
            have : ([], ls) ∉ gs := fun hm => by obtain ⟨j, q, k, he, _⟩ := (h2 _).mp hm; simp at he
            simp [IsHeading, sees_nil, Node.hides, hh', ht, this]
          | cons i p =>
            simp only [h2]
            simp [IsHeading, Node.sees, Option.bind_eq_some_iff]
            constructor
            · rintro ⟨_, _, ⟨rfl, rfl⟩, k, hk, as, on, hx⟩; exact ⟨as, on, k, hk, hx⟩
            · rintro ⟨as, on, k, hk, hx⟩; exact ⟨_, _, ⟨rfl, rfl⟩, k, hk, as, on, hx⟩
theorem headsFirst_spec : ∀ ks : List Node, ∃ hs : List Heading,
    (∀ at' acc, Node.headsFirst at' ks acc = (hs.map fun h => (at'.reverse ++ h.1, h.2)).reverse ++ acc) ∧
      (∀ h, h ∈ hs ↔ ∃ j q k, h.1 = j :: q ∧ (ks.take 1)[j]? = some k ∧ IsHeading k (q, h.2)) ∧ hs.Pairwise (·.1 < ·.1)
  | [] => ⟨[], by simp [Node.headsFirst], by simp, .nil⟩
  | k :: ks => by
    obtain ⟨hs, h1, h2, h3⟩ := heads_spec k
    refine ⟨hs.map fun h => (0 :: h.1, h.2), fun at' acc => ?_, ?_, ?_⟩
    · simp only [Node.headsFirst]; rw [h1]; simp [Function.comp_def]
    · rintro ⟨p, ls⟩
      simp only [List.mem_map, h2, Prod.mk.injEq]
      constructor
      · rintro ⟨h, hh, rfl, rfl⟩; exact ⟨0, h.1, k, rfl, by simp, hh⟩
      · rintro ⟨j, q, k', rfl, hk, hh⟩
        cases j with
        | zero => simp at hk; subst hk; exact ⟨(q, ls), hh, rfl, rfl⟩
        | succ j => simp at hk
    · exact List.pairwise_map.mpr (h3.imp fun h => List.cons_lt_cons_iff.mpr (.inr ⟨rfl, h⟩))
theorem headss_spec : ∀ ks : List Node, ∃ hs : List Heading,
    (∀ at' i acc, Node.headss at' i ks acc = (hs.map fun h => (at'.reverse ++ moveBy i h.1, h.2)).reverse ++ acc) ∧
      (∀ h, h ∈ hs ↔ ∃ j q k, h.1 = j :: q ∧ ks[j]? = some k ∧ IsHeading k (q, h.2)) ∧ hs.Pairwise (·.1 < ·.1)
  | [] => ⟨[], by simp [Node.headss], by simp, .nil⟩
  | k :: ks => by
    obtain ⟨hs, h1, h2, h3⟩ := heads_spec k
    obtain ⟨gs, g1, g2, g3⟩ := headss_spec ks
    refine ⟨(hs.map fun h => (0 :: h.1, h.2)) ++ gs.map fun h => (moveBy 1 h.1, h.2), fun at' i acc => ?_, ?_, ?_⟩
    · simp only [Node.headss]; rw [g1, h1]
      simp only [List.map_append, List.map_map, List.reverse_append, List.append_assoc]
      congr 1
      · congr 1; refine List.map_congr_left fun h _ => ?_
        dsimp only [Function.comp]
        rcases h.1 with _ | ⟨j, q⟩
        · rfl
        · simp only [moveBy]; rw [Nat.add_assoc]
      · congr 2; refine List.map_congr_left fun h _ => ?_
        simp [moveBy]
    · rintro ⟨p, ls⟩
      simp only [List.mem_append, List.mem_map, h2, g2, Prod.mk.injEq]
      constructor
      · rintro (⟨h, hh, rfl, rfl⟩ | ⟨h, ⟨j, q, k', he, hk, hh⟩, rfl, rfl⟩)
        · exact ⟨0, h.1, k, rfl, by simp, hh⟩
        · exact ⟨j + 1, q, k', by simp [he, moveBy, Nat.add_comm], by simpa using hk, hh⟩
      · rintro ⟨j, q, k', rfl, hk, hh⟩
        cases j with
        | zero => simp at hk; subst hk; exact .inl ⟨(q, ls), hh, rfl, rfl⟩
        | succ j => exact .inr ⟨(j :: q, ls), ⟨j, q, k', rfl, by simpa using hk, hh⟩, by simp [moveBy, Nat.add_comm], rfl⟩
    · refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr (h3.imp fun h => List.cons_lt_cons_iff.mpr (.inr ⟨rfl, h⟩)), ?_, ?_⟩
      · refine List.pairwise_map.mpr (g3.imp fun {x y} h => ?_)
        cases hx : x.1 with
        | nil => cases hy : y.1 with
          | nil => rw [hx, hy] at h; exact absurd h (List.lt_irrefl _)
          | cons => simp [moveBy]
        | cons a as => cases hy : y.1 with
          | nil => rw [hx, hy] at h; exact absurd h (List.not_lt_nil _)
          | cons b bs =>
            rw [hx, hy] at h; simp only [moveBy]
            rcases List.cons_lt_cons_iff.mp h with h | ⟨h, h'⟩
            · exact List.cons_lt_cons_iff.mpr (.inl (by omega))
            · exact List.cons_lt_cons_iff.mpr (.inr ⟨by omega, h'⟩)
      · intro x hx y hy
        obtain ⟨h, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
        obtain ⟨j, q, _, he, _⟩ := (g2 _).mp hg
        rw [he]; exact List.cons_lt_cons_iff.mpr (.inl (by omega))
end

/-- 題名: 目次の元になる見出しの並びは、ページに見えている節の見出しのすべてで、ほかのものは無く、ページの順に 1 度ずつ並ぶ

変数:
* `n` — ページ
* `h` — 見出し。その場所と中身 -/
theorem headings_whole (n : Node) : (∀ h, h ∈ headings n ↔ IsHeading n h) ∧ (headings n).Pairwise (·.1 < ·.1) := by
  obtain ⟨hs, h1, h2, h3⟩ := heads_spec n
  have : headings n = hs := by unfold headings; rw [h1]; simp
  rw [this]; exact ⟨h2, h3⟩

mutual
theorem plain_chars : ∀ n : Node, n.plain.chars = n.chars
  | .text _ => rfl
  | .wait _ => rfl
  | .el _ _ _ ks => by simp only [Node.plain, Node.chars]; exact plains_chars ks
theorem plains_chars : ∀ ks : List Node, Node.charss (Node.plains ks) = Node.charss ks
  | [] => rfl
  | k :: ks => by simp only [Node.plains, Node.charss]; rw [plain_chars k, plains_chars ks]
end

/-- 題名: 目次の項目は見出しと同じ数だけあり、どの位置の項目も、同じ位置の見出しの文字をそのまま示し、その見出しへ移る操作を持つ

変数:
* `n` — ページ
* `i` — 位置
* `h` — その位置の見出し -/
theorem toc_entries (n : Node) : (tocItems n).length = (headings n).length ∧
    ∀ i h, (headings n)[i]? = some h → ∃ e, (tocItems n)[i]? = some e ∧ e.chars = Node.charss h.2 ∧ Offers e (.heading i) := by
  refine ⟨by simp [tocItems], fun i h hi => ⟨_, by simp [tocItems, hi]; rfl, ?_, ?_⟩⟩
  · simp [button, el, Node.chars, Node.charss, plains_chars]
  · exact ⟨_, has_el (.head _) has_self, by simp [el, Node.on]⟩

mutual
theorem heads_fill (b : List (Need × String)) : ∀ (n : Node) (at' : List Nat) (acc : List Heading),
    (n.fill b).heads at' (acc.map fun h => (h.1, Node.fills b h.2)) = (n.heads at' acc).map fun h => (h.1, Node.fills b h.2)
  | .text _, _, _ => by simp [Node.fill, Node.heads]
  | .wait ns, at', acc => by
    simp only [Node.fill, Node.heads]
    split <;> simp [el, tn, Node.heads, Node.headss, Attr.isHide]
  | .el t as on ks, at', acc => by
    simp only [Node.fill, Node.heads]
    split
    · rfl
    · by_cases ht : t = .h2
      · simp only [ht, ite_true]
        rw [show ((at'.reverse, Node.fills b ks) :: acc.map fun h => (h.1, Node.fills b h.2))
          = ((at'.reverse, ks) :: acc).map fun h => (h.1, Node.fills b h.2) from rfl]
        split
        · exact headsFirst_fill b ks at' _
        · exact headss_fill b ks at' 0 _
      · simp only [ht, ite_false]
        split
        · exact headsFirst_fill b ks at' _
        · exact headss_fill b ks at' 0 _
theorem headsFirst_fill (b : List (Need × String)) : ∀ (ks : List Node) (at' : List Nat) (acc : List Heading),
    Node.headsFirst at' (Node.fills b ks) (acc.map fun h => (h.1, Node.fills b h.2))
      = (Node.headsFirst at' ks acc).map fun h => (h.1, Node.fills b h.2)
  | [], _, _ => by simp [Node.fills, Node.headsFirst]
  | k :: _, at', acc => by simp only [Node.fills, Node.headsFirst]; exact heads_fill b k _ _
theorem headss_fill (b : List (Need × String)) : ∀ (ks : List Node) (at' : List Nat) (i : Nat) (acc : List Heading),
    Node.headss at' i (Node.fills b ks) (acc.map fun h => (h.1, Node.fills b h.2))
      = (Node.headss at' i ks acc).map fun h => (h.1, Node.fills b h.2)
  | [], _, _, _ => by simp [Node.fills, Node.headss]
  | k :: ks, at', i, acc => by simp only [Node.fills, Node.headss]; rw [heads_fill b k, headss_fill b ks]
end

/-- A reason in a place that cannot be read adds no heading and takes none. -/
theorem headings_fill (b : List (Need × String)) (n : Node) :
    headings (n.fill b) = (headings n).map fun h => (h.1, Node.fills b h.2) := by
  have := heads_fill b n [] []
  simp only [List.map_nil] at this
  unfold headings; rw [this, List.map_reverse]

theorem toc_seen (c : Ctx) (v : View) (br : List (Need × String)) (a : App) (hb : a.base = (c.screen v).fill br) :
    ∃ m, a.headings.length = (headings m).length ∧ (SECTIONS < (headings m).length → Has (c.screen v) (c.toc m)) := by
  obtain ⟨i, t, m, h⟩ := screen_around c v
  refine ⟨m, ?_, fun hl => ?_⟩
  · have : a.base.at' contentPath = some (m.fill br) := by
      rw [hb, h]; simp [Ctx.around, contentPath, el, Node.fill, Node.fills, Node.at', Node.kids]
    simp [App.headings, this, headings_fill]
  · rw [h]
    refine has_el (.tail _ (.head _)) (has_el (.tail _ (.tail _ (.head _))) (has_el (.head _) (.here _ ?_)))
    simp [Ctx.toc, hl, el, Node.hides, Attr.isHide]

/-- 題名: 節の見出しが多いページには、どれにも目次があり、目次を開くと、どの見出しへ移る操作もある

意味: 目次は初めは閉じている。見出しの多いページとは、見えている節の見出しが 4 つ以上のページである。

変数:
* `a` — ページの状態
* `i` — 見出しの位置 -/
theorem toc_there (a : App) (h : Running a) (hl : SECTIONS < a.headings.length) :
    (∃ y, Has a.shown y ∧ y.on.block = some ("toc", false)) ∧
      (a.ui.opens.lookup "toc" = some true → ∀ i, i < a.headings.length → Offers a.shown (.heading i)) := by
  obtain ⟨c, br, hs, hb⟩ := running_base a h
  obtain ⟨m, hm, ht⟩ := toc_seen c _ br a hb
  rw [hm] at hl ⊢
  have ht := ht hl
  have hn : shut .nav ((if (headings m).length > SECTIONS then [] else [Attr.hide]) ++ [.label "このページの目次"]) = false := by
    simp [hl]; rfl
  constructor
  · obtain ⟨y, hy, ho, _⟩ := hs.parts _ (ht.trans (has_el (.head _) block_seen hn))
    exact ⟨y, hy, by rw [ho]; rfl⟩
  · intro ho i hi
    have hu : c.ui.opens = a.ui.opens := by have := congrArg Ui.opens hs.turned; exact this
    obtain ⟨e, he, _, hx⟩ := (toc_entries m).2 i _ (List.getElem?_eq_getElem hi)
    refine hs.offers _ (.of (ht.trans (has_el (.head _) (block_body ?_ (.head _) has_self) hn)) ?_)
    · simp [Ctx.isOpen, hu, ho]
    · obtain ⟨z, hz, hz'⟩ := hx
      exact ⟨z, has_el (List.mem_of_getElem? he) hz, hz'⟩

/-- 題名: 目次の項目を選ぶと、同じ位置の見出しそのものが見える所へページが動き、キーボードの位置もそこへ移る

意味: 見出しが、開閉できる塊の見出しであるときは、キーボードの位置は、その塊を開閉する行へ移る。

変数:
* `a` — ページの状態
* `f` — 選ばれた要素
* `i` — 項目の位置
* `h` — 同じ位置の見出し -/
theorem toc_leads (a : App) (f : From) (i : Nat) (h : Heading) (hi : a.headings[i]? = some h) :
    (∃ q, (a.act f (.heading i)).2 = [.into (contentPath ++ h.1) false, .focus q] ∧
      (q = contentPath ++ h.1 ∨ q = (contentPath ++ h.1).dropLast ∧ ∃ as on ks, a.base.at' q = some (.el .summary as on ks))) ∧
      ∃ as on, a.base.at' (contentPath ++ h.1) = some (.el .h2 as on h.2) := by
  refine ⟨⟨a.holder (contentPath ++ h.1), by simp only [App.act, hi], ?_⟩, ?_⟩
  · unfold App.holder; split
    · rename_i as on ks hs; exact .inr ⟨rfl, as, on, ks, hs⟩
    · exact .inl rfl
  unfold App.headings at hi
  cases hm : a.base.at' contentPath with
  | none => simp [hm] at hi
  | some m =>
    simp only [hm, Option.map_some, Option.getD_some] at hi
    obtain ⟨as, on, hx⟩ := ((headings_whole m).1 h).mp (List.mem_of_getElem? hi)
    refine ⟨as, on, ?_⟩
    have at_append : ∀ (p q : List Nat) (n : Node), n.at' (p ++ q) = (n.at' p).bind (·.at' q) := by
      intro p q
      induction p with
      | nil => intro n; simp [Node.at']
      | cons j p ih => intro n; simp only [List.cons_append, Node.at', ih, Option.bind_assoc]
    rw [at_append, hm]; exact (sees_has _ _ _ hx).2

/-! ## The version of Lean -/

/-- 題名: 概要のページには「カタログを作った環境」の塊がいつもあり、閉じている間は見出しだけで、開くと Lean の版が出る

意味: 塊は、読む人が開くまで閉じている。版は、カタログのデータに記録されたものである。

変数:
* `c` — ページを作る内容
* `b` — その塊 -/
theorem made_with (c : Ctx) : ∃ b, Has c.projectPage b ∧ b.on.block = some ("f:made", true) ∧
    (c.kept "f:made" = false → b.chars = "カタログを作った環境") ∧
      (c.kept "f:made" = true → J.s (J.get c.P.cat "project") "lean" ≠ "" → Says b (J.s (J.get c.P.cat "project") "lean")) := by
  refine ⟨c.kfold "made" ["カタログを作った環境"] fun _ =>
    [dl [kv "Lean の版" (textOr (J.s (J.get c.P.cat "project") "lean") "記録されていない")]], ?_, rfl, ?_, ?_⟩
  · unfold Ctx.projectPage; dsimp only
    exact has_el (List.mem_append_right _ (List.mem_append_right _ (.head _))) block_seen
  · intro h
    simp [Ctx.kfold, h, block, el, Node.chars, Node.charss]
  · intro h hl
    refine block_body h (.head _) (has_el (k := el .dd [.text (J.s (J.get c.P.cat "project") "lean")]) ?_ (has_el (.head _) (has_text _)))
    simp [kv, textOr, hl]

end Flowtract.Viewer
