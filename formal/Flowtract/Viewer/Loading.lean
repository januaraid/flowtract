import Flowtract.Viewer.Offered

/-!
# Flowtract.Viewer.Loading — a page says that it is loading only while something it asked for is still to come

About `App.settle` and `App.refresh`, which the module runs after every message that changes the page.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)
open Std (HashMap HashSet)

/-- A part the page carries that was neither read nor found damaged. -/
def Store.Due (s : Store) (p : String) : Prop := s.has.contains p = true ∧ s.bytes[p]? = none ∧ s.failed[p]? = none

/-- The parts of two stores are the same. -/
def Store.Alike (s t : Store) : Prop := s.has = t.has ∧ s.bytes = t.bytes ∧ s.failed = t.failed

theorem Store.Alike.due {s t : Store} (h : s.Alike t) {p : String} (hp : s.Due p) : t.Due p := by
  obtain ⟨h1, h2, h3⟩ := h; unfold Store.Due at *; rw [← h1, ← h2, ← h3]; exact hp

theorem Store.Alike.trans {s t u : Store} (h : s.Alike t) (h' : t.Alike u) : s.Alike u :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

namespace Store

theorem part_load {s : Store} {path : String} {ps : List String} (h : s.part path = .load ps) : ps = [path] ∧ s.Due path := by
  unfold part at h
  split at h
  · simp at h
  · rename_i hb; split at h
    · simp at h
    · rename_i hf; split at h
      · rename_i hh; simp only [Asked.load.injEq] at h; exact ⟨h.symm, hh, hb, hf⟩
      · simp at h

theorem project_load {s : Store} {id : String} {ps : List String} (h : s.project id = .load ps) : ps ≠ [] ∧ ∀ p ∈ ps, s.Due p := by
  unfold project at h; dsimp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · rename_i hf
    simp only [Asked.load.injEq] at h; subst h
    refine ⟨by simpa using hf, fun p hp => ?_⟩
    obtain ⟨_, hp⟩ := List.mem_filter.mp hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', HashMap.contains_eq_isSome_getElem?, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hp
    exact ⟨by rw [HashMap.contains_eq_isSome_getElem?]; exact hp.1.1, hp.1.2, hp.2⟩
  split at h
  · simp at h
  · rename_i hl
    simp only [Asked.load.injEq] at h; subst h
    obtain ⟨rfl, hd⟩ := part_load hl
    exact ⟨by simp, by simpa using hd⟩
  · split at h
    · simp at h
    split at h
    · simp at h
    rename_i hn
    generalize (HAppend.hAppend (α := List String) (β := List String) (γ := List String) _ (if J.has _ _ = true then _ else _)) = paths at h hn
    split at h
    · rename_i hf
      simp only [Asked.load.injEq] at h; subst h
      refine ⟨by simpa using hf, fun p hp => ?_⟩
      obtain ⟨hm, hp⟩ := List.mem_filter.mp hp
      have hx := List.findSome?_eq_none_iff.mp hn p hm
      cases hq : s.part p with
      | broken why => simp [hq] at hx
      | load qs => exact (part_load hq).2
      | is b =>
        unfold part at hq; split at hq
        · rename_i hb; simp [HashMap.contains_eq_isSome_getElem?, hb] at hp
        · split at hq
          · simp at hq
          · split at hq <;> simp at hq
    · simp at h

theorem entry_alike (s : Store) (path : String) (inside : List String) (name : String) : s.Alike (s.entry path inside name).1 := by
  unfold entry; split
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩

theorem entry_load {s : Store} {path : String} {inside : List String} {name : String} {ps : List String}
    (h : (s.entry path inside name).2 = .load ps) : ps ≠ [] ∧ ∀ p ∈ ps, s.Due p := by
  unfold entry at h; split at h
  · simp at h
  · rename_i hl
    simp only [Asked.load.injEq] at h; subst h
    obtain ⟨rfl, hd⟩ := part_load hl; exact ⟨by simp, by simpa using hd⟩
  · simp at h

theorem take_spec (s : Store) (id name : String) (put : Known → Option Json → Known) (place : String → Nat → Option (String × List String)) :
    s.Alike (resolve.take s id name put place).1 ∧
      ∀ ps, (resolve.take s id name put place).2 = .load ps → ps ≠ [] ∧ ∀ p ∈ ps, s.Due p := by
  unfold resolve.take; split
  · exact ⟨⟨rfl, rfl, rfl⟩, by simp⟩
  · split
    · exact ⟨⟨rfl, rfl, rfl⟩, by simp⟩
    · rename_i path inside _
      have ha := entry_alike s (base id ++ path) inside name
      have hl := @entry_load s (base id ++ path) inside name
      split <;> rename_i he <;> rw [he] at ha hl
      · exact ⟨⟨ha.1, ha.2.1, ha.2.2⟩, by simp⟩
      · exact ⟨ha, fun ps h => hl (by simpa using h)⟩
      · exact ⟨ha, by simp⟩

theorem resolve_spec (s : Store) (need : Need) : s.Alike (s.resolve need).1 ∧
    (∀ ps, (s.resolve need).2 = .load ps → ps ≠ [] ∧ ∀ p ∈ ps, s.Due p) ∧
    ((s.resolve need).2 = .names → ∃ id x, need = .decl id x ∨ need = .reading id x ∨ need = .forms id x) := by
  have one : ∀ {path ps qs}, s.part path = .load ps → Found.load ps = .load qs → qs ≠ [] ∧ ∀ p ∈ qs, s.Due p := by
    intro path ps qs h he; cases he; obtain ⟨rfl, hd⟩ := part_load h; exact ⟨by simp, by simpa using hd⟩
  cases need with
  | part path =>
    unfold resolve; dsimp only; split
    · refine ⟨?_, by simp, by simp⟩
      dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
    · rename_i h; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => one h, by simp⟩
    · exact ⟨⟨rfl, rfl, rfl⟩, by simp, by simp⟩
  | names id =>
    unfold resolve; dsimp only; split
    · exact ⟨⟨rfl, rfl, rfl⟩, by simp, by simp⟩
    · rename_i h; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => one h, by simp⟩
    · exact ⟨⟨rfl, rfl, rfl⟩, by simp, by simp⟩
  | decl id x => exact ⟨(take_spec ..).1, (take_spec ..).2, fun _ => ⟨id, x, .inl rfl⟩⟩
  | reading id x => exact ⟨(take_spec ..).1, (take_spec ..).2, fun _ => ⟨id, x, .inr (.inl rfl)⟩⟩
  | forms id x => exact ⟨(take_spec ..).1, (take_spec ..).2, fun _ => ⟨id, x, .inr (.inr rfl)⟩⟩

end Store

/-- What is known of a need after it was looked for: something was read, or parts are to come, or the names have to be made, or
there is a reason why it cannot be had. -/
def Found.Settled (f : Found) (x : Need) : Prop := f.more = true ∨ f.load ≠ [] ∨ f.names = true ∨ (f.broken.lookup x).isSome = true

structure Found.Good (s : Store) (f : Found) : Prop where
  alike : s.Alike f.store
  due : ∀ p ∈ f.load, s.Due p

theorem add_good (now : Bool) (s : Store) (f : Found) (x : Need) (h : f.Good s) :
    (f.add now x).Good s ∧ (f.add now x).Settled x ∧ ∀ y, f.Settled y → (f.add now x).Settled y := by
  have key : ∀ g : Found, g = (match f.store.resolve x with
      | (s, .known) => { f with store := s, more := true }
      | (s, .load ps) => { f with store := s, load := f.load ++ ps }
      | (s, .names) => match x with
        | .decl id _ | .reading id _ | .forms id _ =>
          if now then { f with store := (s.resolve (.names id)).1, more := true } else { f with store := s, names := true }
        | _ => { f with store := s }
      | (s, .broken why) => { f with store := s, broken := (x, why) :: f.broken }) →
      g.Good s ∧ g.Settled x ∧ ∀ y, f.Settled y → g.Settled y := by
    rintro g rfl
    obtain ⟨ha, hl, hn⟩ := f.store.resolve_spec x
    cases hr : f.store.resolve x with
    | mk t r =>
      rw [hr] at ha hl hn
      cases r with
      | known => exact ⟨⟨h.alike.trans ha, h.due⟩, .inl rfl, fun _ _ => .inl rfl⟩
      | load ps =>
        obtain ⟨h1, h2⟩ := hl ps rfl
        refine ⟨⟨h.alike.trans ha, fun p hp => ?_⟩, .inr (.inl (by simp [h1])), fun y hy => ?_⟩
        · rcases List.mem_append.mp hp with hp | hp
          · exact h.due p hp
          · have := h2 p hp
            obtain ⟨a, b, c⟩ := h.alike; unfold Store.Due at *; rw [a, b, c]; exact this
        · rcases hy with hy | hy | hy | hy
          · exact .inl hy
          · exact .inr (.inl (by simp [h1]))
          · exact .inr (.inr (.inl hy))
          · exact .inr (.inr (.inr hy))
      | names =>
        have go : ∀ id, (if now then { f with store := (t.resolve (.names id)).1, more := true } else { f with store := t, names := true } : Found).Good s ∧
            (if now then { f with store := (t.resolve (.names id)).1, more := true } else { f with store := t, names := true } : Found).Settled x ∧
            ∀ y, f.Settled y → (if now then { f with store := (t.resolve (.names id)).1, more := true } else { f with store := t, names := true } : Found).Settled y := by
          intro id; split
          · exact ⟨⟨(h.alike.trans ha).trans (t.resolve_spec _).1, h.due⟩, .inl rfl, fun _ _ => .inl rfl⟩
          · exact ⟨⟨h.alike.trans ha, h.due⟩, .inr (.inr (.inl rfl)), fun _ _ => .inr (.inr (.inl rfl))⟩
        obtain ⟨id, n, rfl | rfl | rfl⟩ := hn rfl <;> exact go id
      | broken why =>
        refine ⟨⟨h.alike.trans ha, h.due⟩, .inr (.inr (.inr (by simp))), fun y hy => ?_⟩
        rcases hy with hy | hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.inl hy))
        · refine .inr (.inr (.inr ?_)); simp only [List.lookup_cons]; split <;> simp [hy]
  unfold Found.add; split
  · exact ⟨⟨h.alike, h.due⟩, .inr (.inr (.inl rfl)), fun _ _ => .inr (.inr (.inl rfl))⟩
  · exact key _ rfl

theorem fold_good (now : Bool) (s : Store) : ∀ (xs : List Need) (f : Found), f.Good s →
    (xs.foldl (Found.add now) f).Good s ∧ (∀ x ∈ xs, (xs.foldl (Found.add now) f).Settled x) ∧
      (∀ y, f.Settled y → (xs.foldl (Found.add now) f).Settled y) ∧ f.load ⊆ (xs.foldl (Found.add now) f).load
  | [], f, h => ⟨h, by simp, fun _ h => h, fun _ h => h⟩
  | x :: xs, f, h => by
    obtain ⟨h1, h2, h3⟩ := add_good now s f x h
    obtain ⟨i1, i2, i3, i4⟩ := fold_good now s xs (f.add now x) h1
    refine ⟨i1, fun y hy => ?_, fun y hy => i3 y (h3 y hy), fun p hp => i4 ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact i3 _ h2
      · exact i2 y hy
    · unfold Found.add; repeat' split
      all_goals first | exact hp | exact List.mem_append_left _ hp

/-! ## The places that wait -/

mutual
theorem needs_grow (x : Need) : ∀ (n : Node) (acc : HashSet Need), x ∈ acc → x ∈ n.needs acc
  | .text _, _, h => by simpa only [Node.needs] using h
  | .wait ns, acc, h => by
    simp only [Node.needs]
    induction ns generalizing acc with
    | nil => exact h
    | cons y ys ih => exact ih _ (HashSet.mem_insert.mpr (.inr h))
  | .el _ _ _ ks, acc, h => by simp only [Node.needs]; exact needss_grow x ks acc h
theorem needss_grow (x : Need) : ∀ (ks : List Node) (acc : HashSet Need), x ∈ acc → x ∈ Node.needss ks acc
  | [], _, h => by simpa only [Node.needss] using h
  | k :: ks, acc, h => by simp only [Node.needss]; exact needss_grow x ks _ (needs_grow x k acc h)
end

theorem needss_mem (x : Need) (k : Node) (hx : ∀ acc, x ∈ k.needs acc) : ∀ (ks : List Node) (acc : HashSet Need), k ∈ ks → x ∈ Node.needss ks acc
  | j :: ks, acc, h => by
    simp only [Node.needss]
    rcases List.mem_cons.mp h with rfl | h
    · exact needss_grow x ks _ (hx acc)
    · exact needss_mem x k hx ks _ h

theorem wait_needs (x : Need) (ns : List Need) (h : x ∈ ns) : ∀ acc, x ∈ (Node.wait ns).needs acc := by
  simp only [Node.needs]
  induction ns with
  | nil => simp at h
  | cons y ys ih =>
    intro acc
    rcases List.mem_cons.mp h with rfl | h
    · have := needs_grow x (.wait ys) (acc.insert x) (HashSet.mem_insert_self ..)
      simpa only [Node.needs, List.foldl_cons] using this
    · exact ih h _

theorem mem_fills (b : List (Need × String)) : ∀ (ks : List Node) (k : Node), k ∈ Node.fills b ks → ∃ j ∈ ks, k = j.fill b
  | j :: ks, k, h => by
    simp only [Node.fills] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨j, .head _, rfl⟩
    · obtain ⟨i, hi, he⟩ := mem_fills b ks k h; exact ⟨i, .tail _ hi, he⟩

/-- A place that still waits after the reasons were filled in waits for data no reason was given for, and that the page asks for. -/
theorem still_waits (b : List (Need × String)) (ns : List Need) {N y : Node} (h : Has N y) : ∀ n : Node, N = n.fill b → y = .wait ns →
    ∀ x ∈ ns, b.lookup x = none ∧ ∀ acc, x ∈ n.needs acc := by
  induction h with
  | here N _ =>
    rintro n rfl hy x hx
    cases n with
    | text s => simp [Node.fill] at hy
    | el t as on ks => simp [Node.fill] at hy
    | wait ms =>
      simp only [Node.fill] at hy
      split at hy
      · simp [el] at hy
      · rename_i hn; cases hy
        exact ⟨List.findSome?_eq_none_iff.mp hn x hx, wait_needs x _ hx⟩
  | @kid t as on ks k y hk hh ih =>
    rintro n he hy x hx
    have hk := seen_sub hk
    cases n with
    | text s => simp [Node.fill] at he
    | wait ms =>
      simp only [Node.fill] at he
      split at he
      · simp only [el, Node.el.injEq] at he
        obtain ⟨_, _, _, rfl⟩ := he
        simp only [List.mem_singleton] at hk; subst hk; subst hy
        cases hh
      · simp at he
    | el t' as' on' ks' =>
      simp only [Node.fill, Node.el.injEq] at he
      obtain ⟨_, _, _, rfl⟩ := he
      obtain ⟨j, hj, rfl⟩ := mem_fills b _ k hk
      have := ih j rfl hy x hx
      exact ⟨this.1, fun acc => by simp only [Node.needs]; exact needss_mem x j this.2 ks' acc hj⟩

/-! ## The state -/

theorem view_load (a : App) : (a.view.1 = .coming → a.view.2.2 ≠ []) ∧ ∀ p ∈ a.view.2.2, a.store.Due p := by
  have hl : ∀ p ∈ (match a.store.part "projects.json" with | .load ps => ps | _ => [] : List String), a.store.Due p := by
    split
    · rename_i h; obtain ⟨rfl, hd⟩ := Store.part_load h; simpa using hd
    · simp
  unfold App.view; dsimp only
  split
  · split
    · simp
    · refine ⟨fun h => ?_, hl⟩
      dsimp only at h ⊢
      intro he; rw [he] at h; simp at h
  · exact ⟨by simp, hl⟩
  · split
    · exact ⟨by simp, hl⟩
    · rename_i h; obtain ⟨h1, h2⟩ := Store.project_load h
      exact ⟨fun _ => by simp [h1], fun p hp => (List.mem_append.mp hp).elim (hl p) (h2 p)⟩
    · exact ⟨by simp, hl⟩

theorem seek_good (a : App) : a.seek.Good a.store ∧ (∀ x, x ∈ a.page.needs ∅ → a.seek.Settled x) ∧ a.view.2.2 ⊆ a.seek.load := by
  unfold App.seek
  rw [HashSet.fold_eq_foldl_toList]
  obtain ⟨h1, h2, _, h4⟩ := fold_good a.names a.store (a.page.needs ∅).toList { store := a.store, load := a.view.2.2 }
    ⟨⟨rfl, rfl, rfl⟩, (view_load a).2⟩
  exact ⟨h1, fun x hx => h2 x (HashSet.mem_toList.mpr hx), h4⟩

/-- The page says that something is still to come: instead of the page, or in a place of it. -/
def App.Waiting (a : App) : Prop := a.view.1 = .coming ∨ ∃ ns, ns ≠ [] ∧ Has a.base (.wait ns)

theorem settle_waits : ∀ (n : Nat) (a : App), (App.settle n a).1.Waiting →
    (App.settle n a).2.2 = true ∨ ∃ p ∈ (App.settle n a).2.1, (App.settle n a).1.store.Due p
  | 0, _, _ => .inl rfl
  | n + 1, a, h => by
    unfold App.settle at h ⊢; dsimp only at h ⊢
    split
    · rename_i hm; rw [ite_eq_left hm] at h; exact settle_waits n _ h
    · rename_i hm; rw [ite_eq_right hm] at h
      generalize a.settleProject = a at *
      obtain ⟨hg, hs, hv⟩ := seek_good a
      have fin : a.seek.load ≠ [] ∨ a.seek.names = true := by
        rcases h with h | ⟨ns, hn, h⟩
        · have := (view_load a).1 h
          exact .inl fun he => this (List.subset_nil.mp (he ▸ hv))
        · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil ns hn
          have hb : (a.make a.seek.broken).base = a.page.fill a.seek.broken := by
            unfold App.make; dsimp only; split
            · rename_i h; rw [List.isEmpty_iff.mp h, fill_nil]
            · rfl
          rw [hb] at h
          obtain ⟨h1, h2⟩ := still_waits _ ns h _ rfl rfl x hx
          rcases hs x (h2 _) with h | h | h | h
          · exact absurd h hm
          · exact .inl h
          · exact .inr h
          · simp [h1] at h
      rcases fin with h | h
      · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h
        exact .inr ⟨p, List.mem_eraseDups.mpr hp, hg.due p hp⟩
      · exact .inl h

theorem asked_all (ps : List String) (m : HashMap String Unit) (p : String) (h : m.contains p = true ∨ p ∈ ps) :
    (ps.foldl (fun m p => m.insert p ()) m).contains p = true := by
  induction ps generalizing m with
  | nil => simpa using h
  | cons q ps ih =>
    refine ih _ ?_
    rw [HashMap.contains_insert]
    rcases h with h | h
    · simp [h]
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact .inr h

theorem settleProject_asked (a : App) : a.settleProject.asked = a.asked := by
  unfold App.settleProject; repeat' split
  all_goals first | rfl | (dsimp only; split <;> rfl)

theorem settle_asked : ∀ (n : Nat) (a : App), (App.settle n a).1.asked = a.asked
  | 0, a => settleProject_asked a
  | n + 1, a => by
    unfold App.settle; dsimp only; split
    · exact (settle_asked n _).trans (settleProject_asked a)
    · exact settleProject_asked a

/-- 題名: ページが「読み込み中」を示すのは、頼んだデータがまだ届いていないか、続きを読む回が決まっているときだけである

意味: 必要なデータが揃ったのに「読み込み中」や「…」のまま残ることはない。届いていないデータの部品は、このページが持っていて、まだ届いておらず、
読めないとも分かっていないもので、すでにブラウザに頼んであるか、この回で頼む。読めないと分かった部品の所には、「読み込み中」ではなく理由を示す。

変数:
* `a` — ページの状態 -/
theorem waiting_ends (a : App) (h : a.refresh.1.Waiting) :
    .again ∈ a.refresh.2 ∨ ∃ p, a.refresh.1.store.Due p ∧ a.refresh.1.asked.contains p = true ∧ (a.asked.contains p = false → .load p ∈ a.refresh.2) := by
  have hw : (App.settle 64 a).1.Waiting := h
  have he : a.refresh.1.store = (App.settle 64 a).1.store := rfl
  have hq := settle_asked 64 a
  rcases settle_waits 64 a hw with h | ⟨p, hp, hd⟩
  · refine .inl ?_
    unfold App.refresh; dsimp only; rw [h]; simp
  · refine .inr ⟨p, he ▸ hd, ?_, fun hn => ?_⟩
    · unfold App.refresh; dsimp only
      refine asked_all _ _ p ?_
      cases hc : (App.settle 64 a).1.asked.contains p with
      | true => exact .inl rfl
      | false => exact .inr (List.mem_filter.mpr ⟨hp, by simp only [hc, Bool.not_false]⟩)
    · unfold App.refresh; dsimp only
      repeat refine List.mem_append_left _ ?_
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hp, by rw [hq, hn]; rfl⟩)

end Flowtract.Viewer
