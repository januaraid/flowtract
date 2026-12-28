import Flowtract.GoogleSql.Tree.Script.Said.Acts
import Flowtract.GoogleSql.Tree.Script.ReferenceInto

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Jobs — the tables that outside processing writes

Every table is a `Job`: its rows come from the call of the function of the contract, or, where that function reads the table itself, from a table in which the result was kept before anything was written.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each SqlType)
open Control (Flow Out)

variable {α : Type} {W : World} {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Γ : Scene} {Can : List Nat × Reading α → Nat → Meaning → Prop} {c : Nat}

/-! ## A row that is written twice -/

theorem writtenNull_again (t : SqlType) : Core.Row.write [t.writtenNull] [t] = some [t.writtenNull] := by
  cases t <;> rfl

mutual
theorem write_again : ∀ (d e : Core.Datum) (t : SqlType), d.write t = some e → e.write t = some e
  | .float x, e, t, h => by
    cases t
    case float64 => cases h; simp only [Core.Datum.write, Core.plusZero_again]
    all_goals cases h; rfl
  | .arr xs, e, t, h => by
    cases t
    case array t =>
      simp only [Core.Datum.write, Option.map_eq_some_iff] at h
      obtain ⟨ys, h1, rfl⟩ := h
      simp only [Core.Datum.write, writeElems_again xs ys t h1, Option.map_some]
    all_goals cases h; rfl
  | .struct xs, e, t, h => by
    cases t
    case struct fs =>
      simp only [Core.Datum.write, Option.map_eq_some_iff] at h
      obtain ⟨ys, h1, rfl⟩ := h
      simp only [Core.Datum.write, writeFields_again xs ys _ h1, Option.map_some]
    all_goals cases h; rfl
  | .bool _, e, t, h | .int _, e, t, h | .str _, e, t, h | .date _, e, t, h | .timestamp _, e, t, h | .json _, e, t, h | .numeric _, e, t, h | .bignumeric _, e, t, h | .bytes _, e, t, h
  | .time _, e, t, h | .datetime _, e, t, h | .interval .., e, t, h | .geography _, e, t, h | .range .., e, t, h => by cases t <;> cases h <;> rfl
theorem writeElems_again : ∀ (xs ys : List Value) (t : SqlType), Core.Datum.writeElems xs t = some ys → Core.Datum.writeElems ys t = some ys
  | [], _, _, h => by cases h; rfl
  | none :: _, _, _, h => by simp [Core.Datum.writeElems] at h
  | some d :: xs, ys, t, h => by
    unfold Core.Datum.writeElems at h
    split at h
    · rename_i d' xs' h1 h2
      cases h
      unfold Core.Datum.writeElems
      rw [write_again d d' t h1, writeElems_again xs xs' t h2]
    · cases h
theorem writeFields_again : ∀ (xs ys : List Value) (ts : List SqlType), Core.Datum.writeFields xs ts = some ys → Core.Datum.writeFields ys ts = some ys
  | [], _, _, h => by unfold Core.Datum.writeFields at h; cases h; unfold Core.Datum.writeFields; rfl
  | x :: xs, _, [], h => by unfold Core.Datum.writeFields at h; cases h; unfold Core.Datum.writeFields; rfl
  | none :: xs, ys, t :: ts, h => by
    unfold Core.Datum.writeFields at h
    obtain ⟨zs, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    have h2 := writeFields_again xs zs ts h1
    cases hn : t.writtenNull with
    | none => unfold Core.Datum.writeFields; rw [h2, hn]; rfl
    | some d =>
      have : d.write t = some d := by cases t <;> cases hn; rfl
      unfold Core.Datum.writeFields; rw [this, h2]
  | some d :: xs, ys, t :: ts, h => by
    unfold Core.Datum.writeFields at h
    split at h
    · rename_i d' xs' h1 h2
      cases h
      unfold Core.Datum.writeFields
      rw [write_again d d' t h1, writeFields_again xs xs' ts h2]
    · cases h
end

theorem writeFields_cells : ∀ {r v : List Value} {ts : List SqlType}, Core.Row.write r ts = some v → r.length = ts.length → ∀ (k : Nat) x t, r[k]? = some x → ts[k]? = some t → ∃ y, v[k]? = some y ∧ Core.Row.write [x] [t] = some [y]
  | [], _, _, _, _, k, x, t, hx, _ => by simp at hx
  | _ :: _, _, [], _, hl, _, _, _, _, _ => by simp at hl
  | a :: r, v, u :: ts, h, hl, k, x, t, hx, ht => by
    obtain ⟨y, zs, rfl, h1, h2⟩ := writeFields_cons h
    cases k with
    | zero => cases hx; cases ht; exact ⟨y, rfl, h1⟩
    | succ k => exact writeFields_cells h2 (by simpa using hl) k x t hx ht

/-- 題名: 結果の全部を書き込んでから、選んだ列をテーブルに書き込んだものは、選んだ列を直接書き込んだものと同じである

変数:
* `u` — 結果の行
* `pos0`、`ts0` — 初めに書き込む列の、位置と型
* `pos1` — その中から選ぶ列
* `pos`、`ts` — 選んだ列の、結果の中の位置と型 -/
theorem write_chosen {u r0 v0 r v : List Value} {pos0 pos1 pos : List Nat} {ts0 ts : List SqlType} (h0 : pos0.mapM (u[·]?) = some r0) (h1 : Core.Row.write r0 ts0 = some v0) (hl : pos0.length = ts0.length)
    (hp : pos1.mapM (pos0[·]?) = some pos) (ht : pos1.mapM (ts0[·]?) = some ts) (h2 : pos.mapM (u[·]?) = some r) (h3 : Core.Row.write r ts = some v) : pos1.mapM (v0[·]?) = some v := by
  have e0 := mapM_some.1 h0
  have hl0 : r0.length = ts0.length := by rw [← Each.length e0]; exact hl
  refine mapM_some.2 ?_
  replace hp := mapM_some.1 hp
  replace ht := mapM_some.1 ht
  replace h2 := mapM_some.1 h2
  clear h0
  induction pos1 generalizing pos ts r v with
  | nil => match pos, ts, r, v, hp, ht, h2, h3 with | [], [], [], v, _, _, _, h3 => cases h3; trivial
  | cons k pos1 ih =>
    match pos, ts, r, hp, ht, h2 with
    | p :: pos, t :: ts, x :: r, ⟨hp, hp'⟩, ⟨ht, ht'⟩, ⟨h2, h2'⟩ =>
      obtain ⟨y, zs, rfl, h4, h5⟩ := writeFields_cons h3
      obtain ⟨x', h6, h7⟩ := each_index e0 hp
      cases h7.symm.trans h2
      obtain ⟨y', h8, h9⟩ := writeFields_cells h1 hl0 k _ t h6 ht
      cases h4.symm.trans h9
      exact ⟨h8, ih h5 hp' ht' h2'⟩

theorem writeAll_again {ts : List SqlType} {us c : List (List Value)} (h : writeAll ts us = some c) : writeAll ts c = some c := by
  unfold writeAll at h ⊢
  rw [mapM_some] at h ⊢
  induction us generalizing c with
  | nil => match c, h with | [], _ => trivial
  | cons u us ih => match c, h with | v :: c, ⟨h1, h2⟩ => exact ⟨writeFields_again u v ts h1, ih h2⟩

theorem mapM_perm {β γ : Type} {f : β → Option γ} {l l' : List β} (h : l.Perm l') : ∀ {k' : List γ}, l'.mapM f = some k' → ∃ k, l.mapM f = some k ∧ k.Perm k' := by
  induction h with
  | nil => exact fun h => ⟨_, h, .refl _⟩
  | cons x _ ih =>
    intro k' h
    match k', mapM_some.1 h with
    | y :: k', ⟨h1, h2⟩ =>
      obtain ⟨k, h3, h4⟩ := ih (mapM_some.2 h2)
      exact ⟨y :: k, mapM_some.2 ⟨h1, mapM_some.1 h3⟩, h4.cons y⟩
  | swap x y l =>
    intro k' h
    match k', mapM_some.1 h with
    | a :: b :: k', ⟨h1, h2, h3⟩ => exact ⟨b :: a :: k', mapM_some.2 ⟨h2, h1, h3⟩, .swap a b k'⟩
  | trans _ _ ih1 ih2 =>
    intro k' h
    obtain ⟨k, h1, h2⟩ := ih2 h
    obtain ⟨k0, h3, h4⟩ := ih1 h1
    exact ⟨k0, h3, h4.trans h2⟩

/-- 題名: 結果の全部を別のテーブルに取っておいてから、選んだ列を入れたテーブルの内容は、結果から直接に作った内容として許される

変数:
* `t` — 結果の行
* `c0` — 取っておいた内容
* `d` — 直接に作った内容 -/
theorem becomes_twice {t c0 d : List (List Value)} {pos0 pos1 pos : List Nat} {ts0 ts : List SqlType} (hl : pos0.length = ts0.length) (hp : pos1.mapM (pos0[·]?) = some pos) (ht : pos1.mapM (ts0[·]?) = some ts)
    (h0 : Becomes pos0 ts0 t c0) (h : Becomes pos ts t d) : Becomes pos1 ts c0 d := by
  obtain ⟨rows0, us0, h1, h2, h3⟩ := h0
  obtain ⟨rows, us, h4, h5, h6⟩ := h
  -- the rows in the order in which they were kept
  obtain ⟨d', h7, h8⟩ := mapM_perm h5.symm h6
  have key : ∀ {t rows0 rows : List (List Value)}, Each (fun (u : List Value) r => pos0.mapM (u[·]?) = some r) t rows0 → Each (fun (u : List Value) r => pos.mapM (u[·]?) = some r) t rows →
      ∀ {d' c1 : List (List Value)}, Each (fun r v => Core.Row.write r ts = some v) rows d' → Each (fun r v => Core.Row.write r ts0 = some v) rows0 c1 → Each (fun (u : List Value) v => pos1.mapM (u[·]?) = some v) c1 d' := by
    intro t
    induction t with
    | nil => intro rows0 rows a b d' c1 e f; match rows0, rows, d', c1, a, b, e, f with | [], [], [], [], _, _, _, _ => trivial
    | cons u t ih =>
      intro rows0 rows a b d' c1 e f
      match rows0, rows, d', c1, a, b, e, f with
      | _ :: _, _ :: _, _ :: _, _ :: _, ⟨a, a'⟩, ⟨b, b'⟩, ⟨e, e'⟩, ⟨f, f'⟩ => exact ⟨write_chosen a f hl hp ht b e, ih a' b' e' f'⟩
  obtain ⟨c1, h9, h10⟩ := mapM_perm h2.symm h3
  have h11 := mapM_some.2 (key (mapM_some.1 h1) (mapM_some.1 h4) (mapM_some.1 h7) (mapM_some.1 h9))
  obtain ⟨d1, h12, h13⟩ := mapM_perm h10.symm h11
  exact ⟨d1, d, h12, (h8.symm.trans h13.symm), writeAll_again h6⟩

/-! ## The tables of one call -/

/-- 意味: 外の処理が書くテーブル 1 つの、読んだ文。`asked` は契約の関数の呼び出し、`pos` と `ts` は、列ごとの、答えの中の位置と型。関数がこのテーブル自身を読むときは、`first` の文が、先に結果を一時テーブル `temp`（読む列は、初めの
`width` 個のうち）に取っておく。`pos0` と `ts0` は、その列、`pos1` は、その中から選ぶ列。 -/
structure Job (α : Type) where
  first : List (List Nat × Reading α) := []
  writes : List (List Nat × Reading α)
  asked : Asked
  pos : List Nat
  types : List SqlType
  table : String
  temp : Option (String × Nat) := none
  pos0 : List Nat := []
  types0 : List SqlType := []
  pos1 : List Nat := []

/-- 意味: 文が行を読むもの。 -/
def Job.source (j : Job α) : Source := match j.temp with
  | none => .asked j.asked
  | some (n, w) => .kept n w

/-- 意味: 文が選ぶ列の位置。 -/
def Job.chosen (j : Job α) : List Nat := match j.temp with
  | none => j.pos
  | some _ => j.pos1

/-- 意味: `c` のどの行も、型 `ts` の列の値であって、書き込んでも変わらないこと。 -/
def Even (ts : List SqlType) (c : List (List Value)) : Prop := ∀ r ∈ c, r.length = ts.length ∧ Core.Row.write r ts = some r

/-- 意味: 読んだ文が、`Job` の述べるとおりのものであること。`fits` は、書かれる行が、テーブルの内容について分かっていることに反しないこと。 -/
structure Job.Read (P : String → Bool) (wr : String → Prop) (Γ : Scene) (hs : List (String × Ty)) (j : Job α) : Prop where
  writes : Writes hs j.source j.chosen j.types j.table (j.writes.map (·.2))
  table : P j.table = false ∧ wr j.table
  inside : ∀ p ∈ j.pos, p < j.asked.width
  length : j.chosen.length = j.types.length
  fits : ∀ c, Even j.types c → Γ.holds j.table (some (some c))
  first : match j.temp with
    | none => j.first = []
    | some (n, w) => Writes hs (.asked j.asked) j.pos0 j.types0 n (j.first.map (·.2)) ∧ P n = true ∧ n ∉ Γ.vars.map (·.1) ∧ n ∉ hs.map (·.1) ∧ j.pos0.length = j.types0.length ∧ w ≤ j.types0.length ∧
        j.pos1.mapM (j.pos0[·]?) = some j.pos ∧ j.pos1.mapM (j.types0[·]?) = some j.types ∧ (∀ p ∈ j.pos0, p < j.asked.width) ∧ ∀ p ∈ j.pos1, p < j.types0.length

/-- 意味: テーブル 1 つに起きること。`content` は新しい内容、`kept` は、取っておいた内容。`good` と `held` は、それぞれ、失敗とは限らないこと。 -/
structure Fate where
  content : List (List Value)
  kept : List (List Value) := []
  good : Prop
  held : Prop := True

/-- 意味: `A` が答えに許されるもののとき、テーブル `j` に起きることとして許されるもの。 -/
def Fate.Of (A : Except Err (List (List Value)) → Prop) (j : Job α) (f : Fate) : Prop := match j.temp with
  | none => Comes A (Becomes j.pos j.types) f.content f.good
  | some _ => Comes A (Becomes j.pos0 j.types0) f.kept f.held ∧ (f.held → Comes (· = .ok f.kept) (Becomes j.pos1 j.types) f.content f.good)

/-- 意味: テーブルに、何が起きても失敗とは限らないこと。 -/
def Fate.Fine (j : Job α) (f : Fate) : Prop := f.good ∧ (j.temp.isSome = true → f.held)

variable {A : Except Err (List (List Value)) → Prop} {hs : List (String × Ty)}

/-- 意味: 取っておいた内容のどの行も、一時テーブルの列の数だけ値を持つこと。 -/
def Fate.Even (j : Job α) (f : Fate) : Prop := j.temp.isSome = true → f.held → ∀ u ∈ f.kept, u.length = j.types0.length

theorem becomes_even {pos : List Nat} {ts : List SqlType} {t c : List (List Value)} (hl : pos.length = ts.length) (h : Becomes pos ts t c) : ∀ u ∈ c, u.length = ts.length := by
  obtain ⟨rows, us, h1, h2, h3⟩ := h
  intro v hv
  obtain ⟨u, hu, h4⟩ := Each.of_mem (mapM_some.1 h3) v hv
  obtain ⟨w, _, h5⟩ := Each.of_mem (mapM_some.1 h1) u (h2.mem_iff.1 hu)
  rw [write_len h4, ← Each.length (mapM_some.1 h5), hl]

theorem becomes_fit {pos : List Nat} {ts : List SqlType} {t c : List (List Value)} (hl : pos.length = ts.length) (h : Becomes pos ts t c) : Even ts c := fun r hr => by
  refine ⟨becomes_even hl h r hr, ?_⟩
  obtain ⟨_, _, _, _, h3⟩ := h
  obtain ⟨u, _, h4⟩ := Each.of_mem (mapM_some.1 h3) r hr
  exact writeFields_again u r ts h4

/-- Whatever is answered, something happens; and an error does not end well. -/
theorem fate_some {j : Job α} (hj : j.Read P wr Γ hs) {r : Except Err (List (List Value))} (h : A r) : ∃ f : Fate, f.Of A j ∧ f.Even j ∧ ((∃ e, r = .error e) → ¬ f.Fine j) := by
  have h0 := hj.first
  unfold Fate.Of Fate.Fine Fate.Even
  cases ht : j.temp with
  | none =>
    obtain ⟨d, g, h1, h2⟩ := comes_some (F := Becomes j.pos j.types) h
    exact ⟨⟨d, [], g, True⟩, h1, nofun, fun ⟨e, he⟩ h => by obtain ⟨_, h, _⟩ := h2 h.1; rw [he] at h; cases h⟩
  | some n =>
    rw [ht] at h0
    obtain ⟨d0, g0, h1, h2⟩ := comes_some (F := Becomes j.pos0 j.types0) h
    obtain ⟨d, g, h3, -⟩ := comes_some (A := (· = .ok d0)) (F := Becomes j.pos1 j.types) (r := .ok d0) rfl
    exact ⟨⟨d, d0, g, g0⟩, ⟨h1, fun _ => h3⟩, fun _ hg => by obtain ⟨_, _, h⟩ := h2 hg; exact becomes_even h0.2.2.2.2.1 h,
      fun ⟨e, he⟩ h => by obtain ⟨_, h, _⟩ := h2 (h.2 rfl); rw [he] at h; cases h⟩

theorem becomes_or {pos : List Nat} {ts : List SqlType} {t : List (List Value)} (h : A (.ok t)) : ∃ d g, Comes A (Becomes pos ts) d g ∧ (g → Becomes pos ts t d) := by
  obtain ⟨d, g, h1, h2⟩ := comes_some (F := Becomes pos ts) h
  exact ⟨d, g, h1, fun hg => by obtain ⟨_, e, h⟩ := h2 hg; cases e; exact h⟩

/-- 題名: 契約の関数の答えから許される内容は、読んだ文からも許されるか、文が失敗しうる

変数:
* `j` — テーブルのために読んだ文
* `t` — 答えの行
* `d` — 許される内容 -/
theorem fate_of {j : Job α} (hj : j.Read P wr Γ hs) {t d : List (List Value)} (h : A (.ok t)) (hd : Becomes j.pos j.types t d) : ∃ f : Fate, f.Of A j ∧ f.Even j ∧ f.content = d := by
  have h1 := hj.first
  unfold Fate.Of Fate.Even
  cases ht : j.temp with
  | none => exact ⟨⟨d, [], True, True⟩, .inl ⟨trivial, t, h, hd⟩, nofun, rfl⟩
  | some n =>
    rw [ht] at h1
    obtain ⟨_, _, _, _, hl, _, hp, hq, _⟩ := h1
    obtain ⟨d0, g, h2, h3⟩ := becomes_or (pos := j.pos0) (ts := j.types0) h
    exact ⟨⟨d, d0, True, g⟩, ⟨h2, fun hg => .inl ⟨trivial, _, rfl, becomes_twice hl hp hq (h3 hg) hd⟩⟩, fun _ hg => becomes_even hl (h3 hg), rfl⟩

/-- 意味: 状態 `t` で、取っておいた値と、`l` のテーブルのために読むものが、`s` のとおりであること。取っておいた結果は、`kept` のとおりである。 -/
def Standing (s : State) (hs : List (String × Ty)) (l : List (Job α × Fate)) (t : State) : Prop := (∀ h ∈ hs, t.lookup h.1 = s.lookup h.1) ∧
  ∀ x ∈ l, match x.1.temp with
    | none => ∀ i ∈ (Source.asked x.1.asked).names, t.lookup i = s.lookup i
    | some n => x.2.held ∧ t.lookup n.1 = some (some x.2.kept)

/-- 意味: テーブルの、先に書くものが、後に読むものに無いこと。 -/
def Apart : List (Job α) → Prop
  | [] => True
  | j :: l => (∀ i ∈ l, i.temp = none → j.table ∉ (Source.asked i.asked).names) ∧ Apart l

/-- 意味: 書かれたテーブルを加えた状態。 -/
def Memory.wrote (m : Memory) (l : List (Job α × Fate)) : Memory := l.foldl (fun m x => { m with tables := (x.1.table, some x.2.content) :: m.tables }) m

theorem Like.write {m : Memory} {s : State} (h : Like W S P wr Γ m s) {n : String} (hn : P n = false) (hw : wr n) (d : Option (List (List Value))) (hd : Γ.holds n (some d)) : Like W S P wr Γ { m with tables := (n, d) :: m.tables } ((n, d) :: s) where
  tables := fun k => by
    by_cases e : k = n
    · subst e; exact .inl (by simp)
    · rw [lookup_past e, lookup_past e]; exact h.tables k
  clean := fun k hk => by
    have e : k ≠ n := fun e => by rw [e, hn] at hk; cases hk
    exact (lookup_past e).trans (h.clean k hk)
  scope := h.scope
  names := h.names
  vars := fun x hx => by
    obtain ⟨h1, h2⟩ := h.vars x hx
    have e : x.name ≠ n := fun e => by rw [e, hn] at h1; cases h1
    exact ⟨h1, (lookup_past e).trans h2⟩
  funs := h.funs
  rest := h.rest
  saved := h.saved
  zone := h.zone
  wrote := ⟨fun k hk => by
    by_cases e : k = n
    · exact e ▸ hw
    · exact h.wrote.1 k (by rwa [show List.lookup k ((n, d) :: m.tables) = _ from lookup_past e] at hk), h.wrote.2⟩
  holds := fun k => by
    by_cases e : k = n
    · subst e; rw [show List.lookup k ((k, d) :: m.tables) = some d by simp]; exact hd
    · rw [show List.lookup k ((n, d) :: m.tables) = _ from lookup_past e]; exact h.holds k

/-- 題名: 外の処理が書くテーブルのために読んだ文は、順に、どのテーブルにも許される内容を書いて終わるか、失敗しうる

変数:
* `l` — テーブルと、起きること
* `s` — 文の前の状態
* `m` — 書かれた状態 -/
theorem goes_tables {M : Meaning} {s : State} {vs : List Value} (hvs : Each (fun (h : String × Ty) v => s.lookup h.1 = some (some [[heldAs h.2 v]])) hs vs) (hP : ∀ h ∈ hs, P h.1 = true) :
    ∀ {l : List (Job α × Fate)} {m : Memory}, (∀ x ∈ l, x.1.Read P wr Γ hs ∧ (∀ a ∈ x.1.writes, Can a c M) ∧ x.2.Even x.1) → Apart (l.map (·.1)) →
      (∀ x ∈ l, x.2.Of ((Source.asked x.1.asked).Answers M (s.tables (S M)) vs) x.1) →
      Goes W S P wr Γ Can c (Standing s hs l) (fun _ => True) m (m.wrote l) (∀ x ∈ l, x.2.good) ((l.flatMap (·.1.writes)).foldr .stmt .done)
  | [], m, _, _, _ => (Goes.nil fun _ _ => trivial).weaken (fun _ h => h) fun _ => nofun
  | (j, f) :: l, m, hj, ha, hA => by
    obtain ⟨hr, hM, hk⟩ := hj (j, f) List.mem_cons_self
    dsimp only at hr hM hk
    have hof := hA (j, f) List.mem_cons_self
    dsimp only at hof
    have rest := goes_tables (m := { m with tables := (j.table, some f.content) :: m.tables }) hvs hP (fun x hx => hj x (List.mem_cons_of_mem _ hx)) ha.2 fun x hx => hA x (List.mem_cons_of_mem _ hx)
    rw [List.flatMap_cons, foldr_append]
    refine Goes.weaken (Goes.append (g := f.good) (K1 := Standing s hs l) ?_ rest) (fun _ h => h) fun h x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ h.1) (h.2 x)
    -- what is read later is not written now
    have keeps : ∀ t, Standing s hs ((j, f) :: l) t → Standing s hs l ((j.table, some f.content) :: t) := fun t ht => by
      refine ⟨fun h hh => (lookup_past fun e => ?_).trans (ht.1 h hh), fun x hx => ?_⟩
      · have := hP h hh; rw [e, hr.table.1] at this; cases this
      · have h1 := ht.2 x (List.mem_cons_of_mem _ hx)
        cases hx' : x.1.temp with
        | none =>
          rw [hx'] at h1
          exact fun i hi => (lookup_past fun e => ha.1 x.1 (List.mem_map_of_mem hx) hx' (by rw [← e]; exact hi)).trans (h1 i hi)
        | some n =>
          rw [hx'] at h1
          have h2 := (hj x (List.mem_cons_of_mem _ hx)).1.first
          rw [hx'] at h2
          exact ⟨h1.1, (lookup_past fun e => by have := h2.2.1; rw [e, hr.table.1] at this; cases this).trans h1.2⟩
    have same : ∀ t t' : State, (∀ k, t'.lookup k = t.lookup k) → Standing s hs l t → Standing s hs l t' := fun t t' he ht =>
      ⟨fun h hh => (he _).trans (ht.1 h hh), fun x hx => by
        have h1 := ht.2 x hx
        cases hx' : x.1.temp with
        | none => rw [hx'] at h1; exact fun i hi => (he i).trans (h1 i hi)
        | some n => rw [hx'] at h1; exact ⟨h1.1, (he _).trans h1.2⟩⟩
    have hw := hr.writes
    have hl := hr.length
    have hfst := hr.first
    have hins := hr.inside
    unfold Fate.Of at hof
    unfold Job.source Job.chosen at hw
    unfold Job.chosen at hl
    cases ht : j.temp with
    | none =>
      rw [ht] at hof hw hl
      refine goes_writes (vs := vs) hw hM (A := (Source.asked j.asked).Answers M (s.tables (S M)) vs) (fun t hK r hr' => ?_) keeps (fun t hd h => h.write hr.table.1 hr.table.2 _ (hr.fits _ (hd.elim fun _ hd => becomes_fit hl hd))) same hof fun t h r hr' p hp => ?_
      · have h1 := hK.2 (j, f) List.mem_cons_self
        dsimp only at h1
        rw [ht] at h1
        exact AtHand.same (s := s) ⟨hvs, hr'⟩ hK.1 h1
      · rw [h.2 t rfl r hr']; exact hins p hp
    | some n =>
      rw [ht] at hof hw hl hfst
      obtain ⟨n, w⟩ := n
      obtain ⟨-, -, -, -, -, hwl, -, -, -, hp1⟩ := hfst
      intro t i hi hm hK
      have h1 := hK.2 (j, f) List.mem_cons_self
      dsimp only at h1
      rw [ht] at h1
      refine goes_writes (vs := vs) hw hM (A := (· = .ok f.kept)) (K := fun t => Standing s hs ((j, f) :: l) t) (fun t hK r hr' => ?_) keeps (fun t hd h => h.write hr.table.1 hr.table.2 _ (hr.fits _ (hd.elim fun _ hd => becomes_fit hl hd))) same (hof.2 h1.1) (fun t h r hr' p hp => ?_) t i hi hm hK
      · subst hr'
        have h1 := hK.2 (j, f) List.mem_cons_self
        dsimp only at h1
        rw [ht] at h1
        refine ⟨Each.mono_mem (fun a ha _ h3 => (hK.1 a ha).trans h3) hvs, f.kept, ?_, fun u hu => ?_, rfl⟩
        · unfold State.tables; rw [h1.2]
        · rw [hk (by rw [ht]; rfl) h1.1 u hu]; exact hwl
      · cases h; rw [hk (by rw [ht]; rfl) h1.1 r hr']; exact hp1 p hp

end Flowtract.GoogleSql.Tree.Reference
