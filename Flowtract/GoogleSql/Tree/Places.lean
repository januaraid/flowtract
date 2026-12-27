import Flowtract.GoogleSql.Tree.SimAgg

/-!
# Flowtract.GoogleSql.Tree.Places — the places of a partition, in the tree and in the core

The tree says which rows come before a row and which lie in its frame by relations between the rows of a partition
(`Precedes`, `InFrame`, `SpotAt`); the core computes them from the values of the order keys (`Frame.rows`, `spotOf`). Both are
the same (`inFrame_iff`, `spotAt_iff`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Row Value Each Dir Frame Bnd Spot)

/-! ## Lists of places -/

/-- Two lists of the same places are equal. -/
theorem Lists.unique {p : Nat → Prop} {l l' : List Nat} (h : Lists l p) (h' : Lists l' p) : l = l' :=
  List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl _)) h.1 h'.1
    ((List.perm_ext_iff_of_nodup (h.1.imp Nat.ne_of_lt) (h'.1.imp Nat.ne_of_lt)).2 fun j => by rw [h.2, h'.2])

theorem lists_filter {p : Nat → Prop} {n : Nat} {b : Nat → Bool} (h : ∀ j, p j ↔ j < n ∧ b j = true) : Lists ((List.range n).filter b) p :=
  ⟨List.pairwise_lt_range.filter _, fun j => by rw [List.mem_filter, List.mem_range, h]⟩

theorem lists_exists (n : Nat) (p : Nat → Prop) : ∃ l, Lists l fun j => j < n ∧ p j := by
  classical exact ⟨_, lists_filter (n := n) (b := fun j => decide (p j)) fun j => by simp⟩

theorem lists_iff {p : Nat → Prop} {n : Nat} {b : Nat → Bool} (h : ∀ j, p j ↔ j < n ∧ b j = true) {l : List Nat} : Lists l p ↔ l = (List.range n).filter b :=
  ⟨fun hl => hl.unique (lists_filter h), fun e => e ▸ lists_filter h⟩

theorem count_iff {p : Nat → Prop} {n : Nat} {b : Nat → Bool} (h : ∀ j, p j ↔ j < n ∧ b j = true) {k : Nat} :
    (∃ l, Lists l p ∧ k = l.length) ↔ k = ((List.range n).filter b).length := by simp only [lists_iff h, exists_eq_left]

/-! ## Order -/

variable {w : World} {ρo : Row} {o : Asn} {cur : Slots} {O : Outer} {is : List OrderItem} {os : List (Core.Expr × Dir)} {part : List Asn} {p : List Row}
  {K : Nat → List Value}

/-- 意味: `K j` が、`j` 番目の行の `ORDER BY` のキーであること。 -/
def KeysAt (w : World) (ρo : Row) (os : List (Core.Expr × Dir)) (p : List Row) (K : Nat → List Value) : Prop :=
  ∀ j ρ, p[j]? = some ρ → K j = Core.rowOf (Core.exprsOf w.env ρo.full (os.map (·.1))) ρ

theorem Each.at {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : Each R l m) {i : Nat} (hi : i < l.length) :
    ∃ a b, l[i]? = some a ∧ m[i]? = some b ∧ R a b := by
  obtain ⟨b, h1, h2⟩ := Each.get h (List.getElem?_eq_getElem hi)
  exact ⟨_, b, List.getElem?_eq_getElem hi, h1, h2⟩

theorem precedes_iff (h : orderExprs O cur is = .ok os) (hO : Sees O o ρo) (hr : Each (Reads cur) part p) (hK : KeysAt w ρo os p K) {i j : Nat}
    (hi : i < part.length) (hj : j < part.length) : Precedes o is part i j ↔ Core.keysLe (os.map (·.2)) (K j) (K i) = false := by
  obtain ⟨a, ρa, h1, h2, h3⟩ := Each.at hr hi
  obtain ⟨b, ρb, h4, h5, h6⟩ := Each.at hr hj
  rw [hK _ _ h2, hK _ _ h5, ← before_keys (w := w) (orderExprs_ok h) hO h6 h3]
  unfold Precedes
  simp only [h1, h4, Option.some.injEq, exists_and_left, exists_eq_left']

theorem keysLe_one (d : Dir) (a b : Value) : Core.keysLe [d] [a] [b] = Core.keyLe d a b := by simp [Core.keysLe]

theorem dirOf_desc {i : OrderItem} {d : Dir} (h : dirOf i = .ok d) : d.desc = i.descending := by
  unfold dirOf at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · simp at h

/-- One key: what a frame of `RANGE` with a number compares. -/
theorem beyond_iff {it : OrderItem} (h : orderExprs O cur [it] = .ok os) (hO : Sees O o ρo) (hr : Each (Reads cur) part p) (hK : KeysAt w ρo os p K) :
    ∃ d, os.map (·.2) = [d] ∧ ∀ {i j : Nat}, i < part.length → j < part.length → ∃ x y, K i = [x] ∧ K j = [y] ∧ ∀ (s : Bool) (k : Int),
      (¬ Beyond o [it] part s k i j ↔ (if s then Core.keyLe d (x.plus (if d.desc then -k else k)) y else Core.keyLe d y (x.plus (if d.desc then -k else k))) = true) := by
  have h' := orderExprs_ok h
  match os, h' with
  | [(e, d)], h' =>
    refine ⟨d, rfl, fun {i j} hi hj => ?_⟩
    obtain ⟨a, ρa, h1, h2, h3⟩ := Each.at hr hi
    obtain ⟨b, ρb, h4, h5, h6⟩ := Each.at hr hj
    have ha : Before.get o it a = some (valOf w.env ρo ρa e) := col_val h'.1.1 hO h3
    have hb : Before.get o it b = some (valOf w.env ρo ρb e) := col_val h'.1.1 hO h6
    refine ⟨valOf w.env ρo ρa e, valOf w.env ρo ρb e, by rw [hK _ _ h2]; simp [Core.rowOf, Core.exprsOf], by rw [hK _ _ h5]; simp [Core.rowOf, Core.exprsOf], fun s k => ?_⟩
    have hd : d.desc = it.descending := dirOf_desc h'.1.2
    unfold Beyond
    simp only [List.cons.injEq, and_true, h1, h4, Option.some.injEq, exists_and_left, exists_eq_left', ha, hb, dirOf_ok h'.1.2, hd]
    cases s <;> simp

/-! ## Frames -/

theorem windowFrame_ok {fr : String × Bound × Bound} {g : Frame} (h : windowFrame is fr = some g) :
    boundOf true g.range is fr.2.1 = some g.lo ∧ boundOf false g.range is fr.2.2 = some g.hi := by
  obtain ⟨u, s, e⟩ := fr
  have both : ∀ {r : Bool}, windowFrame.both is s e r = some g → boundOf true g.range is s = some g.lo ∧ boundOf false g.range is e = some g.hi := fun {r} h => by
    simp only [windowFrame.both, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, h1, _, h2, rfl⟩ := h; exact ⟨h1, h2⟩
  simp only [windowFrame] at h
  split at h
  · exact both h
  · split at h
    · exact both h
    · cases h

/-- A number at the end of a frame of `RANGE` needs one key. -/
theorem boundOf_one {s : Bool} {b : Bound} {c : Bnd} (h : boundOf s true is b = some c) : c = .free ∨ c = .cur ∨ ∃ it, is = [it] := by
  have key : ∀ {e : Expr} {k : Nat}, offsetOf true is e = some k → ∃ it, is = [it] := fun {e k} h => by
    unfold offsetOf at h
    split at h
    · (repeat' split at h) <;> first
        | cases h; done
        | (rename_i h'; simp only [Bool.true_eq_false, false_or, true_and] at h'
           have h' := h'.2
           unfold offsetOf.keyType at h'
           split at h'
           · exact ⟨_, rfl⟩
           · cases h')
    · cases h
  obtain ⟨k, e⟩ := b
  cases e with
  | none =>
    simp only [boundOf] at h
    split at h
    · cases h; exact .inr (.inl rfl)
    · (repeat' split at h) <;> first | (cases h; exact .inl rfl) | (cases h; done)
  | some e =>
    simp only [boundOf] at h
    split at h
    · obtain ⟨_, h, _⟩ := Option.map_eq_some_iff.1 h; exact .inr (.inr (key h))
    · split at h
      · obtain ⟨_, h, _⟩ := Option.map_eq_some_iff.1 h; exact .inr (.inr (key h))
      · cases h

theorem starts_iff (h : orderExprs O cur is = .ok os) (hO : Sees O o ρo) (hr : Each (Reads cur) part p) (hK : KeysAt w ρo os p K) {g : Frame} {b : Bound}
    (hg : boundOf true g.range is b = some g.lo) {i j : Nat} (hi : i < part.length) (hj : j < part.length) :
    InFrame.starts o is part g i j ↔ g.from (os.map (·.2)) K i j = true := by
  obtain ⟨r, lo, hi'⟩ := g
  cases r with
  | false => cases lo <;> simp [InFrame.starts, Frame.from]
  | true =>
    cases lo with
    | free => simp [InFrame.starts, Frame.from]
    | cur => simp [InFrame.starts, Frame.from, Bnd.key, precedes_iff h hO hr hK hj hi]
    | back k =>
      obtain ⟨it, rfl⟩ : ∃ it, is = [it] := by rcases boundOf_one hg with h | h | h <;> first | exact h | cases h
      obtain ⟨d, h1, h2⟩ := beyond_iff h hO hr hK
      obtain ⟨x, y, h3, h4, h5⟩ := h2 hi hj
      simp only [InFrame.starts, Frame.from, h5, h1, h3, h4, Bnd.key, keysLe_one, Int.neg_neg, ↓reduceIte]
    | ahead k =>
      obtain ⟨it, rfl⟩ : ∃ it, is = [it] := by rcases boundOf_one hg with h | h | h <;> first | exact h | cases h
      obtain ⟨d, h1, h2⟩ := beyond_iff h hO hr hK
      obtain ⟨x, y, h3, h4, h5⟩ := h2 hi hj
      simp only [InFrame.starts, Frame.from, h5, h1, h3, h4, Bnd.key, keysLe_one, ↓reduceIte]

theorem ends_iff (h : orderExprs O cur is = .ok os) (hO : Sees O o ρo) (hr : Each (Reads cur) part p) (hK : KeysAt w ρo os p K) {g : Frame} {b : Bound}
    (hg : boundOf false g.range is b = some g.hi) {i j : Nat} (hi : i < part.length) (hj : j < part.length) :
    InFrame.ends o is part g i j ↔ g.upto (os.map (·.2)) K i j = true := by
  obtain ⟨r, lo, hi'⟩ := g
  cases r with
  | false => cases hi' <;> simp [InFrame.ends, Frame.upto]
  | true =>
    cases hi' with
    | free => simp [InFrame.ends, Frame.upto]
    | cur => simp [InFrame.ends, Frame.upto, Bnd.key, precedes_iff h hO hr hK hi hj]
    | back k =>
      obtain ⟨it, rfl⟩ : ∃ it, is = [it] := by rcases boundOf_one hg with h | h | h <;> first | exact h | cases h
      obtain ⟨d, h1, h2⟩ := beyond_iff h hO hr hK
      obtain ⟨x, y, h3, h4, h5⟩ := h2 hi hj
      simp only [InFrame.ends, Frame.upto, h5, h1, h3, h4, Bnd.key, keysLe_one, Int.neg_neg, ↓reduceIte, Bool.false_eq_true]
    | ahead k =>
      obtain ⟨it, rfl⟩ : ∃ it, is = [it] := by rcases boundOf_one hg with h | h | h <;> first | exact h | cases h
      obtain ⟨d, h1, h2⟩ := beyond_iff h hO hr hK
      obtain ⟨x, y, h3, h4, h5⟩ := h2 hi hj
      simp only [InFrame.ends, Frame.upto, h5, h1, h3, h4, Bnd.key, keysLe_one, ↓reduceIte, Bool.false_eq_true]

/-- **The frame of the tree is the frame of the core.** -/
theorem inFrame_iff (h : orderExprs O cur is = .ok os) (hO : Sees O o ρo) (hr : Each (Reads cur) part p) (hK : KeysAt w ρo os p K)
    {fr : String × Bound × Bound} {g : Frame} (hg : windowFrame is fr = some g) {i : Nat} (hi : i < part.length) {l : List Nat} :
    Lists l (InFrame o is part g i) ↔ l = g.rows (os.map (·.2)) K part.length i := by
  obtain ⟨h1, h2⟩ := windowFrame_ok hg
  refine lists_iff fun j => ?_
  unfold InFrame
  by_cases hj : j < part.length
  · rw [starts_iff h hO hr hK h1 hi hj, ends_iff h hO hr hK h2 hi hj, Bool.and_eq_true]
  · exact ⟨fun h => absurd h.1 hj, fun h => absurd h.1 hj⟩

/-- **The place of a row in the tree is its place in the core.** -/
theorem spotAt_iff (h : orderExprs O cur is = .ok os) (hO : Sees O o ρo) (hr : Each (Reads cur) part p) (hK : KeysAt w ρo os p K)
    {fr : Option (String × Bound × Bound)} {g : Option Frame} (hg : FrameRead is fr g) {i : Nat} (hi : i < part.length) {vals : List (List Value)}
    (hv : vals.length = part.length) {s : Spot} : SpotAt o is part vals g i s ↔ s = Core.spotOf vals (os.map (·.2)) K g i := by
  have e1 := fun k => count_iff (n := part.length) (p := fun j => j < part.length ∧ Precedes o is part j i) (b := fun j => !Core.keysLe (os.map (·.2)) (K i) (K j)) (k := k) fun j => by
    refine and_congr_right fun hj => ?_
    rw [precedes_iff h hO hr hK hj hi]; simp
  have e2 := fun k => count_iff (n := part.length) (p := fun j => j < part.length ∧ ¬ Precedes o is part i j) (b := fun j => Core.keysLe (os.map (·.2)) (K j) (K i)) (k := k) fun j => by
    refine and_congr_right fun hj => ?_
    rw [precedes_iff h hO hr hK hi hj]; simp
  have e3 := fun k => count_iff (n := part.length) (p := fun j => j < part.length ∧ j ≤ i ∧ (j = 0 ∨ Precedes o is part (j - 1) j))
    (b := fun j => decide (j ≤ i) && (j == 0 || !Core.keysLe (os.map (·.2)) (K j) (K (j - 1)))) (k := k) fun j => by
    refine and_congr_right fun hj => ?_
    rw [precedes_iff h hO hr hK (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj) hj]; simp
  have e4 : (match (generalizing := false) g with | none => s.frame = [] | some f => Lists s.frame (InFrame o is part f i)) ↔
      s.frame = (match (generalizing := false) g with | some f => f.rows (os.map (·.2)) K vals.length i | none => []) := by
    cases g with
    | none => rfl
    | some f =>
      cases fr with
      | none => cases hg
      | some fr => obtain ⟨_, h1, h2⟩ := hg; cases h2; rw [hv]; exact inFrame_iff h hO hr hK h1 hi
  refine (and_congr .rfl (and_congr .rfl (and_congr (e1 _) (and_congr (e2 _) (and_congr (e3 _) e4))))).trans ?_
  rw [← hv]
  obtain ⟨_, _, _, _, _, _⟩ := s
  simp only [Core.spotOf, Spot.mk.injEq]
  exact .rfl

end Flowtract.GoogleSql.Tree
