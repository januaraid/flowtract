import Flowtract.GoogleSql.Tree.Script.Reference
import Flowtract.GoogleSql.Tree.Script.Wears

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceAges — time that passes between two statements, and rows that disappear in it

`World.Ages` says what may happen to the tables between two moments. Here is what the comparison with the read statements needs of it: it can be done in several steps, it keeps everything but rows, what a state
loses this way is a loss in the sense of `State.Worn`, and in a world in which no row disappears (`World.still`) only the time moves.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)

variable {W : World} {m m' m'' : Memory}

theorem Thinned.refl {g : List Value → Prop} : ∀ l, Thinned g l l
  | [] => .nil
  | _ :: l => .keep (.refl l)

theorem Thinned.mono {g g' : List Value → Prop} (h : ∀ r, g r → g' r) {l l' : List (List Value)} (h1 : Thinned g l l') : Thinned g' l l' := by
  induction h1 with
  | nil => exact .nil
  | keep _ ih => exact .keep ih
  | lose hr _ ih => exact .lose (h _ hr) ih

theorem Thinned.trans {g : List Value → Prop} {a b c : List (List Value)} (h : Thinned g a b) (h' : Thinned g b c) : Thinned g a c := by
  induction h generalizing c with
  | nil => exact h'
  | keep _ ih => cases h' with
    | keep h => exact .keep (ih h)
    | lose hr h => exact .lose hr (ih h)
  | lose hr _ ih => exact .lose hr (ih h')

theorem Thinned.lost {g : List Value → Prop} {l l' : List (List Value)} (h : Thinned g l l') : Lost g l l' := by
  induction h with
  | nil => exact ⟨[], .refl _, nofun⟩
  | keep _ ih =>
    obtain ⟨x, h1, h2⟩ := ih
    exact ⟨x, h1.cons _, h2⟩
  | lose hr _ ih =>
    obtain ⟨x, h1, h2⟩ := ih
    exact ⟨_ :: x, (h1.cons _).trans List.perm_middle.symm, fun r hr' => (List.mem_cons.1 hr').elim (fun e => e ▸ hr) (h2 r)⟩

theorem Thinned.same {g : List Value → Prop} {l l' : List (List Value)} (h : Thinned g l l') (hg : ∀ r ∈ l, ¬ g r) : l' = l := by
  induction h with
  | nil => rfl
  | keep _ ih => rw [ih fun r hr => hg r (List.mem_cons_of_mem _ hr)]
  | lose hr _ _ => exact absurd hr (hg _ List.mem_cons_self)

theorem World.Gone.later {j k : Nat} (hk : j ≤ k) {n : String} {r : List Value} (h : W.Gone j n r) : W.Gone k n r := h.imp fun _ h => ⟨Nat.le_trans h.1 hk, h.2⟩

theorem World.Aged.later {j k : Nat} (hk : j ≤ k) {a b} (h : W.Aged j a b) : W.Aged k a b :=
  h.imp_right fun ⟨l, l', h1, h2, h3⟩ => ⟨l, l', h1, h2, h3.mono fun _ => World.Gone.later hk⟩

theorem World.Aged.trans {k : Nat} {a b c} (h : W.Aged k a b) (h' : W.Aged k b c) : W.Aged k a c := by
  rcases h with rfl | ⟨l, l', h1, rfl, h3⟩
  · exact h'
  · rcases h' with rfl | ⟨u, u', h4, rfl, h6⟩
    · exact .inr ⟨l, l', h1, rfl, h3⟩
    · cases h4; exact .inr ⟨l, u', h1, rfl, h3.trans h6⟩

theorem each_self {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) : ∀ l : List α, Each R l l
  | [] => trivial
  | a :: l => ⟨h a, each_self h l⟩

theorem each_step {α : Type} {R R' Q : α → α → Prop} (h : ∀ a b c, R a b → R' b c → Q a c) : ∀ {l l' l'' : List α}, Each R l l' → Each R' l' l'' → Each Q l l''
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h1, h2 => ⟨h _ _ _ h1.1 h2.1, each_step h h1.2 h2.2⟩

/-- 題名: 時間がたつだけなら、何も消えないことがありうる

変数:
* `m` — 状態
* `s` — 後の時刻 -/
theorem World.Ages.at {s : Nat} (h : m.now ≤ s) : W.Ages m (m.at s) := ⟨s, m.tables, h, each_self (fun _ => .inl rfl) _, fun _ => rfl, rfl⟩

theorem World.Ages.refl : W.Ages m m := .at (Nat.le_refl _)

/-- 題名: 時間が 2 度に分けてたつことは、1 度にたつことである

変数:
* `m` — 初めの状態
* `m'` — 途中の状態
* `m''` — 後の状態 -/
theorem World.Ages.trans (h : W.Ages m m') (h' : W.Ages m' m'') : W.Ages m m'' := by
  obtain ⟨s, T, h1, h2, h5, rfl⟩ := h
  obtain ⟨s', T', h3, h4, h6, rfl⟩ := h'
  exact ⟨s', T', Nat.le_trans h1 h3, each_step (fun _ _ _ a b => (a.later h3).trans b) h2 h4, fun h => (h6 h).trans (h5 h), rfl⟩

theorem World.Ages.now (h : W.Ages m m') : m.now ≤ m'.now := by obtain ⟨_, _, h, _, _, rfl⟩ := h; exact h

/-- What happens to the tables does not depend on the rest of the state. -/
theorem World.Ages.with (h : W.Ages m m') (f : Memory → Memory) (hf : ∀ m, (f m).tables = m.tables ∧ (f m).now = m.now ∧ (f m).saved = m.saved) (hg : ∀ m T s, f { m with tables := T, now := s } = { f m with tables := T, now := s }) :
    W.Ages (f m) (f m') := by
  obtain ⟨s, T, h1, h2, h3, rfl⟩ := h
  exact ⟨s, T, (hf m).2.1 ▸ h1, (hf m).1 ▸ h2, fun h => (h3 ((hf m).2.2 ▸ h)).trans (hf m).1.symm, hg m T s⟩

theorem lookup_aged {k : Nat} {n : String} : ∀ {T T' : State}, Each (W.Aged k) T T' → T'.lookup n = T.lookup n ∨ ∃ l l', T.lookup n = some (some l) ∧ T'.lookup n = some (some l') ∧ Thinned (W.Gone k n) l l'
  | [], [], _ => .inl rfl
  | (a, x) :: T, (b, y) :: T', h => by
    obtain ⟨h1, h2⟩ := h
    have e : b = a := by rcases h1 with e | ⟨_, _, _, e, _⟩ <;> cases e <;> rfl
    subst e
    by_cases hn : n = b
    · subst hn
      simp only [List.lookup_cons, beq_self_eq_true]
      rcases h1 with e | ⟨l, l', rfl, e, h3⟩
      · cases e; exact .inl rfl
      · cases e; exact .inr ⟨l, l', rfl, rfl, h3⟩
    · have hb : (n == b) = false := by simpa using hn
      simp only [List.lookup_cons, hb]
      exact lookup_aged h2

/-- 題名: 時間がたって消えた行は、`State.Worn` の言う消え方で消えたものである

変数:
* `T` — 前のテーブル
* `T'` — 後のテーブル
* `k` — 後の時刻 -/
theorem worn_aged {k : Nat} {T T' : State} (h : Each (W.Aged k) T T') : T.Worn (W.Gone k) T' := fun n => by
  classical
  rcases lookup_aged (n := n) h with e | ⟨l, l', h1, h2, h3⟩
  · exact .inl e
  · by_cases hr : ∃ r ∈ l, W.Gone k n r
    · exact .inr ⟨l, l', h1, h2, hr, h3.lost⟩
    · rw [h1, h2, h3.same fun r hr' hg => hr ⟨r, hr', hg⟩]; exact .inl rfl

theorem World.Ages.worn (h : W.Ages m m') : m.tables.Worn (W.Gone m'.now) m'.tables := by obtain ⟨_, _, _, h, _, rfl⟩ := h; exact worn_aged h

/-- The names that have an entry stay the same. -/
theorem World.Ages.lookup (h : W.Ages m m') (n : String) : m'.tables.lookup n = none ↔ m.tables.lookup n = none := by
  obtain ⟨_, _, _, h, _, rfl⟩ := h
  rcases lookup_aged (n := n) h with e | ⟨l, l', h1, h2, _⟩
  · exact iff_of_eq (congrArg (· = none) e)
  · simp [h1, h2]

theorem World.Passing.ages : ∀ {ms : List Memory} {m k : Memory}, W.Passing m ms k → (∀ x ∈ ms, W.Ages m x) ∧ W.Ages m k
  | [], _, _, h => ⟨nofun, h ▸ .refl⟩
  | _ :: _, _, _, h => ⟨fun _ hx => (List.mem_cons.1 hx).elim (fun e => e ▸ h.1) fun hx => h.1.trans (h.2.ages.1 _ hx), h.1.trans h.2.ages.2⟩

theorem World.Passing.same {W' : World} (h : W.Ages = W'.Ages) : W.Passing = W'.Passing := by
  funext m ms k
  induction ms generalizing m with
  | nil => rfl
  | cons a ms ih => simp only [World.Passing, h, ih]

/-! ### A world in which nothing disappears -/

/-- 意味: `W` と同じで、行が期限によって消えない周り。 -/
def World.still (W : World) : World := { W with gone := fun _ _ _ => False }

theorem ages_still : W.still.Ages m m' ↔ ∃ s, m.now ≤ s ∧ m' = m.at s := by
  constructor
  · rintro ⟨s, T, h1, h2, _, rfl⟩
    have : ∀ {l l' : State}, Each (W.still.Aged s) l l' → l' = l := by
      intro l
      induction l with
      | nil => intro l' h; cases l' with
        | nil => rfl
        | cons => exact h.elim
      | cons a l ih => intro l' h; cases l' with
        | nil => exact h.elim
        | cons b l' =>
          rw [ih h.2]
          congr 1
          rcases h.1 with e | ⟨u, u', h3, rfl, h4⟩
          · exact e.symm
          · rw [h4.same fun _ _ ⟨_, _, h⟩ => h, ← h3]
    exact ⟨s, h1, by rw [this h2]; rfl⟩
  · rintro ⟨s, h, rfl⟩; exact .at h

theorem during_still {Q : Memory → Meaning → Outcome → Prop} {o : Outcome} : W.still.During m Q o ↔ ∃ s M, m.now ≤ s ∧ W.At (m.at s) M ∧ Q (m.at s) M o := by
  constructor
  · rintro ⟨_, M, h, h1, h2⟩; obtain ⟨s, h3, rfl⟩ := ages_still.1 h; exact ⟨s, M, h3, h1, h2⟩
  · rintro ⟨s, M, h, h1, h2⟩; exact ⟨_, M, .at h, h1, h2⟩

/-- 題名: 開いているトランザクションの中では、時間がたつだけで、行は消えない

変数:
* `m` — 状態
* `m'` — 時間がたった後の状態 -/
theorem ages_inside (hs : m.saved.isSome = true) : W.Ages m m' ↔ W.still.Ages m m' := by
  rw [ages_still]
  constructor
  · rintro ⟨s, T, h1, _, h2, rfl⟩; cases h2 hs; exact ⟨s, h1, rfl⟩
  · rintro ⟨s, h, rfl⟩; exact .at h

/-- **A statement that starts at a time of its own runs in a state in which the rows are gone already.**

題名: 時間がたってから始まる文のすることは、時間がたった後の状態から、行が消えない周りですることである

変数:
* `Q` — 文のすること
* `o` — 終わり方 -/
theorem During.ages {Q : Memory → Meaning → Outcome → Prop} {o : Outcome} : W.During m Q o ↔ ∃ m', W.Ages m m' ∧ W.still.During m' Q o := by
  constructor
  · rintro ⟨m', M, h, h1, h2⟩; exact ⟨m', h, m', M, .refl, h1, h2⟩
  · rintro ⟨m', h, h1⟩
    obtain ⟨s, M, h2, h3, h4⟩ := during_still.1 h1
    exact ⟨_, M, h.trans (.at h2), h3, h4⟩

end Flowtract.GoogleSql.Tree.Reference
