import Flowtract.GoogleSql.Lex

/-!
# Flowtract.GoogleSql.LexCut — a text cut between two of its pieces

`Lex.lex_append` puts two texts together. Here a text is taken apart: cut behind a piece, the front has the pieces before the cut and the back those after it (`lex_parted`). A tool that writes a `;` between the last word of a text and the comment behind it cuts a text there.
-/

namespace Flowtract.GoogleSql.Lex

theorem closeAt_cut {q : Char} {triple : Bool} (y : List Char) : ∀ (k : Nat) {n m : Nat} {x : List Char}, x.length ≤ k → closeAt q triple n (x ++ y) = some m → m ≤ n + x.length → closeAt q triple n x = some m
  | _, n, m, [], _, h, hm => by
    obtain ⟨body, rest, -, e⟩ := closeAt_marks h
    exfalso; subst e; cases triple <;> simp at hm <;> omega
  | 0, _, _, _ :: _, hk, _, _ => by simp at hk
  | k + 1, n, m, c :: r, hk, h, hm => by
    simp only [List.length_cons] at hk hm
    by_cases hc : c = '\\'
    · subst hc
      cases r with
      | nil =>
        cases y with
        | nil => simpa using h
        | cons d y =>
          exfalso
          by_cases hd : d = '\r' ∧ y.head? = some '\n'
          · obtain ⟨rfl, hy⟩ := hd
            cases y with
            | nil => simp at hy
            | cons e y =>
              obtain rfl : e = '\n' := by simpa using hy
              have := closeAt_marks (show closeAt q triple (n + 3) y = some m from h)
              obtain ⟨_, _, -, e⟩ := this
              simp only [List.length_nil] at hm; omega
          · obtain ⟨_, _, -, e⟩ := closeAt_marks (closeAt_pair hd ▸ (show closeAt q triple n ('\\' :: d :: y) = some m from h))
            simp only [List.length_nil] at hm; omega
      | cons d r =>
        by_cases hd : d = '\r' ∧ r.head? = some '\n'
        · obtain ⟨rfl, hy⟩ := hd
          cases r with
          | nil => simp at hy
          | cons e r =>
            obtain rfl : e = '\n' := by simpa using hy
            simp only [List.length_cons] at hk hm
            exact show closeAt q triple (n + 3) r = some m from closeAt_cut y k (x := r) (n := n + 3) (by omega) h (by omega)
        · rw [closeAt_pair hd]
          simp only [List.length_cons] at hk hm
          by_cases hd' : d = '\r' ∧ (r ++ y).head? = some '\n'
          · obtain ⟨rfl, hy⟩ := hd'
            cases r with
            | cons e r => exact absurd ⟨rfl, by simpa using hy⟩ hd
            | nil =>
              cases y with
              | nil => simp at hy
              | cons e y =>
                obtain rfl : e = '\n' := by simpa using hy
                obtain ⟨_, _, -, e⟩ := closeAt_marks (show closeAt q triple (n + 3) y = some m from h)
                exfalso; simp only [List.length_nil] at hm; omega
          · have h' : closeAt q triple (n + 2) (r ++ y) = some m := closeAt_pair hd' ▸ (show closeAt q triple n ('\\' :: d :: (r ++ y)) = some m from h)
            exact closeAt_cut y k (by omega) h' (by omega)
    · rw [List.cons_append, closeAt_plain hc] at h
      rw [closeAt_plain hc]
      cases triple with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h ⊢
        split
        · rename_i h1; rw [ite_eq_left h1] at h; exact h
        · rename_i h1; rw [ite_eq_right h1] at h
          split
          · rename_i h2; rw [ite_eq_left h2] at h; exact h
          · rename_i h2; rw [ite_eq_right h2] at h
            exact closeAt_cut y k (by omega) h (by omega)
      | true =>
        simp only [ite_true] at h ⊢
        by_cases h1 : (c == q && [q, q].isPrefixOf (r ++ y)) = true
        · rw [ite_eq_left h1] at h
          obtain rfl := Option.some.inj h
          have h2 : (c == q && [q, q].isPrefixOf r) = true := by
            simp only [Bool.and_eq_true] at h1 ⊢
            refine ⟨h1.1, ?_⟩
            match r, h1.2 with
            | a :: b :: r, h1 => simpa using h1
            | [], _ => simp at hm
            | [_], _ => simp at hm
          rw [ite_eq_left h2]
        · rw [ite_eq_right h1] at h
          have h2 : ¬ (c == q && [q, q].isPrefixOf r) = true := fun h2 => h1 (by
            simp only [Bool.and_eq_true] at h2 ⊢
            exact ⟨h2.1, List.isPrefixOf_iff_prefix.2 ((List.isPrefixOf_iff_prefix.1 h2.2).trans (List.prefix_append r y))⟩)
          rw [ite_eq_right h2]
          exact closeAt_cut y k (by omega) h (by omega)

theorem commentAt_cut (y : List Char) : ∀ {x : List Char} {n m : Nat}, commentAt n (x ++ y) = some m → m ≤ n + x.length → commentAt n x = some m
  | [], n, m, h, hm => by
    obtain ⟨_, _, -, e, -⟩ := commentAt_marks h
    exfalso; simp at hm e; omega
  | c :: r, n, m, h, hm => by
    by_cases hc : c = '*' ∧ (r ++ y).head? = some '/'
    · obtain ⟨rfl, hy⟩ := hc
      cases r with
      | nil =>
        cases y with
        | nil => simp at hy
        | cons d y =>
          obtain rfl : d = '/' := by simpa using hy
          obtain rfl := Option.some.inj (show some (n + 2) = some m from h)
          simp at hm
      | cons d r =>
        obtain rfl : d = '/' := by simpa using hy
        exact h
    · have h1 : commentAt (n + 1) (r ++ y) = some m := by
        rw [List.cons_append, commentAt] at h
        · exact h
        · rintro r' rfl e; exact hc ⟨rfl, by rw [e]; rfl⟩
      rw [commentAt]
      · exact commentAt_cut y h1 (by simp only [List.length_cons] at hm; omega)
      · rintro r' rfl e; subst e; exact hc ⟨rfl, rfl⟩

theorem lineAt_cut {x y : List Char} (h : lineAt (x ++ y) ≤ x.length) : lineAt x = lineAt (x ++ y) := by
  unfold lineAt at h ⊢
  dsimp only at h ⊢
  have hw := List.takeWhile_append (p := (!isBreak ·)) (xs := x) (ys := y)
  by_cases hf : (x.takeWhile (!isBreak ·)).length = x.length
  · rw [ite_eq_left hf] at hw
    rw [hw, List.length_append] at h ⊢
    have h0 : (y.takeWhile (!isBreak ·)).length = 0 := by omega
    rw [h0, Nat.add_zero] at h ⊢
    rw [hf, List.drop_length]
    rw [List.drop_left] at h ⊢
    have : breakAt y = 0 := by omega
    rw [this]; rfl
  · rw [ite_eq_right hf] at hw
    rw [hw] at h ⊢
    have hle : (x.takeWhile (!isBreak ·)).length ≤ x.length := (List.takeWhile_prefix _).length_le
    rw [List.drop_append_of_le_length hle] at h ⊢
    congr 1
    have hl : (x.drop (x.takeWhile (!isBreak ·)).length).length = x.length - (x.takeWhile (!isBreak ·)).length := List.length_drop
    match hd : x.drop (x.takeWhile (!isBreak ·)).length with
    | [] => rw [hd] at hl; simp at hl; omega
    | [d] =>
      rw [hd] at h hl
      simp only [List.length_singleton] at hl
      cases y with
      | nil => rfl
      | cons e y =>
        by_cases h1 : d = '\r' ∧ e = '\n'
        · obtain ⟨rfl, rfl⟩ := h1
          exfalso; simp [breakAt] at h; omega
        · by_cases h2 : d = '\r'
          · subst h2
            have h3 : e ≠ '\n' := fun h3 => h1 ⟨rfl, h3⟩
            simp [breakAt, h3]
          · by_cases h3 : d = '\n'
            · subst h3; rfl
            · simp [breakAt, h2, h3]
    | d :: e :: r =>
      by_cases h2 : d = '\r'
      · subst h2
        by_cases h3 : e = '\n'
        · subst h3; rfl
        · simp [breakAt, h3]
      · by_cases h3 : d = '\n'
        · subst h3; rfl
        · simp [breakAt, h2, h3]

theorem quoted_cut {before r : List Char} {q : Char} {y : List Char} (hk : (quoted before.length (before ++ q :: r ++ y)).1 ≠ .broken) :
    before.length < (quoted before.length (before ++ q :: r ++ y)).2 ∧
      ((quoted before.length (before ++ q :: r ++ y)).2 ≤ (before ++ q :: r).length → quoted before.length (before ++ q :: r) = quoted before.length (before ++ q :: r ++ y)) := by
  unfold quoted at hk ⊢
  rw [List.append_assoc, List.drop_left, List.cons_append] at hk ⊢
  rw [List.drop_left]
  dsimp only at hk ⊢
  cases e : closeAt q ([q, q].isPrefixOf (r ++ y)) (before.length + if [q, q].isPrefixOf (r ++ y) = true then 3 else 1) ((r ++ y).drop ((if [q, q].isPrefixOf (r ++ y) = true then 3 else 1) - 1)) with
  | none => rw [e] at hk; exact absurd rfl hk
  | some m =>
    dsimp only
    obtain ⟨_, _, -, hm⟩ := closeAt_marks e
    refine ⟨by split at hm <;> omega, fun hle => ?_⟩
    simp only [List.length_append, List.length_cons] at hle
    have hp : [q, q].isPrefixOf r = [q, q].isPrefixOf (r ++ y) := by
      cases h1 : [q, q].isPrefixOf (r ++ y) with
      | false =>
        cases h2 : [q, q].isPrefixOf r with
        | false => rfl
        | true => rw [List.isPrefixOf_iff_prefix.2 ((List.isPrefixOf_iff_prefix.1 h2).trans (List.prefix_append r y))] at h1; cases h1
      | true =>
        rw [h1] at hm
        simp only [ite_true] at hm
        match r, h1 with
        | a :: b :: r, h1 => simpa using h1
        | [], _ => simp at hle; omega
        | [_], _ => simp at hle; omega
    rw [hp]
    cases h1 : [q, q].isPrefixOf (r ++ y) with
    | false =>
      rw [h1] at e
      simp only [Bool.false_eq_true, ite_false, Nat.sub_self, List.drop_zero] at e ⊢
      rw [closeAt_cut y r.length (Nat.le_refl _) e (by omega)]
    | true =>
      have hr : 2 ≤ r.length := by
        have := (List.isPrefixOf_iff_prefix.1 (hp.trans h1)).length_le
        simpa using this
      rw [h1] at e
      simp only [ite_true] at e ⊢
      rw [List.drop_append_of_le_length (by omega)] at e
      rw [closeAt_cut y _ (Nat.le_refl _) e (by rw [List.length_drop]; omega)]

/-- The first piece of a text is that of the front, if the front holds all of it. -/
theorem first_cut {x y : List Char} (hx : x ≠ []) (hk : (first (x ++ y)).1 ≠ .broken) (hn : (first (x ++ y)).2 ≤ x.length) : first x = first (x ++ y) := by
  obtain ⟨c, r, rfl⟩ : ∃ c r, x = c :: r := by cases x with
    | nil => exact absurd rfl hx
    | cons c r => exact ⟨c, r, rfl⟩
  rw [List.cons_append] at hk hn ⊢
  by_cases h1 : isBlank c = true
  · simp [first, h1]
  by_cases h2 : isNameChar c = true
  · have h1' : isBlank c = false := by simpa using h1
    have e1 := first_word h1' h2 r
    have e2 := first_word h1' h2 (r ++ y)
    have hw := List.takeWhile_append (p := isNameChar) (xs := c :: r) (ys := y)
    have hs := List.takeWhile_append_dropWhile (p := isNameChar) (l := c :: r)
    obtain ⟨t1, t2⟩ := take_takeWhile isNameChar (c :: r)
    rw [← List.cons_append] at e2 hk hn ⊢
    by_cases hf : ((c :: r).takeWhile isNameChar).length = (c :: r).length
    · rw [ite_eq_left hf] at hw
      rw [hw] at e2
      rw [e2] at hk hn ⊢
      have hg : (c :: r).takeWhile isNameChar = c :: r := (List.takeWhile_prefix _).eq_of_length hf
      split at hn
      · rename_i hc
        rw [ite_eq_left hc] at hk
        exfalso
        rw [List.length_append, ← List.drop_drop, List.drop_left] at hc
        obtain ⟨u1, u2⟩ := take_takeWhile isNameChar y
        rw [u2] at hc
        cases hd : y.dropWhile isNameChar with
        | nil => rw [hd] at hc; simp at hc
        | cons q z =>
          have hy : c :: r ++ y = (c :: r ++ y.takeWhile isNameChar) ++ q :: z ++ [] := by
            rw [List.append_nil, List.append_assoc, ← hd, List.takeWhile_append_dropWhile]
          rw [hy] at hk hn
          have := (quoted_cut hk).1
          have := List.length_append (as := c :: r) (bs := y.takeWhile isNameChar)
          omega
      · rename_i hc
        have h0 : (y.takeWhile isNameChar).length = 0 := by simp only [List.length_append] at hn; omega
        rw [ite_eq_right hc, e1, hf, List.drop_length, List.length_append, h0]
        simp
    · rw [ite_eq_right hf] at hw
      have hle : ((c :: r).takeWhile isNameChar).length ≤ (c :: r).length := (List.takeWhile_prefix _).length_le
      rw [hw, List.drop_append_of_le_length hle, List.take_append_of_le_length hle] at e2
      cases hd : (c :: r).drop ((c :: r).takeWhile isNameChar).length with
      | nil =>
        exfalso
        have := congrArg List.length hd
        rw [List.length_drop, List.length_nil] at this; omega
      | cons q z =>
        rw [hd] at e1 e2
        simp only [List.cons_append, List.head?_cons] at e1 e2
        rw [← List.cons_append] at e2
        rw [e2] at hk hn ⊢
        rw [e1]
        have hx : c :: r = (c :: r).takeWhile isNameChar ++ q :: z := by rw [← hd, t2]; exact hs.symm
        have key : ∀ b : Bool, (if b = true then quoted ((c :: r).takeWhile isNameChar).length (c :: r ++ y) else (Kind.word, ((c :: r).takeWhile isNameChar).length)).1 ≠ .broken →
            (if b = true then quoted ((c :: r).takeWhile isNameChar).length (c :: r ++ y) else (Kind.word, ((c :: r).takeWhile isNameChar).length)).2 ≤ (c :: r).length →
            (if b = true then quoted ((c :: r).takeWhile isNameChar).length (c :: r) else (Kind.word, ((c :: r).takeWhile isNameChar).length)) =
              if b = true then quoted ((c :: r).takeWhile isNameChar).length (c :: r ++ y) else (Kind.word, ((c :: r).takeWhile isNameChar).length) := by
          intro b hk hn
          cases b with
          | false => rfl
          | true =>
            simp only [ite_true] at hk hn ⊢
            generalize (c :: r).takeWhile isNameChar = b at *
            rw [hx] at hk hn ⊢
            exact (quoted_cut hk).2 hn
        exact key _ hk hn
  by_cases h3 : (c == '#' || ['-', '-'].isPrefixOf (c :: (r ++ y))) = true
  · have e2 : first (c :: (r ++ y)) = (.comment, lineAt (c :: (r ++ y))) := by simp only [first, h1, h2, h3, ite_true, Bool.false_eq_true, ite_false]
    rw [e2] at hn ⊢
    have hl : lineAt (c :: r) = lineAt (c :: (r ++ y)) := lineAt_cut (x := c :: r) hn
    have h4 : (c == '#' || ['-', '-'].isPrefixOf (c :: r)) = true := by
      simp only [Bool.or_eq_true] at h3 ⊢
      rcases h3 with h3 | h3
      · exact .inl h3
      · refine .inr ?_
        cases r with
        | cons d r => simpa using h3
        | nil =>
          exfalso
          obtain ⟨z, hz⟩ := List.isPrefixOf_iff_prefix.1 h3
          rw [← hz] at hn
          have hb : isBreak '-' = false := by decide
          simp [lineAt, hb] at hn
          omega
    simp only [first, h1, h2, h4, ite_true, Bool.false_eq_true, ite_false, hl]
  have h3' : ¬ (c == '#' || ['-', '-'].isPrefixOf (c :: r)) = true := fun h => h3 (by
    simp only [Bool.or_eq_true] at h ⊢
    exact h.imp_right fun h => List.isPrefixOf_iff_prefix.2 ((List.isPrefixOf_iff_prefix.1 h).trans (List.prefix_append (c :: r) y)))
  by_cases h4 : ['/', '*'].isPrefixOf (c :: (r ++ y)) = true
  · cases e : commentAt 2 ((c :: (r ++ y)).drop 2) with
    | none =>
      have e2 : first (c :: (r ++ y)) = (.broken, (c :: (r ++ y)).length) := by simp only [first, h1, h2, h3, h4, e, ite_true, Bool.false_eq_true, ite_false]
      rw [e2] at hk; exact absurd rfl hk
    | some m =>
      have e2 : first (c :: (r ++ y)) = (.comment, m) := by simp only [first, h1, h2, h3, h4, e, ite_true, Bool.false_eq_true, ite_false]
      rw [e2] at hn ⊢
      obtain ⟨_, _, -, hm, -⟩ := commentAt_marks e
      simp only [List.length_append, List.length_cons, List.length_nil] at hm hn
      cases r with
      | nil => simp at hn; omega
      | cons d r =>
        have h5 : ['/', '*'].isPrefixOf (c :: d :: r) = true := by simpa using h4
        have e3 : commentAt 2 ((c :: d :: r).drop 2) = some m := commentAt_cut y (x := r) e (by simp only [List.length_cons] at hn; omega)
        simp only [first, h1, h2, h3', h5, e3, ite_true, Bool.false_eq_true, ite_false]
  have h4' : ¬ ['/', '*'].isPrefixOf (c :: r) = true := fun h => h4 (List.isPrefixOf_iff_prefix.2 ((List.isPrefixOf_iff_prefix.1 h).trans (List.prefix_append (c :: r) y)))
  by_cases h5 : (c == '\'' || c == '"') = true
  · have e2 : first (c :: (r ++ y)) = quoted 0 (c :: (r ++ y)) := by simp only [first, h1, h2, h3, h4, h5, ite_true, Bool.false_eq_true, ite_false]
    have e1 : first (c :: r) = quoted 0 (c :: r) := by simp only [first, h1, h2, h3', h4', h5, ite_true, Bool.false_eq_true, ite_false]
    rw [e2] at hk hn ⊢
    rw [e1]
    exact (quoted_cut (before := []) hk).2 hn
  by_cases h6 : (c == '`') = true
  · cases e : closeAt '`' false 1 (r ++ y) with
    | none =>
      have e2 : first (c :: (r ++ y)) = (.broken, (c :: (r ++ y)).length) := by simp only [first, h1, h2, h3, h4, h5, h6, e, ite_true, Bool.false_eq_true, ite_false]
      rw [e2] at hk; exact absurd rfl hk
    | some m =>
      have e2 : first (c :: (r ++ y)) = (.name, m) := by simp only [first, h1, h2, h3, h4, h5, h6, e, ite_true, Bool.false_eq_true, ite_false]
      rw [e2] at hn ⊢
      have e3 := closeAt_cut y r.length (Nat.le_refl _) e (by simp only [List.length_cons] at hn; omega)
      simp only [first, h1, h2, h3', h4', h5, h6, e3, ite_true, Bool.false_eq_true, ite_false]
  · simp only [first, h1, h2, h3, h3', h4, h4', h5, h6, Bool.false_eq_true, ite_false]

/-- 題名: 文字列を、2 つの部分の間で切ると、前の部分の並びは前の文字列のもの、後の部分の並びは後の文字列のものである

`lex_append` の逆。前の部分に、閉じていない引用符や注釈は無いとする。

変数:
* `a`、`b` — 切った、前と後の文字列
* `ps`、`qs` — 全体の部分の並びを、`a` の終わりで分けたもの。例: `select 1 -- x` を `1` の後で切れば、`ps` は 3 つ、`qs` は空白と注釈 -/
theorem lex_parted {b : List Char} {qs : List Piece} : ∀ {ps : List Piece} {a : List Char}, lex (a ++ b) = ps ++ qs → ps.flatMap (·.chars) = a → isOpen ps = false → lex a = ps ∧ lex b = qs
  | [], a, h, e, _ => by subst e; exact ⟨rfl, h⟩
  | p :: ps, a, h, e, ho => by
    have hb : p.kind ≠ .broken := fun hb => by simp [isOpen, hb] at ho
    have ho' : isOpen ps = false := by simp only [isOpen, List.any_cons, Bool.or_eq_false_iff] at ho ⊢; exact ho.2
    cases hx : a ++ b with
    | nil => rw [hx] at h; simp [lex, lexed] at h
    | cons c r =>
      have hp := (first_reads c r).2
      have hle := first_le (c :: r)
      rw [hx, lex_cons, List.cons_append] at h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      have hl : p.chars.length = (first (c :: r)).2 := by rw [← h1]; simp only [List.length_take]; omega
      simp only [List.flatMap_cons] at e
      have hn : (first (a ++ b)).2 ≤ a.length := by rw [hx, ← hl, ← e, List.length_append]; omega
      have ha : a ≠ [] := by intro ha; have := congrArg List.length e; rw [List.length_append, ha, List.length_nil] at this; omega
      have hf := first_cut ha (by rw [hx]; exact fun h => hb (by rw [← h1]; exact h)) hn
      have hd : (c :: r).drop (first (c :: r)).2 = ps.flatMap (·.chars) ++ b := by rw [← hl, ← hx, ← e, List.append_assoc, List.drop_left]
      rw [hd] at h2
      obtain ⟨h3, h4⟩ := lex_parted h2 rfl ho'
      refine ⟨?_, h4⟩
      cases a with
      | nil => exact absurd rfl ha
      | cons d a =>
        rw [lex_cons, hf, hx, ← hl]
        have e1 : (d :: a).take p.chars.length = p.chars := by rw [← e, List.take_left]
        have e2 : (d :: a).drop p.chars.length = ps.flatMap (·.chars) := by rw [← e, List.drop_left]
        rw [e1, e2, h3, show (first (c :: r)).1 = p.kind from congrArg Piece.kind h1]

/-- What follows a piece matters to it by its first character alone. -/
theorem first_swap {a x y : List Char} (hk : (first (a ++ x)).1 ≠ .broken) (hn : (first (a ++ x)).2 ≤ a.length) (he : x.head? = y.head?) : first (a ++ y) = first (a ++ x) := by
  cases x with
  | nil => cases y with
    | nil => rfl
    | cons => cases he
  | cons d x => cases y with
    | nil => cases he
    | cons e y =>
      obtain rfl : d = e := by simpa using he
      have ex : a ++ d :: x = (a ++ [d]) ++ x := by simp
      have ey : a ++ d :: y = (a ++ [d]) ++ y := by simp
      rw [ex] at hk hn
      have h1 := first_cut (by simp) hk (by rw [List.length_append]; omega)
      rw [ex, ey, ← h1]
      rw [← h1] at hk hn
      exact first_append (by simp) hk fun h => by rw [h, List.length_append, List.length_singleton] at hn; omega

theorem lex_swap {x y : List Char} (he : x.head? = y.head?) {qs : List Piece} : ∀ {ps : List Piece} {a : List Char}, lex (a ++ x) = ps ++ qs → ps.flatMap (·.chars) = a → isOpen ps = false → lex (a ++ y) = ps ++ lex y
  | [], a, _, e, _ => by subst e; rfl
  | p :: ps, a, h, e, ho => by
    have hb : p.kind ≠ .broken := fun hb => by simp [isOpen, hb] at ho
    have ho' : isOpen ps = false := by simp only [isOpen, List.any_cons, Bool.or_eq_false_iff] at ho ⊢; exact ho.2
    simp only [List.flatMap_cons] at e
    cases a with
    | nil =>
      exfalso
      obtain ⟨rest, hr⟩ := Cut.reads (lex_cut x) p (by rw [show lex x = p :: ps ++ qs from h]; simp)
      have hp : p.chars = [] := (List.append_eq_nil_iff.1 e).1
      cases hx : x with
      | nil => rw [hx] at h; simp [lex, lexed] at h
      | cons c r =>
        rw [hx, List.nil_append, lex_cons, List.cons_append] at h
        have := congrArg (fun q => q.chars.length) (List.cons.inj h).1
        have h2 := (first_reads c r).2
        simp [hp] at this; omega
    | cons c r =>
      have hf0 := (first_reads c (r ++ x)).2
      have hle := first_le (c :: (r ++ x))
      rw [List.cons_append, lex_cons, List.cons_append] at h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      have hl : p.chars.length = (first (c :: (r ++ x))).2 := by rw [← h1]; simp only [List.length_take]; omega
      have hn : (first (c :: r ++ x)).2 ≤ (c :: r).length := by rw [List.cons_append, ← hl, ← e, List.length_append]; omega
      have hf := first_swap (a := c :: r) (fun h => hb (by rw [← h1]; exact h)) hn he
      have hd : ∀ z, (c :: (r ++ z)).drop p.chars.length = ps.flatMap (·.chars) ++ z := fun z => by rw [← List.cons_append, ← e, List.append_assoc, List.drop_left]
      have ht : ∀ z, (c :: (r ++ z)).take p.chars.length = p.chars := fun z => by rw [← List.cons_append, ← e, List.append_assoc, List.take_left]
      rw [← hl, hd] at h2
      rw [List.cons_append] at hf ⊢
      rw [lex_cons, hf, List.cons_append, ← hl, ht, hd, lex_swap he h2 rfl ho', show (first (c :: (r ++ x))).1 = p.kind from congrArg Piece.kind h1]
      rfl

end Flowtract.GoogleSql.Lex
