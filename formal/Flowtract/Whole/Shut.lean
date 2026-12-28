import Flowtract.GoogleSql.LexCut
import Flowtract.Whole.Texts

/-!
# Flowtract.Whole.Shut — the last word of a text, and the comments behind it

A tool may write a `;` behind the last word of a text and leave the comments behind that; another writes it on a line of its own. `shut` says that every text whose quotations and comments are closed has such a place, and that white space at its end changes nothing.
-/

namespace Flowtract.Whole

open GoogleSql.Lex (Piece lex isSealed isOpen first isBlank isNameChar isBreak lineAt commentAt breakAt)

/-- 意味: 部分の並びが、空白と注釈だけであること。 -/
def Gaps (ps : List Piece) : Prop := ∀ p ∈ ps, p.isGap = true

theorem gaps_blank {w : List Char} (hw : ∀ c ∈ w, isBlank c = true) : Gaps (lex w) := by
  have h := lex_blank (b := []) hw
  rw [List.append_nil] at h
  rw [h]
  intro p hp
  simp only [show lex [] = [] from rfl, List.append_nil, List.mem_map] at hp
  obtain ⟨_, _, rfl⟩ := hp; rfl

theorem lineAt_past {x y : List Char} (h : x.length < lineAt (x ++ y)) : x.length ≤ lineAt x := by
  unfold lineAt at h ⊢
  dsimp only at h ⊢
  have hw := List.takeWhile_append (p := (!isBreak ·)) (xs := x) (ys := y)
  by_cases hf : (x.takeWhile (!isBreak ·)).length = x.length
  · omega
  · rw [ite_eq_right hf] at hw
    rw [hw] at h
    have hle : (x.takeWhile (!isBreak ·)).length ≤ x.length := (List.takeWhile_prefix _).length_le
    rw [List.drop_append_of_le_length hle] at h
    have hl : (x.drop (x.takeWhile (!isBreak ·)).length).length = x.length - (x.takeWhile (!isBreak ·)).length := List.length_drop
    have hb : ∀ d, (x.drop (x.takeWhile (!isBreak ·)).length).head? = some d → isBreak d = true := fun d hd => by
      rw [(GoogleSql.Lex.take_takeWhile (!isBreak ·) x).2] at hd
      simpa using GoogleSql.Lex.head_dropWhile hd
    match hd : x.drop (x.takeWhile (!isBreak ·)).length with
    | [] => rw [hd] at hl; simp at hl; omega
    | [d] =>
      rw [hd] at hl
      have := hb d (by rw [hd]; rfl)
      simp only [isBreak, Bool.or_eq_true, beq_iff_eq] at this
      simp only [List.length_singleton] at hl
      rcases this with rfl | rfl <;> simp [breakAt] <;> omega
    | d :: e :: r =>
      rw [hd] at h hl
      simp only [List.length_cons] at hl
      have : breakAt (d :: e :: r ++ y) ≤ 2 := by simp only [List.cons_append]; fun_cases breakAt (d :: e :: (r ++ y)) <;> simp
      have h2 : breakAt (d :: e :: r) = breakAt (d :: e :: r ++ y) := by
        by_cases h2 : d = '\r'
        · subst h2
          by_cases h3 : e = '\n'
          · subst h3; rfl
          · simp [breakAt, h3]
        · by_cases h3 : d = '\n'
          · subst h3; rfl
          · simp [breakAt, h2, h3]
      omega

theorem gaps_drop {w : List Char} (hw : ∀ c ∈ w, isBlank c = true) {x : List Char} {n : Nat} (h : x.length ≤ n) : Gaps (lex ((x ++ w).drop n)) := by
  refine gaps_blank fun c hc => hw c ?_
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append] at hc
  exact List.mem_of_mem_drop hc

/-- Comments and white space stay so, whatever white space follows. -/
theorem gaps_shut {w₀ w : List Char} (h₀ : ∀ c ∈ w₀, isBlank c = true) (hw : ∀ c ∈ w, isBlank c = true) : ∀ (k : Nat) {g : List Char}, g.length ≤ k → Gaps (lex (g ++ w₀)) → Gaps (lex (g ++ w))
  | _, [], _, _ => gaps_blank hw
  | 0, _ :: _, h, _ => by simp at h
  | k + 1, c :: r, hk, h => by
    have next : ∀ n, 0 < n → n ≤ (c :: r).length → first (c :: (r ++ w₀)) = (.comment, n) ∨ first (c :: (r ++ w₀)) = (.blank, n) → Gaps (lex ((c :: (r ++ w)).drop n)) := by
      intro n h0 hn hf
      have h1 : Gaps (lex ((c :: (r ++ w₀)).drop n)) := fun p hp => h p (by
        rw [List.cons_append, GoogleSql.Lex.lex_cons]
        rcases hf with hf | hf <;> rw [hf] <;> exact List.mem_cons_of_mem _ hp)
      rw [← List.cons_append, List.drop_append_of_le_length hn] at h1 ⊢
      exact gaps_shut h₀ hw k (by simp only [List.length_drop, List.length_cons] at hk ⊢; omega) h1
    have hfirst := h _ (by rw [List.cons_append, GoogleSql.Lex.lex_cons]; exact List.mem_cons_self)
    have close : ∀ kind n, first (c :: (r ++ w)) = (kind, n) → (kind = .comment ∨ kind = .blank) → Gaps (lex ((c :: (r ++ w)).drop n)) → Gaps (lex (c :: r ++ w)) := by
      intro kind n hf hk h1 p hp
      rw [List.cons_append, GoogleSql.Lex.lex_cons, hf] at hp
      rcases List.mem_cons.1 hp with rfl | hp
      · rcases hk with rfl | rfl <;> rfl
      · exact h1 p hp
    by_cases h1 : isBlank c = true
    · have e : ∀ z, first (c :: z) = (.blank, 1) := fun z => by simp [first, h1]
      exact close _ _ (e _) (.inr rfl) (next 1 (by omega) (by simp) (.inr (e _)))
    by_cases h2 : isNameChar c = true
    · exfalso
      have e2 := GoogleSql.Lex.first_word (by simpa using h1) h2 (r ++ w₀)
      rw [e2] at hfirst
      split at hfirst
      · rename_i hc
        have : ∀ n cs, (GoogleSql.Lex.quoted n cs).1 = .text ∨ (GoogleSql.Lex.quoted n cs).1 = .broken := fun n cs => by
          by_cases hb : (GoogleSql.Lex.quoted n cs).1 = .broken
          · exact .inr hb
          · exact .inl (GoogleSql.Lex.quoted_kind hb)
        rcases this ((c :: (r ++ w₀)).takeWhile GoogleSql.Lex.isNameChar).length (c :: (r ++ w₀)) with h | h <;> simp [Piece.isGap, h] at hfirst
      · simp [Piece.isGap] at hfirst
    by_cases h3 : (c == '#' || ['-', '-'].isPrefixOf (c :: r)) = true
    · have e : ∀ z, first (c :: (r ++ z)) = (.comment, lineAt (c :: (r ++ z))) := fun z => by
        have h3' : (c == '#' || ['-', '-'].isPrefixOf (c :: (r ++ z))) = true := by
          simp only [Bool.or_eq_true] at h3 ⊢
          exact h3.imp_right fun h => List.isPrefixOf_iff_prefix.2 ((List.isPrefixOf_iff_prefix.1 h).trans (List.prefix_append (c :: r) z))
        simp only [first, h1, h2, h3', ite_true, Bool.false_eq_true, ite_false]
      refine close _ _ (e w) (.inl rfl) ?_
      by_cases h4 : lineAt (c :: r ++ w) ≤ (c :: r).length
      · have h5 := GoogleSql.Lex.lineAt_cut h4
        by_cases h6 : lineAt (c :: r ++ w₀) ≤ (c :: r).length
        · have h7 := GoogleSql.Lex.lineAt_cut h6
          have h0 := (GoogleSql.Lex.first_reads c (r ++ w₀)).2
          rw [e] at h0
          have h8 : lineAt (c :: (r ++ w)) = lineAt (c :: (r ++ w₀)) := h5.symm.trans h7
          rw [h8]
          exact next _ h0 h6 (.inl (e _))
        · exact gaps_drop hw (x := c :: r) (by have := lineAt_past (Nat.lt_of_not_le h6); rw [← List.cons_append, ← h5]; exact this)
      · exact gaps_drop hw (x := c :: r) (Nat.le_of_lt (Nat.lt_of_not_le h4))
    by_cases h4 : ['/', '*'].isPrefixOf (c :: r) = true
    · obtain ⟨r, rfl, rfl⟩ : ∃ r', c = '/' ∧ r = '*' :: r' := by
        obtain ⟨z, hz⟩ := List.isPrefixOf_iff_prefix.1 h4
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hz
        exact ⟨z, hz.1.symm, hz.2.symm⟩
      have e : ∀ z, first ('/' :: ('*' :: r ++ z)) = match commentAt 2 (r ++ z) with | some n => (.comment, n) | none => (.broken, ('/' :: ('*' :: r ++ z)).length) := fun z => by
        simp only [first, h1, h2, List.cons_append]; rfl
      rw [e] at hfirst
      cases hm : commentAt 2 (r ++ w₀) with
      | none => rw [hm] at hfirst; simp [Piece.isGap] at hfirst
      | some m =>
        obtain ⟨body, rest, h5, h6, -⟩ := GoogleSql.Lex.commentAt_marks hm
        have hle : m ≤ 2 + r.length := by
          have h5' : r ++ w₀ = (body ++ ['*', '/']) ++ rest := by simpa using h5
          simp only [List.length_append, List.length_cons, List.length_nil] at h6
          rcases List.append_eq_append_iff.1 h5' with ⟨x, e1, e2⟩ | ⟨x, e1, -⟩
          · rcases List.eq_nil_or_concat x with rfl | ⟨x', d, rfl⟩
            · have := congrArg List.length e1
              simp at this; omega
            · rw [List.concat_eq_append] at e1 e2
              have := congrArg List.getLast? e1
              simp [List.getLast?_append] at this
              subst this
              exact absurd (h₀ '/' (by rw [e2]; simp)) (by decide)
          · have := congrArg List.length e1
            simp at this; omega
        have h7 := GoogleSql.Lex.commentAt_append w (GoogleSql.Lex.commentAt_cut w₀ hm hle)
        simp only [List.length_append, List.length_cons, List.length_nil] at h6
        exact close _ m (by rw [e, h7]) (.inl rfl) (next m (by omega) (by simp only [List.length_cons]; omega) (.inl (by rw [e, hm])))
    · exfalso
      have h3' : ¬ (c == '#' || ['-', '-'].isPrefixOf (c :: (r ++ w₀))) = true := by
        intro h; apply h3
        simp only [Bool.or_eq_true] at h ⊢
        refine h.imp_right fun h => ?_
        cases r with
        | nil =>
          cases w₀ with
          | nil => simp at h
          | cons d v =>
            have hd := h₀ d (by simp)
            simp only [List.nil_append, List.isPrefixOf, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
            rw [← h.2] at hd; exact absurd hd (by decide)
        | cons d r => simpa using h
      have h4' : ¬ ['/', '*'].isPrefixOf (c :: (r ++ w₀)) = true := by
        intro h; apply h4
        cases r with
        | nil =>
          cases w₀ with
          | nil => simp at h
          | cons d v =>
            have hd := h₀ d (by simp)
            simp only [List.nil_append, List.isPrefixOf, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
            rw [← h.2] at hd; exact absurd hd (by decide)
        | cons d r => simpa using h
      simp only [first, h1, h2, h3', h4', Bool.false_eq_true, ite_false] at hfirst
      split at hfirst
      · have : ∀ n cs, (GoogleSql.Lex.quoted n cs).1 = .text ∨ (GoogleSql.Lex.quoted n cs).1 = .broken := fun n cs => by
          by_cases hb : (GoogleSql.Lex.quoted n cs).1 = .broken
          · exact .inr hb
          · exact .inl (GoogleSql.Lex.quoted_kind hb)
        rcases this 0 (c :: (r ++ w₀)) with h | h <;> simp [Piece.isGap, h] at hfirst
      · split at hfirst
        · split at hfirst <;> simp [Piece.isGap] at hfirst
        · simp [Piece.isGap] at hfirst

theorem blank_code {d : Char} (h : isBlank d = true) : isNameChar d = false ∧ d ∉ ['\'', '"', '`'] := by
  have : ∀ c ∈ GoogleSql.Lex.blanks, isNameChar c = false ∧ c ∉ ['\'', '"', '`'] := by decide
  exact this d (by simpa [isBlank] using h)

/-- The piece that ends with white space is white space or a comment. -/
theorem last_gap {cs : List Char} {p : Piece} {d : Char} (hd : isBlank d = true) (hp : p ∈ lex cs) (ho : p.kind ≠ .broken) (h : p.chars.getLast? = some d) : p.isGap = true := by
  obtain ⟨h1, h2⟩ := blank_code hd
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h2
  obtain ⟨rest, hr⟩ := GoogleSql.Lex.Cut.reads (GoogleSql.Lex.lex_cut cs) p hp
  obtain ⟨k, xs⟩ := p
  cases k with
  | blank | comment => rfl
  | broken => exact absurd rfl ho
  | word => have := hr.2.1 d (List.mem_of_getLast? h); rw [h1] at this; cases this
  | text =>
    obtain ⟨before, mark, body, e, _, hm⟩ := hr
    simp only at e h; subst e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> rw [List.getLast?_append] at h <;> simp at h <;> first | exact absurd h.symm h2.1 | exact absurd h.symm h2.2.1 | exact absurd h.symm h2.2.2
  | name =>
    obtain ⟨body, e⟩ := hr
    simp only at e h; subst e
    rw [List.getLast?_append] at h; simp at h; exact absurd h.symm h2.2.2
  | sign =>
    obtain ⟨c, e, hb, _⟩ := hr
    simp only at e h; subst e
    simp at h; subst h; rw [hd] at hb; cases hb

/-- No piece is empty. -/
theorem piece_written {cs : List Char} {q : Piece} (hq : q ∈ lex cs) (hk : q.kind ≠ .broken) : q.chars ≠ [] := by
  intro hn
  obtain ⟨rest, hr⟩ := GoogleSql.Lex.Cut.reads (GoogleSql.Lex.lex_cut _) q hq
  obtain ⟨k, xs⟩ := q
  cases k <;> simp only at hn hr <;> subst hn
  · obtain ⟨_, e, _⟩ := hr; simp at e
  · rcases hr with ⟨m, _, _, e, hm, _⟩ | ⟨_, e, _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> simp at e
    · simp at e
  · exact hr.1 rfl
  · obtain ⟨_, m, _, e, _, hm⟩ := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp at e
  · obtain ⟨_, e⟩ := hr; simp at e
  · obtain ⟨_, e, _⟩ := hr; simp at e
  · exact hk rfl

/-- The last character of a text is that of its last piece. -/
theorem last_char {cs : List Char} {p : Piece} (h : (lex cs).getLast? = some p) (hk : p.kind ≠ .broken) : p.chars.getLast? = cs.getLast? := by
  rcases List.eq_nil_or_concat (lex cs) with e | ⟨a, q, e⟩
  · rw [e] at h; cases h
  · rw [List.concat_eq_append] at e
    rw [e, List.getLast?_concat] at h
    cases h
    have hp := piece_written (cs := cs) (q := p) (by rw [e]; simp) hk
    have ht := GoogleSql.Lex.lex_text cs
    rw [e] at ht
    rw [← ht]
    cases hq : p.chars.getLast? with
    | none => exact absurd (by simpa using hq) hp
    | some c => simp [List.getLast?_append, hq]

/-- A closed text that ends with a line break can be followed by any other. -/
theorem sealed_line {cs : List Char} (h : isOpen (lex (cs ++ ['\n'])) = false) : isSealed (lex (cs ++ ['\n'])) = true ∧ ∀ p, (lex (cs ++ ['\n'])).getLast? = some p → p.isGap = true := by
  have key : ∀ p, (lex (cs ++ ['\n'])).getLast? = some p → p.kind ≠ .broken ∧ p.chars.getLast? = some '\n' := fun p hp => by
    have hk : p.kind ≠ .broken := fun hk => by
      rw [isOpen, List.any_eq_false] at h
      exact h p (List.mem_of_getLast? hp) (by simp [hk])
    exact ⟨hk, by rw [last_char hp hk]; simp⟩
  refine ⟨?_, fun p hp => last_gap (d := '\n') (by decide) (List.mem_of_getLast? hp) (key p hp).1 (key p hp).2⟩
  simp only [isSealed, h, Bool.not_false, Bool.true_and]
  cases hp : (lex (cs ++ ['\n'])).getLast? with
  | none => rfl
  | some p => simp [(key p hp).2]

/-- 意味: 部分の並びを、最後の語までと、その後の空白と注釈に分けたもの。 -/
def behind (ps : List Piece) : List Piece × List Piece := ((ps.reverse.dropWhile (·.isGap)).reverse, (ps.reverse.takeWhile (·.isGap)).reverse)

theorem behind_eq (ps : List Piece) : (behind ps).1 ++ (behind ps).2 = ps ∧ Gaps (behind ps).2 ∧ ∀ p, (behind ps).1.getLast? = some p → p.isGap = false := by
  refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [behind, ← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · exact List.all_eq_true.1 List.all_takeWhile p (List.mem_reverse.1 hp)
  · rw [behind, List.getLast?_reverse] at hp
    have := List.head?_dropWhile_not (·.isGap) ps.reverse
    rw [hp] at this; simpa using this

/-- The cut is where the last word ends, however the text is written as words and comments. -/
theorem behind_unique {a b : List Piece} (ha : ∀ p, a.getLast? = some p → p.isGap = false) (hb : Gaps b) : behind (a ++ b) = (a, b) := by
  have h1 : (a ++ b).reverse = b.reverse ++ a.reverse := List.reverse_append
  have hd : a.reverse.dropWhile (·.isGap) = a.reverse ∧ a.reverse.takeWhile (·.isGap) = [] := by
    cases h : a.reverse with
    | nil => exact ⟨rfl, rfl⟩
    | cons p r =>
      have := ha p (by rw [← List.head?_reverse, h]; rfl)
      simp [this]
  have hb' : ∀ p ∈ b.reverse, p.isGap = true := fun p hp => hb p (List.mem_reverse.1 hp)
  rw [behind, h1, List.dropWhile_append_of_pos hb', List.takeWhile_append_of_pos hb', hd.1, hd.2]
  simp

/-- 題名: 引用符と注釈の閉じた文字列は、最後の語の後で 2 つに分けられる。後の部分は、どんな空白を続けても、空白と注釈だけである

行末までの注釈で終わり、改行の無い文字列でもよい。

変数:
* `t` — 閉じる文字列。例: `select 1 -- x` は、`select 1` と ` -- x` に分かれる
* `w₀` — 続けると閉じる空白。無くてもよい。例: 改行 -/
theorem shut_tail {t w₀ : List Char} (h₀ : ∀ c ∈ w₀, isBlank c = true) (h : isOpen (lex (t ++ w₀)) = false) : ∃ c g, t = c ++ g ∧ isSealed (lex c) = true ∧ (∀ p, (lex c).getLast? = some p → p.isGap = false) ∧
    ∀ w, (∀ x ∈ w, isBlank x = true) → lex (t ++ w) = lex c ++ lex (g ++ w) ∧ Gaps (lex (g ++ w)) := by
  obtain ⟨h1, h2, h3⟩ := behind_eq (lex (t ++ w₀))
  generalize (behind (lex (t ++ w₀))).1 = a at h1 h3
  generalize (behind (lex (t ++ w₀))).2 = b at h1 h2
  have ho : isOpen a = false := by rw [← h1] at h; simp only [isOpen, List.any_append, Bool.or_eq_false_iff] at h ⊢; exact h.1
  have ht : a.flatMap (·.chars) ++ b.flatMap (·.chars) = t ++ w₀ := by rw [← List.flatMap_append, h1, GoogleSql.Lex.lex_text]
  obtain ⟨g, hg, ht⟩ : ∃ g, b.flatMap (·.chars) = g ++ w₀ ∧ t = a.flatMap (·.chars) ++ g := by
    rcases List.append_eq_append_iff.1 ht with ⟨g, e1, e2⟩ | ⟨x, e1, e2⟩
    · exact ⟨g, e2, e1⟩
    · rcases List.eq_nil_or_concat x with rfl | ⟨x', d, rfl⟩
      · exact ⟨[], by simpa using e2.symm, by simpa using e1.symm⟩
      · exfalso
        rw [List.concat_eq_append] at e1 e2
        have hd : isBlank d = true := h₀ d (by rw [e2]; simp)
        rcases List.eq_nil_or_concat a with rfl | ⟨a', p, rfl⟩
        · simp at e1
        · rw [List.concat_eq_append] at e1 h1 h3 ho
          have hp : p ∈ lex (t ++ w₀) := by rw [← h1]; simp
          have hk : p.kind ≠ .broken := fun hk => by simp [isOpen, List.any_append, hk] at ho
          have hl : p.chars.getLast? = some d := by
            have := congrArg List.getLast? e1
            simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getLast?_append, List.getLast?_singleton, Option.some_or] at this
            cases hq : p.chars.getLast? with
            | some c => rw [hq] at this; simpa using this
            | none => exact absurd (by simpa using hq) (piece_written hp hk)
          have := h3 p (by simp)
          rw [last_gap hd hp hk hl] at this; cases this
  have hl : lex (a.flatMap (·.chars) ++ (g ++ w₀)) = a ++ b := by rw [h1, ht, List.append_assoc]
  obtain ⟨e1, e2⟩ := GoogleSql.Lex.lex_parted hl rfl ho
  have hs : isSealed (lex (a.flatMap (·.chars))) = true := by
    rw [e1]
    simp only [isSealed, ho, Bool.not_false, Bool.true_and]
    cases hq : a.getLast? with
    | none => rfl
    | some p => have := h3 p hq; simp only [Piece.isGap, Bool.or_eq_false_iff] at this; simp [bne, this.2]
  refine ⟨_, g, ht, hs, by rw [e1]; exact h3, fun w hw => ⟨?_, gaps_shut h₀ hw g.length (Nat.le_refl _) (by rw [e2]; exact h2)⟩⟩
  rw [ht, List.append_assoc]
  cases g with
  | nil => exact GoogleSql.Lex.lex_append _ (Nat.le_refl _) hs fun p d _ hd => endsBefore_blank p (hw d (List.mem_of_mem_head? (by simpa using hd)))
  | cons x g =>
    have := GoogleSql.Lex.lex_swap (x := x :: g ++ w₀) (y := x :: g ++ w) rfl hl rfl ho
    rw [this, e1]

theorem gaps_open {ps : List Piece} (h : Gaps ps) : isOpen ps = false := by
  rw [isOpen, List.any_eq_false]
  intro p hp hk
  have := h p hp
  simp only [beq_iff_eq] at hk
  simp [Piece.isGap, hk] at this

/-- 題名: 引用符と注釈が閉じているかどうかは、文字列の終わりの空白を、ほかの空白に取り替えても、変わらない

変数:
* `t` — 文字列。例: `select 1 -- x`
* `w₀`、`w` — 取り替える前と後の空白。無くてもよい。例: 無しと、改行 -/
theorem shut_open {t w₀ w : List Char} (h₀ : ∀ c ∈ w₀, isBlank c = true) (hw : ∀ c ∈ w, isBlank c = true) (h : isOpen (lex (t ++ w₀)) = false) : isOpen (lex (t ++ w)) = false := by
  obtain ⟨c, g, -, hs, -, h4⟩ := shut_tail h₀ h
  obtain ⟨h5, h6⟩ := h4 w hw
  have e2 := gaps_open h6
  simp only [isSealed, Bool.and_eq_true, Bool.not_eq_true'] at hs
  have e3 := hs.1
  rw [h5]
  unfold isOpen at e2 e3 ⊢
  rw [List.any_append, e2, e3]; rfl

end Flowtract.Whole
