import Flowtract.Whole.Texts
import Flowtract.Adapter.Sent

/-!
# Flowtract.Whole.Joined — the script Flowtract joins from the texts of a job

`Adapter.scriptText` puts a `;` behind a text that has none. Here it is shown that this changes nothing that counts (`SameScript`), and that the script is finished text by text. Used for dbt and for Dataform alike.
-/

namespace Flowtract.Whole

open GoogleSql.Lex (Piece lex isSealed)
open Adapter (endsStatement sentText scriptText blankText)

theorem semicolon_last {cs : List Char} {p : Piece} (hp : p ∈ lex cs) (ho : p.kind ≠ .broken) (hg : p.isGap = false) (h : p.chars.getLast? = some ';') : p.is ';' = true := by
  obtain ⟨rest, hr⟩ := GoogleSql.Lex.Cut.reads (GoogleSql.Lex.lex_cut cs) p hp
  obtain ⟨k, xs⟩ := p
  cases k with
  | blank => simp [Piece.isGap] at hg
  | comment => simp [Piece.isGap] at hg
  | broken => exact absurd rfl ho
  | word =>
    have := hr.2.1 ';' (List.mem_of_getLast? h)
    exact absurd this (by decide)
  | text =>
    obtain ⟨before, mark, body, e, _, hm⟩ := hr
    simp only at e h; subst e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> rw [List.getLast?_append] at h <;> simp at h
  | name =>
    obtain ⟨body, e⟩ := hr
    simp only at e h; subst e
    rw [List.getLast?_append] at h; simp at h
  | sign =>
    obtain ⟨c, e, _⟩ := hr
    simp only at e h; subst e
    simp at h; subst h; rfl

/-! ## A line break closes a comment -/

/-- 意味: 文字列が、引用符か `/*` の開いたまま終わっていないこと。`--` の注釈が、改行の無いまま最後にあるのはよい。 -/
def Unopened (a : String) : Prop := GoogleSql.Lex.isOpen (lex a.toList) = false

theorem Whole.unopened {a : String} (h : Whole a) : Unopened a := by
  unfold Whole isSealed at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1

theorem unopened_whole {a : String} (h : Adapter.wholeText a = true) : Unopened a := by
  unfold Adapter.wholeText Adapter.lastCode at h
  unfold Unopened
  cases ho : GoogleSql.Lex.isOpen (lex a.toList) with
  | false => rfl
  | true => simp [ho] at h

theorem unopened_ends {a : String} (h : endsStatement a = true) : Unopened a := by
  refine unopened_whole ?_
  unfold endsStatement at h
  unfold Adapter.wholeText
  split at h <;> simp_all

theorem line_break {a : List Char} (h : GoogleSql.Lex.lineAt a = a.length) (hl : a.getLast? ≠ some '\n') : GoogleSql.Lex.lineAt (a ++ ['\n']) = a.length + 1 := by
  obtain ⟨h1, h2⟩ := GoogleSql.Lex.take_takeWhile (!GoogleSql.Lex.isBreak ·) a
  have hs := List.takeWhile_append_dropWhile (p := (!GoogleSql.Lex.isBreak ·)) (l := a)
  have hw : ∀ c ∈ a.takeWhile (!GoogleSql.Lex.isBreak ·), (!GoogleSql.Lex.isBreak c) = true := fun c hc => GoogleSql.Lex.mem_takeWhile (p := (!GoogleSql.Lex.isBreak ·)) hc
  have hd : ∀ c, (a.dropWhile (!GoogleSql.Lex.isBreak ·)).head? = some c → (!GoogleSql.Lex.isBreak c) = false := fun c hc => GoogleSql.Lex.head_dropWhile (p := (!GoogleSql.Lex.isBreak ·)) hc
  unfold GoogleSql.Lex.lineAt at h ⊢
  simp only [h2] at h
  generalize a.takeWhile (!GoogleSql.Lex.isBreak ·) = w at *
  generalize a.dropWhile (!GoogleSql.Lex.isBreak ·) = d at *
  subst hs
  have hb : GoogleSql.Lex.breakAt d = d.length := by rw [List.length_append] at h; omega
  have hd' : d = [] ∨ d = ['\r'] := by
    revert hb
    fun_cases GoogleSql.Lex.breakAt d with
    | case1 r => intro hb; cases r with | nil => simp at hl | cons => simp at hb
    | case2 r _ => intro hb; cases r with | nil => exact .inr rfl | cons => simp at hb
    | case3 r => intro hb; cases r with | nil => simp at hl | cons => simp at hb
    | case4 => intro hb; exact .inl (List.length_eq_zero_iff.1 hb.symm)
  have ht : (w ++ d ++ ['\n']).takeWhile (!GoogleSql.Lex.isBreak ·) = w := by
    rw [List.append_assoc, List.takeWhile_append_of_pos hw]
    rcases hd' with rfl | rfl <;> simp [GoogleSql.Lex.isBreak]
  simp only [ht]
  rw [List.append_assoc, List.drop_left]
  rcases hd' with rfl | rfl <;> simp [GoogleSql.Lex.breakAt]

theorem first_line {c : Char} {r : List Char} (hk : (GoogleSql.Lex.first (c :: r)).1 = .comment) (hn : (GoogleSql.Lex.first (c :: r)).2 = (c :: r).length) (hs : c ≠ '/')
    (hl : (c :: r).getLast? ≠ some '\n') : GoogleSql.Lex.first (c :: r ++ ['\n']) = (.comment, (c :: r).length + 1) := by
  have quoted : ∀ n cs, (GoogleSql.Lex.quoted n cs).1 ≠ .comment := fun n cs h => by
    have := GoogleSql.Lex.quoted_kind (n := n) (cs := cs) (by rw [h]; simp)
    rw [h] at this; cases this
  by_cases h1 : GoogleSql.Lex.isBlank c = true
  · simp [GoogleSql.Lex.first, h1] at hk
  by_cases h2 : GoogleSql.Lex.isNameChar c = true
  · rw [GoogleSql.Lex.first_word (by simpa using h1) h2] at hk
    split at hk
    · exact absurd hk (quoted _ _)
    · cases hk
  by_cases h3 : (c == '#' || ['-', '-'].isPrefixOf (c :: r)) = true
  · have h3' : (c == '#' || ['-', '-'].isPrefixOf (c :: (r ++ ['\n']))) = true := by
      rw [Bool.or_eq_true] at h3 ⊢
      refine h3.imp id fun h => ?_
      rw [List.isPrefixOf_iff_prefix] at h ⊢
      exact h.trans ⟨['\n'], by simp⟩
    have e : ∀ x, (c == '#' || ['-', '-'].isPrefixOf (c :: x)) = true → GoogleSql.Lex.first (c :: x) = (.comment, GoogleSql.Lex.lineAt (c :: x)) := fun x hx => by
      simp only [GoogleSql.Lex.first, h1, h2, hx, ite_true, Bool.false_eq_true, ite_false]
    rw [e r h3] at hn
    rw [List.cons_append, e _ h3', ← List.cons_append, line_break hn hl]
  · exfalso
    have h4 : ['/', '*'].isPrefixOf (c :: r) = false := by
      rw [← Bool.not_eq_true, List.isPrefixOf_iff_prefix]; rintro ⟨t, ht⟩; simp at ht; exact hs ht.1.symm
    simp only [GoogleSql.Lex.first, h1, h2, h3, h4, Bool.false_eq_true, ite_false] at hk
    split at hk
    · exact quoted _ _ hk
    · split at hk
      · split at hk <;> cases hk
      · cases hk

theorem lex_line : ∀ (k : Nat) {a : List Char}, a.length ≤ k → GoogleSql.Lex.isOpen (lex a) = false →
    ∃ u v w, lex a = u ++ v ∧ lex (a ++ ['\n']) = u ++ w ∧ (∀ p ∈ v, p.isGap = true) ∧ (∀ p ∈ w, p.isGap = true) ∧ isSealed w = true ∧ w ≠ []
  | _, [], _, _ => ⟨[], [], [⟨.blank, ['\n']⟩], rfl, by decide, by simp, by simp [Piece.isGap], by decide, by simp⟩
  | 0, _ :: _, h, _ => by simp at h
  | k + 1, c :: r, h, ho => by
    have hp := (GoogleSql.Lex.first_reads c r).2
    have hle := GoogleSql.Lex.first_le (c :: r)
    have e := GoogleSql.Lex.lex_cons c r
    rw [e] at ho
    have hk : (GoogleSql.Lex.first (c :: r)).1 ≠ .broken := by intro hk; simp [GoogleSql.Lex.isOpen, hk] at ho
    by_cases hn : (GoogleSql.Lex.first (c :: r)).2 = (c :: r).length
    · have e1 : lex (c :: r) = [⟨(GoogleSql.Lex.first (c :: r)).1, c :: r⟩] := by rw [e, hn, List.drop_length, List.take_length]; rfl
      by_cases hs : isSealed (lex (c :: r)) = true
      · refine ⟨lex (c :: r), [], [⟨.blank, ['\n']⟩], by simp, ?_, by simp, by simp [Piece.isGap], by decide, by simp⟩
        rw [GoogleSql.Lex.lex_append _ (Nat.le_refl _) hs]
        · rfl
        · intro p d _ hd
          have : d = '\n' := by simpa using hd.symm
          subst this; exact endsBefore_blank p (by decide)
      · rw [e1] at hs
        simp only [isSealed, GoogleSql.Lex.isOpen, List.any_cons, List.any_nil, Bool.or_false, List.getLast?_singleton, List.head?_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, hk,
          not_false_eq_true, true_and, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, Option.some.injEq, not_or, Decidable.not_not] at hs
        obtain ⟨⟨hc, hh⟩, hl⟩ := hs
        have hf := first_line hc hn hh hl
        refine ⟨[], [⟨(GoogleSql.Lex.first (c :: r)).1, c :: r⟩], [⟨.comment, c :: r ++ ['\n']⟩], e1, ?_, by simp [Piece.isGap, hc], by simp [Piece.isGap],
          by unfold isSealed GoogleSql.Lex.isOpen; simp only [List.getLast?_singleton, List.getLast?_concat]; simp, by simp⟩
        rw [List.cons_append, GoogleSql.Lex.lex_cons, ← List.cons_append, hf, List.take_of_length_le (by simp), List.drop_eq_nil_of_le (by simp)]; rfl
    · have hf : GoogleSql.Lex.first (c :: r ++ ['\n']) = GoogleSql.Lex.first (c :: r) := GoogleSql.Lex.first_append (by simp) hk fun hl => absurd hl hn
      obtain ⟨u, v, w, g1, g2, g3, g4, g5, g6⟩ := lex_line k (a := (c :: r).drop (GoogleSql.Lex.first (c :: r)).2) (by simp only [List.length_drop, List.length_cons] at h ⊢; omega)
        (by simp only [GoogleSql.Lex.isOpen, List.any_cons, Bool.or_eq_false_iff] at ho ⊢; exact ho.2)
      refine ⟨⟨(GoogleSql.Lex.first (c :: r)).1, (c :: r).take (GoogleSql.Lex.first (c :: r)).2⟩ :: u, v, w, by rw [e, g1, List.cons_append], ?_, g3, g4, g5, g6⟩
      rw [List.cons_append, GoogleSql.Lex.lex_cons, ← List.cons_append, hf, List.take_append_of_le_length hle, List.drop_append_of_le_length hle, g2, List.cons_append]

theorem apart_gaps : ∀ {v : List Piece} (last : Option Piece) (gap : Bool), (∀ p ∈ v, p.isGap = true) → apart last gap v = []
  | [], _, _, _ => rfl
  | p :: v, last, gap, h => by simp only [apart, h p (by simp), ite_true]; exact apart_gaps _ _ fun q hq => h q (by simp [hq])

/-- 題名: 引用符と `/*` の閉じた文字列は、改行を続ければ、後に何が続いても変わらず、比べる部分は同じである

変数:
* `a` — 文字列。例: `select 1 -- 終わり` -/
theorem core_line {a : String} (ha : Unopened a) : Whole (a ++ "\n") ∧ core (a ++ "\n") = core a ∧ ∀ p, (lex (a ++ "\n").toList).getLast? = some p → p.isGap = true := by
  obtain ⟨u, v, w, g1, g2, g3, g4, g5, g6⟩ := lex_line _ (Nat.le_refl _) ha
  have g2' : lex (a ++ "\n").toList = u ++ w := by rw [String.toList_append]; exact g2
  refine ⟨?_, ?_, ?_⟩
  · unfold Unopened at ha
    unfold Whole
    rw [g2']
    rw [g1] at ha
    unfold isSealed GoogleSql.Lex.isOpen at *
    simp only [List.any_append, Bool.or_eq_false_iff, Bool.and_eq_true, Bool.not_eq_true'] at *
    refine ⟨⟨ha.1, g5.1⟩, ?_⟩
    rw [List.getLast?_append]
    cases hl : w.getLast? with
    | none => simp at hl; exact absurd hl g6
    | some p => rw [hl] at g5; exact g5.2
  · unfold core
    rw [g2', g1, apart_append, apart_append, apart_gaps _ _ g3, apart_gaps _ _ g4]
  · intro p hp
    rw [g2', List.getLast?_append] at hp
    cases hl : w.getLast? with
    | none => simp at hl; exact absurd hl g6
    | some q => rw [hl] at hp; cases hp; exact g4 _ (List.mem_of_getLast? hl)

/-- 題名: 閉じていて、最後が `;` である文字列は、改行を続ければ、終わっている

変数:
* `a` — 文字列。例: `sql_header` の `create temp function …;` -/
theorem finished_line {a : String} (ha : Unopened a) (he : endsStatement a = true) : Finished (a ++ "\n") := by
  obtain ⟨hw, hc, hg⟩ := core_line ha
  have hopen : GoogleSql.Lex.isOpen (lex a.toList) = false := ha
  refine ⟨hw, hg, ?_⟩
  · rw [hc]
    unfold endsStatement Adapter.lastCode at he
    simp only [hopen, Bool.false_eq_true, ite_false] at he
    rw [← apart_pieces _ none false] at he
    change (match some ((((core a).map (·.2)).getLast?).bind (·.chars.getLast?)) with | some none => true | some (some c) => c == ';' | none => false) = true at he
    rcases List.eq_nil_or_concat (core a) with e | ⟨x, z, e⟩
    · exact .inl e
    · refine .inr ⟨x, ?_⟩
      rw [e] at he ⊢
      have hz : z ∈ core a := by rw [e]; simp
      have hz2 : z.2 ∈ GoogleSql.Lex.solid (lex a.toList) := by
        rw [← apart_pieces _ none false]; exact List.mem_map_of_mem hz
      obtain ⟨hm, hg⟩ := List.mem_filter.1 hz2
      have hg : z.2.isGap = false := by simpa using hg
      have hb : z.2.kind ≠ .broken := fun hk => by
        unfold GoogleSql.Lex.isOpen at hopen
        rw [List.any_eq_false] at hopen
        exact hopen _ hm (by simp [hk])
      have hlast : z.2.chars.getLast? = some ';' := by
        simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil, List.getLast?_concat, Option.bind_some] at he
        cases hq : z.2.chars.getLast? with
        | none =>
          exfalso
          obtain ⟨rest, hr⟩ := GoogleSql.Lex.Cut.reads (GoogleSql.Lex.lex_cut a.toList) _ hm
          have hn : z.2.chars = [] := by simpa using hq
          cases hk : z.2.kind with
          | blank => simp [Piece.isGap, hk] at hg
          | comment => simp [Piece.isGap, hk] at hg
          | broken => exact hb hk
          | word => rw [hk, hn] at hr; exact hr.1 rfl
          | text =>
            rw [hk, hn] at hr
            obtain ⟨b, m, d, e', _, hm'⟩ := hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
            rcases hm' with rfl | rfl | rfl | rfl <;> simp at e'
          | name => rw [hk, hn] at hr; obtain ⟨b, e'⟩ := hr; simp at e'
          | sign => rw [hk, hn] at hr; obtain ⟨c, e', _⟩ := hr; simp at e'
        | some c => rw [hq] at he; simp at he; rw [he]
      rw [List.concat_eq_append, apart_semicolon (lex a.toList) none false z hz (semicolon_last hm hb hg hlast)]

/-- **What Flowtract puts behind a text.**

題名: Flowtract が 1 つの文の後に置く `;` と改行は、空の文の違いにしかならず、文字列は終わる

変数:
* `a` — 引用符と `/*` の閉じた文字列。例: `merge` 文 -/
theorem sent_same {a : String} (ha : Unopened a) : Finished (sentText a) ∧ SameScript (sentText a) a := by
  unfold sentText
  cases he : endsStatement a with
  | true =>
    simp only [ite_true]
    refine ⟨finished_line ha he, ?_⟩
    unfold SameScript; rw [(core_line ha).2.1]
  | false =>
    have e : a ++ "\n;\n" = a ++ "\n" ++ ("" ++ ";\n") := by rw [String.append_assoc]; rfl
    simp only [Bool.false_eq_true, ite_false]
    rw [e]
    obtain ⟨h1, h2⟩ := ended (g := "") (core_line ha).1 (by simp)
    refine ⟨h1, h2.trans ?_⟩
    unfold SameScript; rw [(core_line ha).2.1]

/-- The same for texts of which only this is known: with what Flowtract puts behind them they are finished. A text that ends with a comment and no line break is one. -/
theorem script_finished {as bs : List String} (ha : ∀ a ∈ as, Finished (sentText a) ∧ blankText a = false) (hb : ∀ b ∈ bs, Finished b)
    (h : as.map (statements true <| core <| sentText ·) = bs.map (statements true <| core ·)) : SameScript (scriptText as) (String.join bs) := by
  have hf : as.filter (!blankText ·) = as := List.filter_eq_self.2 fun a hm => by simp [(ha a hm).2]
  unfold scriptText
  rw [hf]
  refine SameScript.join ?_ hb (by rw [← h, List.map_map]; rfl)
  intro x hx
  obtain ⟨a, hm, rfl⟩ := List.mem_map.1 hx
  exact (ha a hm).1

/-- **The script of a job of Flowtract.**

題名: Flowtract がジョブの文字列をつないだスクリプトは、1 つずつ同じ、終わった文字列をつないだスクリプトと同じである

変数:
* `as` — Flowtract の書いた、ジョブの文字列
* `bs` — ツールがつなぐ文字列。後に置く `;` と改行を含む -/
theorem script_joined {as bs : List String} (ha : ∀ a ∈ as, Unopened a ∧ blankText a = false) (hb : ∀ b ∈ bs, Finished b)
    (h : as.map (statements true <| core ·) = bs.map (statements true <| core ·)) : SameScript (scriptText as) (String.join bs) :=
  script_finished (fun a hm => ⟨(sent_same (ha a hm).1).1, (ha a hm).2⟩) hb (h ▸ List.map_congr_left fun a hm => (sent_same (ha a hm).1).2)

/-! ## The last statement

A tool puts `;` directly behind the statement it sends last. Where the statement ends with a comment up to the end of the line, the `;` belongs to the comment. Nothing follows, so that the script is the same. -/

theorem comment_reads {c : Char} {r : List Char} (hk : (GoogleSql.Lex.first (c :: r)).1 = .comment) (hs : c ≠ '/') (t : List Char) :
    (GoogleSql.Lex.first (c :: r)).2 = GoogleSql.Lex.lineAt (c :: r) ∧ GoogleSql.Lex.first (c :: r ++ t) = (.comment, GoogleSql.Lex.lineAt (c :: r ++ t)) := by
  have quoted : ∀ n cs, (GoogleSql.Lex.quoted n cs).1 ≠ .comment := fun n cs h => by
    have := GoogleSql.Lex.quoted_kind (n := n) (cs := cs) (by rw [h]; simp)
    rw [h] at this; cases this
  by_cases h1 : GoogleSql.Lex.isBlank c = true
  · simp [GoogleSql.Lex.first, h1] at hk
  by_cases h2 : GoogleSql.Lex.isNameChar c = true
  · rw [GoogleSql.Lex.first_word (by simpa using h1) h2] at hk
    split at hk
    · exact absurd hk (quoted _ _)
    · cases hk
  by_cases h3 : (c == '#' || ['-', '-'].isPrefixOf (c :: r)) = true
  · have h3' : (c == '#' || ['-', '-'].isPrefixOf (c :: (r ++ t))) = true := by
      rw [Bool.or_eq_true] at h3 ⊢
      refine h3.imp id fun h => ?_
      rw [List.isPrefixOf_iff_prefix] at h ⊢
      exact h.trans ⟨t, by simp⟩
    have e : ∀ x, (c == '#' || ['-', '-'].isPrefixOf (c :: x)) = true → GoogleSql.Lex.first (c :: x) = (.comment, GoogleSql.Lex.lineAt (c :: x)) := fun x hx => by
      simp only [GoogleSql.Lex.first, h1, h2, hx, ite_true, Bool.false_eq_true, ite_false]
    exact ⟨by rw [e r h3], by rw [List.cons_append, e _ h3']⟩
  · exfalso
    have h4 : ['/', '*'].isPrefixOf (c :: r) = false := by
      rw [← Bool.not_eq_true, List.isPrefixOf_iff_prefix]; rintro ⟨t, ht⟩; simp at ht; exact hs ht.1.symm
    simp only [GoogleSql.Lex.first, h1, h2, h3, h4, Bool.false_eq_true, ite_false] at hk
    split at hk
    · exact quoted _ _ hk
    · split at hk
      · split at hk <;> cases hk
      · cases hk

/-- 意味: 行末までの注釈の後に `;` と改行を続けたとき、注釈は、それらを含むか、`\r` で終わっていて前のまま終わる。 -/
theorem line_ends {a : List Char} (h : GoogleSql.Lex.lineAt a = a.length) (hl : a.getLast? ≠ some '\n') :
    GoogleSql.Lex.lineAt (a ++ [';', '\n']) = a.length + 2 ∨ GoogleSql.Lex.lineAt (a ++ [';', '\n']) = a.length := by
  obtain ⟨h1, h2⟩ := GoogleSql.Lex.take_takeWhile (!GoogleSql.Lex.isBreak ·) a
  have hs := List.takeWhile_append_dropWhile (p := (!GoogleSql.Lex.isBreak ·)) (l := a)
  have hw : ∀ c ∈ a.takeWhile (!GoogleSql.Lex.isBreak ·), (!GoogleSql.Lex.isBreak c) = true := fun c hc => GoogleSql.Lex.mem_takeWhile (p := (!GoogleSql.Lex.isBreak ·)) hc
  unfold GoogleSql.Lex.lineAt at h ⊢
  simp only [h2] at h
  generalize a.takeWhile (!GoogleSql.Lex.isBreak ·) = w at *
  generalize a.dropWhile (!GoogleSql.Lex.isBreak ·) = d at *
  subst hs
  have hb : GoogleSql.Lex.breakAt d = d.length := by rw [List.length_append] at h; omega
  have hd' : d = [] ∨ d = ['\r'] := by
    revert hb
    fun_cases GoogleSql.Lex.breakAt d with
    | case1 r => intro hb; cases r with | nil => simp at hl | cons => simp at hb
    | case2 r _ => intro hb; cases r with | nil => exact .inr rfl | cons => simp at hb
    | case3 r => intro hb; cases r with | nil => simp at hl | cons => simp at hb
    | case4 => intro hb; exact .inl (List.length_eq_zero_iff.1 hb.symm)
  rcases hd' with rfl | rfl
  · left
    have ht : (w ++ [] ++ [';', '\n']).takeWhile (!GoogleSql.Lex.isBreak ·) = w ++ [';'] := by
      rw [List.append_assoc, List.takeWhile_append_of_pos hw]; simp [GoogleSql.Lex.isBreak]
    simp only [ht]
    rw [show w ++ [] ++ [';', '\n'] = (w ++ [';']) ++ ['\n'] by simp, List.drop_left]
    simp [GoogleSql.Lex.breakAt]
  · right
    have ht : (w ++ ['\r'] ++ [';', '\n']).takeWhile (!GoogleSql.Lex.isBreak ·) = w := by
      rw [List.append_assoc, List.takeWhile_append_of_pos hw]; simp [GoogleSql.Lex.isBreak]
    simp only [ht]
    rw [List.append_assoc, List.drop_left]
    simp [GoogleSql.Lex.breakAt]

theorem lex_last : ∀ (k : Nat) {a : List Char}, a.length ≤ k → GoogleSql.Lex.isOpen (lex a) = false →
    lex (a ++ [';', '\n']) = lex a ++ lex [';', '\n'] ∨ ∃ u v w, lex a = u ++ v ∧ lex (a ++ [';', '\n']) = u ++ w ∧ (∀ p ∈ v, p.isGap = true) ∧ ∀ p ∈ w, p.isGap = true
  | _, [], _, _ => .inl rfl
  | 0, _ :: _, h, _ => by simp at h
  | k + 1, c :: r, h, ho => by
    have hle := GoogleSql.Lex.first_le (c :: r)
    have e := GoogleSql.Lex.lex_cons c r
    rw [e] at ho
    have hk : (GoogleSql.Lex.first (c :: r)).1 ≠ .broken := by intro hk; simp [GoogleSql.Lex.isOpen, hk] at ho
    by_cases hn : (GoogleSql.Lex.first (c :: r)).2 = (c :: r).length
    · have e1 : lex (c :: r) = [⟨(GoogleSql.Lex.first (c :: r)).1, c :: r⟩] := by rw [e, hn, List.drop_length, List.take_length]; rfl
      by_cases hs : isSealed (lex (c :: r)) = true
      · left
        refine GoogleSql.Lex.lex_append _ (Nat.le_refl _) hs ?_
        intro p d _ hd
        have : d = ';' := by simpa using hd.symm
        subst this
        unfold GoogleSql.Lex.Piece.endsBefore
        split <;> simp [GoogleSql.Lex.isNameChar] <;> decide
      · rw [e1] at hs
        simp only [isSealed, GoogleSql.Lex.isOpen, List.any_cons, List.any_nil, Bool.or_false, List.getLast?_singleton, List.head?_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, hk,
          not_false_eq_true, true_and, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, Option.some.injEq, not_or, Decidable.not_not] at hs
        obtain ⟨⟨hc, hh⟩, hl⟩ := hs
        obtain ⟨f1, f2⟩ := comment_reads hc hh [';', '\n']
        rcases line_ends (f1.symm.trans hn) hl with hf | hf
        · right
          refine ⟨[], [⟨(GoogleSql.Lex.first (c :: r)).1, c :: r⟩], [⟨.comment, c :: r ++ [';', '\n']⟩], e1, ?_, by simp [Piece.isGap, hc], by simp [Piece.isGap]⟩
          rw [List.cons_append, GoogleSql.Lex.lex_cons, ← List.cons_append, f2, hf, List.take_of_length_le (by simp), List.drop_eq_nil_of_le (by simp)]; rfl
        · left
          rw [e1, List.cons_append, GoogleSql.Lex.lex_cons, ← List.cons_append, f2, hf, List.take_left, List.drop_left, hc]; rfl
    · have hf : GoogleSql.Lex.first (c :: r ++ [';', '\n']) = GoogleSql.Lex.first (c :: r) := GoogleSql.Lex.first_append (by simp) hk fun hl => absurd hl hn
      have g := lex_last k (a := (c :: r).drop (GoogleSql.Lex.first (c :: r)).2) (by simp only [List.length_drop, List.length_cons] at h ⊢; have := GoogleSql.Lex.first_reads c r; omega)
        (by simp only [GoogleSql.Lex.isOpen, List.any_cons, Bool.or_eq_false_iff] at ho ⊢; exact ho.2)
      have e2 : lex (c :: r ++ [';', '\n']) = ⟨(GoogleSql.Lex.first (c :: r)).1, (c :: r).take (GoogleSql.Lex.first (c :: r)).2⟩ :: lex ((c :: r).drop (GoogleSql.Lex.first (c :: r)).2 ++ [';', '\n']) := by
        rw [List.cons_append, GoogleSql.Lex.lex_cons, ← List.cons_append, hf, List.take_append_of_le_length hle, List.drop_append_of_le_length hle]
      rcases g with g | ⟨u, v, w, g1, g2, g3, g4⟩
      · left; rw [e2, g, e, List.cons_append]
      · right; exact ⟨⟨(GoogleSql.Lex.first (c :: r)).1, (c :: r).take (GoogleSql.Lex.first (c :: r)).2⟩ :: u, v, w, by rw [e, g1, List.cons_append], by rw [e2, g2, List.cons_append], g3, g4⟩

/-- 題名: 引用符と `/*` の閉じた文を、スクリプトの最後に `;` を付けて送っても、同じスクリプトである。文が行末までの注釈で終わり、`;` が注釈に入るときも、そうである

変数:
* `a` — 文。例: `create or replace view v as select 1 -- 終わり` -/
theorem last_ended {a : String} (ha : Unopened a) : SameScript (a ++ ";\n") a := by
  unfold SameScript
  rcases lex_last _ (Nat.le_refl _) ha with h | ⟨u, v, w, h1, h2, h3, h4⟩
  · have hc : core (a ++ ";\n") = core a ++ [separator] := by
      unfold core
      rw [String.toList_append, show ";\n".toList = [';', '\n'] from rfl, h, show lex [';', '\n'] = [⟨.sign, [';']⟩, ⟨.blank, ['\n']⟩] by decide, apart_append]
      have : ∀ last : Option Piece, last.any (tight · ⟨.sign, [';']⟩) = false := by intro last; cases last <;> simp [tight, show closed ⟨.sign, [';']⟩ = true from by decide]
      simp [apart, Piece.isGap, separator, this]
    rw [hc, statements_append [] (core a) true (apart_semicolon (lex a.toList) none false)]
    simp [glued, statements]
  · refine congrArg _ ?_
    unfold core
    rw [String.toList_append, show ";\n".toList = [';', '\n'] from rfl, h2, h1, apart_append, apart_append, apart_gaps _ _ h3, apart_gaps _ _ h4]

end Flowtract.Whole
