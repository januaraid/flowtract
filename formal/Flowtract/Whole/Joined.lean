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

theorem core_line {a : String} (ha : Whole a) : lex (a ++ "\n").toList = lex a.toList ++ [⟨.blank, ['\n']⟩] ∧ core (a ++ "\n") = core a := by
  have hl : lex (a ++ "\n").toList = lex a.toList ++ [⟨.blank, ['\n']⟩] := by
    rw [String.toList_append, GoogleSql.Lex.lex_append _ (Nat.le_refl _) ha]
    · rfl
    · intro p d _ hd
      have : d = '\n' := by simpa using hd.symm
      subst this; exact endsBefore_blank p (by decide)
  refine ⟨hl, ?_⟩
  unfold core; rw [hl, apart_append]; simp [apart, Piece.isGap]

/-- 題名: 閉じていて、最後が `;` である文字列は、改行を続ければ、終わっている

変数:
* `a` — 文字列。例: `sql_header` の `create temp function …;` -/
theorem finished_line {a : String} (ha : Whole a) (he : endsStatement a = true) : Finished (a ++ "\n") := by
  obtain ⟨hl, hc⟩ := core_line ha
  have hopen : GoogleSql.Lex.isOpen (lex a.toList) = false := by
    have := ha; unfold Whole isSealed at this; simp only [Bool.and_eq_true, Bool.not_eq_true'] at this; exact this.1
  refine ⟨?_, ?_, ?_⟩
  · unfold Whole isSealed
    rw [hl]
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, by simp⟩
    unfold GoogleSql.Lex.isOpen at hopen ⊢; simp [List.any_append, hopen]
  · intro p hp; rw [hl] at hp; simp at hp; subst hp; rfl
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
* `a` — 引用符と注釈の閉じた文字列。例: `merge` 文 -/
theorem sent_same {a : String} (ha : Whole a) : Finished (sentText a) ∧ SameScript (sentText a) a := by
  unfold sentText
  cases he : endsStatement a with
  | true =>
    simp only [ite_true]
    refine ⟨finished_line ha he, ?_⟩
    unfold SameScript; rw [(core_line ha).2]
  | false => exact ended (g := "\n") ha (by decide)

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
theorem script_joined {as bs : List String} (ha : ∀ a ∈ as, Whole a ∧ blankText a = false) (hb : ∀ b ∈ bs, Finished b)
    (h : as.map (statements true <| core ·) = bs.map (statements true <| core ·)) : SameScript (scriptText as) (String.join bs) :=
  script_finished (fun a hm => ⟨(sent_same (ha a hm).1).1, (ha a hm).2⟩) hb (h ▸ List.map_congr_left fun a hm => (sent_same (ha a hm).1).2)

end Flowtract.Whole
