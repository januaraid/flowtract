import Flowtract.GoogleSql.Tree.PlainCall
import Flowtract.GoogleSql.Tree.Settled

/-!
# Flowtract.GoogleSql.Tree.PlainSample — TABLESAMPLE as a filter

A filter whose condition may be TRUE or FALSE for each row, without being determined, keeps any of the rows.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each World)

variable {D : Decls} {w : World} {node : String} {x : Ctx} {o r : Asn}

/-- 意味: 呼び出すたびに、TRUE か FALSE のどちらかになる条件（`RAND() < 0.5`）。 -/
def coin : Expr := .call (builtin "$less") boolTy [.call (builtin "rand") (.simple "DOUBLE") [], .lit (.simple "DOUBLE") (.double 0x3FE0000000000000) false 0]

/-- Half of one. -/
abbrev half : Float.Model := .ofBits 0x3FE0000000000000

theorem rand_ev (h : Extern.leaves D.externs (builtin "rand") = true) {t : Ty} {res : Except Err Value} :
    Expr.Ev (meaning D w node) x o r (.call (builtin "rand") t []) res ↔ ∃ v, Core.FreshFn.rand.Allows v = true ∧ res = .ok v := by
  have hf : freshOf (builtin "rand").name = some .rand := by decide +kernel
  have hs : scalarCallee D (builtin "rand") = none := leaf_of h
  constructor
  · intro hv
    generalize he : Expr.call (builtin "rand") t [] = e at hv
    cases hv with
    | call _ h1 h2 =>
      cases he
      simp only [meaning, hs, hf] at h2
      exact h2
    | callErr _ h1 => cases he; cases h1 with | err hm _ => cases hm
    | callForm _ _ h2 => cases he; obtain ⟨-, h3, -⟩ := h2; rw [hf] at h3; cases h3
    | conn h _ _ => cases he; rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> (first | unfold isAnd at h | unfold isOr at h) <;> exact absurd h (by decide)
    | connBad h _ _ _ => cases he; rcases h with h | h <;> (first | unfold isAnd at h | unfold isOr at h) <;> exact absurd h (by decide)
    | first h _ => cases he; rcases h with h | h <;> exact absurd h (by decide)
    | early h _ _ _ => cases he; exact absurd h (by decide)
    | caseNo h _ => cases he; exact absurd h (by decide)
    | _ => cases he
  · rintro ⟨v, h1, rfl⟩
    refine .call (by decide) .nil ?_
    simp only [meaning, hs, hf]
    exact ⟨v, h1, rfl⟩

theorem coin_ev (h1 : Extern.leaves D.externs (builtin "$less") = true) (h2 : Extern.leaves D.externs (builtin "rand") = true) {res : Except Err Value} :
    Expr.Ev (meaning D w node) x o r coin res ↔ res = .ok (some (.bool true)) ∨ res = .ok (some (.bool false)) := by
  have hl : Expr.Ev (meaning D w node) x o r (.lit (.simple "DOUBLE") (.double 0x3FE0000000000000) false 0) (.ok (some (.float half))) := .lit rfl
  have go : ∀ m, Core.FreshFn.rand.Allows (some (.float m)) = true →
      Expr.Ev (meaning D w node) x o r coin (.ok (some (.bool (m.lt half)))) := fun m hm =>
    leaf_ok (Leaf.less h1) (vs := [some (.float m), some (.float half)]) (by rfl) (.cons ((rand_ev h2).2 ⟨_, hm, rfl⟩) (.cons hl .nil))
  constructor
  · intro hv
    obtain ⟨vs, g1, g2⟩ | ⟨e, -, g1⟩ := leaf_ev (Leaf.less h1) hv
    · cases g1 with
      | cons a b =>
        obtain ⟨v, a1, a2⟩ := (rand_ev h2).1 a
        cases a2
        obtain ⟨m, rfl, -⟩ := Core.FreshFn.rand_range a1
        cases b with
        | cons b c =>
          cases (lit_settled (v := some (.float half)) rfl _).1 b
          cases c
          subst g2
          show Except.ok (some (Core.Datum.bool (m.lt half))) = _ ∨ Except.ok (some (Core.Datum.bool (m.lt half))) = _
          cases m.lt half <;> simp
    · cases g1 with
      | err hm he =>
        simp only [valueArgs, partOf, List.filter] at hm
        rcases List.mem_cons.1 hm with rfl | hm
        · obtain ⟨_, _, h⟩ := (rand_ev h2).1 he; cases h
        · cases List.mem_singleton.1 hm; cases (lit_settled (v := some (.float half)) rfl _).1 he
  · rintro (rfl | rfl)
    · exact go (.ofInt 0) (by decide +kernel)
    · exact go half (by decide +kernel)

theorem coin_keep (h1 : Extern.leaves D.externs (builtin "$less") = true) (h2 : Extern.leaves D.externs (builtin "rand") = true) : ∀ {l : List Asn} {res},
    Keep.Ev (meaning D w node) x o (some coin) l res ↔ ∃ k, k.Sublist l ∧ res = .ok k
  | [], res => by
    constructor
    · intro h
      cases h with
      | nil => exact ⟨[], .slnil, rfl⟩
      | err hm _ => cases hm
    · rintro ⟨k, h, rfl⟩; cases h; exact .nil
  | r :: l, res => by
    constructor
    · intro h
      cases h with
      | yes _ h4 => obtain ⟨k, h5, h6⟩ := (coin_keep h1 h2).1 h4; cases h6; exact ⟨_, h5.cons_cons r, rfl⟩
      | no _ _ h4 => obtain ⟨k, h5, h6⟩ := (coin_keep h1 h2).1 h4; cases h6; exact ⟨_, h5.cons r, rfl⟩
      | err _ h3 => rcases (coin_ev h1 h2).1 h3 with h | h <;> cases h
    · rintro ⟨k, h, rfl⟩
      cases h with
      | cons _ h => exact .no ((coin_ev h1 h2).2 (.inr rfl)) (by simp) ((coin_keep h1 h2).2 ⟨_, h, rfl⟩)
      | cons_cons _ h => exact .yes ((coin_ev h1 h2).2 (.inl rfl)) ((coin_keep h1 h2).2 ⟨_, h, rfl⟩)

/-- **TABLESAMPLE is a filter that may keep any of the rows.** -/
theorem plainSample_ev (h : Head) (i : Scan) (m : String) (z : Expr) (u : String) (res : Except Err (List Asn)) :
    Scan.Ev (meaning D w node) x o (.sample h i m z u) res ↔ Scan.Ev (meaning D w node) x o (plainSample D.externs h i m z u) res := by
  unfold plainSample
  split
  case isFalse => exact .rfl
  rename_i hf
  constructor
  · intro hv
    cases hv with
    | sample g1 g2 g3 => exact .filter g1 ((coin_keep hf.1 hf.2).2 ⟨_, g2, rfl⟩) g3
    | sampleErr g1 => exact .input (.head _) g1
    | input hm _ => cases hm
  · intro hv
    cases hv with
    | filter g1 g2 g3 => obtain ⟨k, g4, g5⟩ := (coin_keep hf.1 hf.2).1 g2; cases g5; exact .sample g1 g4 g3
    | filterErr g1 g2 => obtain ⟨k, _, g5⟩ := (coin_keep hf.1 hf.2).1 g2; cases g5
    | input hm g1 => cases List.mem_singleton.1 hm; exact .sampleErr g1

theorem plainSample_head (E : List Extern) (h : Head) (i : Scan) (m : String) (z : Expr) (u : String) : (plainSample E h i m z u).head = h := by
  unfold plainSample; split <;> rfl

end Flowtract.GoogleSql.Tree
