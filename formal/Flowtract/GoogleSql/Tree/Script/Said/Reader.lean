import Flowtract.GoogleSql.Tree.Script.Checked

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Reader — the script of what was read, computed

`Control.Flow.Reads` says when a script `r` is the script `p` with, at every place, the statements that were read for it; `readFlow` computes it. `Reads.unique` says that there is no other.
-/

namespace Flowtract.GoogleSql.Tree

open Control (Flow)

variable {α : Type}

/-- 意味: スクリプト `p` の部分のそれぞれを、`gs` の先頭から順に、そのために読んだ文に置き換えたものと、`gs` の残り。`u` は、分岐の中であること。`gs` が足りなければ「なし」。 -/
def readFlow (M : Meaning) : Bool → Flow α → List (List (Meaning × ReadStmt)) → Option (Flow (Reading α) × List (List (Meaning × ReadStmt)))
  | _, .done, gs => some (.done, gs)
  | u, .stmt a r, es :: gs => (readFlow M u r gs).map fun y => ((partsRead u a es).foldr .stmt y.1, y.2)
  | u, .raise a r, es :: gs => (readFlow M u r gs).map fun y => (.raise (condRead M u .raise 0 a es) y.1, y.2)
  | u, .ifs c y n yes no r, es :: gs =>
    if yes.fails then match gs with
      | _ :: gs => (readFlow M u no gs).bind fun b => (readFlow M u r b.2).map fun z => (.ifs (condRead M u (.ask false) 0 c es) (.off M y) (.off M n) (yes.map (.off M)) b.1 z.1, z.2)
      | [] => none
    else if no.fails then (readFlow M u yes gs).bind fun b => match b.2 with
      | _ :: gs => (readFlow M u r gs).map fun z => (.ifs (condRead M u (.ask true) 0 c es) (.off M y) (.off M n) b.1 (no.map (.off M)) z.1, z.2)
      | [] => none
    else (readFlow M true yes gs).bind fun a => (readFlow M true no a.2).bind fun b => (readFlow M u r b.2).map fun z =>
      (.ifs (condRead M u .flag (if u then 1 else 0) c es) (.off M y) (.off M n) a.1 b.1 z.1, z.2)
  | u, .guarded b h hd r, gs =>
    if hd.fails then (readFlow M u b gs).bind fun x => match x.2 with
      | _ :: gs => (readFlow M u r gs).map fun z => (.guarded x.1 (.off M h) (hd.map (.off M)) z.1, z.2)
      | [] => none
    else none
  | _, _, [] => none

theorem readFlow_reads {M : Meaning} : ∀ {p : Flow α} {u : Bool} {gs hs : List (List (Meaning × ReadStmt))} {r : Flow (Reading α)}, readFlow M u p gs = some (r, hs) → ∃ g, gs = g ++ hs ∧ p.Reads M u g r
  | .done, _, _, _, _, h => by cases h; exact ⟨[], rfl, .done⟩
  | .stmt a r, u, es :: gs, hs, _, h => by
    obtain ⟨⟨y, _⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    obtain ⟨g, rfl, h3⟩ := readFlow_reads h1
    exact ⟨es :: g, rfl, .stmt h3⟩
  | .raise a r, u, es :: gs, hs, _, h => by
    obtain ⟨⟨y, _⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    obtain ⟨g, rfl, h3⟩ := readFlow_reads h1
    exact ⟨es :: g, rfl, .raise h3⟩
  | .ifs c y n yes no r, u, es :: gs, hs, _, h => by
    unfold readFlow at h
    split at h
    · rename_i hy
      split at h
      · rename_i e _
        obtain ⟨⟨b, _⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨z, _⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h2
        cases h4
        obtain ⟨g2, rfl, h5⟩ := readFlow_reads h1
        obtain ⟨g3, rfl, h6⟩ := readFlow_reads h3
        exact ⟨es :: e :: g2 ++ g3, by simp, .failsYes hy h5 h6⟩
      · cases h
    · rename_i hy
      rw [Bool.not_eq_true] at hy
      split at h
      · rename_i hn
        obtain ⟨⟨b, k⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        dsimp only at h2
        split at h2
        · rename_i e _
          obtain ⟨⟨z, _⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h2
          cases h4
          obtain ⟨g1, rfl, h5⟩ := readFlow_reads h1
          obtain ⟨g3, rfl, h6⟩ := readFlow_reads h3
          exact ⟨es :: (g1 ++ [e]) ++ g3, by simp, .failsNo hy hn h5 h6⟩
        · cases h2
      · rename_i hn
        rw [Bool.not_eq_true] at hn
        obtain ⟨⟨a, _⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨b, _⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨z, _⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h
        cases h4
        obtain ⟨g1, rfl, h5⟩ := readFlow_reads h1
        obtain ⟨g2, rfl, h6⟩ := readFlow_reads h2
        obtain ⟨g3, rfl, h7⟩ := readFlow_reads h3
        exact ⟨es :: (g1 ++ g2) ++ g3, by simp, .ifs hy hn h5 h6 h7⟩
  | .guarded b h hd r, u, gs, hs, _, h9 => by
    unfold readFlow at h9
    split at h9
    · rename_i hy
      obtain ⟨⟨b, k⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h9
      dsimp only at h2
      split at h2
      · rename_i e _
        obtain ⟨⟨z, _⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h2
        cases h4
        obtain ⟨g1, rfl, h5⟩ := readFlow_reads h1
        obtain ⟨g3, rfl, h6⟩ := readFlow_reads h3
        exact ⟨(g1 ++ [e]) ++ g3, by simp, .guarded hy h5 h6⟩
      · cases h2
    · cases h9
  | .stmt .., _, [], _, _, h | .raise .., _, [], _, _, h | .ifs .., _, [], _, _, h => by simp [readFlow] at h

/-- **What `readFlow` computes is the only script of what was read.** -/
theorem readFlow_only {M : Meaning} {p : Flow α} {u : Bool} {gs : List (List (Meaning × ReadStmt))} {r r' : Flow (Reading α)} (h : readFlow M u p gs = some (r, [])) (h' : p.Reads M u gs r') : r' = r := by
  obtain ⟨g, rfl, h1⟩ := readFlow_reads h
  rw [List.append_nil] at h'
  exact h'.unique h1

end Flowtract.GoogleSql.Tree
