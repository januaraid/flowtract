import Flowtract.Viewer.Dom

/-!
# Flowtract.Viewer.DiffSound — the change of a page leads to the new page

The viewer hands the browser only the difference between the page shown and the page to be shown. `diff_sound`: what the
browser holds after the change is exactly the new page, whatever both pages are.
-/

namespace Flowtract.Viewer

theorem showns_length (ks : List Node) : (Node.showns ks).length = ks.length := by
  induction ks with
  | nil => simp [Node.showns]
  | cons k ks ih => simp [Node.showns, ih]

theorem showns_append (xs ys : List Node) : Node.showns (xs ++ ys) = Node.showns xs ++ Node.showns ys := by
  induction xs with
  | nil => simp [Node.showns]
  | cons k ks ih => simp [Node.showns, ih]

theorem applies_length : ∀ (ps : List Patch) (ks : List Shown), (Patch.applies ps ks).length = ks.length
  | [], ks => by simp [Patch.applies]
  | _ :: _, [] => by simp [Patch.applies]
  | p :: ps, k :: ks => by simp [Patch.applies, applies_length ps ks]

theorem apply_keep (p : Patch) (h : p.isKeep = true) (s : Shown) : p.apply s = s := by
  cases p <;> simp_all [Patch.isKeep, Patch.apply]

theorem applies_keep : ∀ (ps : List Patch) (ks : List Shown), ps.all Patch.isKeep = true → Patch.applies ps ks = ks
  | [], ks, _ => by simp [Patch.applies]
  | _ :: _, [], _ => by simp [Patch.applies]
  | p :: ps, k :: ks, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [Patch.applies, apply_keep p h.1, applies_keep ps ks h.2]

mutual
theorem diff_sound : ∀ a b : Node, (diff a b).apply a.shown = b.shown
  | .text a, .text b => by
    unfold diff; split
    · next h => simp [Patch.apply, h]
    · simp [Patch.apply, Node.shown]
  | .el t as o ks, .el u bs on ls => by
    unfold diff
    split
    · next h =>
      subst h
      have hk := diffs_sound ks ls
      dsimp only
      split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨⟨ha, hp⟩, hl⟩ := hc
        rw [applies_keep _ _ hp] at hk
        have : Node.showns ks = Node.showns ls := by
          have h1 := hk
          rw [hl, List.take_of_length_le (by rw [showns_length]; omega), List.drop_of_length_le (by omega)] at h1
          simpa [Node.showns] using h1
        simp [Patch.apply, Node.shown, ha, this]
      · simp only [Patch.apply, Node.shown]
        rw [hk]
        congr 1
        by_cases e : as = bs <;> simp [e]
    · simp [Patch.apply]
  | .wait _, .wait _ => by simp [diff, Patch.apply, Node.shown]
  | .text _, .el .. => by simp [diff, Patch.apply]
  | .text _, .wait _ => by simp [diff, Patch.apply]
  | .el .., .text _ => by simp [diff, Patch.apply]
  | .el .., .wait _ => by simp [diff, Patch.apply]
  | .wait _, .text _ => by simp [diff, Patch.apply]
  | .wait _, .el .. => by simp [diff, Patch.apply]
theorem diffs_sound : ∀ ks ls : List Node,
    (Patch.applies (diffs ks ls) (Node.showns ks)).take (min ks.length ls.length) ++ Node.showns (ls.drop ks.length) = Node.showns ls
  | [], ls => by simp [diffs, Patch.applies, Node.showns]
  | k :: ks, [] => by simp [diffs, Patch.applies, Node.showns]
  | k :: ks, l :: ls => by
    simp only [diffs, Node.showns, Patch.applies, List.length_cons, Nat.succ_min_succ, List.take_succ_cons, List.drop_succ_cons,
      List.cons_append, diff_sound k l, diffs_sound ks ls]
end

end Flowtract.Viewer
