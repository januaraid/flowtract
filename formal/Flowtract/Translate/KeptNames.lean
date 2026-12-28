import Flowtract.Translate.Step

/-!
# Flowtract.Translate.KeptNames — how many names are kept for a view

With the views in place, a query can name a table twice as often with every layer of views. Two functions therefore keep, for each view, the names below
it without the repetitions, and return these lists. Shown here: however the views stand above one another, and without a premise about the pipeline, neither
list is longer than the number of different names written.

* `viewReach_length`: for the names of the readings (`readers?`). `step` makes this list.
* `viewBases_length`: for a materialized view that may answer with older rows (`staleFault?`). `step` makes this list.

**Not shown.** `momentsInBy` and `readInBy` keep such lists too, but do not return them. A theorem about their results holds just as well for `momentsIn` and `readIn`,
which open every view anew (`momentsInBy_eq`, `readInBy_eq`), so it could not bound what is kept. The lists made on the way, before
equal names are dropped, can be longer. Lengths of lists are no measurements of time or memory.
-/

namespace Flowtract.Translate

open GoogleSql.Core (ViewBases)

/-- 意味: `ms` のどの並びも、同じ名前を 2 度挙げず、`T` の名前だけを挙げること。後のビューに隠れて、もう引かれない並びも含む。 -/
def _root_.Flowtract.GoogleSql.Core.ViewBases.Within (T : List String) (ms : ViewBases) : Prop := ∀ y ∈ ms, y.2.Nodup ∧ ∀ x ∈ y.2, x ∈ T

theorem _root_.Flowtract.GoogleSql.Core.ViewBases.Within.lookup {T : List String} {ms : ViewBases} (h : ms.Within T) {n x : String} (hx : x ∈ (ms.lookup n).getD []) : x ∈ T := by
  cases e : ms.lookup n with
  | none => rw [e] at hx; cases hx
  | some l =>
    rw [e] at hx
    obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.1 e
    exact (h (n, l) (by simp)).2 x hx

/-- 題名: 読み取りに名前を付けるためにビューごとに持つ名前の数は、ビューの問い合わせに書かれた、異なる名前の数を超えない -/
theorem viewReach_length (es : GoogleSql.Tree.Stages) :
    ∀ y ∈ viewReach es, y.2.length ≤ (es.flatMap fun e => e.2.query?.toList.flatMap (·.scan.mentions)).eraseDups.length := by
  suffices h : ViewBases.Within (es.flatMap fun e => e.2.query?.toList.flatMap (·.scan.mentions)).eraseDups (viewReach es) from
    fun y hy => (h y hy).1.length_le_of_subset (h y hy).2
  unfold viewReach
  refine List.foldlRecOn (motive := ViewBases.Within _) es _ nofun fun vs h e he => ?_
  split
  · rename_i s hs
    refine List.forall_mem_cons.2 ⟨⟨GoogleSql.Core.nodup_eraseDups _ _ (Nat.le_refl _), fun x hx => ?_⟩, h⟩
    obtain ⟨m, hm, hx⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 hx)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨e, he, by simpa [hs] using hm⟩)
    · exact h.lookup hx
  · exact h

/-- 題名: 古い行を返しうるビューの検査がビューごとに持つ名前の数は、ノードが読む、異なる名前の数を超えない -/
theorem viewBases_length (done : List Done) : ∀ y ∈ viewBases done, y.2.length ≤ (done.flatMap (·.reads)).eraseDups.length := by
  suffices h : ViewBases.Within (done.flatMap (·.reads)).eraseDups (viewBases done) from fun y hy => (h y hy).1.length_le_of_subset (h y hy).2
  unfold viewBases
  refine List.foldlRecOn (motive := ViewBases.Within _) done _ nofun fun vs h d hd => ?_
  split
  · refine List.forall_mem_cons.2 ⟨⟨GoogleSql.Core.nodup_eraseDups _ _ (Nat.le_refl _), fun x hx => ?_⟩, h⟩
    obtain ⟨m, hm, hx⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 hx)
    cases e : vs.lookup m with
    | none =>
      rw [e] at hx
      exact List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨d, hd, List.mem_singleton.1 hx ▸ hm⟩)
    | some l => exact h.lookup (n := m) (by rw [e] at hx ⊢; exact hx)
  · exact h

end Flowtract.Translate
