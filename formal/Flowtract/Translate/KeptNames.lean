import Flowtract.Translate.Step

/-!
# Flowtract.Translate.KeptNames — how many names are kept for a view

With the views in place, a query can name a table twice as often with every layer of views. Three functions therefore keep, for each view, the names below
it without the repetitions, and return these lists. Shown here: however the views stand above one another, and without a premise about the pipeline, none of
the lists is longer than the number of different names written, or twice that number.

* `viewReach_length`: for the names of the readings (`readers?`). `step` makes this list.
* `viewBases_length`: for a materialized view that may answer with older rows (`staleFault?`). `step` makes this list.
* `viewRefersBy_length`: for the inputs one statement refers to more than once (`repeated`, in whose place the compiled program runs `repeatedBy`;
  `repeated_run`). The premises of an answer need this list. A name is kept twice at most.

**Not shown.** `momentsInBy` and `readInBy` keep such lists too, but do not return them. A theorem about their results holds just as well for `momentsIn` and `readIn`,
which open every view anew (`momentsInBy_eq`, `readInBy_eq`), so it could not bound what is kept. The lists made on the way, before
equal names are dropped, can be longer. Lengths of lists are no measurements of time or memory.
-/

namespace Flowtract.Translate

open GoogleSql.Core (Rel Stages ViewBases)

/-- 意味: `ms` のどの並びも、同じ名前を 2 度挙げず、`T` の名前だけを挙げること。後のビューに隠れて、もう引かれない並びも含む。 -/
def _root_.Flowtract.GoogleSql.Core.ViewBases.Within (T : List String) (ms : ViewBases) : Prop := ∀ y ∈ ms, y.2.Nodup ∧ ∀ x ∈ y.2, x ∈ T

theorem _root_.Flowtract.GoogleSql.Core.ViewBases.Within.lookup {T : List String} {ms : ViewBases} (h : ms.Within T) {n x : String} (hx : x ∈ (ms.lookup n).getD []) : x ∈ T := by
  cases e : ms.lookup n with
  | none => rw [e] at hx; cases hx
  | some l =>
    rw [e] at hx
    obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.1 e
    exact (h (n, l) (by simp)).2 x hx

/-- 意味: パイプラインの問い合わせに書かれた、テーブルとビューの名前。どの名前も 1 回だけ挙げる。 -/
def namesIn (es : Stages) : List String := (es.flatMap fun x => (runsOf x.2).flatten.flatMap Rel.tables).eraseDups

theorem mem_namesIn {es : Stages} {x : String × GoogleSql.Core.Stage} (hx : x ∈ es) {q : Rel} (hq : q ∈ (runsOf x.2).flatten) : ∀ t ∈ q.tables, t ∈ namesIn es :=
  fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨x, hx, List.mem_flatMap.2 ⟨q, hq, ht⟩⟩)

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

private theorem length_le_twice : ∀ (T : List String) {l : List String}, (∀ t, l.count t ≤ 2) → (∀ x ∈ l, x ∈ T) → l.length ≤ 2 * T.length
  | [], l, _, h => by cases l with | nil => simp | cons x _ => exact nomatch h x (.head _)
  | t :: T, l, hc, h => by
    have hr := length_le_twice T (l := l.filter (· != t)) (fun x => Nat.le_trans (List.filter_sublist.count_le x) (hc x)) fun x hx => by
      obtain ⟨hx, hn⟩ := List.mem_filter.1 hx
      exact (List.mem_cons.1 (h x hx)).resolve_left (bne_iff_ne.1 hn)
    have hl := List.length_eq_countP_add_countP (l := l) (· == t)
    have : l.countP (fun a => decide ¬(a == t) = true) = (l.filter (· != t)).length := by
      rw [← List.countP_eq_length_filter]; exact List.countP_congr fun x _ => by simp
    have := hc t
    rw [List.length_cons]; simp only [List.count] at this; omega

private theorem mem_upToTwice {x : String} {l : List String} (h : x ∈ Delivered.upToTwice l) : x ∈ l := by
  have := Delivered.upToTwice_count x l
  have h := List.count_pos_iff.2 h
  exact List.count_pos_iff.1 (by omega)

/-- 題名: 2 度以上の参照を探す検査がビューごとに持つ名前の数は、パイプラインの問い合わせに書かれた、異なる名前の数の 2 倍を超えない -/
theorem viewRefersBy_length (d : Delivered) : ∀ y ∈ d.viewRefersBy, y.2.length ≤ 2 * (namesIn d.stages).length := by
  suffices h : ∀ y ∈ d.viewRefersBy, (∀ t, y.2.count t ≤ 2) ∧ ∀ x ∈ y.2, x ∈ namesIn d.stages from
    fun y hy => length_le_twice _ (h y hy).1 (h y hy).2
  unfold Delivered.viewRefersBy
  refine List.foldlRecOn (motive := fun vs : ViewBases => ∀ y ∈ vs, (∀ t, y.2.count t ≤ 2) ∧ ∀ x ∈ y.2, x ∈ namesIn d.stages) d.nodes _ nofun fun vs h n hn => ?_
  have one (q : Rel) (hq : q ∈ (runsOf n.stage).flatten) : ∀ y ∈ (n.name, Delivered.upToTwice (Delivered.refers vs q)) :: vs,
      (∀ t, y.2.count t ≤ 2) ∧ ∀ x ∈ y.2, x ∈ namesIn d.stages := by
    refine List.forall_mem_cons.2 ⟨⟨fun t => ?_, fun x hx => ?_⟩, h⟩
    · rw [Delivered.upToTwice_count]; omega
    · obtain ⟨m, hm, hl⟩ := List.mem_flatMap.1 (mem_upToTwice hx)
      cases e : vs.lookup m with
      | none =>
        rw [e] at hl
        exact mem_namesIn (x := (n.name, n.stage)) (List.mem_map.2 ⟨n, hn, rfl⟩) hq x (List.mem_singleton.1 hl ▸ hm)
      | some l =>
        rw [e] at hl
        obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.1 e
        exact (h (m, l) (by simp)).2 x hl
  cases hs : n.stage with
  | view q _ | cached q _ => exact one q (by simp [hs, runsOf])
  | _ => exact h

end Flowtract.Translate
