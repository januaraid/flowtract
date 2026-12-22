import Flowtract.GoogleSql.Core.Rel

/-!
# Flowtract.GoogleSql.Core.Groups — groups, partitions and orders of rows

What grouping and ordering do to the rows, for every key: every row is in exactly one group
(`Den.groups_perm`), a partition is put into the order of its keys (`Den.sorted_perm`,
`Den.sorted_pairwise`), a window function keeps every row once (`Den.windowOf_perm`).
-/

namespace Flowtract.GoogleSql.Core

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.2 ⟨?_, nodup_eraseDups n _ ?_⟩
    · simp [List.mem_eraseDups]
    · exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h)

namespace Den
variable {α β : Type} [DecidableEq β] {key : α → β} {rows : List α}

theorem mem_keysOf {k : β} : k ∈ keysOf key rows ↔ ∃ r ∈ rows, key r = k := by
  simp [keysOf, List.mem_eraseDups]

theorem keysOf_nodup : (keysOf key rows).Nodup := nodup_eraseDups _ _ (Nat.le_refl _)

theorem mem_groupOf {k : β} {r : α} : r ∈ groupOf key rows k ↔ r ∈ rows ∧ key r = k := by
  simp [groupOf]

theorem mem_groups {x : β × List α} (h : x ∈ groups key rows) :
    (∃ r ∈ rows, key r = x.1) ∧ x.2 = groupOf key rows x.1 := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
  exact ⟨mem_keysOf.1 hk, rfl⟩

theorem groups_sublist {x : β × List α} (h : x ∈ groups key rows) : x.2.Sublist rows := by
  rw [(mem_groups h).2]; exact List.filter_sublist

theorem flatMap_perm {γ δ : Type} {f g : γ → List δ} : ∀ {l : List γ}, (∀ x ∈ l, (f x).Perm (g x)) →
    (l.flatMap f).Perm (l.flatMap g)
  | [], _ => .refl _
  | x :: l, h => by
    simp only [List.flatMap_cons]
    exact (h x List.mem_cons_self).append (flatMap_perm fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem groupOf_perm : ∀ (ks : List β) (rows : List α), ks.Nodup → (∀ r ∈ rows, key r ∈ ks) →
    (ks.flatMap (groupOf key rows)).Perm rows
  | [], rows, _, h => by
    cases rows with
    | nil => exact .refl _
    | cons r _ => simpa using h r List.mem_cons_self
  | k :: ks, rows, hn, h => by
    have hn := List.nodup_cons.1 hn
    have hrec := groupOf_perm ks (rows.filter fun r => !decide (key r = k)) hn.2 fun r hr => by
      have := List.mem_filter.1 hr
      have hk := h r this.1
      simp only [List.mem_cons] at hk
      exact hk.resolve_left (by simpa using this.2)
    refine .trans ?_ (List.filter_append_perm (fun r => decide (key r = k)) rows)
    rw [List.flatMap_cons]
    refine .append_left _ (.trans (flatMap_perm fun k' hk' => .of_eq ?_) hrec)
    simp only [groupOf, List.filter_filter]
    refine List.filter_congr fun r _ => ?_
    by_cases hr : key r = k'
    · have : k' ≠ k := fun he => hn.1 (he ▸ hk')
      simp [hr, this]
    · simp [hr]

/-- **Grouping loses no row and counts none twice.**

**グループに分けても、どの行もちょうど 1 つのグループに 1 回だけ現れる。** -/
theorem groups_perm : ((groups key rows).flatMap (·.2)).Perm rows := by
  unfold groups
  rw [List.flatMap_map]
  exact groupOf_perm _ _ keysOf_nodup fun r hr => mem_keysOf.2 ⟨r, hr, rfl⟩

theorem sorted_perm (order : α → Row) (dirs : List Dir) (sh : Shuffle α) (g : List α) :
    (sorted order dirs sh g).Perm g := (sortBy_perm _ _).trans (sh.perm g)

/-- A partition is in the order of its keys. -/
theorem sorted_pairwise {order : α → Row} {dirs : List Dir} (h : ∀ a, (order a).length = dirs.length) (sh : Shuffle α)
    (g : List α) : (sorted order dirs sh g).Pairwise fun a b => keysLe dirs (order a) (order b) = true :=
  sortBy_sorted (le := fun a b => keysLe dirs (order a) (order b)) (fun _ => True) (fun _ _ => keysLe_total dirs _ _)
    (fun a b c _ _ _ => keysLe_trans (h a) (h b) (h c)) fun _ _ => trivial

theorem mem_windowOf {part : α → β} {order : α → Row} {dirs : List Dir} {sh : Nat → Shuffle α}
    {f : Nat → List α → Nat → EDen} {n : Nat → Nat} {x : α × EDen} (h : x ∈ windowOf part order dirs sh f n rows) :
    ∃ j k g i, (k, g) ∈ groups part rows ∧ (sorted order dirs (sh j) g)[i]? = some x.1 ∧
      x.2 = f (n j) (sorted order dirs (sh j) g) i := by
  obtain ⟨⟨⟨k, g⟩, j⟩, hy, h⟩ := List.mem_flatMap.1 h
  obtain ⟨⟨a, i⟩, hz, rfl⟩ := List.mem_map.1 h
  exact ⟨j, k, g, i, List.fst_mem_of_mem_zipIdx hy, List.mk_mem_zipIdx_iff_getElem?.1 hz, rfl⟩

theorem sorted_group {part : α → β} {order : α → Row} {dirs : List Dir} {sh : Shuffle α} {k : β} {g : List α}
    (h : (k, g) ∈ groups part rows) : ∀ r ∈ sorted order dirs sh g, r ∈ rows :=
  fun _ hr => (groups_sublist h).subset ((sorted_perm order dirs sh g).mem_iff.1 hr)

/-- **A window function keeps every row, once.**

**ウィンドウ関数の前後で、行は増えも減りもしない。** -/
theorem windowOf_perm {part : α → β} {order : α → Row} {dirs : List Dir} {sh : Nat → Shuffle α}
    {f : Nat → List α → Nat → EDen} {n : Nat → Nat} : ((windowOf part order dirs sh f n rows).map (·.1)).Perm rows := by
  unfold windowOf
  rw [List.map_flatMap]
  simp only [List.map_map]
  have h : ((groups part rows).zipIdx.flatMap fun x => (sorted order dirs (sh x.2) x.1.2).zipIdx.map
      ((fun y : α × EDen => y.1) ∘ fun y => (y.1, f (n x.2) (sorted order dirs (sh x.2) x.1.2) y.2))).Perm
      ((groups part rows).zipIdx.flatMap fun x => x.1.2) := by
    refine flatMap_perm fun x _ => ?_
    rw [show ((fun y : α × EDen => y.1) ∘ fun y : α × Nat => (y.1, f (n x.2) (sorted order dirs (sh x.2) x.1.2) y.2)) =
      Prod.fst from rfl, List.zipIdx_map_fst]
    exact sorted_perm _ _ _ _
  refine h.trans ?_
  rw [← List.flatMap_map (f := Prod.fst) (g := fun x : β × List α => x.2), List.zipIdx_map_fst]
  exact groups_perm

end Den

end Flowtract.GoogleSql.Core
