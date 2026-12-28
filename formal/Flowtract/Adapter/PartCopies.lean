import Flowtract.Adapter.Copies

/-!
# Flowtract.Adapter.PartCopies — a table in which only some partitions are replaced

With `copy_partitions` there is no transaction over the copy jobs of a run. While they run, and after a run that stopped among them, some partitions
of the table are the new ones and the others the old ones (`Partly`). Here: every such state is one of these (`copyAll_partly`), these are no more than
what copies leave (`partly_iff`), a property of every single partition holds of them (`partly_each`), and uniqueness over several partitions
need not (`partly_repeats_key`).
-/

namespace Flowtract.Adapter

section
variable {α β : Type} [DecidableEq β] {part : α → β}

/-- **Only some of the partitions are replaced.**

意味: 行 `now` のどのパーティションも、丸ごと `old` のものか、丸ごと `new` のものであること。どのパーティションがどちらであるかは、何も述べない。
`part` は、行のパーティション。

例: 2 日分のうち 1 日分だけが新しい内容に替わったところ。 -/
def Partly (part : α → β) (old new now : List α) : Prop :=
  ∀ p, (now.filter fun r => part r = p).Perm (old.filter fun r => part r = p) ∨ (now.filter fun r => part r = p).Perm (new.filter fun r => part r = p)

theorem copyOne_part (new old : List α) (p q : β) : (copyOne part new old p).filter (fun r => part r = q) =
    if q = p then new.filter (fun r => part r = p) else old.filter fun r => part r = q := by
  rw [copyOne, copyJob, List.filter_append, List.filter_filter, List.filter_filter]
  split
  · rename_i e
    subst e
    rw [List.filter_eq_nil_iff.2 fun r _ => by simp, List.nil_append]
    exact List.filter_congr fun r _ => by simp
  · rename_i e
    rw [(List.filter_eq_nil_iff (l := new)).2 fun r _ => by simp only [Bool.and_eq_true, decide_eq_true_eq]; rintro ⟨rfl, h⟩; exact e h, List.append_nil]
    refine List.filter_congr fun r _ => ?_
    by_cases h : part r = q
    · simp [h, e]
    · simp [h]

/-- 題名: 複製のジョブをいくつか終えたとき、終えたパーティションは丸ごと中間テーブルのもので、ほかのパーティションは丸ごと元のままである

変数:
* `part` — 行のパーティション。例: 日付の列の日
* `new` — 中間テーブルの行
* `q` — 見るパーティション
* `ps` — 終えたジョブのパーティション。順序は問わず、重複があってもよい
* `old` — 既存のテーブルの行 -/
theorem copyAll_part (new : List α) (q : β) : ∀ (ps : List β) (old : List α),
    (copyAll part new old ps).filter (fun r => part r = q) = if q ∈ ps then new.filter (fun r => part r = q) else old.filter fun r => part r = q
  | [], old => by simp [copyAll]
  | p :: ps, old => by
    show (copyAll part new (copyOne part new old p) ps).filter _ = _
    rw [copyAll_part new q ps, copyOne_part]
    by_cases h : q = p
    · subst h; simp
    · simp [h]

/-- 題名: パーティションを 1 つずつ複製で置き換える途中では、どのパーティションも、丸ごと更新の前のものか、丸ごと更新の後のものである

ジョブがどの順に終わっても、どこで止まっても、同じである。更新の後の行は、形式モデルの 1 つの文が残す行、つまり、置き換えないパーティションの元の行に、中間テーブルの行を加えたものである。

述べていないこと: 置き換えるジョブの前と後に、同じテーブルを変える文（`pre-hook` と `post-hook`）が残す内容。そのとき `old` と `final` は、ジョブの並びの直前と直後の内容である。

変数:
* `part` — 行のパーティション。例: 日付の列の日
* `old` — 更新の前の行
* `new` — 中間テーブルの行
* `final` — 更新の後の行
* `ps` — 置き換えるパーティションの一覧
* `qs` — 終えたジョブのパーティション
* `hf` — 更新の後の行が、置き換えないパーティションの元の行に、中間テーブルの行を加えたものであること -/
theorem copyAll_partly {old new final : List α} {ps qs : List β} (hq : ∀ q ∈ qs, q ∈ ps)
    (hf : final.Perm (old.filter (fun r => part r ∉ ps) ++ new)) : Partly part old final (copyAll part new old qs) := by
  intro p
  rw [copyAll_part]
  split
  · rename_i h
    refine .inr ?_
    have h1 := hf.filter fun r => decide (part r = p)
    have h2 : (old.filter fun r => decide (part r ∉ ps)).filter (fun r => decide (part r = p)) = [] := List.filter_eq_nil_iff.2 fun r hr => by
      have h3 := (List.mem_filter.1 hr).2
      simp only [decide_eq_true_eq] at h3 ⊢
      rintro rfl
      exact h3 (hq _ h)
    rw [List.filter_append, h2, List.nil_append] at h1
    exact h1.symm
  · exact .inl (.refl _)

/-- Rows whose partitions are the same are the same rows. -/
theorem perm_of_parts [DecidableEq α] {part : α → β} {a b : List α} (h : ∀ p, (a.filter fun r => part r = p).Perm (b.filter fun r => part r = p)) : a.Perm b := by
  refine List.perm_iff_count.2 fun r => ?_
  have h1 := (h (part r)).count_eq r
  rwa [List.count_filter (by simp), List.count_filter (by simp)] at h1

/-- 題名: 一部だけが置き換わった内容とは、パーティションのどれかを複製で置き換えた内容のことであり、それより広くない

変数:
* `part` — 行のパーティション
* `old`、`new` — 置き換えの前の行と、複製の元の行
* `now` — 一部だけが置き換わった行 -/
theorem partly_iff [DecidableEq α] {old new now : List α} : Partly part old new now ↔ ∃ qs : List β, now.Perm (copyAll part new old qs) := by
  constructor
  · intro h
    refine ⟨((old ++ new ++ now).map part).filter fun p => decide (¬ (now.filter fun r => part r = p).Perm (old.filter fun r => part r = p)), perm_of_parts (part := part) fun p => ?_⟩
    rw [copyAll_part]
    split
    · rename_i hp
      exact (h p).resolve_left (by simpa using (List.mem_filter.1 hp).2)
    · rename_i hp
      refine Decidable.byContradiction fun hc => ?_
      have none : ∀ l : List α, (∀ r ∈ l, r ∈ old ++ new ++ now) → (l.filter fun r => part r = p) = [] := fun l hl =>
        List.filter_eq_nil_iff.2 fun r hr => by
          simp only [decide_eq_true_eq]
          rintro rfl
          exact hp (List.mem_filter.2 ⟨List.mem_map_of_mem (hl r hr), by simpa using hc⟩)
      rw [none now fun r hr => List.mem_append_right _ hr, none old fun r hr => List.mem_append_left _ (List.mem_append_left _ hr)] at hc
      exact hc (.refl _)
  · rintro ⟨qs, h⟩ p
    have h1 := h.filter fun r => decide (part r = p)
    rw [copyAll_part] at h1
    split at h1
    · exact .inr h1
    · exact .inl h1

/-- 題名: パーティション 1 つずつについての性質は、更新の前の内容と後の内容で成り立つなら、一部だけが置き換わった内容でも成り立つ

例えば、どの行もある条件を満たすことと、日付をまたがないキーの一意性は、この形で述べられる。

変数:
* `part` — 行のパーティション
* `Q` — パーティション 1 つと、その行についての性質。例: 「その日の行に、同じ注文 ID が 2 度は無い」
* `hQ` — 性質が、行の並ぶ順序に依らないこと
* `old`、`new` — 更新の前と後の行
* `now` — 一部だけが置き換わった行 -/
theorem partly_each {old new now : List α} (h : Partly part old new now) {Q : β → List α → Prop} (hQ : ∀ p l l', l.Perm l' → Q p l → Q p l')
    (ho : ∀ p, Q p (old.filter fun r => part r = p)) (hn : ∀ p, Q p (new.filter fun r => part r = p)) (p : β) : Q p (now.filter fun r => part r = p) :=
  (h p).elim (fun e => hQ p _ _ e.symm (ho p)) fun e => hQ p _ _ e.symm (hn p)

/-- 題名: 一部だけが置き換わった内容のどの行も、更新の前の行か、更新の後の行である

変数:
* `part` — 行のパーティション
* `old`、`new` — 更新の前と後の行
* `now` — 一部だけが置き換わった行
* `r` — 行 -/
theorem partly_mem {old new now : List α} (h : Partly part old new now) : ∀ r ∈ now, r ∈ old ∨ r ∈ new := fun r hr => by
  have hm : r ∈ now.filter fun x => part x = part r := List.mem_filter.2 ⟨hr, by simp⟩
  exact (h (part r)).elim (fun e => .inl (List.mem_filter.1 (e.mem_iff.1 hm)).1) fun e => .inr (List.mem_filter.1 (e.mem_iff.1 hm)).1

/-- 題名: 更新の前にも後にもキーの重複が無いのに、一部のパーティションだけが置き換わったところでは、キーが重複することがある

行のパーティションが変わるときに起こる。例では、注文 1 が、日 0 から日 1 に移る。日 1 だけを置き換えたところでは、注文 1 が両方の日にある。

変数:
* `old`、`new` — 更新の前の行と、中間テーブルの行。行は、注文 ID と日の組
* `ps` — 置き換えるパーティションの一覧
* `qs` — そのうち、置き換えの終わったもの -/
theorem partly_repeats_key : ∃ (old new : List (Nat × Nat)) (ps qs : List Nat), (∀ q ∈ qs, q ∈ ps) ∧ (∀ r ∈ new, r.2 ∈ ps) ∧
    (old.map (·.1)).Nodup ∧ ((copyAll (·.2) new old ps).map (·.1)).Nodup ∧ ¬ ((copyAll (·.2) new old qs).map (·.1)).Nodup :=
  ⟨[(1, 0)], [(2, 0), (1, 1)], [0, 1], [1], by decide⟩

end

end Flowtract.Adapter
