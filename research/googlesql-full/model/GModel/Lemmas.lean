import GModel.Typing

/-!
# Lemmas about operators that several requirements need

Facts a library for authors would offer: what a group is, that the keys of a grouping are
unique, what ROW_NUMBER() = 1 keeps, how a sum over groups adds up.
-/

namespace GModel

theorem Den.mem_keysOf {key : Row → Row} {rows : List Row} {k : Row} :
    k ∈ Den.keysOf key rows ↔ ∃ r ∈ rows, key r = k := by
  simp [Den.keysOf, List.mem_eraseDups, List.mem_map]

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | a :: l =>
    rw [List.eraseDups_cons]
    refine List.nodup_cons.2 ⟨fun h => ?_, nodup_eraseDups _⟩
    simp [List.mem_eraseDups] at h
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem Den.keysOf_nodup (key : Row → Row) (rows : List Row) : (Den.keysOf key rows).Nodup :=
  nodup_eraseDups _

theorem Den.mem_groupOf {key : Row → Row} {rows : List Row} {k r : Row} :
    r ∈ Den.groupOf key rows k ↔ r ∈ rows ∧ key r = k := by
  simp [Den.groupOf]

/-- The ordered partition of a window. -/
def Den.sorted (order : List RowFn) (dirs : List Dir) (sh : List Row → List Row) (g : List Row) : List Row :=
  sortBy (fun a b => keysLe dirs (valsOf order a) (valsOf order b)) (sh g)

theorem Den.sorted_perm {order : List RowFn} {dirs : List Dir} {sh : List Row → List Row}
    (hs : ∀ l, (sh l).Perm l) (g : List Row) : (Den.sorted order dirs sh g).Perm g :=
  (sortBy_perm _ _).trans (hs g)

theorem Den.sorted_pairwise {order : List RowFn} {dirs : List Dir} (hl : order.length = dirs.length)
    (sh : List Row → List Row) (g : List Row) :
    (Den.sorted order dirs sh g).Pairwise fun a b => keysLe dirs (valsOf order a) (valsOf order b) = true :=
  have hv : ∀ r, (valsOf order r).length = dirs.length := fun r => by simp [valsOf, hl]
  sortBy_sorted (le := fun a b => keysLe dirs (valsOf order a) (valsOf order b)) (fun _ => True)
    (fun a b => keysLe_total dirs _ _) (fun a b c _ _ _ => keysLe_trans (hv a) (hv b) (hv c))
    fun _ _ => trivial

theorem zipIdx_filter_one (n : Nat) : ∀ (s : List Row) (i : Nat), (∀ r ∈ s, r.length = n) →
    ((s.zipIdx i).map fun x => x.1 ++ [Val.int (x.2 + 1)]).filter (fun r => decide (r[n]? = some (.int 1))) =
      if i = 0 then (s.head?.toList.map (· ++ [.int 1])) else []
  | [], i, _ => by simp
  | r :: s, i, h => by
    have hr := h r List.mem_cons_self
    have ih := zipIdx_filter_one n s (i + 1) fun r hr => h r (List.mem_cons_of_mem _ hr)
    simp only [List.zipIdx_cons, List.map_cons, List.filter_cons, ih]
    have : (r ++ [Val.int ((i : Int) + 1)])[n]? = some (.int ((i : Int) + 1)) := by
      rw [← hr]; simp
    by_cases hi : i = 0
    · subst hi; simp [← hr]
    · have : ¬ ((i : Int) + 1 = 1) := by omega
      simp_all

@[simp] theorem Den.windowOf_nil {part order : List RowFn} {dirs : List Dir} {sh : List Row → List Row}
    {f : List Row → Nat → EDen} : Den.windowOf part order dirs sh f [] = [] := rfl

/-- A window over rows of which none was dropped: an expression above meets the rows of the
result only. -/
theorem Den.window_leaf {part order args : List RowFn} {dirs : List Dir} {need : RowFn} {sh : List Row → List Row}
    {f : List Row → Nat → EDen} {ch : Choice} {p : List Nat} {rows : List Row} {ok : Bool} {errs : List Err} :
    (Den.window part order dirs args need sh f (ch.late p) ⟨rows, ok, errs, [], []⟩).reach =
      (Den.windowOf part order dirs sh f rows).map fun x => x.1 ++ [x.2.val] := by
  simp [Den.reach, Den.window, Den.windowOf, Den.keysOf]

/-- **ROW_NUMBER() = 1 keeps the first row of every partition**, and only that. `n` is the
number of columns before the window column. -/
theorem Den.first_rows {part order args : List RowFn} {dirs : List Dir} {sh : List Row → List Row} {d : Den}
    {need : RowFn} {late : List Row → List Row} {f : List Row → Nat → EDen}
    {n : Nat} (hf : ∀ s i, (f s i).val = .int (i + 1)) (hs : ∀ l, (sh l).Perm l) (hn : ∀ r ∈ d.rows, r.length = n) :
    (Den.window part order dirs args need sh f late d).rows.filter
        (fun r => decide (r[n]? = some (.int 1))) =
      (Den.keysOf (valsOf part) d.rows).flatMap fun k =>
        (Den.sorted order dirs sh (Den.groupOf (valsOf part) d.rows k)).head?.toList.map (· ++ [.int 1]) := by
  simp only [Den.window, Den.windowOf, List.map_flatMap, List.filter_flatMap, List.flatMap_map]
  refine congrArg List.flatten (List.map_congr_left fun k _ => ?_)
  have := zipIdx_filter_one n (Den.sorted order dirs sh (Den.groupOf (valsOf part) d.rows k)) 0 fun r hr =>
    hn r (Den.mem_groupOf.1 ((Den.sorted_perm hs _).mem_iff.1 hr)).1
  simpa [hf, Function.comp_def, Den.sorted] using this

/-! ## Sums over groups -/

theorem sum_perm {l l' : List Int} (h : l.Perm l') : l.sum = l'.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ h h' => exact h.trans h'

theorem sum_filter_split (f : Row → Int) (p : Row → Bool) : ∀ l : List Row,
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter fun r => !p r).map f).sum
  | [] => rfl
  | r :: l => by
    have := sum_filter_split f p l
    cases h : p r <;> simp [h, this] <;> omega

/-- The rows of a table, group by group, add up to the table: nothing is counted twice and
nothing is lost. -/
theorem sum_groups (f : Row → Int) (key : Row → Row) : ∀ (ks : List Row) (rows : List Row), ks.Nodup →
    (∀ r ∈ rows, key r ∈ ks) → (ks.map fun k => ((Den.groupOf key rows k).map f).sum).sum = (rows.map f).sum
  | [], rows, _, h => by
    cases rows with
    | nil => rfl
    | cons r _ => simpa using h r List.mem_cons_self
  | k :: ks, rows, hn, h => by
    have hn := List.nodup_cons.1 hn
    have hrec := sum_groups f key ks (rows.filter fun r => !decide (key r = k)) hn.2 fun r hr => by
      have := List.mem_filter.1 hr
      have hk := h r this.1
      simp only [List.mem_cons] at hk
      exact hk.resolve_left (by simpa using this.2)
    rw [sum_filter_split f (fun r => decide (key r = k)) rows, ← hrec, List.map_cons, List.sum_cons]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun k' hk' => ?_)
    congr 2
    simp only [Den.groupOf, List.filter_filter]
    refine List.filter_congr fun r _ => ?_
    by_cases hr : key r = k'
    · have : k' ≠ k := fun he => hn.1 (he ▸ hk')
      simp [hr, this]
    · simp [hr]

/-! ## SUM of a part of a table -/

/-- Leaving values out brings the positive sum down and the negative sum up. -/
theorem sums_mono {l l' : List Val} (h : l.Sublist l') :
    0 ≤ posSum l ∧ posSum l ≤ posSum l' ∧ negSum l' ≤ negSum l ∧ negSum l ≤ 0 := by
  induction h with
  | slnil => simp [posSum, negSum]
  | cons a _ ih => simp only [posSum, negSum, List.map_cons, List.sum_cons] at ih ⊢; omega
  | cons_cons a _ ih => simp only [posSum, negSum, List.map_cons, List.sum_cons] at ih ⊢; omega

theorem sum_split (l : List Val) : sumInt l = posSum l + negSum l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumInt, posSum, negSum, List.map_cons, List.sum_cons] at ih ⊢; omega

theorem sum_nonNull (l : List Val) : sumInt (nonNull l) = sumInt l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp_all [nonNull, sumInt, intOf]

/-- SUM of a part of the table: no error, and its number is the sum of the amounts. -/
theorem sum_part {l l' : List Val} (h : l.Sublist l') (hi : ∀ v ∈ l, v.hasType .int64 = true)
    (hp : InInt64 (posSum l')) (hn : InInt64 (negSum l')) :
    (sumDen l).errs = [] ∧ intOf (sumDen l).val = sumInt l := by
  have hs := sums_mono ((List.filter_sublist (p := fun v => decide (v ≠ .null)) (l := l)).trans h)
  have hsum := sum_split (nonNull l)
  have hpos : InInt64 (posSum (nonNull l)) := by unfold InInt64 int64Min int64Max nonNull at *; omega
  have hneg : InInt64 (negSum (nonNull l)) := by unfold InInt64 int64Min int64Max nonNull at *; omega
  have htot : InInt64 (sumInt (nonNull l)) := by unfold InInt64 int64Min int64Max nonNull at *; omega
  have hty : (nonNull l).any (!·.isInt) = false := by
    refine List.any_eq_false.2 fun v hv => ?_
    have hv := List.mem_filter.1 hv
    rcases int_cases (hi v hv.1) with rfl | ⟨i, rfl, -⟩ <;> simp [Val.isInt] at hv ⊢
  unfold sumDen
  by_cases he : nonNull l = []
  · rw [← sum_nonNull l]; simp [he, EDen.pure, intOf, sumInt]
  · simp only [hty, he, hpos, hneg, htot, and_self, ↓reduceIte, Bool.false_eq_true]
    exact ⟨trivial, sum_nonNull l⟩

/-- The rows of a grouping whose aggregates do not depend on the number of the group. -/
theorem Den.agg_rows {keys args needs : List RowFn} {aggs : List (Nat → List Row → EDen)}
    {late : List Row → List Row} {d : Den}
    (vals : List Row → Row) (hk : keys.isEmpty = false)
    (hv : ∀ i g, aggs.map (fun a => (a i g).val) = vals g) :
    (Den.agg keys args needs aggs late d).rows =
      (Den.keysOf (valsOf keys) d.rows).map fun k => k ++ vals (Den.groupOf (valsOf keys) d.rows k) := by
  simp only [Den.agg, Den.groups, Den.aggOf, hk, Bool.false_eq_true, ↓reduceIte, List.map_map]
  have : ∀ (gs : List (Row × List Row)) (n : Nat),
      (gs.zipIdx n).map (Den.aggRow ∘
          fun x : (Row × List Row) × Nat => (x.1.1, aggs.map fun a => a x.2 x.1.2)) =
        gs.map fun g => g.1 ++ vals g.2 := by
    intro gs
    induction gs with
    | nil => simp
    | cons g gs ih =>
      intro n
      rw [List.zipIdx_cons, List.map_cons, ih, List.map_cons, ← hv n]
      simp [Function.comp_def, Den.aggRow]
  rw [this, List.map_map]; rfl

end GModel
