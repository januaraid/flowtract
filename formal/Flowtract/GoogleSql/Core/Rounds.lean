import Flowtract.GoogleSql.Core.Rel

/-!
# Flowtract.GoogleSql.Core.Rounds — the iterations of a recursive query

What `Den.recur` does, without looking at the plans it repeats. `Den.Turn` is the one notion everything else speaks with: from the
rows found so far and the new ones, the iterations may get to a later state. All later files use the lemmas below and never unfold
the 500 iterations.

* `Den.recur_errs` and its converses — which errors are possible, exactly;
* `Den.recur_rows` — the rows of a successful run are those found when an iteration gave nothing new;
* `Den.Turns.all`, `Den.recur_rows_inv` — an induction over the iterations;
* `Den.recur_rows_base`, `Den.recur_rows_step` — nothing found is lost.
-/

namespace Flowtract.GoogleSql.Core

namespace Den

variable {d : Bool} {step step' : Nat → List Row → Den}

/-- **The state a later iteration starts with.** `Turn d step j s t i seen new`: if iteration `i` starts with the rows `seen` found so
far and the new rows `new`, then iteration `j` starts with `s` and `t`, and every iteration between them has succeeded.

意味: 繰り返しの途中の状態。`i` 回目を、それまでに得た行 `seen` と新しい行 `new` で始めると、`j` 回目は `s` と `t` で始まり、その間の
どの回も成功していること。 -/
inductive Turn (d : Bool) (step : Nat → List Row → Den) (j : Nat) (s t : List Row) : Nat → List Row → List Row → Prop
  | here : Turn d step j s t j s t
  | next {i seen new} : new ≠ [] → (step i new).ok = true →
      Turn d step j s t (i + 1) (seen ++ fresh d seen (step i new).rows) (fresh d seen (step i new).rows) → Turn d step j s t i seen new

/-- **A state the recursion reaches**: the base has succeeded, and from its rows iteration `j` starts with `s` and `t`.

意味: 再帰の問い合わせが、`j` 回目の繰り返しを、それまでに得た行 `s` と、直前の回で得た新しい行 `t` で始めうること。 -/
def Turns (d : Bool) (b : Den) (step : Nat → List Row → Den) (j : Nat) (s t : List Row) : Prop :=
  b.ok = true ∧ Turn d step j s t 0 (fresh d [] b.rows) (fresh d [] b.rows)

/-! ## The new rows -/

theorem mem_fresh {seen new : List Row} {r : Row} (h : r ∈ fresh d seen new) : r ∈ new := by
  unfold fresh at h
  split at h
  · exact List.mem_eraseDups.1 (List.mem_filter.1 h).1
  · exact h

/-- A row that is computed is new or was found before. -/
theorem fresh_or_seen {seen new : List Row} {r : Row} (h : r ∈ new) : r ∈ seen ∨ r ∈ fresh d seen new := by
  by_cases hs : r ∈ seen
  · exact .inl hs
  · refine .inr ?_
    unfold fresh
    split
    · exact List.mem_filter.2 ⟨List.mem_eraseDups.2 h, by simpa using hs⟩
    · exact h

theorem mem_fresh_nil {new : List Row} {r : Row} : r ∈ fresh d [] new ↔ r ∈ new :=
  ⟨mem_fresh, fun h => (fresh_or_seen h).resolve_left (by simp)⟩

theorem fresh_nil {seen : List Row} : fresh d seen [] = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun _ h => nomatch mem_fresh h

/-! ## One iteration -/

theorem turn_ok {seen : List Row} {e : List Err} {x : Den} {k : List Row → Den} :
    (turn d seen e x k).ok = (x.ok && (k (fresh d seen x.rows)).ok) := by
  unfold turn after; cases h : x.ok <;> simp

theorem turn_errs {seen : List Row} {e : List Err} {x : Den} {k : List Row → Den} :
    (turn d seen e x k).errs = x.errs ++ e ++ if x.ok = true then (k (fresh d seen x.rows)).errs else [] := by
  unfold turn after; cases h : x.ok <;> simp

theorem turn_rows {seen : List Row} {e : List Err} {x : Den} {k : List Row → Den} :
    (turn d seen e x k).rows = if x.ok = true then (k (fresh d seen x.rows)).rows else [] := by
  unfold turn after; cases h : x.ok <;> simp

theorem turn_late {seen : List Row} {e : List Err} {x : Den} {k : List Row → Den} : (turn d seen e x k).late = [] := by
  unfold turn after; cases h : x.ok <;> simp

theorem turn_lone {seen : List Row} {e : List Err} {x : Den} {k : List Row → Den} : (turn d seen e x k).lone = [] := by
  unfold turn after; cases h : x.ok <;> simp

theorem rounds_empty {f i : Nat} {seen : List Row} : rounds d step f i seen [] = ⟨seen, true, [], [], []⟩ := by cases f <;> rfl

theorem rounds_none {i : Nat} {seen new : List Row} (h : new ≠ []) : rounds d step 0 i seen new = ⟨[], false, [.iterations], [], []⟩ := by
  cases new with
  | nil => exact absurd rfl h
  | cons => rfl

theorem rounds_some {f i : Nat} {seen new : List Row} (h : new ≠ []) : rounds d step (f + 1) i seen new =
    turn d seen (limitErrs f) (step i new) fun n => rounds d step f (i + 1) (seen ++ n) n := by
  cases new with
  | nil => exact absurd rfl h
  | cons => rfl

theorem rounds_ok {f i : Nat} {seen new : List Row} (h : new ≠ []) (ho : (step i new).ok = true) : rounds d step (f + 1) i seen new =
    after ((step i new).errs ++ limitErrs f)
      (rounds d step f (i + 1) (seen ++ fresh d seen (step i new).rows) (fresh d seen (step i new).rows)) := by
  rw [rounds_some h, turn, ite_eq_left ho]

/-- Later iterations do not look at the choices of earlier ones. -/
theorem rounds_congr : ∀ {f i : Nat} {seen new : List Row}, (∀ k, i ≤ k → ∀ t, step k t = step' k t) →
    rounds d step f i seen new = rounds d step' f i seen new := by
  intro f
  induction f with
  | zero => intro i seen new _; rfl
  | succ f ih =>
    intro i seen new h
    by_cases hn : new = []
    · subst hn; rw [rounds_empty, rounds_empty]
    · rw [rounds_some hn, rounds_some hn, h i (Nat.le_refl i)]
      exact congrArg _ (funext fun n => ih fun k hk t => h k (Nat.le_of_succ_le hk) t)

/-! ## Without a possible error it succeeds -/

theorem turn_good {seen : List Row} {e : List Err} {x : Den} {k : List Row → Den} (hx : x.errs = [] → x.ok = true)
    (hk : ∀ n, (k n).errs = [] → (k n).ok = true) (h : (turn d seen e x k).errs = []) : (turn d seen e x k).ok = true := by
  rw [turn_errs] at h
  obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h
  have ho := hx (List.append_eq_nil_iff.1 h1).1
  rw [ite_eq_left ho] at h2
  rw [turn_ok, ho, Bool.true_and]
  exact hk _ h2

theorem rounds_good (hs : ∀ i t, (step i t).errs = [] → (step i t).ok = true) : ∀ {f i : Nat} {seen new : List Row},
    (rounds d step f i seen new).errs = [] → (rounds d step f i seen new).ok = true := by
  intro f
  induction f with
  | zero =>
    intro i seen new h
    by_cases hn : new = []
    · subst hn; rw [rounds_empty]
    · rw [rounds_none hn] at h; cases h
  | succ f ih =>
    intro i seen new h
    by_cases hn : new = []
    · subst hn; rw [rounds_empty]
    · rw [rounds_some hn] at h ⊢; exact turn_good (hs _ _) (fun _ => ih) h

theorem recur_good {b : Den} (hb : b.errs = [] → b.ok = true) (hs : ∀ i t, (step i t).errs = [] → (step i t).ok = true)
    (h : (recur d b step).errs = []) : (recur d b step).ok = true := turn_good hb (fun _ => rounds_good hs) h

/-! ## The states -/

theorem Turn.le {j i : Nat} {s t seen new : List Row} (h : Turn d step j s t i seen new) : i ≤ j := by
  induction h with
  | here => exact Nat.le_refl _
  | next _ _ _ ih => exact Nat.le_of_succ_le ih

/-- **Induction over the iterations.** -/
theorem Turn.inv {j i : Nat} {s t seen new : List Row} {P : Nat → List Row → List Row → Prop} (h : Turn d step j s t i seen new)
    (h0 : P i seen new) (hs : ∀ i seen new, P i seen new → new ≠ [] → (step i new).ok = true →
      P (i + 1) (seen ++ fresh d seen (step i new).rows) (fresh d seen (step i new).rows)) : P j s t := by
  induction h with
  | here => exact h0
  | next hn ho _ ih => exact ih (hs _ _ _ h0 hn ho)

theorem Turn.agree {j i : Nat} {s t seen new : List Row} (h : Turn d step j s t i seen new)
    (hs : ∀ k, k < j → ∀ t, step k t = step' k t) : Turn d step' j s t i seen new := by
  induction h with
  | here => exact .here
  | @next i seen new hn ho h ih =>
    have e := hs i h.le new
    rw [e] at ho ih
    exact .next hn ho ih

/-- One more iteration at the end. -/
theorem Turn.snoc {j i : Nat} {s t seen new : List Row} (h : Turn d step j s t i seen new) (ht : t ≠ []) (ho : (step j t).ok = true) :
    Turn d step (j + 1) (s ++ fresh d s (step j t).rows) (fresh d s (step j t).rows) i seen new := by
  induction h with
  | here => exact .next ht ho .here
  | next hn h _ ih => exact .next hn h ih

/-- The same, where only the iterations from the first one on are compared. -/
theorem Turn.agree_from {j i : Nat} {s t seen new : List Row} (h : Turn d step j s t i seen new)
    (hs : ∀ k, i ≤ k → ∀ t, step k t = step' k t) : Turn d step' j s t i seen new := by
  induction h with
  | here => exact .here
  | @next i seen new hn ho h ih =>
    have e := hs i (Nat.le_refl i) new
    have ih := ih fun k hk => hs k (Nat.le_of_succ_le hk)
    rw [e] at ho ih
    exact .next hn ho ih

theorem Turns.agree {b b' : Den} {j : Nat} {s t : List Row} (h : Turns d b step j s t) (hb : b' = b)
    (hs : ∀ k, k < j → ∀ t, step' k t = step k t) : Turns d b' step' j s t := by
  subst hb; exact ⟨h.1, h.2.agree fun k hk t => (hs k hk t).symm⟩

theorem Turns.inv {b : Den} {j : Nat} {s t : List Row} {P : Nat → List Row → List Row → Prop} (h : Turns d b step j s t)
    (h0 : b.ok = true → P 0 (fresh d [] b.rows) (fresh d [] b.rows)) (hs : ∀ i seen new, P i seen new → new ≠ [] → (step i new).ok = true →
      P (i + 1) (seen ++ fresh d seen (step i new).rows) (fresh d seen (step i new).rows)) : P j s t := h.2.inv (h0 h.1) hs

/-- A property of the rows of the base that every successful iteration keeps holds for every row there is. -/
theorem Turns.all {b : Den} {j : Nat} {s t : List Row} {P : Row → Prop} (h : Turns d b step j s t) (hb : ∀ r ∈ b.rows, P r)
    (hs : ∀ i t, (∀ r ∈ t, P r) → (step i t).ok = true → ∀ r ∈ (step i t).rows, P r) : (∀ r ∈ s, P r) ∧ ∀ r ∈ t, P r :=
  h.inv (P := fun _ s t => (∀ r ∈ s, P r) ∧ ∀ r ∈ t, P r) (fun _ => ⟨fun r hr => hb r (mem_fresh hr), fun r hr => hb r (mem_fresh hr)⟩)
    fun i _ new ⟨h1, h2⟩ _ ho => ⟨fun r hr => (List.mem_append.1 hr).elim (h1 r) fun hr => hs i new h2 ho r (mem_fresh hr),
      fun r hr => hs i new h2 ho r (mem_fresh hr)⟩

/-! ## The errors -/

theorem Turn.rounds_errs {j i : Nat} {s t seen new : List Row} (h : Turn d step j s t i seen new) (ht : t ≠ []) {a : Err} :
    ∀ {f : Nat}, j < i + f → a ∈ (step j t).errs → a ∈ (rounds d step f i seen new).errs := by
  induction h with
  | here =>
    intro f hf ha
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [rounds_some ht, turn_errs]
    exact List.mem_append_left _ (List.mem_append_left _ ha)
  | next hn ho h ih =>
    intro f hf ha
    have := h.le
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [rounds_some hn, turn_errs, ite_eq_left ho]
    exact List.mem_append_right _ (ih (by omega) ha)

theorem Turn.rounds_limit {j i : Nat} {s t seen new : List Row} (h : Turn d step j s t i seen new) (ht : t ≠ []) :
    ∀ {f : Nat}, j ≤ i + f → i + f ≤ j + 2 → Err.iterations ∈ (rounds d step f i seen new).errs := by
  induction h with
  | here =>
    intro f _ hf
    cases f with
    | zero => rw [rounds_none ht]; exact List.mem_singleton.2 rfl
    | succ f =>
      rw [rounds_some ht, turn_errs]
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [limitErrs, ite_eq_left (by omega)]; exact List.mem_singleton.2 rfl
  | next hn ho h ih =>
    intro f h1 h2
    have := h.le
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [rounds_some hn, turn_errs, ite_eq_left ho]
    exact List.mem_append_right _ (ih (by omega) (by omega))

theorem rounds_errs {a : Err} : ∀ {f i : Nat} {seen new : List Row}, a ∈ (rounds d step f i seen new).errs →
    ∃ j s t, Turn d step j s t i seen new ∧ t ≠ [] ∧
      ((j < i + f ∧ a ∈ (step j t).errs) ∨ (a = .iterations ∧ j ≤ i + f ∧ i + f ≤ j + 2)) := by
  intro f
  induction f with
  | zero =>
    intro i seen new ha
    by_cases hn : new = []
    · subst hn; rw [rounds_empty] at ha; cases ha
    · rw [rounds_none hn] at ha
      exact ⟨i, seen, new, .here, hn, .inr ⟨List.mem_singleton.1 ha, by omega, by omega⟩⟩
  | succ f ih =>
    intro i seen new ha
    by_cases hn : new = []
    · subst hn; rw [rounds_empty] at ha; cases ha
    · rw [rounds_some hn, turn_errs] at ha
      rcases List.mem_append.1 ha with ha | ha
      · rcases List.mem_append.1 ha with ha | ha
        · exact ⟨i, seen, new, .here, hn, .inl ⟨by omega, ha⟩⟩
        · unfold limitErrs at ha
          split at ha
          · exact ⟨i, seen, new, .here, hn, .inr ⟨List.mem_singleton.1 ha, by omega, by omega⟩⟩
          · cases ha
      · split at ha
        · rename_i ho
          obtain ⟨j, s, t, h, ht, h'⟩ := ih ha
          refine ⟨j, s, t, .next hn ho h, ht, ?_⟩
          rcases h' with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · exact .inl ⟨by omega, h2⟩
          · exact .inr ⟨h1, by omega, by omega⟩
        · cases ha

theorem recur_errs_base {b : Den} {a : Err} (h : a ∈ b.errs) : a ∈ (recur d b step).errs := by
  rw [recur, turn_errs]; exact List.mem_append_left _ (List.mem_append_left _ h)

theorem recur_errs_turn {b : Den} {j : Nat} {s t : List Row} (h : Turns d b step j s t) (ht : t ≠ []) (hj : j < iterationLimit) {a : Err}
    (ha : a ∈ (step j t).errs) : a ∈ (recur d b step).errs := by
  rw [recur, turn_errs, ite_eq_left h.1]
  exact List.mem_append_right _ (h.2.rounds_errs ht (by omega) ha)

theorem recur_iterations {b : Den} {j : Nat} {s t : List Row} (h : Turns d b step j s t) (ht : t ≠ []) (hj : j ≤ iterationLimit)
    (hl : iterationLimit ≤ j + 2) : Err.iterations ∈ (recur d b step).errs := by
  rw [recur, turn_errs, ite_eq_left h.1]
  exact List.mem_append_right _ (h.2.rounds_limit ht (by omega) (by omega))

/-- **The possible errors of a recursion**: those of its base, those of an iteration it reaches with a new row, and the limit. -/
theorem recur_errs {b : Den} {a : Err} (h : a ∈ (recur d b step).errs) : a ∈ b.errs ∨ ∃ j s t, Turns d b step j s t ∧ t ≠ [] ∧
    ((j < iterationLimit ∧ a ∈ (step j t).errs) ∨ (a = .iterations ∧ j ≤ iterationLimit ∧ iterationLimit ≤ j + 2)) := by
  rw [recur, turn_errs, List.append_nil] at h
  rcases List.mem_append.1 h with h | h
  · exact .inl h
  · split at h
    · rename_i ho
      obtain ⟨j, s, t, h1, h2, h3⟩ := rounds_errs h
      refine .inr ⟨j, s, t, ⟨ho, h1⟩, h2, ?_⟩
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
      · exact .inl ⟨by omega, h4⟩
      · exact .inr ⟨h3, by omega, by omega⟩
    · cases h

/-! ## The rows -/

theorem recur_late {b : Den} : (recur d b step).late = [] := turn_late
theorem recur_lone {b : Den} : (recur d b step).lone = [] := turn_lone

theorem recur_base_ok {b : Den} (h : (recur d b step).ok = true) : b.ok = true := by
  rw [recur, turn_ok, Bool.and_eq_true] at h; exact h.1

theorem rounds_failed : ∀ {f i : Nat} {seen new : List Row}, (rounds d step f i seen new).ok = false → (rounds d step f i seen new).rows = [] := by
  intro f
  induction f with
  | zero =>
    intro i seen new h
    by_cases hn : new = []
    · subst hn; rw [rounds_empty] at h; cases h
    · rw [rounds_none hn]
  | succ f ih =>
    intro i seen new h
    by_cases hn : new = []
    · subst hn; rw [rounds_empty] at h; cases h
    · rw [rounds_some hn] at h ⊢
      rw [turn_rows]
      split
      · rename_i ho; rw [turn_ok, ho, Bool.true_and] at h; exact ih h
      · rfl

theorem rounds_rows : ∀ {f i : Nat} {seen new : List Row}, (rounds d step f i seen new).ok = true →
    ∃ j, Turn d step j (rounds d step f i seen new).rows [] i seen new := by
  intro f
  induction f with
  | zero =>
    intro i seen new h
    by_cases hn : new = []
    · subst hn; rw [rounds_empty]; exact ⟨i, .here⟩
    · rw [rounds_none hn] at h; cases h
  | succ f ih =>
    intro i seen new h
    by_cases hn : new = []
    · subst hn; rw [rounds_empty]; exact ⟨i, .here⟩
    · rw [rounds_some hn] at h ⊢
      rw [turn_ok, Bool.and_eq_true] at h
      rw [turn_rows, ite_eq_left h.1]
      obtain ⟨j, hj⟩ := ih h.2
      exact ⟨j, .next hn h.1 hj⟩

/-- **The rows of a successful recursion** are the rows found when an iteration gave no new row. -/
theorem recur_rows {b : Den} (h : (recur d b step).ok = true) : ∃ j, Turns d b step j (recur d b step).rows [] := by
  rw [recur] at h ⊢
  rw [turn_ok, Bool.and_eq_true] at h
  rw [turn_rows, ite_eq_left h.1]
  obtain ⟨j, hj⟩ := rounds_rows h.2
  exact ⟨j, h.1, hj⟩

theorem recur_failed {b : Den} (h : (recur d b step).ok = false) : (recur d b step).rows = [] := by
  rw [recur] at h ⊢
  rw [turn_rows]
  split
  · rename_i ho; rw [turn_ok, ho, Bool.true_and] at h; exact rounds_failed h
  · rfl

/-- **Induction over the rows of a recursion.** -/
theorem recur_rows_inv {b : Den} {P : Row → Prop} (hb : ∀ r ∈ b.rows, P r)
    (hs : ∀ i t, (∀ r ∈ t, P r) → (step i t).ok = true → ∀ r ∈ (step i t).rows, P r) : ∀ r ∈ (recur d b step).rows, P r := by
  cases h : (recur d b step).ok with
  | true => obtain ⟨j, hj⟩ := recur_rows h; exact (hj.all hb hs).1
  | false => rw [recur_failed h]; nofun

theorem rounds_seen : ∀ {f i : Nat} {seen new : List Row}, (rounds d step f i seen new).ok = true →
    ∀ r ∈ seen, r ∈ (rounds d step f i seen new).rows := by
  intro f
  induction f with
  | zero =>
    intro i seen new h r hr
    by_cases hn : new = []
    · subst hn; rw [rounds_empty]; exact hr
    · rw [rounds_none hn] at h; cases h
  | succ f ih =>
    intro i seen new h r hr
    by_cases hn : new = []
    · subst hn; rw [rounds_empty]; exact hr
    · rw [rounds_some hn] at h ⊢
      rw [turn_ok, Bool.and_eq_true] at h
      rw [turn_rows, ite_eq_left h.1]
      exact ih h.2 r (List.mem_append_left _ hr)

/-- What is left of a successful run from a state it reaches. -/
theorem Turn.rest {j i : Nat} {s t seen new : List Row} (h : Turn d step j s t i seen new) : ∀ {f : Nat},
    (rounds d step f i seen new).ok = true →
      ∃ g, (rounds d step g j s t).ok = true ∧ (rounds d step g j s t).rows = (rounds d step f i seen new).rows := by
  induction h with
  | here => exact fun {f} h => ⟨f, h, rfl⟩
  | next hn ho _ ih =>
    intro f h
    cases f with
    | zero => rw [rounds_none hn] at h; cases h
    | succ f => rw [rounds_ok hn ho] at h ⊢; exact ih h

/-- Every row of the base is a row of the result. -/
theorem recur_rows_base {b : Den} (h : (recur d b step).ok = true) : ∀ r ∈ b.rows, r ∈ (recur d b step).rows := by
  intro r hr
  rw [recur] at h ⊢
  rw [turn_ok, Bool.and_eq_true] at h
  rw [turn_rows, ite_eq_left h.1]
  exact rounds_seen h.2 r (mem_fresh_nil.2 hr)

/-- Every row an iteration computes from the rows it reaches is a row of the result. -/
theorem recur_rows_step {b : Den} (h : (recur d b step).ok = true) {j : Nat} {s t : List Row} (hj : Turns d b step j s t) (ht : t ≠ []) :
    ∀ r ∈ (step j t).rows, r ∈ (recur d b step).rows := by
  intro r hr
  rw [recur] at h ⊢
  rw [turn_ok, Bool.and_eq_true] at h
  rw [turn_rows, ite_eq_left h.1]
  obtain ⟨g, h1, h2⟩ := hj.2.rest h.2
  rw [← h2]
  cases g with
  | zero => rw [rounds_none ht] at h1; cases h1
  | succ g =>
    rw [rounds_some ht] at h1 ⊢
    rw [turn_ok, Bool.and_eq_true] at h1
    rw [turn_rows, ite_eq_left h1.1]
    refine rounds_seen h1.2 r (List.mem_append.2 (fresh_or_seen hr))

/-- The rows of every state are rows of the result. -/
theorem recur_sub {b : Den} (h : (recur d b step).ok = true) {j : Nat} {s t : List Row} (hj : Turns d b step j s t) :
    ∀ r ∈ t, r ∈ (recur d b step).rows := by
  have key : (∀ r ∈ t, r ∈ s) := hj.inv (P := fun _ s t => ∀ r ∈ t, r ∈ s) (fun _ _ hr => hr)
    fun _ _ _ _ _ _ _ hr => List.mem_append_right _ hr
  intro r hr
  rw [recur] at h ⊢
  rw [turn_ok, Bool.and_eq_true] at h
  rw [turn_rows, ite_eq_left h.1]
  obtain ⟨g, h1, h2⟩ := hj.2.rest h.2
  rw [← h2]
  exact rounds_seen h1 r (key r hr)

/-- Where the rows found so far come from. -/
theorem Turns.origin {b : Den} {j : Nat} {s t : List Row} {Q : Row → Prop} (h : Turns d b step j s t)
    (hq : ∀ {i seen new}, Turns d b step i seen new → ∀ r ∈ new, Q r) :
    ∀ r ∈ s, r ∈ b.rows ∨ ∃ (i : Nat) (t : List Row), (∀ r' ∈ t, Q r') ∧ r ∈ (step i t).rows := by
  -- the statement along the path, together with the fact that the path starts at the base
  suffices ∀ {i seen new}, Turn d step j s t i seen new → Turns d b step i seen new →
      (∀ r ∈ seen, r ∈ b.rows ∨ ∃ (i : Nat) (t : List Row), (∀ r' ∈ t, Q r') ∧ r ∈ (step i t).rows) →
      ∀ r ∈ s, r ∈ b.rows ∨ ∃ (i : Nat) (t : List Row), (∀ r' ∈ t, Q r') ∧ r ∈ (step i t).rows from
    this h.2 ⟨h.1, .here⟩ fun r hr => .inl (mem_fresh hr)
  intro i seen new hp
  induction hp with
  | here => exact fun _ h => h
  | @next i seen new hn ho _ ih =>
    intro hr hs
    refine ih ⟨hr.1, hr.2.snoc hn ho⟩ fun r hm => ?_
    rcases List.mem_append.1 hm with hm | hm
    · exact hs r hm
    · exact .inr ⟨i, new, hq hr, mem_fresh hm⟩

/-! ## Without choices: which tables the iterations may give -/

/-- **The iterations, as a relation between tables.** `step t u`: from the new rows `t` the recursive part may give `u`.

意味: 繰り返しが返しうるテーブル。残り `f` 回で、それまでに得た行 `seen` と新しい行 `new` から始めて、新しい行が無くなったときに、
得た行の全体が `t` であること。 -/
inductive Loop (d : Bool) (step : List Row → List Row → Prop) : Nat → List Row → List Row → List Row → Prop
  | done {f seen} : Loop d step f seen [] seen
  | next {f seen new u t} : new ≠ [] → step new u → Loop d step f (seen ++ fresh d seen u) (fresh d seen u) t →
      Loop d step (f + 1) seen new t

/-- A state the iterations may reach, with the number of iterations done.

意味: 繰り返しが到達しうる途中の状態。 -/
inductive LoopAt (d : Bool) (step : List Row → List Row → Prop) (j : Nat) (s t : List Row) : Nat → List Row → List Row → Prop
  | here : LoopAt d step j s t j s t
  | next {i seen new u} : new ≠ [] → step new u → LoopAt d step j s t (i + 1) (seen ++ fresh d seen u) (fresh d seen u) →
      LoopAt d step j s t i seen new

theorem Loop.imp {S S' : List Row → List Row → Prop} (h : ∀ t u, S t u → S' t u) {f : Nat} {seen new t : List Row}
    (hl : Loop d S f seen new t) : Loop d S' f seen new t := by
  induction hl with
  | done => exact .done
  | next hn hs _ ih => exact .next hn (h _ _ hs) ih

theorem Loop.congr {S S' : List Row → List Row → Prop} (h : ∀ t u, S t u ↔ S' t u) {f : Nat} {seen new t : List Row} :
    Loop d S f seen new t ↔ Loop d S' f seen new t := ⟨.imp fun _ _ => (h _ _).1, .imp fun _ _ => (h _ _).2⟩

theorem LoopAt.imp {S S' : List Row → List Row → Prop} (h : ∀ t u, S t u → S' t u) {j i : Nat} {s t seen new : List Row}
    (hl : LoopAt d S j s t i seen new) : LoopAt d S' j s t i seen new := by
  induction hl with
  | here => exact .here
  | next hn hs _ ih => exact .next hn (h _ _ hs) ih

theorem LoopAt.congr {S S' : List Row → List Row → Prop} (h : ∀ t u, S t u ↔ S' t u) {j i : Nat} {s t seen new : List Row} :
    LoopAt d S j s t i seen new ↔ LoopAt d S' j s t i seen new := ⟨.imp fun _ _ => (h _ _).1, .imp fun _ _ => (h _ _).2⟩

/-- One more iteration at the end. -/
theorem LoopAt.snoc {S : List Row → List Row → Prop} {j i : Nat} {s t u seen new : List Row} (h : LoopAt d S j s t i seen new) (ht : t ≠ [])
    (hs : S t u) : LoopAt d S (j + 1) (s ++ fresh d s u) (fresh d s u) i seen new := by
  induction h with
  | here => exact .next ht hs .here
  | next hn h _ ih => exact .next hn h ih

/-- The last state of iterations that end. -/
theorem Loop.last {S : List Row → List Row → Prop} {f : Nat} {seen new t : List Row} (h : Loop d S f seen new t) :
    ∀ i, ∃ j, LoopAt d S j t [] i seen new := by
  induction h with
  | done => exact fun i => ⟨i, .here⟩
  | next hn hs _ ih => exact fun i => let ⟨j, hj⟩ := ih (i + 1); ⟨j, .next hn hs hj⟩

/-- A state of a run is one the relation permits. -/
theorem Turn.loopAt {S : List Row → List Row → Prop} {T : List Row → Prop} (h : ∀ i t, T t → (step i t).ok = true → S t (step i t).rows)
    (hk : ∀ i seen t, T t → (step i t).ok = true → T (fresh d seen (step i t).rows)) {j i : Nat} {s t seen new : List Row}
    (ht : Turn d step j s t i seen new) : T new → LoopAt d S j s t i seen new ∧ T t := by
  induction ht with
  | here => exact fun hT => ⟨.here, hT⟩
  | next hn ho _ ih => exact fun hT => let ⟨h1, h2⟩ := ih (hk _ _ _ hT ho); ⟨.next hn (h _ _ hT ho) h1, h2⟩

/-- **Where iterations without a result have stopped**: an iteration they reach has failed, or the limit was met with a new row left. -/
theorem rounds_stop : ∀ {f i : Nat} {seen new : List Row}, (rounds d step f i seen new).ok = false →
    ∃ j s t, Turn d step j s t i seen new ∧ t ≠ [] ∧ ((j < i + f ∧ (step j t).ok = false) ∨ j = i + f) := by
  intro f
  induction f with
  | zero =>
    intro i seen new h
    by_cases hn : new = []
    · subst hn; rw [rounds_empty] at h; cases h
    · exact ⟨i, seen, new, .here, hn, .inr rfl⟩
  | succ f ih =>
    intro i seen new h
    by_cases hn : new = []
    · subst hn; rw [rounds_empty] at h; cases h
    · rw [rounds_some hn, turn_ok] at h
      by_cases ho : (step i new).ok = true
      · rw [ho, Bool.true_and] at h
        obtain ⟨j, s, t, h1, h2, h3⟩ := ih h
        exact ⟨j, s, t, .next hn ho h1, h2, h3.imp (fun h => ⟨by have := h.1; omega, h.2⟩) fun h => by omega⟩
      · exact ⟨i, seen, new, .here, hn, .inl ⟨by omega, by simpa using ho⟩⟩

theorem recur_stop {b : Den} (h : (recur d b step).ok = false) : b.ok = false ∨ ∃ j s t, Turns d b step j s t ∧ t ≠ [] ∧
    ((j < iterationLimit ∧ (step j t).ok = false) ∨ j = iterationLimit) := by
  rw [recur, turn_ok] at h
  by_cases ho : b.ok = true
  · rw [ho, Bool.true_and] at h
    obtain ⟨j, s, t, h1, h2, h3⟩ := rounds_stop h
    exact .inr ⟨j, s, t, ⟨ho, h1⟩, h2, h3.imp (fun h => ⟨by have := h.1; omega, h.2⟩) fun h => by omega⟩
  · exact .inl (by simpa using ho)

/-- The rows of a successful run are those found when an iteration gave nothing new. -/
theorem recur_end {b : Den} (h : (recur d b step).ok = true) {j : Nat} {s : List Row} (hj : Turns d b step j s []) :
    (recur d b step).rows = s := by
  rw [recur] at h ⊢
  rw [turn_ok, Bool.and_eq_true] at h
  rw [turn_rows, ite_eq_left h.1]
  obtain ⟨g, -, h2⟩ := hj.2.rest h.2
  rw [← h2, rounds_empty]

/-- A successful run is one the relation permits. `T`: what is known of the rows of every iteration. -/
theorem rounds_loop {S : List Row → List Row → Prop} {T : List Row → Prop} (h : ∀ i t, T t → (step i t).ok = true → S t (step i t).rows)
    (hk : ∀ i seen t, T t → (step i t).ok = true → T (fresh d seen (step i t).rows)) : ∀ {f i : Nat} {seen new : List Row}, T new →
    (rounds d step f i seen new).ok = true → Loop d S f seen new (rounds d step f i seen new).rows := by
  intro f
  induction f with
  | zero =>
    intro i seen new _ ho
    by_cases hn : new = []
    · subst hn; rw [rounds_empty]; exact .done
    · rw [rounds_none hn] at ho; cases ho
  | succ f ih =>
    intro i seen new ht ho
    by_cases hn : new = []
    · subst hn; rw [rounds_empty]; exact .done
    · rw [rounds_some hn] at ho ⊢
      rw [turn_ok, Bool.and_eq_true] at ho
      rw [turn_rows, ite_eq_left ho.1]
      exact .next hn (h i new ht ho.1) (ih (hk i seen new ht ho.1) ho.2)

/-- A successful recursion is one the relation permits. -/
theorem recur_loop {S : List Row → List Row → Prop} {T : List Row → Prop} {b : Den} (h : ∀ i t, T t → (step i t).ok = true → S t (step i t).rows)
    (hk : ∀ i seen t, T t → (step i t).ok = true → T (fresh d seen (step i t).rows)) (h0 : T (fresh d [] b.rows))
    (ho : (recur d b step).ok = true) : Loop d S iterationLimit (fresh d [] b.rows) (fresh d [] b.rows) (recur d b step).rows := by
  rw [recur] at ho ⊢
  rw [turn_ok, Bool.and_eq_true] at ho
  rw [turn_rows, ite_eq_left ho.1]
  exact rounds_loop h hk h0 ho.2

end Den

/-! ## The iterations of a plan -/

/-- The recursive part of a plan as a function of the iteration and of its new rows. -/
abbrev Rel.roundOf (w : World) (db : Database) (st : Rel) (ch : Choice) (s : Site) (out : Cells) : Nat → List Row → Den :=
  fun i t => st.den w (db.set workName t) (ch.kid (i + 1)) ((s.at 1).at i) out

/-- **A state the recursion `recur d b st` reaches** for the choices `ch`: iteration `i` starts with the rows `seen` found so far, and
with `new` in the working table.

意味: 再帰の問い合わせの実行で、`i` 回目（0 から数える）の繰り返しが、それまでに得た行 `seen` と、作業テーブルの中の新しい行 `new` で始まること。 -/
def Rel.Turns (w : World) (db : Database) (d : Bool) (b st : Rel) (ch : Choice) (s : Site) (out : Cells) (i : Nat) (seen new : List Row) :
    Prop :=
  Den.Turns d (b.den w db (ch.kid 0) (s.at 0) out) (st.roundOf w db ch s out) i seen new

/-- The state depends on the base and on the earlier iterations only. -/
theorem Rel.Turns.agree {w w' : World} {db : Database} {d : Bool} {b st : Rel} {ch ch' : Choice} {s : Site} {out : Cells} {i : Nat}
    {seen new : List Row} (h : Rel.Turns w db d b st ch s out i seen new)
    (hb : b.den w' db (ch'.kid 0) (s.at 0) out = b.den w db (ch.kid 0) (s.at 0) out)
    (hk : ∀ k, k < i → ∀ t, st.den w' (db.set workName t) (ch'.kid (k + 1)) ((s.at 1).at k) out =
      st.den w (db.set workName t) (ch.kid (k + 1)) ((s.at 1).at k) out) : Rel.Turns w' db d b st ch' s out i seen new :=
  Den.Turns.agree h hb hk

end Flowtract.GoogleSql.Core
