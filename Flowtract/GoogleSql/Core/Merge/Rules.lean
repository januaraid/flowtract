import Flowtract.GoogleSql.Core.Lemmas

/-!
# Flowtract.GoogleSql.Core.Merge.Rules — what a MERGE does to the rows, as a function on lists

`Rules` says of a MERGE which rows belong together and which clause applies to them, by ordinary functions on rows. `Rules.result` is
the table afterwards. No plan, no choice of the engine and no intermediate table occurs here. That the generated queries
give these rows is `Merge.steps` (`Core.Merge.Steps`).

* `upsert_rows`, `insertOnly_rows`, `updateOnly_rows`, `overwrite_rows` — the rows for the usual forms;
* `result_keyed` — a key stays unique, for every form;
* `result_forall` — a property of single rows.
-/

namespace Flowtract.GoogleSql.Core

/-! ## Lists -/

theorem Below.nodup {α : Type} {xs ys : List α} (h : Below xs ys) (hn : ys.Nodup) : xs.Nodup :=
  let ⟨_, hl, hs⟩ := h; hs.nodup (hl.nodup_iff.2 hn)

/-- A permutation of a mapped list is the mapped image of a permutation. -/
theorem perm_map_inv {α β : Type} {f : α → β} {l₁ l₂ : List β} (h : l₁.Perm l₂) :
    ∀ xs : List α, xs.map f = l₁ → ∃ ys : List α, ys.Perm xs ∧ ys.map f = l₂ := by
  induction h with
  | nil => intro xs hx; exact ⟨[], by rw [List.map_eq_nil_iff.1 hx], rfl⟩
  | cons b _ ih =>
    intro xs hx
    cases xs with
    | nil => cases hx
    | cons x xs =>
      simp only [List.map_cons, List.cons.injEq] at hx
      obtain ⟨ys, hp, hm⟩ := ih xs hx.2
      exact ⟨x :: ys, hp.cons x, by rw [List.map_cons, hx.1, hm]⟩
  | swap b c l =>
    intro xs hx
    match xs, hx with
    | [], hx => cases hx
    | [_], hx => simp at hx
    | x :: y :: xs, hx =>
      simp only [List.map_cons, List.cons.injEq] at hx
      exact ⟨y :: x :: xs, .swap x y xs, by rw [List.map_cons, List.map_cons, hx.1, hx.2.1, hx.2.2]⟩
  | trans _ _ ih₁ ih₂ =>
    intro xs hx
    obtain ⟨ys, hp, hm⟩ := ih₁ xs hx
    obtain ⟨zs, hq, hn⟩ := ih₂ ys hm
    exact ⟨zs, hq.trans hp, hn⟩

theorem flatMap_append_perm {α β : Type} (f g : α → List β) : ∀ l : List α,
    (l.flatMap fun a => f a ++ g a).Perm (l.flatMap f ++ l.flatMap g)
  | [] => .refl _
  | a :: l => by
    simp only [List.flatMap_cons, List.append_assoc]
    refine .append_left _ ?_
    exact ((flatMap_append_perm f g l).append_left (g a)).trans (List.perm_append_comm_assoc _ _ _)

theorem flatMap_if {α β : Type} (p : α → Bool) (f : α → β) : ∀ l : List α,
    (l.flatMap fun a => if p a then [f a] else []) = (l.filter p).map f
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, flatMap_if p f l, List.filter_cons]
    cases p a <;> rfl

theorem flatMap_one {α β : Type} {f : α → List β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = [g a]) → l.flatMap f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, h a List.mem_cons_self, flatMap_one fun x hx => h x (List.mem_cons_of_mem _ hx)]; rfl

/-- What the rows of `old` find in `src`, one after the other, are the rows of `src` that are found, if none is found twice. -/
theorem flatMap_filter_perm {α β : Type} {on : α → β → Bool} {src : List β} : ∀ {old : List α},
    old.Pairwise (fun a a' => ∀ b ∈ src, ¬ (on a b = true ∧ on a' b = true)) →
    (old.flatMap fun a => src.filter (on a)).Perm (src.filter fun b => old.any fun a => on a b)
  | [], _ => by simp
  | a :: old, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rw [List.flatMap_cons]
    refine ((flatMap_filter_perm h2).append_left _).trans ?_
    clear h2 h
    induction src with
    | nil => exact .refl _
    | cons b src ih =>
      have ih := ih fun a' ha' b' hb' => h1 a' ha' b' (List.mem_cons_of_mem _ hb')
      have hb : on a b = true → (old.any fun a' => on a' b) = false := fun e => by
        refine Bool.eq_false_iff.2 fun h => ?_
        obtain ⟨a', ha', e'⟩ := List.any_eq_true.1 h
        exact h1 a' ha' b List.mem_cons_self ⟨e, e'⟩
      simp only [List.filter_cons, List.any_cons] at ih ⊢
      cases e : on a b with
      | true => simp only [hb e, Bool.true_or, ↓reduceIte, Bool.false_eq_true, List.cons_append]; exact ih.cons b
      | false =>
        cases e' : old.any fun a' => on a' b with
        | true => simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]; exact List.perm_middle.trans (ih.cons b)
        | false => simpa only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] using ih

/-- If every element gives at most one key, its own, the keys are a part of the keys, in order. -/
theorem flatMap_keys_sublist {α β γ : Type} {f : α → List β} {k : β → γ} {k' : α → γ} : ∀ {l : List α},
    (∀ a ∈ l, ((f a).map k).Sublist [k' a]) → ((l.flatMap f).map k).Sublist (l.map k')
  | [], _ => .slnil
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append]
    exact (h a List.mem_cons_self).append (flatMap_keys_sublist fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ## The rules -/

namespace Merge

/-- 意味: MERGE の規則を、行の関数として見たもの。

* `on` — テーブルの行とソースの行が、ON の条件で対応すること。
* `both`、`target`、`source` — 対応する組、相手の無いテーブルの行、相手の無いソースの行に当てはまる句の番号（無ければ 0）と、句の書く行。
* `writes` — その番号の句が、行を書く句（UPDATE か INSERT）であること。番号が 0 でなく、行を書かない句は DELETE である。 -/
structure Rules where
  on : Row → Row → Bool
  both : Row → Row → Int × Row
  target : Row → Int × Row
  source : Row → Int × Row
  writes : Int → Bool

namespace Rules

/-- 意味: テーブルの行 `a` に対して行うこと。対応するソースの行ごとに 1 つ、対応する行が無ければ 1 つ。 -/
def acts (M : Rules) (src : Table) (a : Row) : List (Int × Row) :=
  if (src.filter (M.on a)).isEmpty then [M.target a] else (src.filter (M.on a)).map (M.both a)

/-- 意味: 当てはまった句が書く行。 -/
def written (M : Rules) (xs : List (Int × Row)) : List Row := (xs.filter fun x => M.writes x.1).map (·.2)

/-- 意味: テーブルの行 `a` の、MERGE の後の姿。どの句も当てはまらなければ `a` のまま、当てはまれば句の書く行。 -/
def fate (M : Rules) (src : Table) (a : Row) : List Row :=
  (if (M.acts src a).all (fun x => x.1 == 0) then [a] else []) ++ M.written (M.acts src a)

/-- 意味: 相手の無いソースの行 `b` から書く行。 -/
def born (M : Rules) (b : Row) : List Row := M.written [M.source b]

/-- 意味: テーブルのどの行とも対応しない、ソースの行。 -/
def unmatched (M : Rules) (old src : Table) : List Row := src.filter fun b => old.all fun a => !M.on a b

/-- 意味: MERGE の後のテーブルの行。`old` は更新前の行、`src` はソースの行。 -/
def result (M : Rules) (old src : Table) : List Row := old.flatMap (M.fate src) ++ (M.unmatched old src).flatMap M.born

/-- 意味: テーブルのどの行についても、対応するソースの行が高々 1 つであるか、対応する行に句が当てはまらないこと。
成り立たなければ、MERGE は失敗しうる。 -/
def Single (M : Rules) (old src : Table) : Prop :=
  ∀ a ∈ old, (src.filter (M.on a)).length ≤ 1 ∨ ∀ b ∈ src, M.on a b = true → (M.both a b).1 = 0

variable {M : Rules} {old src : Table} {sel : Row → Row}

theorem result_perm {old' : Table} (h : old.Perm old') : (M.result old src).Perm (M.result old' src) := by
  unfold result unmatched
  refine (h.flatMap_right _).append (.of_eq ?_)
  rw [List.filter_congr fun b _ => h.all_eq]

/-! ### Which rows -/

theorem fate_free {a : Row} (h : src.filter (M.on a) = []) (h0 : (M.target a).1 = 0) (hw : M.writes 0 = false) : M.fate src a = [a] := by
  simp [fate, acts, written, h, h0, hw]

theorem fate_one {a b : Row} (h : src.filter (M.on a) = [b]) (h1 : (M.both a b).1 ≠ 0) (hw : M.writes (M.both a b).1 = true) :
    M.fate src a = [(M.both a b).2] := by
  simp [fate, acts, written, h, h1, hw]

/-- No clause applies: the row stays. -/
theorem fate_idle {a : Row} (h : ∀ x ∈ M.acts src a, x.1 = 0) (hw : M.writes 0 = false) : M.fate src a = [a] := by
  have h1 : (M.acts src a).all (fun x => x.1 == 0) = true := List.all_eq_true.2 fun x hx => by simp [h x hx]
  have h2 : (M.acts src a).filter (fun x => M.writes x.1) = [] := List.filter_eq_nil_iff.2 fun x hx => by simp [h x hx, hw]
  simp [fate, h1, written, h2]

/-- The rows of a table with updates: what is not matched stays, what is matched becomes the source row. -/
private theorem updates_perm
    (hb : ∀ a ∈ old, ∀ b ∈ src, M.on a b = true → M.both a b = (1, sel b)) (ht : ∀ a ∈ old, (M.target a).1 = 0)
    (w0 : M.writes 0 = false) (w1 : M.writes 1 = true)
    (one : ∀ a ∈ old, (src.filter (M.on a)).length ≤ 1)
    (once : old.Pairwise fun a a' => ∀ b ∈ src, ¬ (M.on a b = true ∧ M.on a' b = true)) :
    (old.flatMap (M.fate src)).Perm ((old.filter fun a => !src.any (M.on a)) ++ (src.filter fun b => old.any fun a => M.on a b).map sel) := by
  have key : ∀ a ∈ old, M.fate src a = (if !src.any (M.on a) then [a] else []) ++ (src.filter (M.on a)).map sel := by
    intro a ha
    match e : src.filter (M.on a), one a ha with
    | [], _ =>
      have : src.any (M.on a) = false := by
        refine Bool.eq_false_iff.2 fun h => ?_
        obtain ⟨b, hb, h⟩ := List.any_eq_true.1 h
        have : b ∈ src.filter (M.on a) := List.mem_filter.2 ⟨hb, h⟩
        rw [e] at this; cases this
      rw [fate_free e (ht a ha) w0, this]; rfl
    | [b], _ =>
      have hm : b ∈ src.filter (M.on a) := by rw [e]; exact List.mem_singleton.2 rfl
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hm
      have : src.any (M.on a) = true := List.any_eq_true.2 ⟨b, h1, h2⟩
      rw [fate_one e (by rw [hb a ha b h1 h2]; exact Int.one_ne_zero) (by rw [hb a ha b h1 h2]; exact w1), hb a ha b h1 h2, this]; rfl
    | _ :: _ :: _, h => exact absurd h (by simp)
  have e : old.flatMap (M.fate src) =
      old.flatMap fun a => (if !src.any (M.on a) then [a] else []) ++ (src.filter (M.on a)).map sel := by
    simp only [List.flatMap_def]; rw [List.map_congr_left key]
  rw [e]
  refine (flatMap_append_perm _ _ old).trans ?_
  rw [flatMap_if (fun a => !src.any (M.on a)) (fun a => a) old, List.map_id']
  refine .append_left _ ?_
  rw [← List.map_flatMap]
  exact (flatMap_filter_perm once).map sel

/-- 題名: 更新と追加の MERGE の後のテーブルは、対応の無い行と、ソースのすべての行からなる -/
theorem upsert_rows
    (hb : ∀ a ∈ old, ∀ b ∈ src, M.on a b = true → M.both a b = (1, sel b)) (ht : ∀ a ∈ old, (M.target a).1 = 0)
    (hs : ∀ b ∈ src, M.source b = (2, sel b)) (w0 : M.writes 0 = false) (w1 : M.writes 1 = true) (w2 : M.writes 2 = true)
    (one : ∀ a ∈ old, (src.filter (M.on a)).length ≤ 1)
    (once : old.Pairwise fun a a' => ∀ b ∈ src, ¬ (M.on a b = true ∧ M.on a' b = true)) :
    (M.result old src).Perm ((old.filter fun a => !src.any (M.on a)) ++ src.map sel) := by
  unfold result
  refine ((updates_perm hb ht w0 w1 one once).append_right _).trans ?_
  rw [List.append_assoc, flatMap_one (g := sel) fun b hb' => by simp [born, written, hs b (List.mem_filter.1 hb').1, w2], ← List.map_append]
  refine .append_left _ (.map _ ?_)
  refine .trans (.append_left _ (.of_eq ?_)) (List.filter_append_perm (fun b => old.any fun a => M.on a b) src)
  exact List.filter_congr fun b _ => by rw [List.not_any_eq_all_not]

/-- 題名: 追加だけの MERGE は、テーブルの行をどれも変えず、対応の無いソースの行を足す -/
theorem insertOnly_rows
    (hb : ∀ a ∈ old, ∀ b ∈ src, (M.both a b).1 = 0) (ht : ∀ a ∈ old, (M.target a).1 = 0)
    (hs : ∀ b ∈ src, M.source b = (1, sel b)) (w0 : M.writes 0 = false) (w1 : M.writes 1 = true) :
    M.result old src = old ++ (M.unmatched old src).map sel := by
  unfold result
  rw [flatMap_one (g := fun a => a) (l := old), List.map_id',
    flatMap_one (g := sel) fun b hb' => by simp [born, written, hs b (List.mem_filter.1 hb').1, w1]]
  intro a ha
  refine fate_idle (fun x hx => ?_) w0
  unfold acts at hx
  split at hx
  · rw [List.mem_singleton.1 hx]; exact ht a ha
  · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hx
    exact hb a ha b (List.mem_filter.1 hb').1

/-- 題名: 更新だけの MERGE は、対応のある行だけを書き直し、対応の無いソースの行を使わない -/
theorem updateOnly_rows
    (hb : ∀ a ∈ old, ∀ b ∈ src, M.on a b = true → M.both a b = (1, sel b)) (ht : ∀ a ∈ old, (M.target a).1 = 0)
    (hs : ∀ b ∈ src, (M.source b).1 = 0) (w0 : M.writes 0 = false) (w1 : M.writes 1 = true)
    (one : ∀ a ∈ old, (src.filter (M.on a)).length ≤ 1)
    (once : old.Pairwise fun a a' => ∀ b ∈ src, ¬ (M.on a b = true ∧ M.on a' b = true)) :
    (M.result old src).Perm ((old.filter fun a => !src.any (M.on a)) ++ (src.filter fun b => old.any fun a => M.on a b).map sel) := by
  unfold result
  rw [List.flatMap_eq_nil_iff (l := M.unmatched old src).2 fun b hb' => by simp [born, written, hs b (List.mem_filter.1 hb').1, w0], List.append_nil]
  exact updates_perm hb ht w0 w1 one once

/-- 題名: ソースのどの行とも対応させない MERGE は、条件に合う行を除き、ソースの行をすべて足す

`gone` is the condition of the DELETE; the rows of the source need not belong to the part that is removed. Without a DELETE it is never true,
and the rows of the source are added.

変数:
* `stay`、`go` — 残る行にはどの句も当てはまらず、除く行には、行を書かない句（DELETE）が当てはまること -/
theorem overwrite_rows {gone : Row → Bool}
    (hon : ∀ a ∈ old, ∀ b ∈ src, M.on a b = false) (stay : ∀ a ∈ old, gone a = false → (M.target a).1 = 0)
    (go : ∀ a ∈ old, gone a = true → (M.target a).1 ≠ 0 ∧ M.writes (M.target a).1 = false)
    (hs : ∀ b ∈ src, M.writes (M.source b).1 = true ∧ (M.source b).2 = sel b) (w0 : M.writes 0 = false) :
    M.result old src = (old.filter fun a => !gone a) ++ src.map sel := by
  have free : ∀ a ∈ old, src.filter (M.on a) = [] := fun a ha => List.filter_eq_nil_iff.2 fun b hb => by simp [hon a ha b hb]
  unfold result
  have e : M.unmatched old src = src := List.filter_eq_self.2 fun b hb => List.all_eq_true.2 fun a ha => by simp [hon a ha b hb]
  rw [e, flatMap_one (l := src) (g := sel) fun b hb' => by simp [born, written, (hs b hb').1, (hs b hb').2]]
  congr 1
  have key : ∀ a ∈ old, M.fate src a = if !gone a then [a] else [] := fun a ha => by
    cases hg : gone a
    · exact fate_free (free a ha) (stay a ha hg) w0
    · simp [fate, acts, written, free a ha, go a ha hg]
  simp only [List.flatMap_def]
  rw [List.map_congr_left key, ← List.flatMap_def, flatMap_if (fun a => !gone a) (fun a => a), List.map_id']

/-! ### Keys, for all forms at once -/

/-- 題名: テーブルとソースのそれぞれでキーが重複せず、キーの同じ行が ON で対応するなら、MERGE の後もキーは重複しない

`k` is the key of a row of the table, `k'` that of a row of the source; `β` is anything (one column, several).

変数:
* `hf` — テーブルの行は、MERGE の後に高々 1 行になり、キーは変わらない
* `hb` — ソースの行 1 つから足す行は高々 1 つで、キーはソースの行のキーである
* `hd` — キーの同じ、テーブルの行とソースの行は、ON で対応するか、テーブルの行のほうが残らない。ON に条件を足すと、ここが成り立たなくなりうる -/
theorem result_keyed {β : Type} {k k' : Row → β} (ho : (old.map k).Nodup) (hs : (src.map k').Nodup)
    (hf : ∀ a ∈ old, ((M.fate src a).map k).Sublist [k a]) (hb : ∀ b ∈ src, ((M.born b).map k).Sublist [k' b])
    (hd : ∀ a ∈ old, ∀ b ∈ src, k a = k' b → M.on a b = true ∨ M.fate src a = []) :
    ((M.result old src).map k).Nodup := by
  unfold result
  rw [List.map_append]
  have h2 : (((M.unmatched old src).flatMap M.born).map k).Sublist ((M.unmatched old src).map k') :=
    flatMap_keys_sublist fun b hb' => hb b (List.mem_filter.1 hb').1
  refine List.nodup_append.2 ⟨(flatMap_keys_sublist hf).nodup ho, h2.nodup ((List.filter_sublist.map k').nodup hs), ?_⟩
  rintro x hx y hy rfl
  obtain ⟨b, hb', e⟩ := List.mem_map.1 (h2.subset hy)
  obtain ⟨hb1, hb2⟩ := List.mem_filter.1 hb'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  obtain ⟨a, ha, hr⟩ := List.mem_flatMap.1 hr
  have h1 := List.mem_singleton.1 ((hf a ha).subset (List.mem_map_of_mem hr))
  rcases hd a ha b hb1 (h1.symm.trans e.symm) with h | h
  · have := List.all_eq_true.1 hb2 a ha; simp [h] at this
  · rw [h] at hr; cases hr

/-- A property of single rows. -/
theorem result_forall {P : Row → Prop} (h1 : ∀ a ∈ old, ∀ r ∈ M.fate src a, P r) (h2 : ∀ b ∈ src, ∀ r ∈ M.born b, P r) :
    ∀ r ∈ M.result old src, P r := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨a, ha, hr⟩ := List.mem_flatMap.1 hr; exact h1 a ha r hr
  · obtain ⟨b, hb, hr⟩ := List.mem_flatMap.1 hr; exact h2 b (List.mem_filter.1 hb).1 r hr

/-- 題名: ソースのキーが重複せず、ON がキーの同じ行だけを対応させるなら、テーブルの 1 行に対応するソースの行は高々 1 つである -/
theorem one_of_key {β : Type} {k k' : Row → β} (hs : (src.map k').Nodup)
    (hon : ∀ a ∈ old, ∀ b ∈ src, M.on a b = true → k a = k' b) : ∀ a ∈ old, (src.filter (M.on a)).length ≤ 1 := by
  intro a ha
  have h : ((src.filter (M.on a)).map k').Nodup := (List.filter_sublist.map k').nodup hs
  match e : src.filter (M.on a) with
  | [] | [_] => simp
  | b :: b' :: _ =>
    have hm : ∀ x ∈ src.filter (M.on a), k a = k' x := fun x hx => hon a ha x (List.mem_filter.1 hx).1 (List.mem_filter.1 hx).2
    rw [e] at h hm
    have h1 := hm b List.mem_cons_self
    have h2 := hm b' (List.mem_cons_of_mem _ List.mem_cons_self)
    simp [← h1, ← h2] at h

/-- 題名: テーブルのキーが重複せず、ON がキーの同じ行だけを対応させるなら、ソースの 1 行がテーブルの 2 行に対応することは無い -/
theorem once_of_key {β : Type} {k k' : Row → β} (ho : (old.map k).Nodup)
    (hon : ∀ a ∈ old, ∀ b ∈ src, M.on a b = true → k a = k' b) :
    old.Pairwise fun a a' => ∀ b ∈ src, ¬ (M.on a b = true ∧ M.on a' b = true) :=
  (List.pairwise_map.1 ho).imp_of_mem fun ha ha' hne b hb h => hne ((hon _ ha b hb h.1).trans (hon _ ha' b hb h.2).symm)

end Rules

/-- 題名: 一部の行の入れ替えで、キーが重複しないことが保たれるのは、残る行と足す行のキーが重ならないときである

An append is the case in which nothing is removed. -/
theorem overwrite_keyed {β : Type} {k : Row → β} {gone : Row → Bool} {old new : List Row} (ho : (old.map k).Nodup) (hn : (new.map k).Nodup)
    (part : ∀ a ∈ old, ∀ b ∈ new, k a = k b → gone a = true) : (((old.filter fun a => !gone a) ++ new).map k).Nodup := by
  rw [List.map_append]
  refine List.nodup_append.2 ⟨(List.filter_sublist.map k).nodup ho, hn, ?_⟩
  rintro x hx y hy rfl
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  obtain ⟨b, hb, e⟩ := List.mem_map.1 hy
  have h := (List.mem_filter.1 ha).2
  rw [part a (List.mem_filter.1 ha).1 b hb e.symm] at h
  cases h

end Merge

end Flowtract.GoogleSql.Core
