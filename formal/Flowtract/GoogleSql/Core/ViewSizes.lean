import Flowtract.GoogleSql.Core.PathTypes

/-!
# Flowtract.GoogleSql.Core.ViewSizes — the sizes a pipeline measures, with every view looked at once

`Stages.sizes` looks through every query with the views in place. Which kinds of sizes a plan measures is known from the
query itself and the kinds of the views it reads (`Rel.sizes_plan`); placing the conditions changes nothing (`Rel.push_sizes`).
`Stages.sizesBy` finds them so, and gives the same list.
-/

namespace Flowtract.GoogleSql.Core

/-! ## Placing the conditions -/

theorem Expr.mem_sizesAll {k : SizeKind} : ∀ {es : List Expr}, k ∈ Expr.sizesAll es ↔ ∃ e ∈ es, k ∈ e.sizes
  | [] => by simp [Expr.sizesAll]
  | e :: es => by simp only [Expr.sizesAll, List.mem_append, Expr.mem_sizesAll (es := es), List.mem_cons, exists_eq_or_imp]

mutual
theorem Expr.conjs_sizes {k : SizeKind} : ∀ e : Expr, k ∈ Expr.sizesAll e.conjs ↔ k ∈ e.sizes
  | .conn false es => by unfold Expr.conjs; simp only [Expr.sizes]; exact Expr.conjsAll_sizes es
  | .conn true es => by simp [Expr.conjs, Expr.sizesAll]
  | .lit t v => by unfold Expr.conjs; split <;> simp_all [Expr.sizesAll, Expr.sizes]
  | .col _ | .outer _ | .call .. | .safe .. | .ite .. | .ifNull .. => by simp [Expr.conjs, Expr.sizesAll]
theorem Expr.conjsAll_sizes {k : SizeKind} : ∀ es : List Expr, k ∈ Expr.sizesAll (Expr.conjsAll es) ↔ k ∈ Expr.sizesAll es
  | [] => Iff.rfl
  | e :: es => by
    simp only [Expr.conjsAll, Expr.sizesAll_append, List.mem_append, Expr.sizesAll]
    rw [Expr.conjs_sizes e, Expr.conjsAll_sizes es]
end

mutual
theorem Expr.drop_sizes (n : Nat) : ∀ e : Expr, (e.drop n).sizes = e.sizes
  | .col _ | .outer _ | .lit _ _ => rfl
  | .call _ as | .safe _ as | .conn _ as => by simp only [Expr.drop, Expr.sizes, Expr.dropList_sizes n as]
  | .ite c a b => by simp only [Expr.drop, Expr.sizes, Expr.drop_sizes n c, Expr.drop_sizes n a, Expr.drop_sizes n b]
  | .ifNull a b => by simp only [Expr.drop, Expr.sizes, Expr.drop_sizes n a, Expr.drop_sizes n b]
theorem Expr.dropList_sizes (n : Nat) : ∀ es : List Expr, Expr.sizesAll (Expr.dropList n es) = Expr.sizesAll es
  | [] => rfl
  | e :: es => by simp only [Expr.dropList, Expr.sizesAll, Expr.drop_sizes n e, Expr.dropList_sizes n es]
end

theorem on_sizes {k : SizeKind} (wl : Nat) (cs : List Expr) :
    (k ∈ Expr.sizesAll (onLeft wl cs) ∨ k ∈ Expr.sizesAll (onRight wl cs) ∨ k ∈ Expr.sizesAll (onBoth wl cs)) ↔ k ∈ Expr.sizesAll cs := by
  simp only [Expr.mem_sizesAll, onLeft, onRight, onBoth, List.mem_map, List.mem_filter]
  constructor
  · rintro (⟨e, ⟨h, -⟩, hk⟩ | ⟨_, ⟨e, ⟨h, -⟩, rfl⟩, hk⟩ | ⟨e, ⟨h, -⟩, hk⟩)
    · exact ⟨e, h, hk⟩
    · exact ⟨e, h, Expr.drop_sizes wl e ▸ hk⟩
    · exact ⟨e, h, hk⟩
  · rintro ⟨e, h, hk⟩
    by_cases h1 : e.colsAll (· < wl) = true
    · exact .inl ⟨e, ⟨h, h1⟩, hk⟩
    · by_cases h2 : e.colsAll (wl ≤ ·) = true
      · exact .inr (.inl ⟨_, ⟨e, ⟨h, by simp only [h1, h2]; rfl⟩, rfl⟩, (Expr.drop_sizes wl e).symm ▸ hk⟩)
      · exact .inr (.inr ⟨e, ⟨h, by simp only [h1, h2]; rfl⟩, hk⟩)

theorem Rel.where_sizes {k : SizeKind} (cs : List Expr) (q : Rel) : k ∈ (Rel.where cs q).sizes ↔ k ∈ q.sizes ∨ k ∈ Expr.sizesAll cs := by
  cases cs with
  | nil => simp [Rel.where, Expr.sizesAll]
  | cons c cs => simp only [Rel.where, Rel.sizes, Expr.sizes, List.mem_append]

/-- 題名: 条件を下の場所に置いても、計画が測る大きさの種類は変わらない -/
theorem Rel.push_sizes {k : SizeKind} : ∀ (q : Rel) (cs : List Expr), k ∈ (q.push cs).sizes ↔ k ∈ q.sizes ∨ k ∈ Expr.sizesAll cs
  | .filter p q, cs => by
    simp only [Rel.push, Rel.push_sizes q, Rel.sizes, Expr.sizesAll_append, List.mem_append, Expr.conjs_sizes, or_assoc]
  | .join .inner wl wr on l r, cs => by
    have h := on_sizes (k := k) wl (on.conjs ++ cs)
    simp only [Rel.push, Rel.sizes, List.mem_append, Rel.push_sizes l, Rel.push_sizes r, Expr.sizes]
    rw [Expr.sizesAll_append, List.mem_append, Expr.conjs_sizes] at h
    constructor
    · rintro (((h1 | h1) | (h1 | h1)) | h1)
      · exact .inl (.inl (.inl h1))
      · exact (h.1 (.inl h1)).elim (fun h => .inl (.inr h)) .inr
      · exact .inl (.inl (.inr h1))
      · exact (h.1 (.inr (.inl h1))).elim (fun h => .inl (.inr h)) .inr
      · exact (h.1 (.inr (.inr h1))).elim (fun h => .inl (.inr h)) .inr
    · intro h1
      have h2 : (k ∈ l.sizes ∨ k ∈ r.sizes) ∨ (k ∈ on.sizes ∨ k ∈ Expr.sizesAll cs) := by
        rcases h1 with (h1 | h1) | h1
        · exact .inl h1
        · exact .inr (.inl h1)
        · exact .inr (.inr h1)
      rcases h2 with (h2 | h2) | h2
      · exact .inl (.inl (.inl h2))
      · exact .inl (.inr (.inl h2))
      · rcases h.2 h2 with h3 | h3 | h3
        · exact .inl (.inl (.inr h3))
        · exact .inl (.inr (.inr h3))
        · exact .inr h3
  | .join .left wl wr on l r, cs | .join .full wl wr on l r, cs | .union l r, cs | .recur _ l r, cs => by
    simp only [Rel.push, Rel.where_sizes, Rel.sizes, List.mem_append, Rel.push_sizes l, Rel.push_sizes r, Expr.sizesAll, List.not_mem_nil, or_false]
  | .scan _, cs | .values .., cs => by simp only [Rel.push, Rel.where_sizes]
  | .project _ q, cs | .agg _ _ q, cs | .window _ _ _ _ q, cs | .unnest _ _ q, cs | .distinct q, cs | .limit _ _ q, cs
  | .call _ _ _ q, cs | .rowwise _ _ _ _ q, cs | .table _ _ q, cs => by
    simp only [Rel.push, Rel.where_sizes, Rel.sizes, List.mem_append, Rel.push_sizes q, Expr.sizesAll, List.not_mem_nil, or_false]
  | .apply _ _ sub q, cs => by
    simp only [Rel.push, Rel.where_sizes, Rel.sizes, List.mem_append, Rel.push_sizes q, Rel.push_sizes sub, Expr.sizesAll, List.not_mem_nil, or_false]

/-! ## Views in place -/

/-- 意味: ビューごとの、測る大きさの種類。ビューが読むビューのものも含む。新しいものが先。 -/
abbrev ViewKinds := List (String × List SizeKind)

/-- 意味: `ks` が、ビュー `vs` の測る大きさの種類であること。 -/
def Views.Measure (vs : Views) (ks : ViewKinds) : Prop :=
  ∀ n k, (∃ p, vs.lookup n = some p ∧ k ∈ p.sizes) ↔ k ∈ (ks.lookup n).getD []

/-- 意味: 問い合わせが、読むビューも含めて測る大きさの種類。 -/
def Rel.kinds (ks : ViewKinds) (q : Rel) : List SizeKind := SizeKind.among (q.sizes ++ q.tables.flatMap fun n => (ks.lookup n).getD [])

section
variable {vs : Views} {ks : ViewKinds} {k : SizeKind}

theorem Rel.sizes_inline : ∀ (q : Rel) (v : String → Option Rel), k ∈ (q.inline v).sizes ↔ k ∈ q.sizes ∨ ∃ n ∈ q.tables, ∃ p, v n = some p ∧ k ∈ p.sizes
  | .scan n, v => by
    show k ∈ ((v n).getD (.scan n)).sizes ↔ _
    cases h : v n <;> simp [Rel.sizes, Rel.tables, h]
  | .values .., _ => by simp [Rel.inline, Rel.sizes, Rel.tables]
  | .filter _ q, v | .project _ q, v | .agg _ _ q, v | .window _ _ _ _ q, v | .unnest _ _ q, v | .distinct q, v | .limit _ _ q, v
  | .call _ _ _ q, v | .rowwise _ _ _ _ q, v | .table _ _ q, v => by
    simp only [Rel.inline, Rel.sizes, Rel.tables, List.mem_append, Rel.sizes_inline q, or_assoc, or_comm, or_left_comm]
  | .join _ _ _ _ l r, v | .union l r, v | .apply _ _ l r, v => by
    simp only [Rel.inline, Rel.sizes, Rel.tables, List.mem_append, Rel.sizes_inline l, Rel.sizes_inline r, or_and_right, exists_or]
    simp only [or_assoc, or_comm, or_left_comm]
  | .recur _ l r, v => by
    have hr : (∃ n ∈ r.tables, ∃ p, (if n = workName then none else v n) = some p ∧ k ∈ p.sizes) ↔
        ∃ n ∈ r.tables.filter fun n => decide (n ≠ workName), ∃ p, v n = some p ∧ k ∈ p.sizes := by
      constructor
      · rintro ⟨n, hn, p, hp, hk⟩
        by_cases he : n = workName
        · simp [he] at hp
        · exact ⟨n, List.mem_filter.2 ⟨hn, by simpa using he⟩, p, by simpa only [he, ↓reduceIte] using hp, hk⟩
      · rintro ⟨n, hn, p, hp, hk⟩
        obtain ⟨hn, he⟩ := List.mem_filter.1 hn
        have he : n ≠ workName := of_decide_eq_true he
        exact ⟨n, hn, p, by simpa only [he, ↓reduceIte] using hp, hk⟩
    simp only [Rel.inline, Rel.sizes, Rel.tables, List.mem_append, Rel.sizes_inline l, Rel.sizes_inline r, hr, or_and_right, exists_or]
    simp only [or_assoc, or_left_comm]

/-- 題名: ビューをその場所に置いた計画が測る大きさの種類は、問い合わせ自身のものと、読むビューのものである -/
theorem Rel.sizes_plan (q : Rel) : k ∈ (vs.plan q).sizes ↔ k ∈ q.sizes ∨ ∃ n ∈ q.tables, ∃ p, vs.lookup n = some p ∧ k ∈ p.sizes :=
  Rel.sizes_inline q _

theorem Rel.mem_kinds (h : vs.Measure ks) (q : Rel) : k ∈ q.kinds ks ↔ k ∈ (vs.plan q).sizes := by
  unfold Rel.kinds
  rw [SizeKind.mem_among, List.mem_append, List.mem_flatMap, Rel.sizes_plan]
  exact or_congr_right (exists_congr fun n => and_congr_right fun _ => (h n k).symm)

theorem Views.Measure.nil : Views.Measure [] [] := fun _ _ => by simp

theorem Views.Measure.cons (h : vs.Measure ks) (n : String) (q : Rel) : Views.Measure ((n, vs.plan q) :: vs) ((n, q.kinds ks) :: ks) := by
  intro m k
  simp only [List.lookup_cons]
  split
  · simp [Rel.mem_kinds h]
  · exact h m k

theorem Rel.placed_kinds (h : vs.Measure ks) (q : Rel) : k ∈ ((vs.plan q).push []).sizes ↔ k ∈ q.kinds ks := by
  rw [Rel.push_sizes, Rel.mem_kinds h]; simp [Expr.sizesAll]

end

namespace Stages

/-- `segmentSizes`, from the kinds of the views. -/
def segmentKinds (ks : ViewKinds) (s : Segment) : List SizeKind := SizeKind.among (s.flatMap fun x => x.2.rel.kinds ks)

theorem mem_segmentKinds {vs : Views} {ks : ViewKinds} (h : vs.Measure ks) (s : Segment) (k : SizeKind) :
    k ∈ segmentKinds ks s ↔ k ∈ segmentSizes vs s := by
  unfold segmentKinds segmentSizes
  rw [SizeKind.mem_among, List.mem_flatMap, List.mem_flatMap]
  exact exists_congr fun x => and_congr_right fun _ => (Rel.placed_kinds h _).symm

/-- 意味: 書き込みを行うノードごとの、測る大きさの種類。ビューの中の処理は、それを読むノードのものになる。どの場合の処理も数える。 -/
def nodeKinds : ViewKinds → Stages → List (String × List SizeKind)
  | _, [] => []
  | ks, (n, .view q _) :: rest => nodeKinds ((n, q.kinds ks) :: ks) rest
  | ks, (n, .result q _) :: rest => (n, q.kinds ks) :: nodeKinds ks rest
  | ks, (n, .cached q _) :: rest => (n, q.kinds ks) :: nodeKinds ((n, q.kinds ks) :: ks) rest
  | ks, (n, .script s _) :: rest => (n, segmentKinds ks s) :: nodeKinds ks rest
  | ks, (n, .update u) :: rest => (n, segmentKinds ks (u.create ++ u.update ++ u.refresh.getD [])) :: nodeKinds ks rest

theorem mem_nodeKinds {k : SizeKind} : ∀ (es : Stages) {vs : Views} {ks : ViewKinds}, vs.Measure ks →
    (k ∈ (nodeKinds ks es).flatMap (·.2) ↔ k ∈ sizes.go vs es)
  | [], _, _, _ => Iff.rfl
  | (n, .view q _) :: rest, _, _, h => mem_nodeKinds rest (h.cons n q)
  | (n, .result q _) :: rest, _, _, h => by
    simp only [nodeKinds, List.flatMap_cons, List.mem_append, sizes.go, mem_nodeKinds rest h, Rel.placed_kinds h]
  | (n, .cached q _) :: rest, _, _, h => by
    simp only [nodeKinds, List.flatMap_cons, List.mem_append, sizes.go, mem_nodeKinds rest (h.cons n q), Rel.placed_kinds h]
  | (n, .script s _) :: rest, _, _, h | (n, .update _) :: rest, _, _, h => by
    simp only [nodeKinds, List.flatMap_cons, List.mem_append, sizes.go, mem_nodeKinds rest h, mem_segmentKinds h]

/-- 意味: ビューだけからなるパイプラインの、ビューごとの測る大きさの種類。 -/
def viewKinds : ViewKinds → Stages → ViewKinds
  | ks, [] => ks
  | ks, (n, .view q _) :: rest | ks, (n, .cached q _) :: rest => viewKinds ((n, q.kinds ks) :: ks) rest
  | ks, _ :: rest => viewKinds ks rest

private theorem views_tables (vs : Views) (rest : Closure) : ∀ s : Segment, Closure.views vs (s.closure ++ rest) = Closure.views vs rest
  | [] => rfl
  | _ :: s => views_tables vs rest s

theorem viewKinds_measure (p : String → Branch) : ∀ (es : Stages) {vs : Views} {ks : ViewKinds}, vs.Measure ks →
    (Closure.views vs (es.closure p)).Measure (viewKinds ks es)
  | [], _, _, h => h
  | (n, .view q _) :: rest, _, _, h | (n, .cached q _) :: rest, _, _, h => viewKinds_measure p rest (h.cons n q)
  | (n, .result q _) :: rest, _, _, h => viewKinds_measure p rest h
  | (n, .script s _) :: rest, vs, _, h => by
    rw [closure_cons]
    show (Closure.views vs (s.closure ++ closure rest p)).Measure _
    rw [views_tables]; exact viewKinds_measure p rest h
  | (n, .update u) :: rest, vs, _, h => by
    rw [closure_cons]
    show (Closure.views vs ((u.segment (p n)).closure ++ closure rest p)).Measure _
    rw [views_tables]; exact viewKinds_measure p rest h

private theorem go_const (p : String → Branch) {k : SizeKind} : ∀ (es : Stages) {vs : Views}, es.states = [] →
    (k ∈ Closure.sizes.go vs (es.closure p) ↔ k ∈ sizes.go vs es)
  | [], _, _ => Iff.rfl
  | (n, x) :: rest, vs, h => by
    have hr : states rest = [] := List.eq_nil_iff_forall_not_mem.2 fun y hy => by
      have := mem_states.2 (List.mem_cons_of_mem (n, x) (mem_states.1 hy)); simp [h] at this
    rw [closure_cons]
    cases x with
    | view q cols => exact go_const p rest hr
    | result q cols | cached q cols =>
      simp only [Stage.closure, List.cons_append, List.nil_append, Closure.sizes.go, sizes.go, List.mem_append, go_const p rest hr]
    | script s outs => simp only [Stage.closure, segment_go, sizes.go, List.mem_append, go_const p rest hr]
    | update u => exact absurd (mem_states.2 (List.mem_cons_self (a := (n, Stage.update u)) (l := rest))) (by simp [h])

/-- 意味: `Stages.sizes` と同じ一覧。どのビューも 1 回だけ調べる。 -/
def sizesBy (es : Stages) (target : String) : List SizeKind :=
  if es.states = [] ∧ (es.closure fun _ => ⟨true, false⟩).all (·.2.isView) = true then SizeKind.among (((viewKinds [] es).lookup target).getD [])
  else SizeKind.among ((nodeKinds [] es).flatMap (·.2))

/-- 題名: どのビューも 1 回だけ調べて得た種類の一覧は、定義どおりの一覧と同じである

**The kinds found by looking at every view once are those of the definition.** -/
theorem sizes_eq_by (es : Stages) (target : String) : es.sizes target = es.sizesBy target := by
  unfold sizes sizesBy
  by_cases hs : es.states = []
  · simp only [hs, true_and, ↓reduceIte, Closure.sizes]
    split
    · have hm := viewKinds_measure (fun _ => ⟨true, false⟩) es .nil target
      split
      · rename_i q hq
        refine SizeKind.among_congr fun k => ?_
        rw [Rel.push_sizes, ← hm k, hq]; simp [Expr.sizesAll]
      · rename_i hq
        refine (show ([] : List SizeKind) = SizeKind.among [] from rfl).trans (SizeKind.among_congr fun k => ?_)
        rw [← hm k, hq]; simp
    · exact SizeKind.among_congr fun k => (go_const _ es hs).trans (mem_nodeKinds es .nil).symm
  · simp only [hs, false_and, ↓reduceIte]
    exact SizeKind.among_congr fun k => (mem_nodeKinds es .nil).symm

/-- 題名: 実行するときの、測りうる大きさの種類の一覧は、どのビューも 1 回だけ調べて得たものである -/
@[csimp] theorem sizes_run : @sizes = @sizesBy := by funext es target; exact sizes_eq_by es target

end Stages

end Flowtract.GoogleSql.Core
