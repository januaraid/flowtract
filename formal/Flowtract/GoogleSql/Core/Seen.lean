import Flowtract.GoogleSql.Core.Exact

/-!
# Flowtract.GoogleSql.Core.Seen — the columns that are read, and rows compared in these columns only

`Expr.sees`, `Rel.looks` — which columns an expression, and a subquery of the row outside it, read. Two rows that agree in these columns give the same value (`Expr.eval_sees`).
`mask` keeps of a row what stands in some columns; two tables whose masked rows are the same up to order cannot be told apart by what reads these columns only (`Perm.through`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 列の番号の集まり。 -/
abbrev Columns := Nat → Bool

/-- 意味: すべての列。 -/
def Columns.all : Columns := fun _ => true

mutual
/-- 意味: 式が、行の列 `i` を読むこと。 -/
def Expr.sees (i : Nat) : Expr → Bool
  | .col j => decide (j = i)
  | .outer _ | .lit _ _ => false
  | .call _ as | .safe _ as | .conn _ as => Expr.seesAny i as
  | .ite c a b => c.sees i || a.sees i || b.sees i
  | .ifNull a b => a.sees i || b.sees i
/-- 意味: 式のどれかが、行の列 `i` を読むこと。 -/
def Expr.seesAny (i : Nat) : List Expr → Bool
  | [] => false
  | e :: es => e.sees i || Expr.seesAny i es
end

theorem Expr.seesAny_mem {i : Nat} : ∀ {es : List Expr} {e : Expr}, e ∈ es → e.sees i = true → Expr.seesAny i es = true
  | _ :: _, _, hm, h => by
    simp only [Expr.seesAny, Bool.or_eq_true]
    rcases List.mem_cons.1 hm with rfl | hm
    · exact .inl h
    · exact .inr (Expr.seesAny_mem hm h)

theorem Expr.seesAny_iff {i : Nat} : ∀ {es : List Expr}, Expr.seesAny i es = true ↔ ∃ e ∈ es, e.sees i = true
  | [] => by simp [Expr.seesAny]
  | e :: es => by simp [Expr.seesAny, Expr.seesAny_iff (es := es)]

mutual
/-- **Rows that agree in the columns an expression reads give it one value.** `p`: of the row outside, all columns it may read. -/
theorem Expr.eval_sees {env : Env} {o o' c c' : Cells} {p : Columns} (ho : ∀ i, p i = true → o[i]? = o'[i]?) : ∀ {e : Expr}, e.outersAll p = true →
    (∀ i, e.sees i = true → c[i]? = c'[i]?) → e.eval env o c = e.eval env o' c'
  | .col j, _, h => by simp only [Expr.eval, cellAt, h j (by simp [Expr.sees])]
  | .outer j, hp, _ => by simp only [Expr.eval, cellAt, ho j hp]
  | .lit _ _, _, _ => by simp only [Expr.eval]
  | .call _ as, hp, h | .safe _ as, hp, h | .conn _ as, hp, h => by simp only [Expr.eval]; rw [Expr.evalList_sees ho (es := as) hp h]
  | .ite q a b, hp, h => by
    simp only [Expr.outersAll, Bool.and_eq_true] at hp
    simp only [Expr.sees, Bool.or_eq_true] at h
    simp only [Expr.eval]
    rw [Expr.eval_sees ho (e := q) hp.1.1 fun i hi => h i (.inl (.inl hi)), Expr.eval_sees ho (e := a) hp.1.2 fun i hi => h i (.inl (.inr hi)),
      Expr.eval_sees ho (e := b) hp.2 fun i hi => h i (.inr hi)]
  | .ifNull a b, hp, h => by
    simp only [Expr.outersAll, Bool.and_eq_true] at hp
    simp only [Expr.sees, Bool.or_eq_true] at h
    simp only [Expr.eval]
    rw [Expr.eval_sees ho (e := a) hp.1 fun i hi => h i (.inl hi), Expr.eval_sees ho (e := b) hp.2 fun i hi => h i (.inr hi)]
theorem Expr.evalList_sees {env : Env} {o o' c c' : Cells} {p : Columns} (ho : ∀ i, p i = true → o[i]? = o'[i]?) : ∀ {es : List Expr}, Expr.outersAllList p es = true →
    (∀ i, Expr.seesAny i es = true → c[i]? = c'[i]?) → Expr.evalList env o c es = Expr.evalList env o' c' es
  | [], _, _ => by simp only [Expr.evalList]
  | e :: es, hp, h => by
    simp only [Expr.outersAllList, Bool.and_eq_true] at hp
    simp only [Expr.seesAny, Bool.or_eq_true] at h
    simp only [Expr.evalList]
    rw [Expr.eval_sees ho (e := e) hp.1 fun i hi => h i (.inl hi), Expr.evalList_sees ho (es := es) hp.2 fun i hi => h i (.inr hi)]
end

/-! ## The columns of the row outside -/

/-- 意味: 問い合わせが、外側の行の列 `i` を読むこと。 -/
def Rel.looks (i : Nat) (q : Rel) : Bool := !q.outersAll fun j => decide (j ≠ i)

private theorem or_false {p : Prop} {a b : Bool} (h : (a && b) = false → p) : (a = false → p) ∧ (b = false → p) := by
  cases a <;> cases b <;> simp_all

mutual
private theorem Expr.outers_of {p : Columns} : ∀ {e : Expr}, (∀ i, (e.outersAll fun j => decide (j ≠ i)) = false → p i = true) → e.outersAll p = true
  | .outer j, h => h j (by simp [Expr.outersAll])
  | .col _, _ | .lit _ _, _ => rfl
  | .call _ as, h | .safe _ as, h | .conn _ as, h => Expr.outersList_of (es := as) h
  | .ite c a b, h => by
    simp only [Expr.outersAll] at h ⊢
    rw [Expr.outers_of fun i => (or_false (or_false (h i)).1).1, Expr.outers_of fun i => (or_false (or_false (h i)).1).2, Expr.outers_of fun i => (or_false (h i)).2]; rfl
  | .ifNull a b, h => by
    simp only [Expr.outersAll] at h ⊢
    rw [Expr.outers_of fun i => (or_false (h i)).1, Expr.outers_of fun i => (or_false (h i)).2]; rfl
private theorem Expr.outersList_of {p : Columns} : ∀ {es : List Expr}, (∀ i, (Expr.outersAllList (fun j => decide (j ≠ i)) es) = false → p i = true) →
    Expr.outersAllList p es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [Expr.outersAllList] at h ⊢
    rw [Expr.outers_of fun i => (or_false (h i)).1, Expr.outersList_of fun i => (or_false (h i)).2]; rfl
end

private theorem aggs_of {p : Columns} : ∀ {as : List AggCall}, (∀ i, (as.all (Expr.outersAllList (fun j => decide (j ≠ i)) ·.args)) = false → p i = true) →
    as.all (Expr.outersAllList p ·.args) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons] at h ⊢
    rw [Expr.outersList_of fun i => (or_false (h i)).1, aggs_of fun i => (or_false (h i)).2]; rfl

/-- 意味: 問い合わせが読む外側の列がどれも `p` に入っていれば、読む外側の列は、すべて `p` を満たす。 -/
theorem Rel.outers_of {p : Columns} : ∀ {q : Rel}, (∀ i, q.looks i = true → p i = true) → q.outersAll p = true := by
  have key : ∀ {q : Rel}, (∀ i, (q.outersAll fun j => decide (j ≠ i)) = false → p i = true) → q.outersAll p = true := by
    intro q
    induction q <;> intro h <;> simp only [Rel.outersAll] at h ⊢
    case filter ih => rw [Expr.outers_of fun i => (or_false (h i)).1, ih fun i => (or_false (h i)).2]; rfl
    case project ih => rw [Expr.outersList_of fun i => (or_false (h i)).1, ih fun i => (or_false (h i)).2]; rfl
    case join ih1 ih2 =>
      rw [Expr.outers_of fun i => (or_false (or_false (h i)).1).1, ih1 fun i => (or_false (or_false (h i)).1).2, ih2 fun i => (or_false (h i)).2]; rfl
    case union ih1 ih2 => rw [ih1 fun i => (or_false (h i)).1, ih2 fun i => (or_false (h i)).2]; rfl
    case recur ih1 ih2 => rw [ih1 fun i => (or_false (h i)).1, ih2 fun i => (or_false (h i)).2]; rfl
    case unnest ih => rw [Expr.outers_of fun i => (or_false (h i)).1, ih fun i => (or_false (h i)).2]; rfl
    case agg ih => rw [Expr.outersList_of fun i => (or_false (or_false (h i)).1).1, aggs_of fun i => (or_false (or_false (h i)).1).2, ih fun i => (or_false (h i)).2]; rfl
    case window ih =>
      rw [Expr.outersList_of fun i => (or_false (or_false (or_false (h i)).1).1).1, Expr.outersList_of fun i => (or_false (or_false (or_false (h i)).1).1).2,
        Expr.outersList_of fun i => (or_false (or_false (h i)).1).2, ih fun i => (or_false (h i)).2]; rfl
    case limit ih => rw [Expr.outersList_of fun i => (or_false (h i)).1, ih fun i => (or_false (h i)).2]; rfl
    case call ih => rw [Expr.outersList_of fun i => (or_false (h i)).1, ih fun i => (or_false (h i)).2]; rfl
    case distinct ih => exact ih h
    case apply ih1 ih2 => exact ih2 h
    case rowwise ih => exact ih h
    case table ih => exact ih h
  intro q h
  exact key fun i hi => h i (by simp only [Rel.looks, hi, Bool.not_false])

theorem Rel.outers_looks {q : Rel} : q.outersAll (fun i => q.looks i) = true := Rel.outers_of fun _ h => h

/-! ## Rows compared in some columns -/

/-- 意味: 行のうち、列 `R` にある値。ほかの列は、列があることだけを残す。まだ無い列のある行にも使う。 -/
def mask {α : Type} (R : Columns) (r : List α) : List (Option α) := r.zipIdx.map fun x => if R x.2 then some x.1 else none

theorem mask_get {α : Type} {R : Columns} {r : List α} {i : Nat} : (mask R r)[i]? = (r[i]?).map fun v => if R i then some v else none := by
  simp only [mask, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Nat.zero_add]; rfl

theorem mask_eq {α : Type} {R : Columns} {r r' : List α} : mask R r = mask R r' ↔ r.length = r'.length ∧ ∀ i, R i = true → r[i]? = r'[i]? := by
  constructor
  · intro h
    refine ⟨by simpa [mask] using congrArg List.length h, fun i hi => ?_⟩
    have := congrArg (·[i]?) h
    simp only [mask_get, hi, ↓reduceIte] at this
    exact Option.map_injective (fun _ _ h => Option.some.inj h) this
  · rintro ⟨hl, h⟩
    refine List.ext_getElem? fun i => ?_
    simp only [mask_get]
    by_cases hi : R i = true
    · rw [h i hi]
    · simp only [hi, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : i < r.length
      · rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem (hl ▸ hlt)]; rfl
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), List.getElem?_eq_none (hl ▸ Nat.le_of_not_lt hlt)]

theorem mask_mono {α : Type} {R R' : Columns} (h : ∀ i, R i = true → R' i = true) {r r' : List α} (e : mask R' r = mask R' r') : mask R r = mask R r' :=
  mask_eq.2 ⟨(mask_eq.1 e).1, fun i hi => (mask_eq.1 e).2 i (h i hi)⟩

theorem mask_append {α : Type} {R : Columns} {a a' b b' : List α} (h : mask R a = mask R a') (h' : mask (fun i => R (a.length + i)) b = mask (fun i => R (a.length + i)) b') :
    mask R (a ++ b) = mask R (a' ++ b') := by
  obtain ⟨h1, h2⟩ := mask_eq.1 h
  obtain ⟨h3, h4⟩ := mask_eq.1 h'
  refine mask_eq.2 ⟨by simp [h1, h3], fun i hi => ?_⟩
  by_cases hlt : i < a.length
  · rw [List.getElem?_append_left hlt, List.getElem?_append_left (h1 ▸ hlt), h2 i hi]
  · have hge := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge, List.getElem?_append_right (h1 ▸ hge), ← h1]
    exact h4 _ (by rw [Nat.add_sub_cancel' hge]; exact hi)

/-- Rows that agree in the columns an expression reads give it one value. -/
theorem Expr.eval_mask {env : Env} {o o' r r' : Row} {p R : Columns} (ho : ∀ i, p i = true → o.full[i]? = o'.full[i]?) {e : Expr} (hp : e.outersAll p = true)
    (hs : ∀ i, e.sees i = true → R i = true) (h : mask R r = mask R r') : e.eval env o.full r.full = e.eval env o'.full r'.full :=
  Expr.eval_sees ho hp fun i hi => by simp only [Row.full, List.getElem?_map, (mask_eq.1 h).2 i (hs i hi)]

theorem rowOf_mask {env : Env} {o o' r r' : Row} {p R : Columns} (ho : ∀ i, p i = true → o.full[i]? = o'.full[i]?) : ∀ {es : List Expr}, Expr.outersAllList p es = true →
    (∀ i, Expr.seesAny i es = true → R i = true) → mask R r = mask R r' → rowOf (exprsOf env o.full es) r = rowOf (exprsOf env o'.full es) r'
  | [], _, _, _ => rfl
  | e :: es, hp, hs, h => by
    simp only [Expr.outersAllList, Bool.and_eq_true] at hp
    simp only [Expr.seesAny, Bool.or_eq_true] at hs
    have h1 := Expr.eval_mask (env := env) ho hp.1 (fun i hi => hs i (.inl hi)) h
    have h2 := rowOf_mask (env := env) ho hp.2 (fun i hi => hs i (.inr hi)) h
    simp only [rowOf, exprsOf, List.map_cons] at h2 ⊢
    rw [h1, h2]

/-- 意味: `m` の値の同じものどうしから、同じ（順序のほかは同じ）並びを作るなら、`m` の値の並びが順序のほかは同じ 2 つの並びからは、順序のほかは同じ並びができる。 -/
theorem perm_through_flat {α α' β γ : Type} {m : α → β} {m' : α' → β} {f : α → List γ} {f' : α' → List γ} : ∀ {l : List α} {l' : List α'}, (l.map m).Perm (l'.map m') →
    (∀ a ∈ l, ∀ a' ∈ l', m a = m' a' → (f a).Perm (f' a')) → (l.flatMap f).Perm (l'.flatMap f')
  | [], l', h, _ => by
    have : l' = [] := List.map_eq_nil_iff.1 (List.nil_perm.1 h)
    subst this; exact .refl _
  | a :: l, l', h, hf => by
    obtain ⟨a', ha, e⟩ := List.mem_map.1 (h.mem_iff.1 (List.mem_map.2 ⟨a, List.mem_cons_self, rfl⟩))
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
    have mid : (s ++ a' :: t).Perm (a' :: (s ++ t)) := List.perm_middle
    have h1 : (l.map m).Perm ((s ++ t).map m') := by
      have := h.trans (mid.map m')
      simp only [List.map_cons, e] at this
      exact this.cons_inv
    have h2 := perm_through_flat h1 fun b hb b' hb' => hf b (List.mem_cons_of_mem _ hb) b' (mid.mem_iff.2 (List.mem_cons_of_mem _ hb'))
    refine .trans ?_ (mid.flatMap_right f').symm
    simp only [List.flatMap_cons]
    exact (hf a List.mem_cons_self a' ha e.symm).append h2

theorem perm_through {α α' β γ : Type} {m : α → β} {m' : α' → β} {f : α → γ} {f' : α' → γ} {l : List α} {l' : List α'} (h : (l.map m).Perm (l'.map m'))
    (hf : ∀ a ∈ l, ∀ a' ∈ l', m a = m' a' → f a = f' a') : (l.map f).Perm (l'.map f') := by
  have := perm_through_flat (f := fun a => [f a]) (f' := fun a => [f' a]) h fun a ha a' ha' e => by rw [hf a ha a' ha' e]
  rwa [← List.map_eq_flatMap, ← List.map_eq_flatMap] at this

theorem perm_through_filter {α α' β γ : Type} {m : α → β} {m' : α' → β} {p : α → Bool} {p' : α' → Bool} {f : α → γ} {f' : α' → γ} {l : List α} {l' : List α'}
    (h : (l.map m).Perm (l'.map m')) (hp : ∀ a ∈ l, ∀ a' ∈ l', m a = m' a' → p a = p' a') (hf : ∀ a ∈ l, ∀ a' ∈ l', m a = m' a' → f a = f' a') :
    ((l.filter p).map f).Perm ((l'.filter p').map f') := by
  have e : ∀ {δ : Type} {p : δ → Bool} {f : δ → γ} (l : List δ), (l.filter p).map f = l.flatMap fun a => if p a then [f a] else [] := fun {δ p f} l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.filter_cons, List.flatMap_cons, ← ih]; split <;> rfl
  rw [e, e]
  exact perm_through_flat h fun a ha a' ha' x => by rw [hp a ha a' ha' x, hf a ha a' ha' x]

theorem perm_through_all {α α' β : Type} {m : α → β} {m' : α' → β} {p : α → Bool} {p' : α' → Bool} {l : List α} {l' : List α'}
    (h : (l.map m).Perm (l'.map m')) (hp : ∀ a ∈ l, ∀ a' ∈ l', m a = m' a' → p a = p' a') : l.all p = l'.all p' := by
  have := (perm_through h hp).all_eq (f := id)
  simpa only [List.all_map, Function.id_comp] using this

theorem mask_all_inj {α : Type} {r r' : List α} (h : mask Columns.all r = mask Columns.all r') : r = r' :=
  List.ext_getElem? fun i => (mask_eq.1 h).2 i rfl

theorem perm_of_all {l l' : List Row} (h : (l.map (mask Columns.all)).Perm (l'.map (mask Columns.all))) : l.Perm l' := by
  simpa using perm_through (f := id) (f' := id) h fun _ _ _ _ e => mask_all_inj e

end Flowtract.GoogleSql.Core
