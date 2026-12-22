import GModel.Typing
import GModel.Lemmas

/-!
# P5. UNNEST: one row per item, and what happens to empty baskets

    SELECT b.basket_id, i.qty FROM raw.baskets b [LEFT JOIN | ,] UNNEST(b.items) i

`baskets(basket_id INT64, items ARRAY<STRUCT<sku STRING, qty INT64>>)`. Requirements: the
number of rows is the number of items (a basket without items counts one with the LEFT form),
and the LEFT form loses no basket. The comma form loses baskets without items.
-/

namespace Cases.Baskets

open GModel

def query (outer : Bool) : Rel :=
  .project [.col 0, .call (.field 1) [.col 2]] (.unnest (.col 1) outer (.table "baskets"))

def schema : List Ty := [.int64, .array (.struct [("sku", .string), ("qty", .int64)])]

def items (b : Row) : List Val := Den.elems (b.getD 1 .null)

def Post (baskets out : Table) : Prop :=
  out.length = (baskets.map fun b => max 1 (items b).length).sum ∧
    ∀ b ∈ baskets, ∃ r ∈ out, r[0]? = b[0]?

-- begin proof
theorem elem_type {t : Ty} : ∀ {xs : List Val}, Val.allType xs t = true → ∀ x ∈ xs, x.hasType t = true
  | [], _, _, h => by simp at h
  | y :: ys, h, x, hx => by
    simp only [Val.allType, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact elem_type h.2 x hx

theorem width {r : Row} (h : Val.hasTypes r schema = true) :
    ∃ a b, r = [a, b] ∧ ∀ x ∈ Den.elems b, x = .null ∨ ∃ s q, x = .struct [s, q] := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [schema, Val.hasTypes] at h
  refine ⟨a, b, rfl, fun x hx => ?_⟩
  cases b <;> simp [Den.elems] at hx
  have := elem_type (by simpa [Val.hasType] using h.2) x hx
  cases x <;> simp [Val.hasType] at this
  · exact .inl rfl
  · rename_i ys
    rcases ys with _ | ⟨s, _ | ⟨q, _ | _⟩⟩ <;> simp [Val.hasTypes] at this
    exact .inr ⟨s, q, rfl⟩

theorem verified (w : World) (db : Database) (baskets : Table) (hdb : db "baskets" = some baskets)
    (hs : ∀ r ∈ baskets, Val.hasTypes r schema = true) : Verified w (query true) db (Post baskets) := by
  refine Rel.verified (fun s t h => ?_) fun ch => ?_
  · rintro ⟨h1, h2⟩
    exact ⟨h.length_eq ▸ h1, fun b hb => (h2 b hb).imp fun r hr => ⟨h.mem_iff.1 hr.1, hr.2⟩⟩
  simp only [Rel.run, query, Rel.den, hdb, Den.project, Den.unnest, List.nil_append, Den.reach_leaf, List.append_eq_nil_iff,
    errsOnAll_nil, errsOn_nil]
  refine ⟨⟨fun r hr => ?_, fun f hf r hr => ?_⟩, ?_, fun b hb => ?_⟩
  · obtain ⟨a, b, rfl, -⟩ := width (hs r hr); rfl
  · have hr : r ∈ baskets.flatMap (Den.unnestRow (fun r => (Expr.col 1).den w r) true) := by
      rcases Den.mem_reach.1 hr with h | h | h
      · exact h
      · simp at h
      · -- a row without elements is in the result with NULL already
        simp only [List.flatMap_nil, List.nil_append] at h
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
        obtain ⟨hb, he⟩ := List.mem_filter.1 hb
        exact List.mem_flatMap.2 ⟨b, hb, by simp [Den.unnestRow, List.isEmpty_iff.1 he]⟩
    obtain ⟨b, hb, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨a, b, rfl, hx⟩ := width (hs b hb)
    have : ∃ x, r = [a, b, x] ∧ (x = .null ∨ ∃ s q, x = .struct [s, q]) := by
      simp only [Den.unnestRow, Expr.den, List.getElem?_cons_succ, List.getElem?_cons_zero, EDen.pure] at hr
      split at hr
      · simp at hr; exact ⟨.null, by simp [hr], .inl rfl⟩
      · obtain ⟨x, hxm, rfl⟩ := List.mem_map.1 hr; exact ⟨x, rfl, hx x hxm⟩
    obtain ⟨x, rfl, hx⟩ := this
    simp at hf
    rcases hf with rfl | rfl <;> rcases hx with rfl | ⟨s, q, rfl⟩ <;> rfl
  · rw [List.length_map, List.length_flatMap]
    refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
    obtain ⟨a, b, rfl, -⟩ := width (hs b hb)
    simp only [Den.unnestRow, items, Expr.den, EDen.pure, List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.getD_cons_succ, List.getD_cons_zero]
    split
    · rename_i h; simp [h]
    · rename_i h; simp only [List.length_map]
      have := List.length_pos_iff.2 h; omega
  · obtain ⟨a, b, rfl, -⟩ := width (hs b hb)
    simp only [List.mem_map, List.mem_flatMap]
    have : ∃ x, [a, b] ++ [x] ∈ Den.unnestRow (fun r => (Expr.col 1).den w r) true [a, b] := by
      simp only [Den.unnestRow, Expr.den, List.getElem?_cons_succ, List.getElem?_cons_zero, EDen.pure]
      cases h : Den.elems b with
      | nil => exact ⟨.null, by simp⟩
      | cons x xs => exact ⟨x, by simp⟩
    obtain ⟨x, hx⟩ := this
    exact ⟨_, ⟨_, ⟨_, hb, hx⟩, rfl⟩, rfl⟩
-- end proof

/-! ## Boundary cases and counterexample -/

def w0 : World := ⟨0, fun _ _ => .error .raised⟩
def one (t : Table) : Database := fun n => if n = "baskets" then some t else none
def item (s : String) (q : Val) : Val := .struct [.str s, q]

/-- Two items (one with the quantity NULL), an empty array, a NULL array, a NULL element. -/
def baskets : Table :=
  [[.int 1, .arr [item "a" (.int 2), item "b" .null]], [.int 2, .arr []], [.int 3, .null], [.int 4, .arr [.null]]]

example : ((query true).run w0 .id (one baskets)).rows =
    [[.int 1, .int 2], [.int 1, .null], [.int 2, .null], [.int 3, .null], [.int 4, .null]] := by decide
example : ((query false).run w0 .id (one baskets)).rows = [[.int 1, .int 2], [.int 1, .null], [.int 4, .null]] := by
  decide

theorem comma_loses : ¬ Verified w0 (query false) (one [[.int 2, .arr []]]) (Post [[.int 2, .arr []]]) :=
  Rel.refuted .id (by decide) (by unfold Post; decide)

end Cases.Baskets
