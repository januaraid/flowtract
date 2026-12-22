import GModel.Lemmas

/-!
# P3. GROUP BY with SUM: the totals add up

    SELECT customer_id, SUM(amount), COUNT(*) FROM raw.orders GROUP BY customer_id

Premise: the positive amounts of the whole table add up to an INT64, and so do the negative
ones. Requirements: one row per customer, and the totals add up to the total of the orders.
-/

namespace Cases.SalesByCustomer

open GModel

def query : Rel := .agg [.col 0] [.sum (.col 1), .countStar] (.table "orders")

def amount (r : Row) : Int := intOf (r.getD 1 .null)

def Post (orders out : Table) : Prop :=
  (out.map (·[0]?)).Nodup ∧ (out.map amount).sum = (orders.map amount).sum ∧
    (∀ o ∈ orders, ∃ r ∈ out, r[0]? = o[0]?)

/-- Premise about the values, in terms of the table alone. -/
def SumsFit (orders : Table) : Prop :=
  InInt64 (posSum (orders.map (·.getD 1 .null))) ∧ InInt64 (negSum (orders.map (·.getD 1 .null)))

-- begin proof
theorem Post.perm {orders s t : Table} (h : s.Perm t) : Post orders s → Post orders t := by
  rintro ⟨h1, h2, h3⟩
  refine ⟨(h.map _).nodup_iff.1 h1, by rw [← h2]; exact (sum_perm (h.map _)).symm, fun o ho => ?_⟩
  obtain ⟨r, hr, he⟩ := h3 o ho
  exact ⟨r, h.mem_iff.1 hr, he⟩

theorem width {r : Row} (h : Val.hasTypes r [.int64, .int64] = true) :
    ∃ a b, r = [a, b] ∧ b.hasType .int64 = true := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [Val.hasTypes] at h
  exact ⟨a, b, rfl, h.2⟩

theorem verified (w : World) (db : Database) (orders : Table) (hdb : db "orders" = some orders)
    (hs : ∀ r ∈ orders, Val.hasTypes r [.int64, .int64] = true) (hfit : SumsFit orders) :
    Verified w query db (Post orders) := by
  refine Rel.verified (fun _ _ => Post.perm) fun ch => ?_
  let key : Row → Row := valsOf [fun r => (Expr.col 0).den w r]
  -- the SUM of a group
  have hsum : ∀ k, let g := (Den.groupOf key orders k).map fun r => ((Expr.col 1).den w r).val
      (sumDen g).errs = [] ∧ intOf (sumDen g).val = ((Den.groupOf key orders k).map amount).sum := by
    intro k
    have he : (Den.groupOf key orders k).map (fun r => ((Expr.col 1).den w r).val) =
        (Den.groupOf key orders k).map (·.getD 1 .null) := by
      refine List.map_congr_left fun r hr => ?_
      obtain ⟨a, b, rfl, -⟩ := width (hs r (Den.mem_groupOf.1 hr).1); rfl
    have := sum_part (List.Sublist.map (·.getD 1 .null) (List.filter_sublist (l := orders)
      (p := fun r => decide (key r = k)))) (fun v hv => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
        obtain ⟨a, b, rfl, hb⟩ := width (hs r (List.mem_filter.1 hr).1); exact hb) hfit.1 hfit.2
    simp only [he]
    refine ⟨this.1, this.2.trans ?_⟩
    simp only [sumInt, List.map_map]; rfl
  have hrows : (query.run w ch db).rows = (Den.keysOf key orders).map fun k =>
      k ++ [(sumDen ((Den.groupOf key orders k).map fun r => ((Expr.col 1).den w r).val)).val,
        .int (Den.groupOf key orders k).length] := by
    simp only [Rel.run, query, Rel.den, hdb]
    exact Den.agg_rows (fun g => [(sumDen (g.map fun r => ((Expr.col 1).den w r).val)).val, .int g.length]) rfl
      fun i g => rfl
  constructor
  · simp only [Rel.run, query, Rel.den, hdb, Den.agg, List.nil_append, Den.reach_leaf, List.append_eq_nil_iff, errsOnAll_nil,
      List.flatMap_eq_nil_iff]
    refine ⟨fun f hf r hr => ?_, fun x hx y hy => ?_⟩
    · obtain ⟨a, b, rfl, -⟩ := width (hs r hr)
      simp [Agg.args] at hf
      rcases hf with rfl | rfl <;> rfl
    · rw [Choice.late_nil, List.isEmpty_nil, ite_eq_left rfl, List.append_nil] at hx
      obtain ⟨⟨⟨k, g⟩, i⟩, hg, rfl⟩ := List.mem_map.1 hx
      have hg := List.fst_mem_of_mem_zipIdx hg
      simp only [Den.groups, List.map_cons, List.map_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hg
      obtain ⟨k', -, he⟩ := List.mem_map.1 hg
      cases he
      simp [List.zipIdx] at hy
      rcases hy with rfl | rfl
      · refine List.append_eq_nil_iff.2 ⟨errsOnAll_nil.2 fun f hf r hr => ?_, (hsum k).1⟩
        simp [Agg.args] at hf
        obtain ⟨a, b, rfl, -⟩ := width (hs r (Den.mem_groupOf.1 hr).1)
        subst hf; rfl
      · rfl
  · rw [hrows]
    refine ⟨?_, ?_, fun o ho => ?_⟩
    · rw [List.map_map]
      refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ (Den.keysOf_nodup key orders))
      intro k k' hk hk' hne he
      obtain ⟨r, -, rfl⟩ := Den.mem_keysOf.1 hk
      obtain ⟨r', -, rfl⟩ := Den.mem_keysOf.1 hk'
      simp [key, valsOf] at he hne
      exact hne he
    · rw [List.map_map, ← sum_groups amount key _ orders (Den.keysOf_nodup key orders)
        fun r hr => Den.mem_keysOf.2 ⟨r, hr, rfl⟩]
      refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
      obtain ⟨r, -, rfl⟩ := Den.mem_keysOf.1 hk
      rw [← (hsum _).2]; simp [amount, key, valsOf]
    · refine ⟨_, List.mem_map.2 ⟨key o, Den.mem_keysOf.2 ⟨o, ho, rfl⟩, rfl⟩, ?_⟩
      obtain ⟨a, b, rfl, -⟩ := width (hs o ho); rfl
-- end proof

/-! ## Boundary cases and counterexamples -/

def w0 : World := ⟨0, fun _ _ => .error .raised⟩
def one (t : Table) : Database := fun n => if n = "orders" then some t else none

/-- NULL is one group; a group with NULL amounts only has the total NULL. -/
example : (query.run w0 .id (one [[.null, .int 1], [.int 5, .null], [.null, .int 2]])).rows =
    [[.null, .int 3, .int 2], [.int 5, .null, .int 1]] := by decide
example : (query.run w0 .id (one [])).rows = [] := by decide
/-- Without GROUP BY there is one row also for an empty table. -/
example : ((Rel.agg [] [.sum (.col 1), .countStar] (.table "orders")).run w0 .id (one [])).rows = [[.null, .int 0]] := by
  decide

/-- Without the premise the run may fail, although the exact total is an INT64. -/
theorem may_overflow (post : Table → Prop) :
    ¬ Verified w0 query (one [[.int 1, .int int64Max], [.int 1, .int 1], [.int 1, .int (-1)]]) post :=
  Rel.fails .id (by decide)
/-- Here it fails for certain. -/
example : (query.run w0 .id (one [[.int 1, .int int64Max], [.int 1, .int 1]])).ok = false := by decide

end Cases.SalesByCustomer
