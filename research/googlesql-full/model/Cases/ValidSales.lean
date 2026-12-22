import Cases.SalesByCustomer

/-!
# P3 with a WHERE below the GROUP BY

    SELECT customer_id, SUM(amount), COUNT(*) FROM raw.orders WHERE valid GROUP BY customer_id

The one case here in which rows are dropped below an aggregation. The dropped rows may be
aggregated too, so **the premise about the sums is about all rows, not only the valid ones**;
`premise_needed` shows that the weaker premise is not enough.
-/

namespace Cases.ValidSales

open GModel Cases.SalesByCustomer

def query : Rel := .agg [.col 0] [.sum (.col 1), .countStar] (.filter (.col 2) (.table "orders"))

def valid (r : Row) : Bool := (r.getD 2 .null).isTrue

-- begin proof
theorem width3 {r : Row} (h : Val.hasTypes r [.int64, .int64, .bool] = true) :
    ∃ a b c, r = [a, b, c] ∧ b.hasType .int64 = true ∧ c.hasType .bool = true := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp [Val.hasTypes] at h
  exact ⟨a, b, c, rfl, h.2⟩

theorem verified (w : World) (db : Database) (orders : Table) (hdb : db "orders" = some orders)
    (hs : ∀ r ∈ orders, Val.hasTypes r [.int64, .int64, .bool] = true) (hfit : SumsFit orders) :
    Verified w query db (Post (orders.filter valid)) := by
  refine Rel.verified (fun _ _ => Post.perm) fun ch => ?_
  let key : Row → Row := valsOf [fun r => (Expr.col 0).den w r]
  let kept := orders.filter fun r => ((Expr.col 2).den w r).val.isTrue
  let dropped := orders.filter fun r => !((Expr.col 2).den w r).val.isTrue
  have hkept : kept = orders.filter valid := List.filter_congr fun r hr => by
    obtain ⟨a, b, c, rfl, -⟩ := width3 (hs r hr); rfl
  -- the SUM of a group of any part of the orders
  have hsum : ∀ part : List Row, part.Sublist orders → ∀ k,
      let g := (Den.groupOf key part k).map fun r => ((Expr.col 1).den w r).val
      (sumDen g).errs = [] ∧ intOf (sumDen g).val = ((Den.groupOf key part k).map amount).sum := by
    intro part hpart k
    have hsub : (Den.groupOf key part k).Sublist orders := List.filter_sublist.trans hpart
    have he : (Den.groupOf key part k).map (fun r => ((Expr.col 1).den w r).val) =
        (Den.groupOf key part k).map (·.getD 1 .null) := by
      refine List.map_congr_left fun r hr => ?_
      obtain ⟨a, b, c, rfl, -⟩ := width3 (hs r (hsub.subset hr)); rfl
    have := sum_part (List.Sublist.map (·.getD 1 .null) hsub) (fun v hv => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
        obtain ⟨a, b, c, rfl, hb, -⟩ := width3 (hs r (hsub.subset hr)); exact hb) hfit.1 hfit.2
    simp only [he]
    refine ⟨this.1, this.2.trans ?_⟩
    simp only [sumInt, List.map_map]; rfl
  -- no aggregate of such a part fails
  have hpart : ∀ part : List Row, part.Sublist orders → ∀ n, ∀ x ∈ Den.aggOf ([Agg.sum (.col 1), .countStar].zipIdx.map
      fun (a, j) i g => (a.den w ch [i, j, 1] [] g).over (a.args.map fun e r => e.den w r) g) n
        (Den.groups ([Expr.col 0].map fun e r => e.den w r) part), ∀ y ∈ x.2, y.errs = [] := by
    intro part hp n x hx y hy
    obtain ⟨⟨⟨k, g⟩, i⟩, hg, rfl⟩ := List.mem_map.1 hx
    have hg := List.fst_mem_of_mem_zipIdx hg
    simp only [Den.groups, List.map_cons, List.map_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hg
    obtain ⟨k', -, he⟩ := List.mem_map.1 hg
    cases he
    simp [List.zipIdx] at hy
    rcases hy with rfl | rfl
    · refine List.append_eq_nil_iff.2 ⟨errsOnAll_nil.2 fun f hf r hr => ?_, (hsum part hp k).1⟩
      simp [Agg.args] at hf
      obtain ⟨a, b, c, rfl, -⟩ := width3 (hs r (hp.subset (Den.mem_groupOf.1 hr).1))
      subst hf; rfl
    · rfl
  have hrows : (query.run w ch db).rows = (Den.keysOf key kept).map fun k =>
      k ++ [(sumDen ((Den.groupOf key kept k).map fun r => ((Expr.col 1).den w r).val)).val,
        .int (Den.groupOf key kept k).length] := by
    simp only [Rel.run, query, Rel.den, hdb]
    exact Den.agg_rows (fun g => [(sumDen (g.map fun r => ((Expr.col 1).den w r).val)).val, .int g.length]) rfl
      fun i g => rfl
  constructor
  · simp only [Rel.run, query, Rel.den, hdb, Den.agg, List.nil_append, List.append_eq_nil_iff, errsOnAll_nil,
      List.flatMap_eq_nil_iff, Den.mem_filter_reach, Den.reach_leaf]
    refine ⟨⟨?_, fun f hf r hr => ?_⟩, fun x hx y hy => ?_⟩
    · simp only [Den.filter, List.nil_append, Den.reach_leaf, condErrs, List.flatMap_eq_nil_iff]
      intro r hr
      obtain ⟨a, b, c, rfl, -, hc⟩ := width3 (hs r hr)
      rcases bool_cases hc with rfl | ⟨c, rfl⟩ <;> rfl
    · obtain ⟨a, b, c, rfl, -⟩ := width3 (hs r hr)
      simp [Agg.args] at hf
      rcases hf with rfl | rfl <;> rfl
    · rcases List.mem_append.1 hx with hx | hx
      · exact hpart kept List.filter_sublist _ x hx y hy
      · split at hx
        · cases hx
        · refine hpart _ ((ch.late_sub _ _).trans ?_) _ x hx y hy
          simp only [Den.filter, List.append_nil]; exact List.filter_sublist
  · rw [hrows, ← hkept]
    refine ⟨?_, ?_, fun o ho => ?_⟩
    · rw [List.map_map]
      refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ (Den.keysOf_nodup key kept))
      intro k k' hk hk' hne he
      obtain ⟨r, -, rfl⟩ := Den.mem_keysOf.1 hk
      obtain ⟨r', -, rfl⟩ := Den.mem_keysOf.1 hk'
      simp [key, valsOf] at he hne
      exact hne he
    · rw [List.map_map, ← sum_groups amount key _ kept (Den.keysOf_nodup key kept)
        fun r hr => Den.mem_keysOf.2 ⟨r, hr, rfl⟩]
      refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
      obtain ⟨r, -, rfl⟩ := Den.mem_keysOf.1 hk
      rw [← (hsum kept List.filter_sublist _).2]; simp [amount, key, valsOf]
    · refine ⟨_, List.mem_map.2 ⟨key o, Den.mem_keysOf.2 ⟨o, ho, rfl⟩, rfl⟩, ?_⟩
      obtain ⟨a, b, c, rfl, -⟩ := width3 (hs o (List.mem_filter.1 ho).1); rfl
-- end proof

/-- The premise about the valid rows alone does not suffice: here they add up to 1. -/
theorem premise_needed (post : Table → Prop) :
    ¬ Verified w0 query (one [[.int 1, .int 1, .bool true], [.int 1, .int int64Max, .bool false],
      [.int 1, .int int64Max, .bool false]]) post := Rel.fails .id (by decide)

/-- `DIV(100, SUM(amount))` above, with valid amounts that are positive: a dropped group with
the sum 0 refutes it. -/
theorem division_above (post : Table → Prop) :
    ¬ Verified w0 (.project [.call .div [.lit (.int 100), .col 1]] query)
      (one [[.int 1, .int 1, .bool true], [.int 2, .int 0, .bool false]]) post := Rel.fails .id (by decide)
/-- With `SAFE.DIV` nothing fails there. -/
example : ((Rel.project [.safe .div [.lit (.int 100), .col 1]] query).run w0 .id
    (one [[.int 1, .int 1, .bool true], [.int 2, .int 0, .bool false]])).errs = [] := by decide

end Cases.ValidSales
