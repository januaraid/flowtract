import GModel.Laws

/-!
# The requirement system of the shop sample, in the research model

The same query and the same three requirements as `testdata/shop` (`mart.valid_orders`),
plus normal execution. It is here to compare the length of the proofs with the present
model (`testdata/shop/dataform/flowtract/Shop/Proofs.lean`, 277 lines).
-/

namespace Cases.ShopOrders

open GModel

def query : Rel :=
  .project [.col 0, .col 1, .col 2]
    (.filter (.and (.call .not [.col 3]) (.call .lt [.lit (.int 0), .col 2])) (.table "orders"))

def qualifies (o : Row) : Bool :=
  match o[2]?, o[3]? with
  | some (Val.int a), some (Val.bool false) => decide (0 < a)
  | _, _ => false

def expected (orders : Table) : Table := (orders.filter qualifies).map (·.take 3)

def schema : List Ty := [.int64, .int64, .int64, .bool]

-- begin proof
/-- A value of a declared INT64 (BOOL) column. -/
theorem int_cases {v : Val} (h : v.hasType .int64 = true) : v = .null ∨ ∃ i, v = .int i := by
  cases v <;> simp_all [Val.hasType]

theorem bool_cases {v : Val} (h : v.hasType .bool = true) : v = .null ∨ ∃ b, v = .bool b := by
  cases v <;> simp_all [Val.hasType]

/-- What filter and SELECT list do on one row of the declared schema. -/
theorem row_fact (w : World) {r : Row} (h : Val.hasTypes r schema = true) :
    let p := (Expr.and (.call .not [.col 3]) (.call .lt [.lit (.int 0), .col 2])).den w r
    p.errs = [] ∧ p.ok = true ∧ p.val.isBoolish = true ∧ p.val.isTrue = qualifies r ∧
      allOk ([Expr.col 0, .col 1, .col 2].map fun e r => e.den w r) r = true ∧
      errsOnAll ([Expr.col 0, .col 1, .col 2].map fun e r => e.den w r) [r] = [] ∧
      valsOf ([Expr.col 0, .col 1, .col 2].map fun e r => e.den w r) r = r.take 3 := by
  obtain ⟨a, b, c, d, rfl, hc, hd⟩ : ∃ a b c d, r = [a, b, c, d] ∧ c.hasType .int64 = true ∧
      d.hasType .bool = true := by
    rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp [schema, Val.hasTypes] at h
    exact ⟨a, b, c, d, rfl, h.2.2.1, h.2.2.2⟩
  rcases int_cases hc with rfl | ⟨i, rfl⟩ <;> rcases bool_cases hd with rfl | ⟨_ | _, rfl⟩ <;>
    simp [Expr.den, Expr.denList, EDen.call, EDen.ofRes, EDen.conn, EDen.pure, Fn.app, strict1,
      strict2, cmp, ltV, Val.isBoolish, Val.isTrue, qualifies, allOk, errsOnAll, errsOn, valsOf] <;>
    (by_cases h0 : i ≤ 0 <;> simp [h0] <;> omega)

theorem verified (w : World) (db : Database) (orders : Table) (hdb : db "orders" = some orders)
    (hs : ∀ r ∈ orders, Val.hasTypes r schema = true) :
    Verified w query db fun out => out.Perm (expected orders) := by
  refine Rel.verified (fun _ _ h h' => h.symm.trans h') fun ch => ?_
  simp only [Rel.run, query, Rel.den, hdb, List.nil_append, Den.filter, Den.project]
  constructor
  · simp only [List.append_eq_nil_iff, condErrs, List.flatMap_eq_nil_iff, errsOnAll_nil, Den.reach_leaf]
    refine ⟨fun r hr => ?_, fun f hf r hr => ?_⟩
    · have := row_fact w (hs r hr); simp [this.1, this.2.1, this.2.2.1]
    · have hr : r ∈ orders := by
        rcases Den.mem_reach.1 hr with h | h | h <;> simp at h <;> exact h.1
      exact errsOnAll_nil.1 (row_fact w (hs r hr)).2.2.2.2.2.1 f hf r List.mem_cons_self
  · unfold expected
    rw [List.filter_congr fun r hr => (row_fact w (hs r hr)).2.2.2.1,
      List.map_congr_left fun r hr => (row_fact w (hs r (List.mem_filter.1 hr).1)).2.2.2.2.2.2]
-- end proof

/-- The three requirements of the sample follow from the exact result. -/
theorem requirements {orders out : Table} (h : out.Perm (expected orders)) :
    (∀ row ∈ out, ∃ a : Int, row[2]? = some (.int a) ∧ 0 < a) ∧
    (∀ row, out.count row ≤ (expected orders).count row) ∧
    (∀ row, (expected orders).count row ≤ out.count row) := by
  refine ⟨fun row hr => ?_, fun r => Nat.le_of_eq (h.count_eq r), fun r => Nat.le_of_eq (h.count_eq r).symm⟩
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (h.mem_iff.1 hr)
  have hq := (List.mem_filter.1 ho).2
  unfold qualifies at hq
  split at hq
  · rename_i a h2 h3; exact ⟨a, by simp [h2], by simpa using hq⟩
  · cases hq

end Cases.ShopOrders
