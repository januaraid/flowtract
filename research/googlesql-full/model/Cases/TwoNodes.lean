import GModel.Node
import Cases.Dedup
import Cases.LeftJoin

/-!
# P9. Two nodes: a property proved upstream is used downstream

    customers := the latest version per customer    (P1, over raw.customer_versions)
    sales     := orders LEFT JOIN customers        (P2)

The premise of P2 — a customer number occurs once in `customers` — is not a premise of the
pipeline: it follows from what P1 proves about the upstream node. The only premises left are
the declared schemas of the raw tables.
-/

namespace Cases.TwoNodes

open GModel

/-- `SELECT customer_id, country` of the latest versions. -/
def customers : Rel := .project [.col 0, .col 2] (Dedup.query "versions")

def nodes : List (String × Node) :=
  [("customers", .replace customers), ("sales", .replace (LeftJoin.query .left))]

-- begin proof
/-- Every permitted result of the upstream node conforms to its schema and has unique keys. -/
theorem customers_ok (w : World) (db : Database) (versions : Table) (hdb : db "versions" = some versions)
    (hs : ∀ r ∈ versions, Val.hasTypes r Dedup.schema = true) :
    Verified w customers db fun t =>
      LeftJoin.UniqueCustomers t ∧ ∀ r ∈ t, Val.hasTypes r [.int64, .string] = true := by
  refine Rel.verified (fun s t h hp => ⟨(h.pairwise_iff fun {x y} he => ?_).1 hp.1,
    fun r hr => hp.2 r (h.mem_iff.2 hr)⟩) fun ch => ?_
  · by_cases hxy : x[0]? = y[0]?
    · exact .inr (hxy ▸ he.resolve_left fun hn => hn hxy)
    · exact .inl (Ne.symm hxy)
  -- the deduplication, as a part of the plan, has the properties proved for it
  obtain ⟨herr, hk, -, hsub⟩ := (Rel.verified_iff (fun _ _ => Dedup.Post.perm)).1
    (Dedup.verified w db versions hdb hs) (ch.at [0])
  rw [Rel.run, ← Rel.den_at w ch db [0] _ [] []] at herr hk hsub
  -- the rows it makes, also those its filter drops: the SELECT list may see them
  have hreach : ∀ r ∈ ((Dedup.query "versions").den w ch db [0] []).reach,
      ∃ a b c i, r = [a, b, c, .int i] ∧ [a, b, c] ∈ versions := fun r hr =>
        Dedup.numbered_rows w ch hdb hs r (Den.mem_filter_reach.1 hr)
  have hrow : ∀ r ∈ ((Dedup.query "versions").den w ch db [0] []).rows,
      ∃ a b c i, r = [a, b, c, .int i] ∧ [a, b, c] ∈ versions := fun r hr => hreach r (Den.rows_reach hr)
  simp only [Rel.run, customers, Rel.den, Den.project]
  simp only [List.nil_append] at herr hk hsub hreach hrow ⊢
  generalize (Dedup.query "versions").den w ch db [0] [] = d at herr hk hsub hreach hrow ⊢
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · rw [herr, List.nil_append, errsOnAll_nil]
    intro f hf r hr
    obtain ⟨a, b, c, i, rfl, -⟩ := hreach r hr
    simp at hf
    rcases hf with rfl | rfl <;> rfl
  · refine List.pairwise_map.2 ((List.pairwise_map.1 hk).imp_of_mem fun {x y} hx hy hne => .inl ?_)
    obtain ⟨a, b, c, i, rfl, -⟩ := hrow x hx
    obtain ⟨a', b', c', i', rfl, -⟩ := hrow y hy
    exact hne
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hr
    obtain ⟨a, b, c, i, rfl, hm⟩ := hrow o ho
    have := hs _ hm
    simp [Dedup.schema, Val.hasTypes] at this
    simp [valsOf, Expr.den, EDen.pure, Val.hasTypes, this]

/-- **The final table loses and multiplies no order**, for every run of the two nodes. That
customer numbers are unique is proved, not assumed. -/
theorem sales_ok (w : World) {db db' : Database} {versions orders : Table} (hv : db "versions" = some versions)
    (ho : db "orders" = some orders) (hs : ∀ r ∈ versions, Val.hasTypes r Dedup.schema = true)
    (hos : ∀ r ∈ orders, Val.hasTypes r [.int64, .int64, .int64] = true) (h : Runs w nodes db db') :
    ∃ out, db' "sales" = some out ∧ LeftJoin.Post orders out := by
  cases h with | cons day h1 h =>
  cases h with | @cons _ _ _ _ _ t2 day' h2 h =>
  cases h
  rename_i t1
  obtain ⟨hu, ht⟩ := (customers_ok (w.on day) db versions hv hs).2.2 t1 h1
  refine ⟨t2, by simp [Database.set], ?_⟩
  refine (LeftJoin.verified (w.on day') (db := db.set "customers" t1) ?_ (by simpa [Database.set] using ho)
    (by simp [Database.set]) hu).2.2 t2 h2
  intro n ts hn
  unfold LeftJoin.sch at hn
  split at hn <;> cases hn
  · exact ⟨orders, by simpa [Database.set] using ho, hos⟩
  · exact ⟨t1, by simp [Database.set], ht⟩
-- end proof

end Cases.TwoNodes
