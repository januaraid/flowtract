import ShopKeys.LastOrders
import ShopKeys.Rows

/-!
# ShopKeys.LastRows — the rows of `mart.last_orders`

What the proofs of the Dataform and of the dbt table share: the orders after the newest one in the table are orders, and what is known of the rows of earlier runs.
-/

namespace ShopKeys

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

abbrev last : String := "flowtract-fixture.mart.last_orders"

/-- The orders with a larger number than every order in the table. -/
abbrev newer : Rel := .project [.col 0, .col 1, .col 2] (.filter (.conn false [.call .lt [.col 3, .col 0]])
  (.apply .scalar 3 (.agg [] [⟨.max, [.col 1]⟩] (.scan last)) (.scan orders)))

theorem newer_orders {w : World} {db : Database} {ch : Choice} {s : Site} {a : Table} (ha : db orders = some a) (la : ∀ r ∈ a, IsOrder r) :
    ∀ r ∈ (newer.den w db ch s (Row.full [])).rows, IsOrder r := by
  have h : (newer.den w db ch s (Row.full [])).Keeps id (a.map fun r => rowOf (exprsOf w.env (Row.full []) [.col 0, .col 1, .col 2]) r) :=
    .project <| .filter <| .apply (.scan ha) fun r hr v => by obtain ⟨o, c, x, rfl, -⟩ := la r ((Rel.scan_rows ha).mem_iff.1 hr); rfl
  intro r hr
  obtain ⟨r', h1, e⟩ := List.mem_map.1 (h.mem hr)
  obtain ⟨o, c, x, rfl, plain⟩ := la r' h1
  exact ⟨o, c, x, e.symm, plain⟩

/-- A key of one column, said with its position. -/
theorem keyedAt_of {t : Table} (h : KeyHolds [0] t) : KeyedAt 0 t :=
  ⟨fun r hr => h.1 r hr 0 List.mem_cons_self, List.pairwise_map.2 ((List.pairwise_map.1 h.2).imp fun ne e => ne (by simp [e]))⟩

/-- What a proof needs of a table with one row per customer. -/
theorem keyedAt {t : Table} (typed : ∀ r ∈ t, Row.Typed r [.int64, .int64]) (h : OneEach t) : KeyedAt 0 t := by
  refine ⟨fun r hr => ?_, h.2⟩
  obtain ⟨v, hv, ht⟩ := (typed r hr).get (i := 0) rfl
  exact ⟨v, hv, (Value.plain_of_type (t := .int64) rfl ht).resolve_left fun e => h.1 r hr (e ▸ hv)⟩

theorem oneEach_of {t : Table} (h : KeyedAt 0 t) : OneEach t :=
  ⟨fun r hr e => (by obtain ⟨v, hv, p⟩ := h.1 r hr; rw [e] at hv; cases hv; cases p), h.2⟩

/-- The rows of the table after a MERGE whose source has one row per customer. -/
theorem merged {old src t : Table} {sel : Row → Row} (typed : ∀ r ∈ old, Row.Typed r [.int64, .int64]) (ko : OneEach old) (ks : ∀ b ∈ src, IsCustomer (sel b))
    (h : Merge.Upserted 0 0 sel old src t) : KeyedAt 0 t ∧ ∀ r ∈ t, r.length = 2 := by
  have k := keyedAt typed ko
  refine ⟨⟨fun r hr => ?_, h.keyed k.2⟩, fun r hr => ?_⟩
  · rcases h.mem r hr with hr | ⟨b, hb, rfl⟩
    · exact k.1 r hr
    · obtain ⟨c, v, e, p⟩ := ks b hb; exact ⟨_, by rw [e]; rfl, p⟩
  · rcases h.mem r hr with hr | ⟨b, hb, rfl⟩
    · exact (typed r hr).length
    · obtain ⟨c, v, e, -⟩ := ks b hb; rw [e]; rfl

end ShopKeys
