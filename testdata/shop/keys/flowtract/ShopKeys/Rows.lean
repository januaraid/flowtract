import ShopKeys.Requirements
import Flowtract.Verify.Toolbox

/-!
# ShopKeys.Rows — the rows of the grouped query

What the proofs of the Dataform and of the dbt table share: every order has a customer, and grouping by the customer leaves one row for each.
-/

namespace ShopKeys

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

abbrev orders : String := "flowtract-fixture.raw.orders"

/-- The query of `mart.customers`. -/
abbrev largest : Rel := .agg [.col 1] [⟨.max, [.col 2]⟩] (.scan orders)

/-- An order: its number, a customer, and an amount or NULL. -/
def IsOrder (r : Row) : Prop := ∃ o c a, r = [o, some c, a] ∧ Value.plain (some c) = true

/-- A row of `mart.customers`: a customer, and the largest amount or NULL. -/
def IsCustomer (r : Row) : Prop := ∃ c a, r = [some c, a] ∧ Value.plain (some c) = true

/-- The declaration of the input: the customer is REQUIRED, and an INT64. -/
theorem isOrder {r : Row} (h : InputRow (inputs.head (by decide)) r) : IsOrder r := by
  have nn := h.notNull (i := 1) (by decide)
  have ty : Row.Typed r [.int64, .int64, .int64] := h.stored.typed
  match r, ty.length with
  | [_, none, _], _ => exact absurd rfl nn
  | [o, some c, a], _ =>
    simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at ty
    exact ⟨o, c, a, rfl, (Value.plain_of_type (t := .int64) rfl ty.2.1).resolve_left nofun⟩

/-- Every row of the query has a customer. -/
theorem customers {w : World} {db : Database} {ch : Choice} {s : Site} {a : Table} (ha : db orders = some a) (la : ∀ r ∈ a, IsOrder r) :
    ∀ r ∈ (largest.den w db ch s (Row.full [])).rows, IsCustomer r := by
  intro r hr
  obtain ⟨two, r', h1, h2⟩ := Rel.agg_source (o := []) (by simp) hr
  obtain ⟨o, c, x, rfl, plain⟩ := la r' ((Rel.scan_rows ha).mem_iff.1 h1)
  match r, (show r.length = 2 from two) with
  | [_, v], _ => exact ⟨c, v, congrArg (· ++ [v]) h2, plain⟩

/-- GROUP BY customer: the customer number is a key of the rows. -/
theorem grouped {w : World} {db : Database} {ch : Choice} {s : Site} {a : Table} (ha : db orders = some a) (la : ∀ r ∈ a, IsOrder r)
    (he : (largest.den w db ch s (Row.full [])).errs = []) : KeyHolds [0] (largest.den w db ch s (Row.full [])).rows := by
  refine ⟨fun r hr k hk => ?_, nodup_range (n := 1) (fun r hr => ?_) (Rel.agg_nodup (o := []) (by simp) he).1⟩
  · obtain ⟨c, v, rfl, plain⟩ := customers ha la r hr; obtain rfl := List.mem_singleton.1 hk; exact ⟨_, rfl, plain⟩
  · obtain ⟨c, v, rfl, -⟩ := customers ha la r hr; simp

/-- A key does not depend on the order of the rows. -/
theorem key_perm {ks : List Nat} {t u : Table} (p : t.Perm u) (h : KeyHolds ks t) : KeyHolds ks u :=
  ⟨fun r hr => h.1 r (p.mem_iff.2 hr), (p.map _).nodup_iff.1 h.2⟩

/-- The declared key says what the requirement asks. -/
theorem oneRow_of_key {t : Table} (h : KeyHolds [0] t) : oneRowEach t :=
  List.pairwise_map.2 ((List.pairwise_map.1 h.2).imp fun ne e => ne (by simp [e]))

/-- An order written out. -/
def order (number customer amount : Int) : Row := [Value.int number, Value.int customer, Value.int amount]

end ShopKeys
