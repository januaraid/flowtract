/-!
# Specification of `mart.valid_orders` (placeholder for E3)

A placeholder: the model below is written by hand. In the product it is the part that is
translated deterministically from the compiled SQL; that translation and the verification
engine do not exist yet. Nothing here counts as verified.

Everything is fictional. No real data or business.
-/

namespace Shop

/-- One row of the external input `raw.orders` (the columns the final table reads). -/
structure Order where
  orderId : Int
  customerId : Int
  amountCents : Int
  isCancelled : Bool

/-- One row of the final table `mart.valid_orders`. -/
structure ValidOrder where
  orderId : Int
  customerId : Int
  amountCents : Int

/-- `mart.valid_orders`: the orders that are not cancelled and have a positive amount.

    SELECT order_id, customer_id, amount_cents
    FROM raw.orders
    WHERE NOT is_cancelled AND 0 < amount_cents

NULL and errors are left out of this hand-written placeholder. -/
def validOrders (orders : List Order) : List ValidOrder :=
  (orders.filter fun o => !o.isCancelled && decide (0 < o.amountCents)).map fun o =>
    { orderId := o.orderId, customerId := o.customerId, amountCents := o.amountCents }

/-- **Every amount in the final table is positive.** -/
def amountsPositive : Prop :=
  ∀ (orders : List Order) (r : ValidOrder), r ∈ validOrders orders → 0 < r.amountCents

/-- **The final table has no more rows than the input.** -/
def noRowAdded : Prop :=
  ∀ (orders : List Order), (validOrders orders).length ≤ orders.length

/-- A verification target (final table). -/
structure Target where
  name : String
  title : String
  about : String := ""

/-- A requirement. -/
structure Requirement where
  id : String
  target : String := ""
  title : String
  statements : List Lean.Name := []

def targets : List Target := [
  { name := "mart.valid_orders", title := "Valid orders",
    about := "Orders that are not cancelled and have a positive amount." }
]

def requirements : List Requirement := [
  { id := "R-01", target := "mart.valid_orders", title := "Every amount is positive.",
    statements := [``amountsPositive] },
  { id := "R-02", target := "mart.valid_orders", title := "No row is added.",
    statements := [``noRowAdded] }
]

end Shop
