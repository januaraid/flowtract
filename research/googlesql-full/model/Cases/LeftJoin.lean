import GModel.Typing
import GModel.Lemmas

/-!
# P2. LEFT JOIN: no order is lost and none is multiplied

    SELECT o.order_id, o.amount, c.country
    FROM raw.orders o LEFT JOIN raw.customers c ON o.customer_id = c.customer_id

`orders(order_id, customer_id, amount)`, `customers(customer_id, country)`. Premise: a
customer number occurs once in `customers`. Without it the statement is refuted.
-/

namespace Cases.LeftJoin

open GModel

def query (k : JoinKind) : Rel :=
  .project [.col 0, .col 2, .col 4]
    (.join k 3 2 (.call .eq [.col 1, .col 3]) (.table "orders") (.table "customers"))

def sch : String → Option (List Ty)
  | "orders" => some [.int64, .int64, .int64]
  | "customers" => some [.int64, .string]
  | _ => none

/-- Per order exactly one row with its number and amount, in some order of rows. -/
def Post (orders out : Table) : Prop :=
  (out.map (·.take 2)).Perm (orders.map fun o => [o.getD 0 .null, o.getD 2 .null])

def UniqueCustomers (customers : Table) : Prop :=
  customers.Pairwise fun a b => a[0]? ≠ b[0]? ∨ a[0]? = some .null

-- begin proof
/-- Normal execution: by evaluation of the type check. -/
theorem no_error (k : JoinKind) (w : World) {db : Database} (h : Conforms sch db) (ch : Choice) :
    ((query k).run w ch db).errs = [] :=
  (Rel.check_safe w ch h (query k) [] (ts := [.int64, .int64, .string]) (by cases k <;> rfl)).1

theorem on_eq (w : World) {a b c d e : Val} (h : b.hasType .int64 = true) (h' : d.hasType .int64 = true) :
    ((Expr.call .eq [.col 1, .col 3]).den w ([a, b, c] ++ [d, e])).val.isTrue = decide (b = d ∧ b ≠ .null) := by
  rcases int_cases h with rfl | ⟨i, rfl, -⟩ <;> rcases int_cases h' with rfl | ⟨j, rfl, -⟩ <;>
    simp [Expr.den, Expr.denList, EDen.call, EDen.ofRes, EDen.pure, Fn.app, cmp, strict2, eqV, Val.isTrue]

theorem order_width {r : Row} (h : Val.hasTypes r [.int64, .int64, .int64] = true) :
    ∃ a b c, r = [a, b, c] ∧ b.hasType .int64 = true := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp [Val.hasTypes] at h
  exact ⟨a, b, c, rfl, h.2.1⟩

theorem customer_width {r : Row} (h : Val.hasTypes r [.int64, .string] = true) :
    ∃ a b, r = [a, b] ∧ a.hasType .int64 = true := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all [Val.hasTypes]

theorem verified (w : World) {db : Database} (h : Conforms sch db) {orders customers : Table}
    (ho : db "orders" = some orders) (hc : db "customers" = some customers) (hu : UniqueCustomers customers) :
    Verified w (query .left) db (Post orders) := by
  refine Rel.verified (fun _ _ hp hs => (hp.map _).symm.trans hs) fun ch => ⟨no_error _ w h ch, ?_⟩
  obtain ⟨_, ho', hot⟩ := h "orders" _ rfl
  obtain ⟨_, hc', hct⟩ := h "customers" _ rfl
  cases ho.symm.trans ho'; cases hc.symm.trans hc'
  simp only [Post, Rel.run, query, Rel.den, ho, hc, Den.project, Den.join, List.nil_append,
    JoinKind.outerRight, JoinKind.outerLeft, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.map_map,
    List.map_flatMap]
  refine List.Perm.of_eq ?_
  conv => rhs; rw [List.map_eq_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun o hor => ?_)
  obtain ⟨a, b, c, rfl, hb⟩ := order_width (hot o hor)
  -- at most one customer matches
  have hone : (Den.matched (fun r => (Expr.call .eq [.col 1, .col 3]).den w r) [a, b, c] customers).length ≤ 1 := by
    have hp : (Den.matched (fun r => (Expr.call .eq [.col 1, .col 3]).den w r) [a, b, c] customers).Pairwise
        fun _ _ => False := by
      refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.filter _ hu)
      intro x y hx hy hne
      obtain ⟨hx, hx'⟩ := List.mem_filter.1 hx
      obtain ⟨hy, hy'⟩ := List.mem_filter.1 hy
      obtain ⟨d, e, rfl, hd⟩ := customer_width (hct x hx)
      obtain ⟨d', e', rfl, hd'⟩ := customer_width (hct y hy)
      rw [on_eq w hb hd] at hx'; rw [on_eq w hb hd'] at hy'
      simp at hx' hy' hne
      rw [← hx'.1, ← hy'.1] at hne
      simp [hx'.2] at hne
    generalize Den.matched _ _ _ = l at hp
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
    · simp
    · simp
    · exact absurd ((List.pairwise_cons.1 hp).1 y List.mem_cons_self) id
  unfold Den.leftRows
  revert hone
  generalize Den.matched _ _ _ = l
  intro hone
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · simp [valsOf, Expr.den, EDen.pure]
  · simp [valsOf, Expr.den, EDen.pure]
  · simp at hone
-- end proof

/-! ## Boundary cases and counterexamples -/

def w0 : World := ⟨0, fun _ _ => .error .raised⟩
def two (o c : Table) : Database := fun n => if n = "orders" then some o else if n = "customers" then some c else none

/-- An order without a customer number, and one with an unknown number. -/
def orders : Table := [[.int 1, .int 10, .int 500], [.int 2, .null, .int 7], [.int 3, .int 99, .null]]
def customers : Table := [[.int 10, .str "JP"], [.null, .str "??"]]

example : ((query .left).run w0 .id (two orders customers)).rows =
    [[.int 1, .int 500, .str "JP"], [.int 2, .int 7, .null], [.int 3, .null, .null]] := by decide
example : ((query .left).run w0 .id (two orders [])).rows.length = 3 := by decide
example : ((query .left).run w0 .id (two [] customers)).rows = [] := by decide

/-- INNER JOIN loses the orders without a customer. -/
theorem inner_loses : ¬ Verified w0 (query .inner) (two orders customers) (Post orders) :=
  Rel.refuted .id (by decide) (by unfold Post; decide)

/-- A customer number that occurs twice multiplies the order. -/
theorem fan_out : ¬ Verified w0 (query .left) (two orders [[.int 10, .str "JP"], [.int 10, .str "US"]]) (Post orders) :=
  Rel.refuted .id (by decide) (by unfold Post; decide)

end Cases.LeftJoin
