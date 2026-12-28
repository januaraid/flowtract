import ShopReadings.Goals
import Flowtract.GoogleSql.Core.Several
import Flowtract.GoogleSql.Core.Keeps

/-!
# ShopReadings.Proofs — proofs about an input that two statements read

`mart.customers` and `mart.sales` find `raw.orders` each in its own state. Nothing below says that the two states are equal: the proof takes the rows that the
statement of `mart.sales` read (`Goals.model` has them under the name `raw.orders@mart.sales`) and never looks at the others.

* `sales_shape`: the rows of the final table are the valid orders of that reading, each with its number, its amount and one more value.
* `orderNumberKnown` and `amountPositive` follow for each row; their statements name no reading.
* `amountsAddUp` compares with the orders of that reading, which its statement names.
* `oldOrdersMatch` writes the plain name, which has the rows of one of the two readings, and nothing says of which (`Goals.model.among`). The proof takes any of
  them and carries a row of the reading of `mart.sales` over with the premise `oldOrdersFixed`.
-/

namespace ShopReadings

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

namespace ProofAux

/-- The WHERE condition of both tables: `NOT is_cancelled AND 0 < amount_cents`. -/
abbrev keeps : Expr := .conn false [.call .not [.col 3], .call .lt [.lit .int64 (Value.int 0), .col 2]]

/-- The query of `mart.customers` as the core runs it. -/
abbrev customers : Rel := .agg [.col 1] [] (.filter keeps (.scan "flowtract-fixture.raw.orders@flowtract-fixture.mart.customers"))

/-- `order.customer_id IN (SELECT customer_id FROM mart.customers)`. -/
abbrev listed : Rel :=
  .project [.ite (.col 0) (.lit .bool (some (.bool true))) (.ite (.col 1) (.lit .bool none) (.lit .bool (some (.bool false))))]
    (.agg [] [⟨.max, [.call .eq [.outer 4, .col 0]]⟩, ⟨.max, [.call .isNull [.call .eq [.outer 4, .col 0]]]⟩] (.scan "flowtract-fixture.mart.customers"))

/-- The query of `mart.sales` as the core runs it. -/
abbrev sales : Rel :=
  .project [.col 0, .col 2, .col 5] (.apply .scalar 5 listed
    (.project [.col 0, .col 1, .col 2, .col 3, .col 1] (.filter keeps (.scan "flowtract-fixture.raw.orders@flowtract-fixture.mart.sales"))))

/-- A row of the declared shape: the order number is known. -/
abbrev Order (r : Row) : Prop :=
  ∃ (a : Int) (b c d : Value), r = [Value.int a, b, c, d] ∧ c.HasType .int64 ∧ d.HasType .bool

/-- An order that the condition keeps is valid, and its amount is a positive number; one that it drops counts 0. -/
theorem keeps_iff (env : Env) {r : Row} (h : Order r) :
    if (keeps.eval env (Row.full []) r.full).val.isTrue then ∃ n : Int, r[2]? = some (Value.int n) ∧ 0 < n ∧ validAmount r = n
    else validAmount r = 0 := by
  obtain ⟨a, b, c, d, rfl, hc, hd⟩ := h
  rcases Value.int_cases hc with rfl | ⟨n, rfl, -⟩ <;> rcases Value.bool_cases hd with rfl | ⟨_ | _, rfl⟩ <;>
    first
    | rfl
    | (by_cases hn : 0 < n <;>
        simp [Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, Fn.app, strict1, strict2, cmp, ltD,
          EDen.conn, EDen.is, Value.isBoolish, Value.isTrue, Value.int, validAmount, hn])

/-- What a condition keeps adds up to the whole, if every dropped row counts 0. -/
theorem sum_filter {α : Type} (p : α → Bool) (f : α → Int) : ∀ l : List α, (∀ x ∈ l, p x = false → f x = 0) → ((l.filter p).map f).sum = (l.map f).sum
  | [], _ => rfl
  | x :: l, h => by
    have ih := sum_filter p f l fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases hp : p x
    · simp [hp, ih, h x List.mem_cons_self hp]
    · simp [hp, ih]

/-- **The rows of `mart.sales`.** They are made of the valid orders that its statement read: number, amount, and one more value. -/
theorem sales_shape {w : World} {db : Database} {ch : Choice} {s : Site} {orders : Table}
    (ho : db "flowtract-fixture.raw.orders@flowtract-fixture.mart.sales" = some orders) (hr : ∀ r ∈ orders, Order r) (he : (sales.den w db ch s (Row.full [])).errs = []) :
    ∃ kept : List (Row × Value), (∀ x ∈ kept, x.1 ∈ orders ∧ ∃ n : Int, x.1[2]? = some (Value.int n) ∧ 0 < n ∧ validAmount x.1 = n) ∧
      (kept.map fun x => validAmount x.1).sum = (orders.map validAmount).sum ∧
      (sales.den w db ch s (Row.full [])).rows = kept.map fun x => [x.1.getD 0 none, x.1.getD 2 none, x.2] := by
  obtain ⟨h1, e1⟩ := Rel.project_rows (o := []) he
  obtain ⟨h2, -, e2⟩ := Rel.apply_rows (o := []) h1
  obtain ⟨v, e2⟩ : ∃ v : Row × Nat → Value, _ = List.map (fun x : Row × Nat => x.1 ++ [v x]) _ := ⟨_, e2⟩
  obtain ⟨h3, e3⟩ := Rel.project_rows (o := []) h2
  obtain ⟨-, e4⟩ := Rel.filter_rows (o := []) h3
  have hp := Rel.scan_rows (w := w) (ch := ((((ch.kid 0).kid 0).kid 0).kid 0)) (s := ((((s.at 0).at 0).at 0).under keeps.drops)) (out := Row.full []) ho
  rw [e1, e2, e3, e4]
  generalize Den.rows _ = rows at hp ⊢
  have hr' : ∀ r ∈ rows, Order r := fun r h => hr r (hp.mem_iff.1 h)
  simp only [List.zipIdx_map, List.map_map]
  refine ⟨((rows.filter fun r => (keeps.eval w.env (Row.full []) r.full).val.isTrue).zipIdx.map fun x => (x.1, v (rowOf (exprsOf w.env (Row.full []) [.col 0, .col 1, .col 2, .col 3, .col 1]) x.1, x.2))), ?_, ?_, ?_⟩
  rotate_left 2
  · rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨a, b, c, d, e, -, -⟩ := hr' x.1 (List.mem_filter.1 (List.fst_mem_of_mem_zipIdx hx)).1
    obtain ⟨r, i⟩ := x
    cases e
    rfl
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hm, hk⟩ := List.mem_filter.1 (List.fst_mem_of_mem_zipIdx hy)
    have := keeps_iff w.env (hr' _ hm)
    rw [ite_eq_left hk] at this
    exact ⟨hp.mem_iff.1 hm, this⟩
  · rw [List.map_map]
    refine (congrArg List.sum (zipIdx_map_with validAmount _ 0)).trans ?_
    rw [sum_filter _ _ _ fun r h hn => by
      have := keeps_iff w.env (hr' r h)
      rwa [ite_eq_right (by simpa using hn)] at this]
    exact (hp.map validAmount).foldr_eq' (fun _ _ _ _ _ => by omega) 0

/-- Normal execution and the statement `d`, as one proposition (`goals_iff`). -/
abbrev Both (as : List AssumptionDef) (d : ReqDef) : Prop :=
  Closure.Goal (Goals.model.decls []) Goals.model.required Goals.model.nodes Goals.model.target (assumeOf Goals.model as) (postOf d)

/-- **Normal execution and any statement that holds of every order of the final table's rows.** The orders that `mart.customers` read are not mentioned. -/
theorem sales_goal {as : List AssumptionDef} (d : ReqDef)
    (h : ∀ {_ : RunMoment} db orders t (kept : List (Row × Value)), Admissible Goals.model as db → NamedBy Goals.model.among db → db ordersOfSales = some orders → (∀ r ∈ orders, Order r) →
      (∀ x ∈ kept, x.1 ∈ orders ∧ ∃ n : Int, x.1[2]? = some (Value.int n) ∧ 0 < n ∧ validAmount x.1 = n) →
      (kept.map fun x => validAmount x.1).sum = (orders.map validAmount).sum →
      (kept.map fun x => [x.1.getD 0 none, x.1.getD 2 none, x.2]).Perm t → d.post db t)
    (same : d.target = Goals.model.target := by rfl) : Both as d := by
  refine Closure.Goal.tables fun E db _ _ _ ha => ?_
  obtain ⟨orders, ho, hrows⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  replace ho : db ordersOfSales = some orders := ho
  have hr : ∀ r ∈ orders, Order r := fun r hm => by
    obtain ⟨hs, hn⟩ := hrows r hm
    replace hn := hn (by decide)
    have ht : r.Typed [.int64, .int64, .int64, .bool] := hs.typed
    match r, ht, hn with
    | [a, b, c, d], ht, hn =>
      simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at ht
      rcases Value.int_cases ht.1 with rfl | ⟨n, rfl, -⟩
      · cases hn
      · exact ⟨n, b, c, d, rfl, ht.2.2.1, ht.2.2.2.1⟩
  refine Closure.Steps.table customers fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ _ _ => ?_⟩
  refine Closure.Steps.table sales fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he t ht => ⟨t, rfl, ?_⟩⟩
  obtain ⟨kept, h1, h2, h3⟩ := sales_shape ((ite_eq_right (by decide)).trans ho) hr he
  have m : Goals.model.moment E = ⟨E.day d.target, E.day⟩ := by rw [same]
  exact h db orders t kept (m ▸ ha.1) ha.2.1.2 ho hr h1 h2 (h3 ▸ ht)

end ProofAux

/-- Proof of SALES-01.order-number, whichever reading is meant. -/
theorem orderNumber_goal {as : List AssumptionDef} : ProofAux.Both as orderNumberKnown := ProofAux.sales_goal orderNumberKnown fun _ _ _ kept _ _ _ hr h1 _ hp row hrow => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hp.mem_iff.2 hrow)
  obtain ⟨a, b, c, d, e, -, -⟩ := hr _ (h1 x hx).1
  exact ⟨a, by rw [e]; rfl⟩

theorem orderNumber_post : Goals.«SALES-01.order-number».post := (goals_iff.2 orderNumber_goal).2

/-- Proof of SALES-01.amount-positive, whichever reading is meant. -/
theorem amountPositive_post : Goals.«SALES-01.amount-positive».post :=
  (goals_iff.2 <| ProofAux.sales_goal amountPositive fun _ _ _ kept _ _ _ _ h1 _ hp row hrow => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hp.mem_iff.2 hrow)
    obtain ⟨-, n, hn, h0, -⟩ := h1 x hx
    exact ⟨n, by simp [List.getD_eq_getElem?_getD, hn], h0⟩).2

/-- Proof of SALES-02.total, about the orders that the statement of `mart.sales` read. -/
theorem total_post : Goals.«SALES-02.total».post :=
  (goals_iff.2 <| ProofAux.sales_goal amountsAddUp fun _ orders t kept _ _ ho _ h1 h2 hp => by
    refine ⟨orders, ho, ((hp.map salesAmount).foldr_eq' (fun _ _ _ _ _ => by omega) 0).symm.trans ?_⟩
    refine Eq.trans (congrArg List.sum ?_) h2
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨-, n, hn, -, hv⟩ := h1 x hx
    simp [salesAmount, List.getD_eq_getElem?_getD, hn, hv, Value.int]).2

/-- Proof of SALES-02.old-orders. The plain name `raw.orders` has the rows of one of the two readings; whichever it is, an old order is in both. -/
theorem oldOrders_post : Goals.«SALES-02.old-orders».post :=
  (goals_iff.2 <| ProofAux.sales_goal oldOrdersMatch fun db orders t kept ha hn ho _ h1 _ hp => by
    obtain ⟨name, hname, same⟩ := hn _ List.mem_cons_self
    obtain ⟨plain, hplain, -⟩ := inputsConform_iff.1 ha.1 _ List.mem_cons_self
    replace hplain : db "flowtract-fixture.raw.orders" = some plain := hplain
    have there : ∀ r ∈ oldOrdersFixed.tables, (db r).isSome := fun r hr => by
      rcases List.mem_cons.1 hr with rfl | hr
      · obtain ⟨_, h, -⟩ := inputsConform_iff.1 ha.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
        exact Option.isSome_iff_exists.2 ⟨_, h⟩
      · obtain rfl := List.mem_singleton.1 hr
        exact Option.isSome_iff_exists.2 ⟨_, ho⟩
    have fixed := (fixedRows_holds there).1 (ha.2 _ List.mem_cons_self) ordersOfSales (List.mem_cons_of_mem _ List.mem_cons_self) name hname orders plain ho
      (same.symm.trans hplain)
    refine ⟨plain, hplain, fun row hrow old => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hp.mem_iff.2 hrow)
    obtain ⟨hm, n, hn, -, hv⟩ := h1 x hx
    obtain ⟨number, e⟩ : ∃ v, x.1[0]? = some v := by
      cases hx0 : x.1 with
      | nil => rw [hx0] at hn; cases hn
      | cons v _ => exact ⟨v, rfl⟩
    have hold : isOld x.1 = true := by simpa [isOld, List.getD_eq_getElem?_getD, e] using old
    refine ⟨x.1, (List.mem_filter.1 (fixed.mem_iff.1 (List.mem_filter.2 ⟨hm, hold⟩))).1, ?_, ?_⟩
    · simp [List.getD_eq_getElem?_getD, e]
    · simp [salesAmount, List.getD_eq_getElem?_getD, hn, hv, Value.int]).2

/-- Proof of normal execution: no expression of the two queries can fail on rows of the declared types. -/
theorem normalExecution_run : Goals.normalExecution := (goals_iff.2 orderNumber_goal).1

/-- The premises can hold together, also for readings that differ: the statement of `mart.sales` finds one order more than that of `mart.customers`. -/
theorem premises_sat : satShown Goals.model [] [] .filled := by
  refine satShown_of_input (by decide) nofun (by decide)
    (fun n =>
      if n = "flowtract-fixture.raw.orders" then some [[Value.int 1, Value.int 10, Value.int 500, Value.bool false]] else
      if n = "flowtract-fixture.raw.orders@flowtract-fixture.mart.customers" then some [[Value.int 1, Value.int 10, Value.int 500, Value.bool false]] else
      if n = ordersOfSales then
        some [[Value.int 1, Value.int 10, Value.int 500, Value.bool false], [Value.int 2, Value.int 11, Value.int 300, Value.bool false]] else none)
    ⟨inputsConform_iff.2 fun t ht => ?_, nofun⟩ (by unfold AllFilled Goals.model; decide)
  simp only [Goals.model, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> exact ⟨_, rfl, by decide⟩

/-- The premise `oldOrdersFixed` can hold too, while a new order arrives between the two statements. -/
theorem fixed_sat : satShown Goals.model [] [oldOrdersFixed] .filled := by
  let old : Row := [Value.int 1, Value.int 10, Value.int 500, Value.bool false]
  let new : Row := [Value.int 2000, Value.int 11, Value.int 300, Value.bool false]
  refine satShown_of_input (by decide) nofun (by decide)
    (fun n =>
      if n = "flowtract-fixture.raw.orders" then some [old] else
      if n = "flowtract-fixture.raw.orders@flowtract-fixture.mart.customers" then some [old] else
      if n = ordersOfSales then some [old, new] else none)
    ⟨inputsConform_iff.2 fun t ht => ?_, fun a ha => ?_⟩ (by unfold AllFilled Goals.model; decide)
  · simp only [Goals.model, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> exact ⟨_, rfl, by decide⟩
  · obtain rfl := List.mem_singleton.1 ha
    refine (fixedRows_holds (by decide)).2 fun r hr s hs a b h1 h2 => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hs
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> cases h1 <;> cases h2 <;> decide

/-- 意味: 要件体系 `ShopReadings.systems` の証拠の一覧。命題ごとに、目標の定理と充足可能性の定理。 -/
def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "SALES-01.order-number", proof := ``ShopReadings.orderNumber_post, witness := ``ShopReadings.premises_sat },
    { proposition := "SALES-01.amount-positive", proof := ``ShopReadings.amountPositive_post, witness := ``ShopReadings.premises_sat },
    { proposition := "SALES-02.total", proof := ``ShopReadings.total_post, witness := ``ShopReadings.premises_sat },
    { proposition := "SALES-02.old-orders", proof := ``ShopReadings.oldOrders_post, used := [``ShopReadings.oldOrdersFixed], witness := ``ShopReadings.fixed_sat },
    { proposition := "flowtract:normal-execution", kind := .success, proof := ``ShopReadings.normalExecution_run, used := [``ShopReadings.oldOrdersFixed], witness := ``ShopReadings.fixed_sat } ]

end ShopReadings
