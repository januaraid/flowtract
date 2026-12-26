import Shop.LateOrderTest.Goals
import Flowtract.Verify.Counterexample

/-!
# Shop.LateOrderTest.Proofs — counterexamples in which the table is there before the run

`inputs` names `mart.orders_current` with its rows before the run, so both are counterexamples to an update, not to the creation.
A counterexample is one in the formal model. Nothing here was run on BigQuery.
-/

namespace Shop.LateOrderTest

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify Shop.IncrementalTest

namespace Proofs

/-- Order 2 arrives late: it was updated before order 1, which the table already has. -/
def lateOrder : Counterexample :=
  { inputs := [("flowtract-fixture.raw.orders",
      [[Value.int 1, Value.int 3, Value.int 500, Value.bool false, some (.timestamp 0), some (.timestamp 100)],
       [Value.int 2, Value.int 3, Value.int 700, Value.bool false, some (.timestamp 0), some (.timestamp 50)]]),
     ("flowtract-fixture.mart.orders_current",
      [[Value.int 1, Value.int 3, Value.int 500, Value.bool false, some (.timestamp 100)]])]
    shown := .success [[Value.int 1, Value.int 3, Value.int 500, Value.bool false, some (.timestamp 100)]]
    note := "Order 2 was updated before the newest order in the table, so the run does not read it." }

/-- The order in the table is cancelled in the source. -/
def cancelledOrder : Counterexample :=
  { inputs := [("flowtract-fixture.raw.orders",
      [[Value.int 1, Value.int 3, Value.int 500, Value.bool true, some (.timestamp 0), some (.timestamp 100)]]),
     ("flowtract-fixture.mart.orders_current",
      [[Value.int 1, Value.int 3, Value.int 500, Value.bool false, some (.timestamp 50)]])]
    shown := .success [[Value.int 1, Value.int 3, Value.int 500, Value.bool true, some (.timestamp 100)]]
    note := "The run writes the cancelled state of the order into the table." }

theorem keyed_of {t : Table} (h : (t.all fun r => match r[0]? with | some (some (Datum.int _)) => true | _ => false) = true)
    (hn : (t.map (·[0]?)).Nodup) : Keyed t := by
  refine ⟨fun r hr => ?_, hn⟩
  have := List.all_eq_true.1 h r hr
  split at this
  · rename_i n e; exact ⟨n, e⟩
  · cases this

/-- Both assumptions, for data whose two tables have unique order numbers. -/
theorem assumed {_ : RunMoment} {cx : Counterexample} {o c : Table} (ho : cx.db "flowtract-fixture.raw.orders" = some o)
    (hc : cx.db "flowtract-fixture.mart.orders_current" = some c) (ko : Keyed o) (kc : Keyed c) :
    ∀ a ∈ [ordersKeyed, currentKeyed], a.holds cx.db := by
  intro a ha
  rcases List.mem_cons.1 ha with rfl | ha
  · exact stateSatisfies_holds.2 fun t h => by cases ho.symm.trans h; exact ko
  · obtain rfl := List.mem_singleton.1 ha
    exact stateSatisfies_holds.2 fun t h => by cases hc.symm.trans h; exact kc

theorem lateOrder_refutes : Program.postRefutes Goals.program [] everyOrder [ordersKeyed, currentKeyed] lateOrder :=
  ⟨by decide, postRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel) (conforms_nil rfl)
    (assumed rfl rfl (keyed_of rfl (by decide)) (keyed_of rfl (by decide))) (by same_run) fun h => by
      obtain ⟨r, hr, e⟩ := h _ rfl _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
      cases List.mem_singleton.1 hr
      cases e⟩

theorem cancelledOrder_refutes : Program.postRefutes Goals.program [] noneCancelled [ordersKeyed, currentKeyed] cancelledOrder :=
  ⟨by decide, postRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel) (conforms_nil rfl)
    (assumed rfl rfl (keyed_of rfl (by decide)) (keyed_of rfl (by decide))) (by same_run) fun h =>
      h _ (List.mem_singleton.2 rfl) rfl⟩

end Proofs

/-- 意味: 2 つの命題への反例。どちらも、テーブルが実行の前から在る場合のものである。 -/
def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "L-01.every"
      counterexample := some ``Shop.LateOrderTest.Proofs.lateOrder
      proof := ``Shop.LateOrderTest.Proofs.lateOrder_refutes },
    { proposition := "L-01.none-cancelled"
      counterexample := some ``Shop.LateOrderTest.Proofs.cancelledOrder
      proof := ``Shop.LateOrderTest.Proofs.cancelledOrder_refutes } ]

end Shop.LateOrderTest
