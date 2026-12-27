import Shop.Goals
import Flowtract.Verify.Toolbox

namespace Shop.Proofs
open Flowtract Flowtract.Verify Flowtract.GoogleSql.Core

/-- An order that is in the table from the run before, and no order with the status 'reset'. -/
def again : Counterexample where
  inputs := [("flowtract-fixture.raw.orders", [[Value.int 1, Value.str "paid", Value.int 100, some (.date 20790)]]),
             ("flowtract-fixture.raw.orders@flowtract-fixture.mart.last_state/flowtract_if_0", [[Value.int 1, Value.str "paid", Value.int 100, some (.date 20790)]]),
             ("flowtract-fixture.raw.orders@flowtract-fixture.mart.last_state/flowtract-fixture.mart.last_state(1/2)", [[Value.int 1, Value.str "paid", Value.int 100, some (.date 20790)]]),
             ("flowtract-fixture.raw.orders@flowtract-fixture.mart.last_state/flowtract-fixture.mart.last_state(2/2)", [[Value.int 1, Value.str "paid", Value.int 100, some (.date 20790)]]),
             ("flowtract-fixture.mart.last_state", [[Value.int 1, Value.str "new"]])]
  shown := .failure .argument
  cause := some ⟨"flowtract-fixture.mart.last_state@after@8#keyed", ⟨[0], some 1, [2], [some (some (.bool false))], .argument⟩⟩
  note := "ELSE の INSERT が、表にすでにある注文をもう一度追加する。"

theorem again_refutes : Program.runRefutes Shop.Goals.program [] [Shop.keyedBefore] again :=
  ⟨by decide +kernel, runRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel) (conforms_nil rfl)
    (by
      intro a ha
      obtain rfl := List.mem_singleton.1 ha
      refine stateSatisfies_holds.2 fun rows h => ?_
      obtain rfl := Option.some.inj h
      exact ⟨by simp [Value.int], by decide +kernel⟩)
    (by same_run)⟩

end Shop.Proofs

def Shop.evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "flowtract:normal-execution", kind := .success, counterexample := some ``Shop.Proofs.again, proof := ``Shop.Proofs.again_refutes } ]
