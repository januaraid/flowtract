import Shop.CounterexampleTest.Goals
import Flowtract.Verify.Counterexample

/-!
# Shop.CounterexampleTest.Proofs — a counterexample, and its evidence

The statement `Shop.CounterexampleTest.amountsAtLeastHundred` is not satisfied by the SQL
of the fixture. This module shows it with a counterexample: the data (`oneCentOrder`: one
order of 1 cent, and the run in which it is put into the final table) and the theorem
that these data are a counterexample of the model of the run
(`oneCentOrder_refutes`). `flowtract verify` reads the data as written, generates the
model again from the compiled artifacts and asks the Lean kernel whether the theorem
proves the refutation for that model, that statement and those data; it then reports the
counterexample and ends with exit code 1.

A counterexample is one in the formal model. Nothing here was run on BigQuery.
-/

namespace Shop.CounterexampleTest.Proofs

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

/-- One order of 1 cent that is not cancelled; the final table holds its row. -/
def oneCentOrder : Counterexample :=
  { inputs := [("flowtract-fixture.raw.orders",
      [[Value.int 7, Value.int 3, Value.int 1, Value.bool false, some (.timestamp 0), some (.timestamp 0)]])]
    shown := .success [[Value.int 7, Value.int 3, Value.int 1]]
    note := "An order of 1 cent is a valid order, so its amount, which is below 100, is in the final table." }

theorem oneCentOrder_refutes :
    postRefutes Shop.CounterexampleTest.Goals.model [] Shop.CounterexampleTest.amountsAtLeastHundred []
      oneCentOrder :=
  postRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel) (conforms_nil rfl) nofun (by same_run) (by
    intro h
    obtain ⟨amount, ha, hle⟩ := h _ (List.mem_singleton.2 rfl)
    cases ha
    omega)

end Shop.CounterexampleTest.Proofs

namespace Shop.CounterexampleTest

/-- 意味: 小さな要件体系の証拠。命題 `X-01.at-least-100` に対する反例 1 件（データと、それが反例であることの
定理）。ほかの命題の証明は無い。 -/
def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "X-01.at-least-100"
      counterexample := some ``Shop.CounterexampleTest.Proofs.oneCentOrder
      proof := ``Shop.CounterexampleTest.Proofs.oneCentOrder_refutes } ]

end Shop.CounterexampleTest
