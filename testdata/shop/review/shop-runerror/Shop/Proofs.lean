import Shop.Goals
import Flowtract.Verify.Counterexample

namespace Shop.Cx

open Flowtract Flowtract.GoogleSql Flowtract.Verify

def boundAmount : Counterexample :=
  { inputs := [("flowtract-fixture.raw.orders", [[Value.int (1), Value.int (10), Value.int (9223372036854775807), Value.bool false]])]
    outcome := .failure
    note := "The computed amount is outside INT64 for this order."
    cause := some { node := "flowtract-fixture.mart.valid_orders", part := .select 2, row := [Value.int (1), Value.int (10), Value.int (9223372036854775807), Value.bool false], error := .overflow, call := some (⟨"$add", false⟩, [Value.int (9223372036854775807), Value.int (1)]) } }

theorem boundAmount_refutes : runRefutes Shop.Goals.model [] boundAmount :=
  runRefutes_of_runs (by decide) (by simp) rfl

end Shop.Cx

namespace Shop

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "flowtract:normal-execution", kind := .success, counterexample := some ``Shop.Cx.boundAmount, proof := ``Shop.Cx.boundAmount_refutes } ]

end Shop
