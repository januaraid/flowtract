import Shop.Goals
import Flowtract.Verify.Counterexample

namespace Shop.Cx

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

def boundAmount : Counterexample :=
  { inputs := [("flowtract-fixture.raw.orders", [[Value.int (1), Value.int (10), Value.int (9223372036854775807), Value.bool false, some (.timestamp 1700000000000000), some (.timestamp 1700000000000000)]])]
    shown := .failure .overflow
    note := "The computed amount is outside INT64 for this order."
    cause := some ⟨"flowtract-fixture.mart.valid_orders", ⟨[], some 2, [], [some (Value.int (1)), some (Value.int (10)), some (Value.int (9223372036854775807)), some (Value.bool false), some (some (.timestamp 1700000000000000)), some (some (.timestamp 1700000000000000))], .overflow⟩⟩ }

theorem boundAmount_refutes : runRefutes Shop.Goals.model [] [] boundAmount :=
  runRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel) (conforms_nil rfl) nofun (by same_run)

end Shop.Cx

namespace Shop

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "flowtract:normal-execution", kind := .success, counterexample := some ``Shop.Cx.boundAmount, proof := ``Shop.Cx.boundAmount_refutes } ]

end Shop
