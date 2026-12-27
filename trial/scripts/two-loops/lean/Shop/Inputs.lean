import Flowtract.Schema
namespace Shop
open Flowtract.Schema
def inputs : List Table :=
  [ { table := "flowtract-fixture.raw.orders"
      columns := [ { name := "order_id", type := .int64, mode := .required }, { name := "status", type := .string },
        { name := "amount_cents", type := .int64 }, { name := "ordered_on", type := .date } ] } ]
end Shop
