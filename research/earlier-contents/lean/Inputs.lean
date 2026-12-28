import Flowtract.Schema
namespace Day
open Flowtract.Schema
def inputs : List Table :=
  [ { table := "demo-shop.raw.orders", columns := [{ name := "order_id", type := .int64 }, { name := "amount", type := .int64 }] },
    { table := "demo-shop.mart.final (before)", columns := [{ name := "order_id", type := .int64 }, { name := "amount", type := .int64 }] } ]
end Day
