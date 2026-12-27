import Flowtract.Schema

def Shop.inputs : List Flowtract.Schema.Table := [
  { table := "flowtract-fixture.raw.orders"
    columns := [
      { name := "order_id", type := .int64, mode := .required },
      { name := "customer_id", type := .int64 },
      { name := "status", type := .string },
      { name := "amount", type := .numeric },
      { name := "ordered_at", type := .timestamp },
      { name := "updated_at", type := .timestamp } ] },
  { table := "flowtract-fixture.raw.customers"
    columns := [
      { name := "customer_id", type := .int64, mode := .required },
      { name := "email", type := .string },
      { name := "country", type := .string },
      { name := "updated_at", type := .timestamp } ] } ]
