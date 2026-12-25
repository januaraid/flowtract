import Flowtract.Schema

/-! # Own.Inputs — declared input tables of three small targets: a view of BigQuery about tables, a table at an earlier point in time, and the input of a table whose old rows expire -/

namespace Own
open Flowtract.Schema

def inputsMeta : List Table :=
  [ { table := "flowtract-fixture.raw.INFORMATION_SCHEMA.TABLES"
      columns := [ { name := "table_catalog", type := .string }, { name := "table_schema", type := .string }, { name := "table_name", type := .string },
        { name := "table_type", type := .string }, { name := "creation_time", type := .timestamp } ] } ]

def inputsPast : List Table :=
  [ { table := "flowtract-fixture.raw.orders"
      columns := [ { name := "order_id", type := .int64 }, { name := "amount", type := .int64 }, { name := "day", type := .date } ] },
    { table := "flowtract-fixture.raw.orders@past"
      columns := [ { name := "order_id", type := .int64 }, { name := "amount", type := .int64 }, { name := "day", type := .date } ] } ]

def inputsAged : List Table :=
  [ { table := "flowtract-fixture.raw.orders"
      columns := [ { name := "order_id", type := .int64 }, { name := "amount", type := .int64 }, { name := "day", type := .date } ] } ]

end Own
