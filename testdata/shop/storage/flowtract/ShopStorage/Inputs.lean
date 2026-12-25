import Flowtract.Schema

/-!
# ShopStorage.Inputs — the external input tables

One list for all targets of the project; a target gets premises only about the tables its closure reads. `INFORMATION_SCHEMA.TABLES` is a view of
BigQuery and declared like a table. `raw.orders@past` is `raw.orders` as it was at the time a `FOR SYSTEM_TIME AS OF` names; its columns have
to be those of the table.
-/

namespace ShopStorage
open Flowtract.Schema

/-- 意味: 外部の入力テーブルの宣言。 -/
def inputs : List Table :=
  [ { table := "flowtract-fixture.raw.orders"
      columns := [ { name := "order_id", type := .int64 }, { name := "amount", type := .int64 }, { name := "day", type := .date } ] },
    { table := "flowtract-fixture.raw.orders@past"
      columns := [ { name := "order_id", type := .int64 }, { name := "amount", type := .int64 }, { name := "day", type := .date } ] },
    { table := "flowtract-fixture.raw.INFORMATION_SCHEMA.TABLES"
      columns := [ { name := "table_catalog", type := .string }, { name := "table_schema", type := .string }, { name := "table_name", type := .string },
        { name := "table_type", type := .string }, { name := "creation_time", type := .timestamp } ] } ]

end ShopStorage
