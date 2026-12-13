import Flowtract.Schema

/-!
# Shop.Inputs — declared schemas of the external input tables

The tables the fictional shop pipeline reads and does not produce: the `raw` dataset of the
invented project `flowtract-fixture`. Declared here once, in Lean, and read from the
compiled project as a literal (`flowtract-model --schemas Shop.inputs`). That the tables of
a real environment have these schemas is an outside premise; there is no real environment
behind this fixture.

The TIMESTAMP columns have no value semantics in the formal model yet: they are declared
all the same (a declaration states the real shape), are not part of the model table, and a
query that reads one is refused.
-/

namespace Shop

open Flowtract.Schema

/-- 意味: 架空のショップのパイプラインが読む外部入力テーブル（`raw` データセット）の宣言。 -/
def inputs : List Table :=
  [ { table := "flowtract-fixture.raw.orders"
      columns :=
        [ { name := "order_id", type := .int64 },
          { name := "customer_id", type := .int64 },
          { name := "amount_cents", type := .int64 },
          { name := "is_cancelled", type := .bool },
          { name := "ordered_at", type := .timestamp },
          { name := "updated_at", type := .timestamp } ] },
    { table := "flowtract-fixture.raw.customers"
      columns :=
        [ { name := "customer_id", type := .int64 },
          { name := "country", type := .string },
          { name := "is_test", type := .bool } ] },
    { table := "flowtract-fixture.raw.order_events"
      columns :=
        [ { name := "event_id", type := .int64 },
          { name := "order_id", type := .int64 },
          { name := "event_type", type := .string },
          { name := "occurred_at", type := .timestamp } ] } ]

end Shop
