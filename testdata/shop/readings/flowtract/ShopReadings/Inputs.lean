import Flowtract.Schema

/-! # ShopReadings.Inputs — the declared schema of the only external input table -/

namespace ShopReadings

open Flowtract.Schema

/-- 意味: 外部入力テーブル `raw.orders` の宣言。注文番号と顧客番号は REQUIRED。 -/
def inputs : List Table :=
  [ { table := "flowtract-fixture.raw.orders"
      columns :=
        [ { name := "order_id", type := .int64, mode := .required },
          { name := "customer_id", type := .int64, mode := .required },
          { name := "amount_cents", type := .int64 },
          { name := "is_cancelled", type := .bool } ] } ]

end ShopReadings
