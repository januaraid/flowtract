import Flowtract.Schema

/-!
# ShopMath.Inputs — declared schema of the external input table

The table of orders of the fictional shop, as in the fixture project (`Shop.Inputs` of
testdata/shop/dataform/flowtract). There is no real environment behind it.
-/

namespace ShopMath

open Flowtract.Schema

/-- 意味: 架空のショップのパイプラインが読む、注文の外部入力テーブルの宣言。 -/
def inputs : List Table :=
  [ { table := "flowtract-fixture.raw.orders"
      columns :=
        [ { name := "order_id", type := .int64 },
          { name := "customer_id", type := .int64 },
          { name := "amount_cents", type := .int64 },
          { name := "is_cancelled", type := .bool },
          { name := "ordered_at", type := .timestamp },
          { name := "updated_at", type := .timestamp } ] } ]

end ShopMath
