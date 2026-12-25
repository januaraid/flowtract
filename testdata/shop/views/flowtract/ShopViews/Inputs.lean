import Flowtract.Schema

/-! # ShopViews.Inputs — the declared schema of the only external input table -/

namespace ShopViews

open Flowtract.Schema

/-- 意味: 外部入力テーブル `raw.customers` の宣言。顧客番号は REQUIRED。 -/
def inputs : List Table :=
  [ { table := "flowtract-fixture.raw.customers"
      columns := [ { name := "customer_id", type := .int64, mode := .required } ] } ]

end ShopViews
