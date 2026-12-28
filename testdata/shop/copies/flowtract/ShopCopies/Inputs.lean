import Flowtract.Schema

/-!
# ShopCopies.Inputs — declared schemas of the external input tables

The one table the models of this fixture read. That a real environment has it is an outside premise; there is no real environment
behind this fixture.
-/

namespace ShopCopies

open Flowtract.Schema

/-- 意味: 架空のショップのパイプラインが読む外部入力テーブル（`raw` データセット）の宣言。 -/
def inputs : List Table :=
  [ { table := "flowtract-fixture.raw.sales"
      columns :=
        [ { name := "sale_id", type := .int64 },
          { name := "sold_on", type := .date },
          { name := "sold_at", type := .timestamp },
          { name := "sold_local", type := .datetime },
          { name := "amount_cents", type := .int64 },
          { name := "is_cancelled", type := .bool } ] } ]

end ShopCopies
