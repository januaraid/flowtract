import Flowtract.Verify
import Flowtract.Spec
import Own.Inputs

/-! # Own.Past.Requirements — one statement about `mart.a` -/

namespace Own.Past

open Flowtract Flowtract.GoogleSql.Core

/-- 意味: 最終テーブルは、過去の時点の注文の、番号と金額を、1 行に 1 行ずつ持つ。 -/
def rows : ReqDef :=
  { target := "flowtract-fixture.mart.a"
    columns := [⟨"order_id", .int64⟩, ⟨"amount", .int64⟩]
    post := fun db t => ∃ rows, db "flowtract-fixture.raw.orders@past" = some rows ∧ t.Perm (rows.map fun s => [(s[0]?).getD none, (s[1]?).getD none]) }

def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.a"
      title := "Exactly the orders of the earlier point in time."
      requirements :=
        [ { id := "O-01"
            title := "Exactly the orders of the earlier point in time."
            conditions :=
              [ { text := "Exactly the orders of the earlier point in time."
                  propositions := [ { id := "O-01.rows", statement := ``Own.Past.rows } ]
                  description := {
                    scene := some {
                      who := "An analyst who compares two days"
                      situation := "The orders changed since yesterday"
                      wants := "To see the orders as they were" } } } ] } ] } ]

end Own.Past
