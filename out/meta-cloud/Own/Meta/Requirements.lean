import Flowtract.Verify
import Flowtract.Spec
import Own.Inputs

/-! # Own.Meta.Requirements — one statement about `mart.a` -/

namespace Own.Meta

open Flowtract Flowtract.GoogleSql.Core

/-- 意味: 最終テーブルのどの行も、BigQuery のテーブルの一覧の、ある行の名前と作成の時刻である。 -/
def rows : ReqDef :=
  { target := "flowtract-fixture.mart.a"
    columns := [⟨"table_name", .string⟩, ⟨"creation_time", .timestamp⟩]
    post := fun db t => ∀ r ∈ t, ∃ rows, db "flowtract-fixture.raw.INFORMATION_SCHEMA.TABLES" = some rows ∧ ∃ s ∈ rows, ∃ a b, s[2]? = some a ∧ s[4]? = some b ∧ r = [a, b] }

def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.a"
      title := "Every row names a table the view of BigQuery lists."
      requirements :=
        [ { id := "O-01"
            title := "Every row names a table the view of BigQuery lists."
            conditions :=
              [ { text := "Every row names a table the view of BigQuery lists."
                  propositions := [ { id := "O-01.rows", statement := ``Own.Meta.rows } ]
                  description := {
                    scene := some {
                      who := "An administrator of a data set"
                      situation := "A list of tables is used to find old ones"
                      wants := "To look up each listed table in BigQuery" } } } ] } ] } ]

end Own.Meta
