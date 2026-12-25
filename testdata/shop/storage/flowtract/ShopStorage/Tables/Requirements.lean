import Flowtract.Verify
import Flowtract.Spec
import ShopStorage.Inputs

/-! # ShopStorage.Tables.Requirements — `mart.base_tables` reads what BigQuery says about its tables -/

namespace ShopStorage.Tables

open Flowtract Flowtract.GoogleSql.Core

/-- 題名: 出力のどの行も、BigQuery のテーブルの一覧にある、あるテーブルの名前と作成の時刻である

意味: `mart.base_tables` のどの行にも、`INFORMATION_SCHEMA.TABLES` の行で、名前と作成の時刻がそれと同じものが在る。

例: 一覧に `orders` が 12 月 1 日の作成として在るときだけ、出力に、`orders` と 12 月 1 日の行が在りうる。 -/
def rows : ReqDef :=
  { target := "flowtract-fixture.mart.base_tables"
    columns := [⟨"table_name", .string⟩, ⟨"creation_time", .timestamp⟩]
    post := fun db t => ∀ r ∈ t, ∃ rows, db "flowtract-fixture.raw.INFORMATION_SCHEMA.TABLES" = some rows ∧ ∃ s ∈ rows, ∃ a b, s[2]? = some a ∧ s[4]? = some b ∧ r = [a, b] }

def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.base_tables"
      title := "Every row names a table the view of BigQuery lists."
      requirements :=
        [ { id := "O-01"
            title := "Every row names a table the view of BigQuery lists."
            conditions :=
              [ { text := "Every row names a table the view of BigQuery lists."
                  propositions := [ { id := "O-01.rows", statement := ``ShopStorage.Tables.rows } ]
                  description := {
                    scene := some {
                      who := "An administrator of a data set"
                      situation := "A list of tables is used to find old ones"
                      wants := "To look up each listed table in BigQuery" } } } ] } ] } ]

end ShopStorage.Tables
