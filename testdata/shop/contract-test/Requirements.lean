import Flowtract.Verify
import Flowtract.Spec
import Shop.Inputs

/-!
# Shop.ContractTest.Requirements — a requirement of a table with predicted scores, and a contract

An example of a pipeline that calls processing whose inside Flowtract does not know: a
prediction of BigQuery ML. The project declares what it relies on as a contract
(`churnPrediction`); nothing else about the model is available to a proof. Everything is
fictional; there is no such model.
-/

namespace Shop.ContractTest

open Flowtract Flowtract.GoogleSql.Core

/-- 題名: 解約予測は、入力の 1 行に 1 行を返し、失敗しない

意味: `ML.PREDICT` でモデル `flowtract-fixture.ml.churn` を呼ぶときの契約。入力の 1 行ごとに 1 回呼ばれ、
`score` の列を付けた 1 行を返す。失敗はしない。スコアの値については何も約束しない（NULL でもありうる）。
同じ入力に同じスコアを返すことも約束しない。 -/
def churnPrediction : Contract where
  callee := { fn := "ML.PREDICT", model := some "flowtract-fixture.ml.churn" }
  form := .rowwise [.int64] [("score", .float64)]
  inputs := ["customer_id"]
  rows := { min := 1, max := some 1 }
  fails := Clause.never

/-- 意味: このプロジェクトが宣言する、外部処理の契約の一覧。 -/
def contracts : List Contract := [churnPrediction]

/-- 題名: 顧客の一覧があり、どの顧客番号も、最終テーブルに、顧客の一覧と同じ回数だけ現れる -/
def everyCustomerOnce : ReqDef :=
  { target := "flowtract-fixture.mart.valid_orders"
    columns := [⟨"customer_id", .int64⟩, ⟨"score", .float64⟩]
    post := fun db output => ∃ customers, db "flowtract-fixture.raw.customers" = some customers ∧
      (output.map (·[0]?)).Perm (customers.map (·[0]?)) }

/-- 題名: 最終テーブルのどの行にも、NULL でないスコアがある（契約からは言えない文） -/
def everyScorePresent : ReqDef :=
  { target := "flowtract-fixture.mart.valid_orders"
    columns := [⟨"customer_id", .int64⟩, ⟨"score", .float64⟩]
    post := fun _ output => ∀ row ∈ output, row[1]? ≠ some none }

def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.valid_orders"
      title := "顧客ごとの解約予測のスコア（契約の検査用）"
      requirements :=
        [ { id := "C-01"
            title := "どの顧客にも、予測の行がある。"
            conditions :=
              [ { text := "顧客の一覧の顧客番号は、同じ回数だけ現れる。"
                  propositions := [ { id := "C-01.every-customer", statement := ``Shop.ContractTest.everyCustomerOnce } ] } ] },
          { id := "C-02"
            title := "どの行にも、スコアがある。"
            conditions :=
              [ { text := "スコアは NULL でない。"
                  propositions := [ { id := "C-02.score-present", statement := ``Shop.ContractTest.everyScorePresent } ] } ] } ] } ]

end Shop.ContractTest
