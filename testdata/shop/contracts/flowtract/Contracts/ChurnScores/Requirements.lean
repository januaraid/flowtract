import Flowtract.Verify
import Flowtract.Spec
import Contracts.Inputs

/-!
# Contracts.ChurnScores.Requirements — the churn score of every customer

The contract promises one row for every customer and no failure. That is enough for this requirement.
-/

namespace Contracts.ChurnScores

open Flowtract Flowtract.GoogleSql.Core

/-- 題名: 顧客の一覧があり、どの顧客番号も、最終テーブルに、一覧と同じ回数だけ現れる -/
def everyCustomerOnce : ReqDef :=
  { target := "flowtract-fixture.mart.churn_scores"
    columns := [⟨"customer_id", .int64⟩, ⟨"score", .float64⟩]
    post := fun db output => ∃ given, db "flowtract-fixture.raw.customers" = some given ∧
      (output.map (·[0]?)).Perm (given.map (·[0]?)) }

def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.churn_scores"
      title := "顧客ごとの解約予測のスコア"
      requirements :=
        [ { id := "CHURN-01"
            title := "どの顧客にも、予測の行がちょうど 1 行ずつある。"
            conditions :=
              [ { text := "顧客の一覧の顧客番号は、最終テーブルに同じ回数だけ現れる。"
                  propositions := [ { id := "CHURN-01.every-customer", statement := ``Contracts.ChurnScores.everyCustomerOnce } ]
                  description := {
                    summary := "予測の過程で、顧客が抜けることも、同じ顧客が増えることも無い。"
                    scene := some {
                      who := "解約を防ぐ施策の対象者を選ぶ担当者"
                      situation := "予測の結果だけを見て、施策の対象者を決めている"
                      wants := "予測から漏れた顧客を、別に探さずに済ませる" } } },
                { text := "スコアは、実際に解約する見込みを表している。"
                  description := {
                    summary := "スコアの高い顧客ほど、実際に解約しやすい。"
                    confirm := [{ what := "スコアの良し悪し。SQL からも契約からも決まらない。", how := "モデルの評価の結果を見る。" }]
                    scene := some {
                      who := "解約を防ぐ施策の対象者を選ぶ担当者"
                      situation := "スコアの高い顧客から順に連絡している"
                      wants := "解約しそうな顧客に、先に連絡する" } } } ] } ] } ]

end Contracts.ChurnScores
