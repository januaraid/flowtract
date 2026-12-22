import Flowtract.Verify
import Flowtract.Spec
import Contracts.Inputs

/-!
# Contracts.ReviewEmbeddings.Requirements — the embedding of every review

The contract lets a call fail for a text that is NULL. The SQL replaces such a text before the call, so
no call can fail.
-/

namespace Contracts.ReviewEmbeddings

open Flowtract Flowtract.GoogleSql.Core

/-- 題名: レビューの一覧があり、どのレビュー番号も、最終テーブルに、一覧と同じ回数だけ現れる -/
def everyReviewOnce : ReqDef :=
  { target := "flowtract-fixture.mart.review_embeddings"
    columns := [⟨"review_id", .int64⟩, ⟨"embedding", .array .float64⟩]
    post := fun db output => ∃ given, db "flowtract-fixture.raw.reviews" = some given ∧
      (output.map (·[0]?)).Perm (given.map (·[0]?)) }

def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.review_embeddings"
      title := "レビューごとの埋め込み"
      requirements :=
        [ { id := "EMBED-01"
            title := "どのレビューにも、埋め込みの行がちょうど 1 行ずつある。"
            conditions :=
              [ { text := "レビューの一覧のレビュー番号は、最終テーブルに同じ回数だけ現れる。"
                  propositions := [ { id := "EMBED-01.every-review", statement := ``Contracts.ReviewEmbeddings.everyReviewOnce } ]
                  description := {
                    summary := "本文の無いレビューがあっても、処理は失敗せず、どのレビューの埋め込みの行も残る。"
                    scene := some {
                      who := "似たレビューを探す機能の開発者"
                      situation := "本文を書かずに点数だけを付けたレビューが混ざっている"
                      wants := "本文の無い 1 件のために、全体の作成が止まるのを防ぐ" } } } ] } ] } ]

end Contracts.ReviewEmbeddings
