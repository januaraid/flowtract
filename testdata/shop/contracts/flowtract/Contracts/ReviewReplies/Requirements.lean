import Flowtract.Verify
import Flowtract.Spec
import Contracts.Inputs

/-!
# Contracts.ReviewReplies.Requirements — a drafted reply for every review

The contract promises neither that a call succeeds nor that a reply is written. So neither normal
execution nor the requirement follows, and a counterexample shows each of them.
-/

namespace Contracts.ReviewReplies

open Flowtract Flowtract.GoogleSql.Core

/-- 題名: 最終テーブルのどの行にも、NULL でない返信がある -/
def everyReplyWritten : ReqDef :=
  { target := "flowtract-fixture.mart.review_replies"
    columns := [⟨"review_id", .int64⟩, ⟨"reply", .string⟩]
    post := fun _ output => ∀ row ∈ output, row[1]? ≠ some none }

def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.review_replies"
      title := "レビューごとの返信の下書き"
      requirements :=
        [ { id := "REPLY-01"
            title := "どの行にも、返信の下書きがある。"
            conditions :=
              [ { text := "返信は NULL でない。"
                  propositions := [ { id := "REPLY-01.reply-written", statement := ``Contracts.ReviewReplies.everyReplyWritten } ]
                  description := {
                    summary := "下書きが空の行は無い。"
                    scene := some {
                      who := "レビューに返信する担当者"
                      situation := "下書きを少し直して、そのまま送っている"
                      wants := "下書きの無いレビューを、自分で見つけて書く手間を無くす" } } } ] } ] } ]

end Contracts.ReviewReplies
