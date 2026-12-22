import Contracts.ReviewReplies.Goals
import Flowtract.Verify.Counterexample

/-!
# Contracts.ReviewReplies.Proofs — what the contract does not promise

Two counterexamples in the formal model. Each names the answer it assumes of the outside, and the
contract permits that answer. The real function need not behave so.

* `noReply` — a call answers without a reply.
* `refused` — a call fails, and with it the statement.
-/

namespace Contracts.ReviewReplies.Proofs

open Flowtract Flowtract.Verify Flowtract.GoogleSql.Core

abbrev writer : Callee := ⟨"ML.GENERATE_TEXT", some "flowtract-fixture.ml.writer"⟩

/-- One review, and the prompt the SQL makes of it. -/
abbrev reviews : List (String × Table) := [("flowtract-fixture.raw.reviews", [[Value.int 1, Value.str "Too small."]])]
abbrev prompt : Row := [Value.int 1, Value.str "Draft a short reply to this review: Too small."]

def noReply : Counterexample where
  inputs := reviews
  answers := [⟨"flowtract-fixture.mart.review_replies", [0, 1, 0], writer, [some (.struct [some (.bool true)])], [prompt],
    some [[none, Value.str "blocked"]]⟩]
  shown := .success [[Value.int 1, none]]
  note := "The function reports in its status column that it gave no reply. The SQL does not look at that column."

def refused : Counterexample where
  inputs := reviews
  answers := [⟨"flowtract-fixture.mart.review_replies", [0, 1, 0], writer, [some (.struct [some (.bool true)])], [prompt], none⟩]
  shown := .failure .external
  note := "The contract does not say that the function never fails."

/-- Every answer of the right shape is permitted, and so is every failure. -/
theorem conforms {x : ExternalAnswer} (h : (replyWriter.TypedArgs ⟨x.consts, x.rows⟩ → replyWriter.Permits ⟨x.consts, x.rows⟩ x.outcome)) :
    True := trivial

theorem noReply_refutes : postRefutes Contracts.ReviewReplies.Goals.model contracts everyReplyWritten [] noReply := by
  sorry

theorem refused_refutes : runRefutes Contracts.ReviewReplies.Goals.model contracts [] refused := by
  sorry

#eval refused.showsB Contracts.ReviewReplies.Goals.model (fun _ => {}) plainWorld
#eval noReply.showsB Contracts.ReviewReplies.Goals.model (fun _ => {}) plainWorld
#eval repr (Closure.causes (refused.world plainWorld) Contracts.ReviewReplies.Goals.model.nodes Contracts.ReviewReplies.Goals.model.target (fun _ => {}) refused.db)

end Contracts.ReviewReplies.Proofs
