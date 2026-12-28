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

/-- One review; the function answers without a reply. The data are written out: Flowtract reads them as a literal. -/
def noReply : Counterexample where
  inputs := [("flowtract-fixture.raw.reviews", [[Value.int 1, Value.str "Too small."]])]
  answers := [⟨"flowtract-fixture.mart.review_replies", [0, 1, 0, 0], ⟨"ML.GENERATE_TEXT", some "flowtract-fixture.ml.writer", ""⟩,
    [some (.struct [some (.bool true)])], [[Value.str "Draft a short reply to this review: Too small."]],
    some [[none, Value.str "blocked"]]⟩]
  shown := .success [[Value.int 1, none]]
  note := "The function reports in its status column that it gave no reply. The SQL does not look at that column."

/-- One review; the function fails. -/
def refused : Counterexample where
  inputs := [("flowtract-fixture.raw.reviews", [[Value.int 1, Value.str "Too small."]])]
  answers := [⟨"flowtract-fixture.mart.review_replies", [0, 1, 0, 0], ⟨"ML.GENERATE_TEXT", some "flowtract-fixture.ml.writer", ""⟩,
    [some (.struct [some (.bool true)])], [[Value.str "Draft a short reply to this review: Too small."]], none⟩]
  shown := .failure .external
  cause := some ⟨"flowtract-fixture.mart.review_replies", ⟨[0, 0], none, [], [], .external⟩⟩
  note := "The contract does not say that the function never fails."

/-- Everything outside the listed answers: no reply either. -/
abbrev silent : RunWorld := ⟨fun _ => .ofDay 0 (by decide), .plain, fun _ _ _ => .ok [[none, none]], fun _ => .plain⟩

/-- An answer of one row with a missing reply is permitted. -/
theorem permits_missing (status : Value) (h : Row.Typed [none, status] [.string, .string]) (a : Args) :
    replyWriter.Permits a (.ok [[none, status]]) := by
  refine ⟨⟨?_, by simp [replyWriter, RowCount.has]⟩, trivial⟩
  intro r hr; cases List.mem_singleton.1 hr
  exact h

theorem silent_conforms : silent.Conforms [replyWriter] := by
  intro n c hc
  cases List.mem_singleton.1 hc
  exact ⟨fun _ a _ => permits_missing none ⟨trivial, trivial, trivial⟩ a, nofun, nofun⟩

theorem noReply_refutes : postRefutes Contracts.ReviewReplies.Goals.model contracts everyReplyWritten [] noReply := by
  refine postRefutes_of silent (fun _ => {}) rfl (by decide +kernel) ?_ nofun (by same_run)
    (by intro h; exact h _ (List.mem_singleton.2 rfl) rfl)
  refine Counterexample.world_conforms silent_conforms fun x hx c hc _ => ?_
  cases List.mem_singleton.1 hx
  cases List.mem_singleton.1 (show c ∈ [replyWriter] from hc)
  exact ⟨rfl, fun _ => permits_missing _ (by decide) _⟩

theorem refused_refutes : runRefutes Contracts.ReviewReplies.Goals.model contracts [] refused := by
  refine runRefutes_of silent (fun _ => {}) rfl (by decide +kernel) ?_ nofun (by same_run)
  refine Counterexample.world_conforms silent_conforms fun x hx c hc _ => ?_
  cases List.mem_singleton.1 hx
  cases List.mem_singleton.1 (show c ∈ [replyWriter] from hc)
  exact ⟨rfl, fun _ => ⟨rfl, trivial⟩⟩

end Contracts.ReviewReplies.Proofs

namespace Contracts.ReviewReplies

/-- 意味: 返信の下書きのテーブルの証拠。反例が 2 つ。 -/
def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "REPLY-01.reply-written", counterexample := some ``Contracts.ReviewReplies.Proofs.noReply,
      proof := ``Contracts.ReviewReplies.Proofs.noReply_refutes },
    { proposition := "flowtract:normal-execution", kind := .success,
      counterexample := some ``Contracts.ReviewReplies.Proofs.refused,
      proof := ``Contracts.ReviewReplies.Proofs.refused_refutes } ]

end Contracts.ReviewReplies
