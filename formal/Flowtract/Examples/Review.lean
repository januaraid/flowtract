import Flowtract.Examples.EndToEnd
import Flowtract.ReviewModel

/-!
# Flowtract.Examples.Review — what the reviewer of the example requirement is shown (F2)

The view of the requirement of `Flowtract.Examples.EndToEnd` (`mart.sales` keeps the
amount of every order), computed by `Review.viewOf` and stated in full, so that the
content of the review display can be read here.

* `propositions_shown`, `clauses_shown`, `not_guaranteed_shown`, `questions_shown` — the
  part derived from the approval subject: the proposition with its statement, approved
  assumption, source clause and examples; each clause with what formalizes it or why it
  is excluded; what is not guaranteed; the question with the human decision.
* `commentary_shown` — explanations supplied by an external AI, kept apart: an
  independent back-translation and a reported difference are shown with the proposition;
  a back-translation written for an earlier statement is shown as stale.
* `status_shown` — no blocker, stored, approved.
* `undecided_is_blocked` — before the human decision the record is not accepted, although
  the AI recorded a "decision" of its own.
* `change_after_approval_lapses` — changing one exclusion reason after the approval makes
  the approval lapse.
* `requirement_constrains_output` — what the violating example establishes.

All of this is example data. Whether clause C1 means what `ORDERS-PRESERVED` states is
not proved here or anywhere: it is the judgment the view is shown for.
-/

namespace Flowtract.Examples.ReviewExample

open Flowtract Flowtract.Sql Flowtract.Authoring Flowtract.Review Flowtract.Examples.EndToEnd

/-! ## Explanations supplied by an external AI -/

/-- A back-translation of the statement, declared as written without the source text:
"the target table is, as a bag, the first column of `raw.orders`". -/
def backTranslation : Annotation :=
  { author := .ai "review-model", kind := .backTranslation false, proposition := pE.key,
    statement := stmt, clauses := [], text := "explanation:bag-of-first-column" }

/-- A reported difference: C1 says "altered", the statement compares amounts only. -/
def difference : Annotation :=
  { author := .ai "review-model", kind := .difference, proposition := pE.key, statement := stmt,
    clauses := [⟨"C1", "text:orders-kept"⟩], text := "explanation:only-amount-is-compared" }

/-- A back-translation written for an earlier statement. -/
def outdated : Annotation :=
  { author := .ai "assistant", kind := .backTranslation true, proposition := pE.key,
    statement := "req:mart.sales:orders-preserved@draft", clauses := [],
    text := "explanation:draft" }

def view : View := viewOf spec recordE [backTranslation, difference, outdated]

/-! ## Derived from the approval subject -/

theorem propositions_shown :
    view.canonical.propositions =
      [{ key := ("ORDERS-PRESERVED", .post)
         statement := "req:mart.sales:orders-preserved"
         assumptions := [("raw.orders.amount-not-null", "assume:amount-not-null")]
         sources := [⟨"C1", "text:orders-kept"⟩]
         examples :=
           [⟨"EX-KEPT", ("ORDERS-PRESERVED", .post), .satisfies, "sample:three-orders-kept",
              "proof:sample-kept"⟩,
            ⟨"EX-DUPLICATE-LOST", ("ORDERS-PRESERVED", .post), .violates, "sample:duplicate-lost",
              "proof:sample-duplicate-lost"⟩,
            ⟨"EX-NO-AMOUNT", ("ORDERS-PRESERVED", .post), .outOfScope,
              "sample:order-without-amount", "proof:sample-no-amount"⟩]
         questions := []
         successRequired := false
         hasSatisfyingExample := true
         hasViolatingExample := true }] := by
  decide

theorem clauses_shown :
    view.canonical.clauses =
      [{ clause := ⟨"C1", "text:orders-kept"⟩
         items := [.proposition ("ORDERS-PRESERVED", .post), .definition "def:first-column"]
         exclusions := [], questions := [] },
       { clause := ⟨"C2", "text:every-order-has-amount"⟩
         items := [.assumption ("raw.orders.amount-not-null", "assume:amount-not-null")]
         exclusions := [], questions := [] },
       { clause := ⟨"C3", "text:yen-tax-included"⟩
         items := [], exclusions := ["reason:currency-not-in-data"], questions := [] },
       { clause := ⟨"C4", "text:load-must-not-fail"⟩
         items := [], exclusions := ["reason:decided-in-Q1"], questions := [qSuccess] }] := by
  decide

theorem not_guaranteed_shown :
    view.canonical.notGuaranteed =
      [.excluded ⟨"C3", "text:yen-tax-included"⟩ "reason:currency-not-in-data",
       .excluded ⟨"C4", "text:load-must-not-fail"⟩ "reason:decided-in-Q1",
       .successNotRequired "ORDERS-PRESERVED"] := by
  decide

/-- The question is shown with the decision of the human owner, not with the answer the
AI proposed. -/
theorem questions_shown :
    view.canonical.questions =
      [(qSuccess, .resolved "decision:operational-target-not-a-requirement")] := by
  decide

/-! ## Supplied from outside -/

theorem commentary_shown :
    view.commentary =
      { propositions := [{ key := ("ORDERS-PRESERVED", .post)
                           annotations := [backTranslation, difference]
                           independentBackTranslation := true }]
        stale := [outdated] } := by
  decide

/-! ## Status -/

theorem status_shown : statusOf c req = ⟨[], true, .approved⟩ := by decide

/-- The record before the human decision: the AI proposed an answer and also recorded a
"decision" of its own. -/
def recordUndecided : Formalization :=
  { recordE with
    questions := [{ qSuccess with
      log := [.propose (.ai "assistant") "answer:add-success-obligation",
              .resolve (.ai "assistant") "answer:add-success-obligation"] }] }

/-- Before the human decision the record is not accepted: the question is reported as
undecided, and the gate rejects. -/
theorem undecided_is_blocked :
    (statusOf c { req with record := recordUndecided }).blockers = [.questionNotClosed "Q1"] ∧
      gate c { req with record := recordUndecided } = false := by
  decide

/-- The record with another reason for the exclusion of C3. -/
def recordChanged : Formalization :=
  { recordE with
    exclusions := [⟨"C3", "reason:not-needed"⟩, ⟨"C4", "reason:decided-in-Q1"⟩] }

/-- A change after the approval — here one exclusion reason — makes the approval lapse. -/
theorem change_after_approval_lapses :
    (statusOf c { req with record := recordChanged }).approval = .lapsed ∧
      gate c { req with record := recordChanged } = false := by
  decide

/-! ## What the violating example establishes -/

/-- The accepted example `EX-DUPLICATE-LOST` shows that the requirement constrains the
output: it does not follow from the approved assumption alone. -/
theorem requirement_constrains_output :
    ¬ ∀ db t, asDenote σ.E [aNN] db → post db t := by
  obtain ⟨p, hp, hk, hden⟩ := gate_examples_sound σ c c_sound (gate c) (gate_isSound c) req
    gate_passes ⟨"EX-DUPLICATE-LOST", pE.key, .violates, "sample:duplicate-lost",
      "proof:sample-duplicate-lost"⟩ (by simp [req, recordE])
  have hp' : p = pE := by simpa [req, spec] using hp
  subst hp'
  obtain ⟨rd, hrd, hn⟩ := violates_nontrivial hden
  have hrd' : rd = ⟨"mart.sales", 1, post⟩ := by simpa [σ, E, lib, pE, stmt] using hrd.symm
  subst hrd'
  exact hn

end Flowtract.Examples.ReviewExample
