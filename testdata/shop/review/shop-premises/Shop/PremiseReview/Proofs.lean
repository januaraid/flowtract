import Shop.PremiseReview.Goals
import Shop.Proofs

/-!
# Shop.PremiseReview.Proofs — the proofs of the shop fixture, used for the variant

The goals of this variant are those of the shop fixture, except that the goal of R-01 and
that of normal execution are stated under the assumption `noZeroAmountOrders`. The proofs of
the fixture prove them without it (the evidence says so with `used := []`), so the report
lists the assumption as unused. The satisfiability witness: the database whose tables of
orders is empty conforms to the declarations and satisfies the assumption.
-/

namespace Shop.PremiseReview

open Flowtract Flowtract.GoogleSql Flowtract.Verify

theorem amountsPositive_post : postGoal Shop.PremiseReview.Goals.model Shop.amountsPositive [] :=
  Shop.amountsPositive_post

theorem onlyQualifying_post : Shop.PremiseReview.Goals.«R-02.only-qualifying».post :=
  Shop.onlyQualifying_post

theorem allQualifying_post : Shop.PremiseReview.Goals.«R-03.all-qualifying».post :=
  Shop.allQualifying_post

theorem normalExecution_run : runGoal Shop.PremiseReview.Goals.model [] :=
  Shop.normalExecution_run

theorem nil_sat : satGoal Shop.PremiseReview.Goals.model [] := satGoal_nil _

theorem noZero_sat : satGoal Shop.PremiseReview.Goals.model [noZeroAmountOrders] := by
  obtain ⟨db, hc, -⟩ := satGoal_nil Shop.PremiseReview.Goals.model
  refine ⟨fun n => if n = Shop.ordersTable then some [] else db n, ?_, ?_⟩
  · refine (inputsConform_iff _ _).2 fun t ht => ?_
    obtain ⟨rows, hrows, hall⟩ := (inputsConform_iff _ _).1 hc t ht
    by_cases h : t.table = Shop.ordersTable
    · exact ⟨[], by simp [h], by simp⟩
    · exact ⟨rows, by simp [h, hrows], hall⟩
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    refine ⟨by simp [noZeroAmountOrders], [], ?_, by simp⟩
    simp [restrictTo, noZeroAmountOrders, Shop.ordersTable]

/-- 意味: この写しの証拠。R-01 と正常実行の証明は、明示された前提を使わない（`used` は空）。 -/
def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "R-01.amounts-positive", proof := ``Shop.PremiseReview.amountsPositive_post,
      witness := ``Shop.PremiseReview.noZero_sat },
    { proposition := "R-02.only-qualifying", proof := ``Shop.PremiseReview.onlyQualifying_post,
      witness := ``Shop.PremiseReview.nil_sat },
    { proposition := "R-03.all-qualifying", proof := ``Shop.PremiseReview.allQualifying_post,
      witness := ``Shop.PremiseReview.nil_sat },
    { proposition := "flowtract:normal-execution", kind := .success,
      proof := ``Shop.PremiseReview.normalExecution_run, witness := ``Shop.PremiseReview.noZero_sat } ]

end Shop.PremiseReview
