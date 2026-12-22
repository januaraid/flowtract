import Shop.PremiseReview.Goals
import Shop.Proofs

/-!
# Shop.PremiseReview.Proofs — the proofs of the shop fixture, used for the variant

The goals of this variant are those of the shop fixture, except that the goal of R-01 and
that of normal execution are stated under the assumption `noZeroAmountOrders`. The proofs of
the fixture prove them without it (the evidence says so with `used := []`), so the report
lists the assumption as unused. The satisfiability witness: the database whose table of
orders holds one order with the amount 500 conforms to the declarations and satisfies the assumption.
-/

namespace Shop.PremiseReview

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

theorem amountsPositive_post : postGoal Shop.PremiseReview.Goals.model [] Shop.amountsPositive [] :=
  Shop.amountsPositive_post

theorem onlyQualifying_post : Shop.PremiseReview.Goals.«R-02.only-qualifying».post :=
  Shop.onlyQualifying_post

theorem allQualifying_post : Shop.PremiseReview.Goals.«R-03.all-qualifying».post :=
  Shop.allQualifying_post

theorem normalExecution_run : runGoal Shop.PremiseReview.Goals.model [] [] :=
  Shop.normalExecution_run

theorem noZero_sat : satShown Shop.PremiseReview.Goals.model [] [noZeroAmountOrders] .filled := by
  refine satShown_of_input (by decide) nofun (by decide)
    (fun n => if n = "flowtract-fixture.raw.orders" then
      some [[Value.int 1, Value.int 10, Value.int 500, Value.bool false, some (.timestamp 0), some (.timestamp 0)]] else none)
    ⟨inputsConform_iff.2 fun t ht => ?_, fun a ha => ?_⟩ (by unfold AllFilled Shop.PremiseReview.Goals.model; decide)
  · obtain rfl := List.mem_singleton.1 ht
    exact ⟨_, rfl, by decide⟩
  · obtain rfl := List.mem_singleton.1 ha
    exact ⟨by simp [noZeroAmountOrders], _, rfl, by decide⟩

theorem nil_sat : satShown Shop.PremiseReview.Goals.model [] [] .filled := Shop.premises_sat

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
