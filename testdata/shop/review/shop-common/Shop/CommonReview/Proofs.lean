import Shop.CommonReview.Goals
import Shop.Proofs

/-!
# Shop.CommonReview.Proofs — the proofs of the shop fixture, for the variant with a common assumption

Every goal of this variant is stated under the common assumption `ordersPresent`; the goal of
R-01 also under `noZeroAmountOrders`, and the goal of normal execution under both. The proof
of R-01 is a proof of the goal under `noZeroAmountOrders` (the evidence says so with `used`),
made from the fixture's proof without it (`postGoal_mono`): the report lists that assumption
as used by a proof of this run, although the proof does not need it. No proof uses the common
assumption. The satisfiability witnesses: the database whose table of orders holds one
order with the amount 500 conforms to the declarations and satisfies both assumptions.
-/

namespace Shop.CommonReview

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

theorem amountsPositive_post : postGoal Shop.CommonReview.Goals.model [] Shop.amountsPositive [noZeroAmountOrders] :=
  postGoal_mono (by simp) Shop.amountsPositive_post

theorem onlyQualifying_post : postGoal Shop.CommonReview.Goals.model [] Shop.onlyQualifyingOrders [] :=
  Shop.onlyQualifying_post

theorem allQualifying_post : postGoal Shop.CommonReview.Goals.model [] Shop.allQualifyingOrders [] :=
  Shop.allQualifying_post

theorem normalExecution_run : runGoal Shop.CommonReview.Goals.model [] [] :=
  Shop.normalExecution_run

/-- 意味: 注文が 1 件（金額 500）のデータベースは、宣言に合い、与えた前提をすべて満たす（前提が同時に成り立ちうる）。 -/
theorem order_sat (as : List AssumptionDef) (has : ∀ a ∈ as, a = ordersPresent ∨ a = noZeroAmountOrders) :
    satShown Shop.CommonReview.Goals.model [] as .filled := by
  refine satShown_of_input (by decide) nofun (by decide)
    (fun n => if n = "flowtract-fixture.raw.orders" then
      some [[Value.int 1, Value.int 10, Value.int 500, Value.bool false, some (.timestamp 0), some (.timestamp 0)]] else none)
    ⟨inputsConform_iff.2 fun t ht => ?_, fun a ha => ?_⟩ (by unfold AllFilled Shop.CommonReview.Goals.model; decide)
  · obtain rfl := List.mem_singleton.1 ht
    exact ⟨_, rfl, by decide⟩
  · rcases has a ha with rfl | rfl
    · exact ⟨by simp [ordersPresent], _, rfl⟩
    · exact ⟨by simp [noZeroAmountOrders], _, rfl, by decide⟩

theorem common_sat : satShown Shop.CommonReview.Goals.model [] [ordersPresent] .filled :=
  order_sat _ (by simp)

theorem noZero_sat : satShown Shop.CommonReview.Goals.model [] [noZeroAmountOrders] .filled :=
  order_sat _ (by simp)

theorem both_sat : satShown Shop.CommonReview.Goals.model [] [ordersPresent, noZeroAmountOrders] .filled :=
  order_sat _ (by simp)

/-- 意味: この写しの証拠。R-01 の証明は個別の前提を使う（`used`）。共通の前提を使う証明は無い。 -/
def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "R-01.amounts-positive", proof := ``Shop.CommonReview.amountsPositive_post,
      used := [``Shop.CommonReview.noZeroAmountOrders],
      witness := ``Shop.CommonReview.both_sat, usedWitness := some ``Shop.CommonReview.noZero_sat },
    { proposition := "R-02.only-qualifying", proof := ``Shop.CommonReview.onlyQualifying_post,
      witness := ``Shop.CommonReview.common_sat },
    { proposition := "R-03.all-qualifying", proof := ``Shop.CommonReview.allQualifying_post,
      witness := ``Shop.CommonReview.common_sat },
    { proposition := "flowtract:normal-execution", kind := .success,
      proof := ``Shop.CommonReview.normalExecution_run, witness := ``Shop.CommonReview.both_sat } ]

end Shop.CommonReview
