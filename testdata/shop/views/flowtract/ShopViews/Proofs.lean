import ShopViews.Goals
import Flowtract.GoogleSql.Core.Merge.Batch

/-!
# ShopViews.Proofs — the array is NULL in every row of the view

The last node of the model is `.reading`: its rows are those of the query as they are. With `.table` in its place a NULL
array would become an empty one, and the statement would be false.
-/

namespace ShopViews.Proofs

open Flowtract Flowtract.Verify Flowtract.GoogleSql.Core

/-- A row of the view has no array with a NULL element. -/
theorem readable (a : Value) : Row.write [a, none] [.int64, .array .int64] ≠ none := by
  cases a <;> simp [Row.write, Datum.writeFields, Datum.write_asIs _ .int64 rfl]

/-- Normal execution and the statement, as one proposition (`goals_iff`). -/
theorem both : Closure.Goal (ShopViews.Goals.model.decls []) ShopViews.Goals.model.required ShopViews.Goals.model.nodes
    ShopViews.Goals.model.target (assumeOf ShopViews.Goals.model []) (postOf couponsNotRecorded) := by
  refine Closure.Goal.storedTables fun E db _ _ _ ha => ?_
  obtain ⟨rows, hc, hrows⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_singleton.2 rfl)
  replace hc : db "flowtract-fixture.raw.customers" = some rows := hc
  refine Closure.StoredSteps.plain (.scan "flowtract-fixture.raw.customers") fun ch => ⟨trivial, fun _ t ht => ?_⟩
  refine Closure.StoredSteps.reading (.project [.col 0, .lit (.array .int64) none] (.scan "flowtract-fixture.mart.customers"))
    fun ch => ⟨⟨trivial, exprsSafe_static (by decide)⟩, fun he => ?_⟩
  obtain ⟨-, h1⟩ := Rel.project_rows (o := []) he
  rw [h1]
  refine ⟨fun r hr => ?_, fun u hu => ⟨u, by simp [Database.set, ShopViews.Goals.model], fun row hrow => ?_⟩⟩
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 hr
    exact readable _
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 (hu.mem_iff.2 hrow)
    rfl

theorem couponsNotRecorded_post : ShopViews.Goals.«COUPON-01.not-recorded».post := (goals_iff.2 both).2

theorem normalExecution_run : ShopViews.Goals.normalExecution := (goals_iff.2 both).1

/-- The premises can hold together, for one customer. -/
theorem premises_sat : satShown ShopViews.Goals.model [] [] .filled := by
  refine satShown_of_input (by decide) nofun (by decide)
    (fun n => if n = "flowtract-fixture.raw.customers" then some [[Value.int 1]] else none)
    ⟨inputsConform_iff.2 fun t ht => ?_, nofun⟩ (by unfold AllFilled ShopViews.Goals.model; decide)
  obtain rfl := List.mem_singleton.1 ht
  exact ⟨_, rfl, by decide⟩

end ShopViews.Proofs

namespace ShopViews

/-- 意味: この最終成果物の証拠の一覧。 -/
def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "COUPON-01.not-recorded", proof := ``ShopViews.Proofs.couponsNotRecorded_post,
      witness := ``ShopViews.Proofs.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success,
      proof := ``ShopViews.Proofs.normalExecution_run, witness := ``ShopViews.Proofs.premises_sat } ]

end ShopViews
