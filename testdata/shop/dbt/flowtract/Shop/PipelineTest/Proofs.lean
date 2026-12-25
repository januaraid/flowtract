import Shop.PipelineTest.Goals
import Flowtract.GoogleSql.Core.Several

/-!
# Shop.PipelineTest.Proofs — the proof of the test system, and its evidence

The goals are the definitions of the generated module `Shop.PipelineTest.Goals`
(`flowtract instruct --task prove`). `flowtract verify` does not read that module: it
generates the goals again from the compiled artifacts and asks the Lean kernel whether the
type of each theorem named below is the goal of the run.
-/

namespace Shop.PipelineTest.Proofs

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

/-- The query of the model as the core runs it. -/
abbrev plan : Rel :=
  .project [.col 0, .col 1, .col 2]
    (.filter (.conn false [.call .not [.col 3], .call .lt [.lit .int64 (Value.int 0), .col 2]]) (.scan "flowtract-fixture.raw.orders"))

/-- Normal execution and the statement, as one proposition (`goals_iff`): nothing in the query can fail
on a row of the declared schema, and a row of the result is made of a row of the orders. -/
theorem both : Closure.Goal (Shop.PipelineTest.Goals.model.decls []) Shop.PipelineTest.Goals.model.required
    Shop.PipelineTest.Goals.model.nodes Shop.PipelineTest.Goals.model.target
    (assumeOf Shop.PipelineTest.Goals.model []) (postOf Shop.PipelineTest.rowsFromOrders) := by
  refine Closure.Goal.tables fun E db _ _ _ ha => ?_
  obtain ⟨rows, hdb, hrows⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_singleton.2 rfl)
  replace hdb : db "flowtract-fixture.raw.orders" = some rows := hdb
  refine Closure.Steps.table plan fun ch => ?_
  refine ⟨⟨⟨trivial, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩,
    fun he t ht => ⟨t, by simp [Database.set, Shop.PipelineTest.Goals.model], fun r hr => ⟨rows, hdb, ?_⟩⟩⟩
  obtain ⟨he, h1⟩ := Rel.project_rows (o := []) he
  have hr := ht.mem_iff.2 hr
  rw [h1, (Rel.filter_rows (o := []) he).2] at hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
  have hs := (Rel.scan_rows hdb).mem_iff.1 (List.mem_filter.1 hs).1
  match s, (hrows s hs).stored.typed with
  | a :: b :: c :: rest, _ => exact ⟨_, hs, a, b, c, rfl, rfl, rfl, rfl⟩

theorem rowsFromOrders : Shop.PipelineTest.Goals.«T-01.from-orders».post := (goals_iff.2 both).2

/-- Normal execution: on every input that conforms to the declared schemas no run-time error is possible. -/
theorem normalExecution : Shop.PipelineTest.Goals.normalExecution := (goals_iff.2 both).1

/-- The premises can hold together. Only that is shown (`satGoal_nil` gives an input without rows), so the
report says that they are known to hold together for empty tables only. -/
theorem sat : Shop.PipelineTest.Goals.«T-01.from-orders».post.sat :=
  satGoal_nil (by decide) nofun (by decide)

/-- The same for the goal of normal execution. -/
theorem runSat : Shop.PipelineTest.Goals.normalExecution.sat :=
  satGoal_nil (by decide) nofun (by decide)

end Shop.PipelineTest.Proofs

namespace Shop.PipelineTest

/-- 意味: 小さな要件体系の証拠。命題 `T-01.from-orders` の証明の定理と、Flowtract が生成する正常実行の
命題の証明の定理。それぞれに、前提（無し）が同時に成り立ちうることの定理を添える。 -/
def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "T-01.from-orders"
      proof := ``Shop.PipelineTest.Proofs.rowsFromOrders
      witness := ``Shop.PipelineTest.Proofs.sat },
    { proposition := "flowtract:normal-execution"
      kind := .success
      proof := ``Shop.PipelineTest.Proofs.normalExecution
      witness := ``Shop.PipelineTest.Proofs.runSat } ]

end Shop.PipelineTest
