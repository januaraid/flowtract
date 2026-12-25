import Own.Meta.Goals
import Flowtract.GoogleSql.Core.Several

/-! # Own.Meta.Proofs -/

namespace Own.Meta.Proofs

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

abbrev plan : Rel :=
  (.project [(.col 2), (.col 4)] (.filter (.conn false [.call .eq [(.col 3), (.lit .string (some (.str "BASE TABLE")))]]) (.scan "flowtract-fixture.raw.INFORMATION_SCHEMA.TABLES")))

theorem both : Closure.Goal (Own.Meta.Goals.model.decls []) Own.Meta.Goals.model.required
    Own.Meta.Goals.model.nodes Own.Meta.Goals.model.target
    (assumeOf Own.Meta.Goals.model []) (postOf Own.Meta.rows) := by
  refine Closure.Goal.tables fun E db _ _ _ ha => ?_
  obtain ⟨rows, hdb, hrows⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_singleton.2 rfl)
  replace hdb : db "flowtract-fixture.raw.INFORMATION_SCHEMA.TABLES" = some rows := hdb
  refine Closure.Steps.table plan fun ch => ?_
  refine ⟨⟨⟨trivial, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩,
    fun he t ht => ⟨t, by simp [Database.set, Own.Meta.Goals.model], fun r hr => ⟨rows, hdb, ?_⟩⟩⟩
  obtain ⟨he, h1⟩ := Rel.project_rows (o := []) he
  have hr := ht.mem_iff.2 hr
  rw [h1, (Rel.filter_rows (o := []) he).2] at hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
  have hs := (Rel.scan_rows hdb).mem_iff.1 (List.mem_filter.1 hs).1
  match s, (hrows s hs).stored.typed with
  | _ :: _ :: a :: _ :: b :: _, _ => exact ⟨_, hs, a, b, rfl, rfl, rfl⟩

theorem rows : Own.Meta.Goals.«O-01.rows».post := (goals_iff.2 both).2

theorem normalExecution : Own.Meta.Goals.normalExecution := (goals_iff.2 both).1

theorem sat : Own.Meta.Goals.«O-01.rows».post.sat :=
  satGoal_nil (by decide) nofun (by decide)

theorem runSat : Own.Meta.Goals.normalExecution.sat :=
  satGoal_nil (by decide) nofun (by decide)

end Own.Meta.Proofs

namespace Own.Meta

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "O-01.rows"
      proof := ``Own.Meta.Proofs.rows
      witness := ``Own.Meta.Proofs.sat },
    { proposition := "flowtract:normal-execution"
      kind := .success
      proof := ``Own.Meta.Proofs.normalExecution
      witness := ``Own.Meta.Proofs.runSat } ]

end Own.Meta
