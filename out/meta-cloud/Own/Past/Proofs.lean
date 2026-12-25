import Own.Past.Goals
import Flowtract.GoogleSql.Core.Several

/-! # Own.Past.Proofs -/

namespace Own.Past.Proofs

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

abbrev plan : Rel :=
  (.project [(.col 0), (.col 1)] (.scan "flowtract-fixture.raw.orders@past"))

theorem both : Closure.Goal (Own.Past.Goals.model.decls []) Own.Past.Goals.model.required
    Own.Past.Goals.model.nodes Own.Past.Goals.model.target
    (assumeOf Own.Past.Goals.model []) (postOf Own.Past.rows) := by
  refine Closure.Goal.tables fun E db _ _ _ ha => ?_
  obtain ⟨rows, hdb, hrows⟩ := inputsConform_iff.1 ha.1.1 _ (.tail _ (.head _))
  replace hdb : db "flowtract-fixture.raw.orders@past" = some rows := hdb
  refine Closure.Steps.table plan fun ch => ?_
  refine ⟨⟨trivial, exprsSafe_static (by decide)⟩,
    fun he t ht => ⟨t, by simp [Database.set, Own.Past.Goals.model], rows, hdb, ?_⟩⟩
  obtain ⟨he, h1⟩ := Rel.project_rows (o := []) he
  rw [h1] at ht
  refine ht.symm.trans (((Rel.scan_rows hdb).map _).trans (.of_eq (List.map_congr_left fun s hs => ?_)))
  match s, (hrows s hs).stored.typed with
  | _ :: _ :: _, _ => rfl

theorem rows : Own.Past.Goals.«O-01.rows».post := (goals_iff.2 both).2

theorem normalExecution : Own.Past.Goals.normalExecution := (goals_iff.2 both).1

theorem sat : Own.Past.Goals.«O-01.rows».post.sat :=
  satGoal_nil (by decide) nofun (by decide)

theorem runSat : Own.Past.Goals.normalExecution.sat :=
  satGoal_nil (by decide) nofun (by decide)

end Own.Past.Proofs

namespace Own.Past

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "O-01.rows"
      proof := ``Own.Past.Proofs.rows
      witness := ``Own.Past.Proofs.sat },
    { proposition := "flowtract:normal-execution"
      kind := .success
      proof := ``Own.Past.Proofs.normalExecution
      witness := ``Own.Past.Proofs.runSat } ]

end Own.Past
