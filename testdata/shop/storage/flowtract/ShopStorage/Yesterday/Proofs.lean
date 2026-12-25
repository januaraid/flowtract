import ShopStorage.Yesterday.Goals
import Flowtract.GoogleSql.Core.Several

/-! # ShopStorage.Yesterday.Proofs -/

namespace ShopStorage.Yesterday.Proofs

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

abbrev plan : Rel :=
  (.project [(.col 0), (.col 1)] (.scan "flowtract-fixture.raw.orders@past"))

theorem both : Closure.Goal (ShopStorage.Yesterday.Goals.model.decls []) ShopStorage.Yesterday.Goals.model.required
    ShopStorage.Yesterday.Goals.model.nodes ShopStorage.Yesterday.Goals.model.target
    (assumeOf ShopStorage.Yesterday.Goals.model []) (postOf ShopStorage.Yesterday.rows) := by
  refine Closure.Goal.tables fun E db _ _ _ ha => ?_
  obtain ⟨rows, hdb, hrows⟩ := inputsConform_iff.1 ha.1.1 _ (.tail _ (.head _))
  replace hdb : db "flowtract-fixture.raw.orders@past" = some rows := hdb
  refine Closure.Steps.table plan fun ch => ?_
  refine ⟨⟨trivial, exprsSafe_static (by decide)⟩,
    fun he t ht => ⟨t, by simp [Database.set, ShopStorage.Yesterday.Goals.model], rows, hdb, ?_⟩⟩
  obtain ⟨he, h1⟩ := Rel.project_rows (o := []) he
  rw [h1] at ht
  refine ht.symm.trans (((Rel.scan_rows hdb).map _).trans (.of_eq (List.map_congr_left fun s hs => ?_)))
  match s, (hrows s hs).stored.typed with
  | _ :: _ :: _, _ => rfl

theorem rows : ShopStorage.Yesterday.Goals.«O-01.rows».post := (goals_iff.2 both).2

theorem normalExecution : ShopStorage.Yesterday.Goals.normalExecution := (goals_iff.2 both).1

theorem sat : ShopStorage.Yesterday.Goals.«O-01.rows».post.sat :=
  satGoal_nil (by decide) nofun (by decide)

theorem runSat : ShopStorage.Yesterday.Goals.normalExecution.sat :=
  satGoal_nil (by decide) nofun (by decide)

end ShopStorage.Yesterday.Proofs

namespace ShopStorage.Yesterday

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "O-01.rows"
      proof := ``ShopStorage.Yesterday.Proofs.rows
      witness := ``ShopStorage.Yesterday.Proofs.sat },
    { proposition := "flowtract:normal-execution"
      kind := .success
      proof := ``ShopStorage.Yesterday.Proofs.normalExecution
      witness := ``ShopStorage.Yesterday.Proofs.runSat } ]

end ShopStorage.Yesterday
