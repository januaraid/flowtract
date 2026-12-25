import Contracts.ChurnScores.Goals
import Flowtract.GoogleSql.Core.OneRow
import Flowtract.GoogleSql.Core.Several

/-!
# Contracts.ChurnScores.Proofs — every customer has one row, whatever the scores are

The proof uses of the contract that a call gives one row and does not fail.
-/

namespace Contracts.ChurnScores.Proofs

open Flowtract Flowtract.Verify Flowtract.GoogleSql.Core

/-- The query of the final table. -/
abbrev plan : Rel :=
  -- the new column comes first (`placement`), and the SELECT list reads the columns by name
  .project [.col 1, .col 0] (.project [.col 1, .col 0]
    (.rowwise ⟨"ML.PREDICT", some "flowtract-fixture.ml.churn", ""⟩ [] [0] 1 (.project [.col 0] (.scan "flowtract-fixture.raw.customers"))))

/-- Normal execution and the statement, as one proposition (`goals_iff`). -/
theorem both : Closure.Goal (Contracts.ChurnScores.Goals.model.decls contracts) Contracts.ChurnScores.Goals.model.required Contracts.ChurnScores.Goals.model.nodes Contracts.ChurnScores.Goals.model.target
    (assumeOf Contracts.ChurnScores.Goals.model []) (postOf everyCustomerOnce) := by
  refine Closure.Goal.storedTables fun E db hE _ _ ha => ?_
  obtain ⟨given, hc, hrows⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_singleton.2 rfl)
  replace hc : db "flowtract-fixture.raw.customers" = some given := hc
  have typed : ∀ r ∈ given, r.Typed [.int64, .string] := fun r hr => (hrows r hr).stored.typed
  -- a row of the final table can be stored, whatever the score is, and keeps its first column
  have written : ∀ (env : Env) (l : List Row), ∀ r ∈ l.map (rowOf (exprsOf env (Row.full []) [.col 1, .col 0])),
      ∃ r', Row.write r [.int64, .float64] = some r' ∧ r'[0]? = r[0]? := fun env l r hr => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨a, v, e⟩ : ∃ a v : Value, rowOf (exprsOf env (Row.full []) [.col 1, .col 0]) z = [a, v] := ⟨_, _, rfl⟩
    rw [e]
    obtain ⟨v', h⟩ := Row.write_cons_float (v := v) (r := []) (r' := []) (ts := []) rfl
    exact ⟨_, Row.write_cons_asIs rfl h, rfl⟩
  refine Closure.StoredSteps.table plan fun ch => ⟨⟨⟨⟨⟨trivial, exprsSafe_static (by decide)⟩, fun c hcon _ _ r _ => by cases hcon; exact nofun⟩, exprsSafe_static (by decide)⟩,
    exprsSafe_static (by decide)⟩, fun he => ?_⟩
  obtain ⟨he, p1⟩ := Rel.project_rows (o := []) he
  obtain ⟨he, p2⟩ := Rel.project_rows (o := []) he
  obtain ⟨he', -, -⟩ := Rel.rowwise_rows (o := []) he
  obtain ⟨-, h2⟩ := Rel.project_rows (o := []) he'
  have scan := Rel.scan_rows (w := E.at "flowtract-fixture.mart.churn_scores") (ch := (((ch.kid 0).kid 0).kid 0).kid 0)
    (s := (((Site.at (.top "flowtract-fixture.mart.churn_scores") 0).at 0).at 0).at 0) (out := Row.full []) hc
  have kept := Rel.rowwise_once_map (o := []) (hE "flowtract-fixture.mart.churn_scores")
    (show (Contracts.ChurnScores.Goals.model.decls contracts).contract? ⟨"ML.PREDICT", some "flowtract-fixture.ml.churn", ""⟩ = some churnPrediction from rfl) rfl rfl (by decide)
    (ts := [.int64]) rfl
    (fun r hr => by
      rw [h2] at hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      match x, typed x (scan.mem_iff.1 hx) with
      | [a, b], h => exact ⟨h.1, trivial⟩) he
    (fun r => (rowOf (exprsOf (E.at "flowtract-fixture.mart.churn_scores").env (Row.full []) [.col 1, .col 0])
      (rowOf (exprsOf (E.at "flowtract-fixture.mart.churn_scores").env (Row.full []) [.col 1, .col 0]) r))[0]?)
    fun r a h => by match r, h with | _ :: _, _ => rfl
  rw [p1]
  refine ⟨fun r hr e => ?_, fun t ht => ⟨t, by simp [Database.set, Contracts.ChurnScores.Goals.model], given, hc, ?_⟩⟩
  · obtain ⟨r', h, -⟩ := written _ _ r hr
    rw [h] at e; cases e
  refine (ht.map _).symm.trans (List.Perm.trans (List.Perm.of_eq (Row.written_map (f := fun r : Row => r[0]?) (written _ _))) ?_)
  rw [p2, List.map_map, List.map_map]
  refine (List.Perm.of_eq kept).trans ?_
  rw [h2, List.map_map]
  refine .trans (.of_eq (List.map_congr_left fun r hr => ?_)) (scan.map _)
  match r, typed r (scan.mem_iff.1 hr) with
  | _ :: _, _ => rfl

theorem statement_post : Contracts.ChurnScores.Goals.«CHURN-01.every-customer».post := (goals_iff.2 both).2

theorem normalExecution_run : Contracts.ChurnScores.Goals.normalExecution := (goals_iff.2 both).1

/-- The premises can hold together, the contract included, for a customer without a country. -/
theorem premises_sat : satShown Contracts.ChurnScores.Goals.model contracts [] .filled := by
  refine satShown_of_input (by decide) (fun c hc => ?_) (by decide)
    (fun n => if n = "flowtract-fixture.raw.customers" then some [[Value.int 1, none]] else none)
    ⟨inputsConform_iff.2 fun t ht => ?_, nofun⟩ (by unfold AllFilled Contracts.ChurnScores.Goals.model; decide)
  · obtain rfl := List.mem_singleton.1 (show c ∈ [churnPrediction] from hc)
    exact churnPrediction.realizable_of_row [none] (by decide) (by simp [churnPrediction]) fun _ _ => trivial
  · obtain rfl := List.mem_singleton.1 ht
    exact ⟨_, rfl, by decide⟩

end Contracts.ChurnScores.Proofs

namespace Contracts.ChurnScores

/-- 意味: この最終テーブルの証拠の一覧。 -/
def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "CHURN-01.every-customer", proof := ``Contracts.ChurnScores.Proofs.statement_post,
      witness := ``Contracts.ChurnScores.Proofs.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success,
      proof := ``Contracts.ChurnScores.Proofs.normalExecution_run, witness := ``Contracts.ChurnScores.Proofs.premises_sat } ]

end Contracts.ChurnScores
