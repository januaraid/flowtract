import Shop.ContractTest.Goals
import Flowtract.GoogleSql.Core.Several
import Flowtract.Verify.Counterexample

/-!
# Shop.ContractTest.Proofs — a proof and a counterexample under a contract

Both rest on the contract `Shop.ContractTest.churnPrediction`, and the report names it:

* every customer is in the final table as often as in the input, whatever the scores are (`both`);
* that every score is present does not follow: the contract permits a NULL (`noScore`). The answer
  in the data is an assumption about the outside; the real model need not behave so.
-/

namespace Shop.ContractTest.Proofs

open Flowtract Flowtract.Verify Flowtract.GoogleSql.Core

abbrev plan : Rel :=
  .rowwise ⟨"ML.PREDICT", some "flowtract-fixture.ml.churn"⟩ [] 1 (.project [.col 0] (.scan "flowtract-fixture.raw.customers"))

/-- Normal execution and the statement, as one proposition (`goals_iff`). -/
theorem both : Closure.Goal (Shop.ContractTest.Goals.model.decls Shop.ContractTest.contracts) Shop.ContractTest.Goals.model.required
    Shop.ContractTest.Goals.model.nodes Shop.ContractTest.Goals.model.target
    (assumeOf Shop.ContractTest.Goals.model []) (postOf everyCustomerOnce) := by
  refine Closure.Goal.tables fun E db hE _ _ ha => ?_
  obtain ⟨customers, hc, hrows⟩ := inputsConform_iff.1 ha.1 _ (List.mem_singleton.2 rfl)
  replace hc : db "flowtract-fixture.raw.customers" = some customers := hc
  have typed : ∀ r ∈ customers, r.Typed [.int64, .string, .bool] := fun r hr => (hrows r hr).stored.typed
  refine Closure.Steps.table plan fun ch => ⟨⟨⟨trivial, exprsSafe_static (by decide)⟩, fun c hcon r hr => ?_⟩, fun he t ht => ?_⟩
  · -- the contract permits no failure
    cases hcon
    exact nofun
  · refine ⟨t, by simp [Database.set, Shop.ContractTest.Goals.model], customers, hc, ?_⟩
    obtain ⟨he, hok, h1⟩ := Rel.rowwise_rows (o := []) he
    obtain ⟨-, h2⟩ := Rel.project_rows (o := []) he
    have scan : ((Rel.scan "flowtract-fixture.raw.customers").den _ db _ _ _).rows.Perm customers :=
      Rel.scan_rows (w := E.at "flowtract-fixture.mart.valid_orders") (ch := (ch.kid 0).kid 0)
        (s := ((Site.at ⟨"flowtract-fixture.mart.valid_orders", []⟩ 0).at 0)) (out := Row.full []) hc
    generalize ((Rel.project [.col 0] (.scan "flowtract-fixture.raw.customers")).den (E.at "flowtract-fixture.mart.valid_orders")
      db (ch.kid 0) (Site.at ⟨"flowtract-fixture.mart.valid_orders", []⟩ 0) (Row.full [])).rows = rows at hok h1 h2
    have width : ∀ x ∈ rows, ∃ a, x = [a] ∧ a.HasType .int64 := fun x hx => by
      rw [h2] at hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      match r, typed r (scan.mem_iff.1 hr) with
      | a :: _, h =>
        simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at h
        exact ⟨a, rfl, h.1⟩
    -- what the contract says of every call: one row of one value
    have call : ∀ x ∈ rows.zipIdx, ∃ score, Den.outRows (extRun (E.at "flowtract-fixture.mart.valid_orders")
        ⟨"ML.PREDICT", some "flowtract-fixture.ml.churn"⟩ [] ⟨"flowtract-fixture.mart.valid_orders", []⟩ x.2 [x.1]) = [[score]] := fun x hx => by
      obtain ⟨t, h⟩ := hok x hx
      obtain ⟨a, e, hty⟩ := width x.1 (List.fst_mem_of_mem_zipIdx hx)
      have := Decls.answer (hE "flowtract-fixture.mart.valid_orders")
        (show (Shop.ContractTest.Goals.model.decls contracts).contract? ⟨"ML.PREDICT", some "flowtract-fixture.ml.churn"⟩ = some churnPrediction from rfl)
        ((Site.at ⟨"flowtract-fixture.mart.valid_orders", []⟩ 1).at x.2) ⟨[], [x.1]⟩
        ⟨trivial, fun r hr => by rw [List.mem_singleton.1 hr, e]; exact ⟨Datum.optHasType_iff.2 hty, trivial⟩, fun _ => rfl⟩
      rw [show (E.at "flowtract-fixture.mart.valid_orders").ext _ _ ⟨[], [x.1]⟩ = .ok t from h] at this
      obtain ⟨⟨htyped, hn⟩, -⟩ := this
      have hlen : t.length = 1 := Nat.le_antisymm (hn.2 1 rfl) hn.1
      match t, hlen with
      | [r], _ =>
        match r, htyped r List.mem_cons_self with
        | [v], _ => exact ⟨v, by rw [h]; rfl⟩
    refine (ht.map _).symm.trans ?_
    rw [h1, List.map_flatMap]
    have : rows.zipIdx.flatMap (fun x => ((Den.outRows (extRun (E.at "flowtract-fixture.mart.valid_orders")
        ⟨"ML.PREDICT", some "flowtract-fixture.ml.churn"⟩ [] ⟨"flowtract-fixture.mart.valid_orders", []⟩ x.2 [x.1])).map
          (x.1 ++ ·)).map (·[0]?)) = rows.zipIdx.map fun x => x.1[0]? := by
      rw [List.map_eq_flatMap]
      simp only [List.flatMap_def]
      refine congrArg List.flatten (List.map_congr_left fun x hx => ?_)
      obtain ⟨score, h⟩ := call x hx
      obtain ⟨a, e, -⟩ := width x.1 (List.fst_mem_of_mem_zipIdx hx)
      rw [h, e]; rfl
    rw [this, zipIdx_map_with (fun r : Row => r[0]?), h2, List.map_map]
    refine .trans (.of_eq (List.map_congr_left fun r hr => ?_)) (scan.map _)
    match r, typed r (scan.mem_iff.1 hr) with
    | _ :: _, _ => rfl

theorem everyCustomer_post : Shop.ContractTest.Goals.«C-01.every-customer».post := (goals_iff.2 both).2

theorem normalExecution_run : Shop.ContractTest.Goals.normalExecution := (goals_iff.2 both).1

/-- The premises can hold together, the contract included, for a table of customers that has a row. -/
theorem premises_sat : satShown Shop.ContractTest.Goals.model Shop.ContractTest.contracts [] .filled := by
  refine satShown_of_input (by decide) ?_ (by decide)
    (fun n => if n = "flowtract-fixture.raw.customers" then some [[Value.int 1, Value.str "JP", Value.bool false]] else none)
    ⟨inputsConform_iff.2 fun t ht => ?_, nofun⟩ (by unfold AllFilled Shop.ContractTest.Goals.model; decide)
  · intro c hc
    obtain rfl := List.mem_singleton.1 (show c ∈ [churnPrediction] from hc)
    exact churnPrediction.realizable_of_row [none] (by decide) (by simp [churnPrediction]) fun _ _ => trivial
  · obtain rfl := List.mem_singleton.1 ht
    exact ⟨_, rfl, by decide⟩

/-- One customer, for whom the prediction has no score. -/
def noScore : Counterexample where
  inputs := [("flowtract-fixture.raw.customers", [[Value.int 1, Value.str "JP", Value.bool false]])]
  answers := [⟨"flowtract-fixture.mart.valid_orders", [0, 1], ⟨"ML.PREDICT", some "flowtract-fixture.ml.churn"⟩, [], [[Value.int 1]], some [[none]]⟩]
  shown := .success [[Value.int 1, none]]
  note := "The contract does not say that a score is never NULL."

theorem noScore_refutes : postRefutes Shop.ContractTest.Goals.model Shop.ContractTest.contracts everyScorePresent [] noScore := by
  refine postRefutes_of ⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => .ok [[none]]⟩ (fun _ => {}) rfl (by decide) ?_ nofun (by same_run)
    (by intro h; exact h _ (List.mem_singleton.2 rfl) rfl)
  have ok : ∀ a, churnPrediction.Permits a (.ok [[none]]) := fun a => by
    refine ⟨⟨?_, by simp [churnPrediction, RowCount.has]⟩, trivial⟩
    intro r hr; cases List.mem_singleton.1 hr; decide
  refine Counterexample.world_conforms ?_ ?_
  · intro n c hc
    cases List.mem_singleton.1 (show c ∈ [churnPrediction] from hc)
    exact ⟨fun _ a _ => ok a, nofun⟩
  · intro x hx c hc _
    cases List.mem_singleton.1 hx
    cases List.mem_singleton.1 (show c ∈ [churnPrediction] from hc)
    exact ⟨rfl, fun _ => ok _⟩

end Shop.ContractTest.Proofs

namespace Shop.ContractTest

/-- 意味: 契約を使う例の証拠の一覧。 -/
def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "C-01.every-customer", proof := ``Shop.ContractTest.Proofs.everyCustomer_post,
      witness := ``Shop.ContractTest.Proofs.premises_sat },
    { proposition := "C-02.score-present", counterexample := some ``Shop.ContractTest.Proofs.noScore,
      proof := ``Shop.ContractTest.Proofs.noScore_refutes },
    { proposition := "flowtract:normal-execution", kind := .success,
      proof := ``Shop.ContractTest.Proofs.normalExecution_run, witness := ``Shop.ContractTest.Proofs.premises_sat } ]

end Shop.ContractTest
