import Shop.Goals
import Flowtract.GoogleSql.Core.Several

/-!
# Shop.Proofs — proofs of the requirement system of `mart.valid_orders`, and its evidence

The goals are the definitions of the generated module `Shop.Goals`
(`flowtract instruct --task prove`). A proof is a theorem whose type is a goal; the list
`Shop.evidence` names, per proposition, the theorem that proves it and the theorem that
shows that its premises can hold together.

Structure of the proofs: the query of the model keeps exactly the rows for which
`Shop.qualifies` is true and makes `Shop.outputOf` of them (`keeps_eq`); so every table the
query may return is a permutation of `Shop.expectedRows orders`. Nothing in the query can
fail. `table_goal` says both for any statement that such a permutation satisfies, and the
goals follow from it.
-/

namespace Shop

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

namespace ProofAux

/-- The WHERE condition of the model, as the list of the parts AND joins: `NOT is_cancelled`, `0 < amount_cents`. -/
abbrev keeps : Expr := .conn false [.call .not [.col 3], .call .lt [.lit .int64 (Value.int 0), .col 2]]

/-- The query of the model as the core runs it. -/
abbrev plan : Rel := .project [.col 0, .col 1, .col 2] (.filter keeps (.scan "flowtract-fixture.raw.orders"))

/-- **The condition keeps exactly the qualifying orders.** -/
theorem keeps_eq (env : Env) (a b c d : Value) (rest : Row) (hc : c.HasType .int64) (hd : d.HasType .bool) :
    (keeps.eval env (Row.full []) (Row.full (a :: b :: c :: d :: rest))).val.isTrue = qualifies (a :: b :: c :: d :: rest) := by
  rcases Value.int_cases hc with rfl | ⟨n, rfl, -⟩ <;> rcases Value.bool_cases hd with rfl | ⟨_ | _, rfl⟩ <;>
    first
    | rfl
    | (by_cases hn : 0 < n <;>
        simp [Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, Fn.app, strict1, strict2, cmp, ltD,
          EDen.conn, EDen.is, Value.isBoolish, Value.isTrue, Value.int, qualifies, hn])

/-- **What the query makes of rows of the declared types**: the expected rows. -/
theorem rows_eq (env : Env) (rows : Table)
    (typed : ∀ r ∈ rows, r.Typed [.int64, .int64, .int64, .bool, .timestamp, .timestamp]) :
    (rows.filter fun r => (keeps.eval env (Row.full []) r.full).val.isTrue).map
      (rowOf (exprsOf env (Row.full []) [.col 0, .col 1, .col 2])) = expectedRows rows := by
  have shape : ∀ r ∈ rows, ∃ a b c d rest, r = a :: b :: c :: d :: rest ∧ c.HasType .int64 ∧ d.HasType .bool := by
    intro r hr
    match r, typed r hr with
    | a :: b :: c :: d :: rest, ht =>
      simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at ht
      exact ⟨a, b, c, d, rest, rfl, ht.2.2.1, ht.2.2.2.1⟩
  rw [expectedRows, List.filter_congr fun r hr => ?_]
  · refine List.map_congr_left fun r hr => ?_
    obtain ⟨a, b, c, d, rest, rfl, -, -⟩ := shape r (List.mem_filter.1 hr).1
    rfl
  · obtain ⟨a, b, c, d, rest, rfl, hc, hd⟩ := shape r hr
    exact keeps_eq env a b c d rest hc hd

/-- Normal execution and the statement `s`, as one proposition (`goals_iff`). -/
abbrev Both (s : ReqDef) : Prop :=
  Closure.Goal (Shop.Goals.model.decls []) Shop.Goals.model.required Shop.Goals.model.nodes Shop.Goals.model.target
    (assumeOf Shop.Goals.model []) (postOf s)

/-- **Normal execution and any statement that every permutation of the expected rows satisfies.** -/
theorem table_goal (s : ReqDef)
    (h : ∀ [RunMoment] db orders t, db ordersTable = some orders → (expectedRows orders).Perm t → s.post db t) : Both s := by
  refine Closure.Goal.tables fun E db _ _ _ ha => ?_
  obtain ⟨orders, ho, hrows⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_singleton.2 rfl)
  replace ho : db "flowtract-fixture.raw.orders" = some orders := ho
  refine Closure.Steps.table plan fun ch => ?_
  refine ⟨⟨⟨trivial, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩,
    fun he t ht => ⟨t, by simp [Database.set, Shop.Goals.model], ?_⟩⟩
  refine @h (_) db orders t ho ?_
  obtain ⟨he, h1⟩ := Rel.project_rows (o := []) he
  rw [h1, (Rel.filter_rows (o := []) he).2] at ht
  rw [rows_eq _ _ fun r hr => (hrows r ((Rel.scan_rows ho).mem_iff.1 hr)).stored.typed] at ht
  exact (((Rel.scan_rows ho).symm.filter _).map _).trans ht

end ProofAux

/-- Proof of R-01.amounts-positive: every amount of the final table is positive. -/
theorem amountsPositive_goal : ProofAux.Both amountsPositive := ProofAux.table_goal amountsPositive fun db orders t _ hperm row hrow => by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (hperm.mem_iff.2 hrow)
  have hq := (List.mem_filter.1 hr).2
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> try (simp [qualifies] at hq)
  split at hq
  · rename_i amount h2 h3
    exact ⟨amount, h2, by simpa using hq⟩
  · cases hq

theorem amountsPositive_post : Shop.Goals.«R-01.amounts-positive».post := (goals_iff.2 amountsPositive_goal).2

/-- Proof of R-02.only-qualifying: no row beyond the output rows of qualifying orders. -/
theorem onlyQualifying_post : Shop.Goals.«R-02.only-qualifying».post :=
  (goals_iff.2 <| ProofAux.table_goal onlyQualifyingOrders fun _ orders _ ho hperm =>
    ⟨orders, ho, fun row => Nat.le_of_eq (hperm.count_eq row).symm⟩).2

/-- Proof of R-03.all-qualifying: every output row of a qualifying order is there. -/
theorem allQualifying_post : Shop.Goals.«R-03.all-qualifying».post :=
  (goals_iff.2 <| ProofAux.table_goal allQualifyingOrders fun _ orders _ ho hperm =>
    ⟨orders, ho, fun row => Nat.le_of_eq (hperm.count_eq row)⟩).2

/-- Proof of normal execution: nothing in the query can fail on rows of the declared types. -/
theorem normalExecution_run : Shop.Goals.normalExecution := (goals_iff.2 amountsPositive_goal).1

/-- The premises can hold together, for an orders table that has a row. No assumption is stated. -/
theorem premises_sat : satShown Shop.Goals.model [] [] .filled := by
  refine satShown_of_input (by decide) nofun (by decide)
    (fun n => if n = "flowtract-fixture.raw.orders" then
      some [[Value.int 1, Value.int 10, Value.int 500, Value.bool false, some (.timestamp 0), some (.timestamp 0)]] else none)
    ⟨inputsConform_iff.2 fun t ht => ?_, nofun⟩ (by unfold AllFilled Shop.Goals.model; decide)
  obtain rfl := List.mem_singleton.1 ht
  exact ⟨_, rfl, by decide⟩

/-- 意味: 要件体系 `Shop.systems` の証拠の一覧。命題ごとに、目標の定理と充足可能性の定理。 -/
def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "R-01.amounts-positive", proof := `Shop.amountsPositive_post,
      witness := `Shop.premises_sat },
    { proposition := "R-02.only-qualifying", proof := `Shop.onlyQualifying_post,
      witness := `Shop.premises_sat },
    { proposition := "R-03.all-qualifying", proof := `Shop.allQualifying_post,
      witness := `Shop.premises_sat },
    -- normal execution (generated by Flowtract; always this id and kind)
    { proposition := "flowtract:normal-execution", kind := .success,
      proof := `Shop.normalExecution_run, witness := `Shop.premises_sat } ]

end Shop
