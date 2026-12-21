import Shop.PipelineTest.Goals

/-!
# Shop.PipelineTest.Proofs — the proof of the test system, and its evidence

The goals are the definitions of the generated module `Shop.PipelineTest.Goals`
(`flowtract instruct --task prove`). `flowtract verify` does not read that module: it
generates the goals again from the compiled artifacts and asks the Lean kernel whether the
type of each theorem named below is the goal of the run.
-/

namespace Shop.PipelineTest.Proofs

open Flowtract Flowtract.GoogleSql Flowtract.Verify

/-- The stated assumptions (none) can hold together. -/
theorem sat : Shop.PipelineTest.Goals.«T-01.from-orders».post.sat := satGoal_nil _

theorem rowsFromOrders : Shop.PipelineTest.Goals.«T-01.from-orders».post := by
  refine (postGoal_single _ _ rfl _ _).2 ?_
  intro ctx db t _ hsem
  unfold srcSem at hsem
  simp only [Query.OrderFree, and_self, ite_true] at hsem
  rcases hsem with ⟨rows, xs, t', hdb, hpw, ht, hperm⟩ | ⟨h, _⟩
  · cases ht
    intro r hr
    have hmem : some r ∈ xs := by
      have := (hperm.mem_iff).2 hr
      simpa using this
    obtain ⟨s, hs, v, _, hrow⟩ := hpw.right _ hmem
    refine ⟨rows, hdb, s, hs, ?_⟩
    rcases hrow with ⟨_, out, hall, hout⟩ | ⟨_, _, _, hnone⟩
    · cases hout
      simp only [Expr.SemAll, Expr.Sem] at hall
      obtain ⟨x0, rest0, h0, ⟨x1, rest1, h1, ⟨x2, rest2, h2, h3, e2⟩, e1⟩, e0⟩ := hall
      subst h3 e2 e1 h0 h1 h2
      rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
      · simp [okAll] at e0
      · simp [okAll] at e0
      · simp [okAll] at e0
      · simp only [okAll, List.map, List.cons.injEq, and_true] at e0
        obtain ⟨h0, h1, h2⟩ := e0
        refine ⟨a, b, c, ?_, ?_, ?_, rfl⟩
        · cases ha : s[0]? with
          | none => rw [ha] at h0; cases h0
          | some v => rw [ha] at h0; cases h0; rfl
        · cases hb : s[1]? with
          | none => rw [hb] at h1; cases h1
          | some v => rw [hb] at h1; cases h1; rfl
        · cases hc : s[2]? with
          | none => rw [hc] at h2; cases h2
          | some v => rw [hc] at h2; cases h2; rfl
      · simp [okAll] at e0
    · cases hnone
  · cases h

/-- All the stated assumptions (none) can hold together. -/
theorem runSat : Shop.PipelineTest.Goals.normalExecution.sat := satGoal_nil _

/-- Normal execution: on every input that conforms to the declared schemas the query has a
successful result and no other. The filter (`NOT is_cancelled AND 0 < amount_cents`) and
the select list (three column references) cannot fail on a row of the declared schema. -/
theorem normalExecution : Shop.PipelineTest.Goals.normalExecution := by
  refine (runGoal_single _ _ rfl _).2 ?_
  intro ctx db hadm
  obtain ⟨rows, hdb, hrows⟩ := (inputsConform_iff _ db).1 hadm.1 _ (List.mem_singleton.2 rfl)
  refine srcSem_total ⟨rfl, rfl⟩ hdb fun r hr => ?_
  have hs := (hrows r hr).typed
  exact Query.row_total
    (Expr.safe_and (Expr.safe_not (Expr.safe_col_of_schema hs rfl))
      (Expr.safe_less_int (Expr.safe_lit (v := Value.int 0) (by decide))
        (Expr.safe_col_of_schema hs rfl)))
    (Expr.safeAll_cons (Expr.safe_col_of_schema hs (i := 0) rfl) <|
      Expr.safeAll_cons (Expr.safe_col_of_schema hs (i := 1) rfl) <|
      Expr.safeAll_cons (Expr.safe_col_of_schema hs (i := 2) rfl) <| Expr.safeAll_nil _ r)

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
