import Flowtract.GoogleSql.Core.Together
import Flowtract.GoogleSql.Core.Cases.ChurnScore
import Flowtract.GoogleSql.Core.Cases.Dedup
import Flowtract.GoogleSql.Core.Cases.SalesByRegion

/-!
# Flowtract.GoogleSql.Core.Cases.Together — premises that hold together, with and without rows

* The example with a contract (`ChurnScore`) and the one that measures a size (`Dedup`) pass
  `Closure.calm`, so their generated premises hold together by the general theorem.
* With rows: the premises the author wrote in `SalesByRegion` hold for two orders of two
  customers, and the premise about ROW_NUMBER in `Dedup` for a table of two versions. So these
  goals speak about tables with rows, too.
-/

namespace Flowtract.GoogleSql.Core.Cases.Together

def env : Env := ⟨.ofDay 0 (by decide), .plain⟩

/-! ## Empty tables: by the general theorem -/

/-- The scores: a contract. -/
theorem churn : ∃ E : RunWorld, E.Conforms ChurnScore.decls.contracts ∧ Closure.Holds E ChurnScore.nodes "scores"
    (Closure.emptyInputs ChurnScore.decls) (ChurnScore.EveryCustomerScored E (Closure.emptyInputs ChurnScore.decls)) :=
  ChurnScore.every_customer_scored.bites env (by simp [ChurnScore.decls])
    (fun c hc => by cases List.mem_singleton.1 hc; exact ChurnScore.realizable) (by decide) (by decide) fun _ => trivial

/-- The latest versions: a size, the row number. -/
example : Closure.sizes Dedup.nodes "latest" = [.rowNumber] := by decide
theorem dedup : ∃ E : RunWorld, E.Conforms Dedup.decls.contracts ∧ Closure.Holds E Dedup.nodes "latest"
    (Closure.emptyInputs Dedup.decls) (Dedup.OneLatest E (Closure.emptyInputs Dedup.decls)) :=
  Dedup.one_latest.bites env (by decide) nofun (by decide) (by decide) fun _ => trivial

/-! ## Tables with rows -/

/-- Customers 1 and 2 with one order each: 30 and -5. -/
def shop : Database := fun n =>
  if n = "orders" then some [[Value.int 1, Value.int 30], [Value.int 2, Value.int (-5)]]
  else if n = "customers" then some [[Value.int 1, some (.str "north")], [Value.int 2, some (.str "south")]] else none

/-- 題名: 売上の集計の前提は、行のある入力で同時に成り立つ

**With rows, the author's premises included.** The run succeeds and gives one row per region. -/
theorem sales : SalesByRegion.decls.Fits shop ∧ Closure.Required (fun _ => []) shop ∧
    SalesByRegion.Premises Dedup.world shop ∧
    (∀ st, ∀ k ∈ Closure.sizes SalesByRegion.nodes "sales", Closure.SizeFits Dedup.world SalesByRegion.nodes "sales" shop st k) ∧
    (Closure.run Dedup.world SalesByRegion.nodes "sales" (fun _ => {}) shop).rows =
      [[some (.str "north"), Value.int 30], [some (.str "south"), Value.int (-5)]] := by
  refine ⟨fun n ts h => ?_, fun _ _ _ i hi => (nomatch hi), ?_, fun st k hk => ?_, by decide⟩
  · simp only [SalesByRegion.decls] at h
    split at h
    · rename_i e; subst e; cases h; exact ⟨_, rfl, by decide⟩
    · split at h <;> cases h
      rename_i e; subst e; exact ⟨_, rfl, by decide⟩
  · intro orders customers ho hc
    cases ho; cases hc
    refine ⟨by decide, fun o ho => ?_, by unfold SumFits; decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact ⟨by decide, _, List.mem_cons_self, rfl⟩
    · exact ⟨by decide, _, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  · rw [show Closure.sizes SalesByRegion.nodes "sales" = [] by decide] at hk; cases hk

/-- 題名: 最新の版を選ぶ問い合わせの前提は、行のある入力で同時に成り立つ

**With rows, where a size is measured**: the row number of two versions of one order. -/
theorem versions : Dedup.decls.Fits Dedup.tied ∧
    (∀ k ∈ Closure.sizes Dedup.nodes "latest", Closure.SizeFits Dedup.world Dedup.nodes "latest" Dedup.tied (fun _ => {}) k) ∧
    (Closure.run Dedup.world Dedup.nodes "latest" (fun _ => {}) Dedup.tied).rows.length = 1 := by
  refine ⟨fun n ts h => ?_, by decide, by decide⟩
  simp only [Dedup.decls] at h
  split at h <;> cases h
  rename_i e; subst e; exact ⟨_, rfl, by decide⟩

end Flowtract.GoogleSql.Core.Cases.Together
