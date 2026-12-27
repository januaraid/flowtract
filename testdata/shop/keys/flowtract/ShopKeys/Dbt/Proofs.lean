import ShopKeys.Dbt.Goals
import ShopKeys.Rows

/-!
# ShopKeys.Dbt.Proofs — the primary key an enforced contract declares

dbt creates the table with the columns of the contract, and with the key. The model makes an empty table (`mart.customers@0`), adds the rows of the
query, of which it checks that the customer is not NULL (`Closure.Steps.checked`), and then asks whether the rows satisfy the key (`mart.customers@2`, `mart.customers@2#keyed`).
-/

namespace ShopKeys.Dbt

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

/-- Both goals at once: the run succeeds, the check of the key included, and no customer has two rows. -/
theorem both : Goals.program.runGoal [] [] ∧ Goals.program.postGoal [] oneRowPerCustomer [] := by
  refine Program.goals_of_one ?_
  refine Closure.Goal.tables fun E db _ _ _ given => ?_
  obtain ⟨a, ha, la⟩ := inputsConform_iff.1 given.1.1 _ List.mem_cons_self
  have la := fun r h => isOrder (la r h)
  -- the empty table, and the rows of the query with the check of NOT NULL
  refine Closure.Steps.checked (q := .project [.col 0, .col 1] largest) rfl (fun t => KeyHolds [0] t ∧ ∀ r ∈ t, IsCustomer r) (fun db' same ch s => ?_) fun rows t ⟨key, ok⟩ ht => ?_
  · have hO := (same orders (by decide)).trans ha
    exact ⟨Rel.quiet_risks _ (by decide) _ _ _, fun r hr => by obtain ⟨c, v, rfl, -⟩ := chosen (scanned hO la) r hr; exact ⟨rfl, rfl⟩,
      fun he => ⟨chosen_key (scanned hO la) he, chosen (scanned hO la)⟩⟩
  exact .primaryKey "flowtract-fixture.mart.customers" 2 [0] (t := t) (by simp [Database.set])
    (fun r hr => by obtain ⟨_, _, rfl, -⟩ := ok r (ht.mem_iff.2 hr); rfl) (key_perm ht key) fun _ => ⟨t, rfl, oneRow_of_key (key_perm ht key)⟩

theorem oneRow_post : Goals.«CUSTOMERS-01.one-row».post := both.2

theorem normalExecution_run : Goals.normalExecution := both.1

/-- The premises hold of two orders of one customer. -/
theorem premises_sat : Goals.program.satShown [] [] .filled := by
  refine ⟨fun _ => ⟨true, false⟩, nofun, satShown_of_input (by decide) nofun (by decide) (fun _ => some [order 1 10 500, order 2 10 700])
    ⟨inputsConform_iff.2 fun t ht => ⟨_, rfl, ?_⟩, nofun⟩ (by unfold AllFilled; decide)⟩
  obtain rfl := List.mem_singleton.1 ht
  decide

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "CUSTOMERS-01.one-row", proof := ``ShopKeys.Dbt.oneRow_post, witness := ``ShopKeys.Dbt.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success
      proof := ``ShopKeys.Dbt.normalExecution_run, witness := ``ShopKeys.Dbt.premises_sat } ]

end ShopKeys.Dbt
