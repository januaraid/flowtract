import ShopKeys.Dataform.Goals
import ShopKeys.Rows

/-!
# ShopKeys.Dataform.Proofs — the primary key a statement declares

The model has two nodes more than the SQL has statements, `mart.customers@1` and `mart.customers@1#keyed`: they ask whether the rows satisfy the key.
`Closure.Steps.primaryKey` passes both.
-/

namespace ShopKeys.Dataform

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

/-- Both goals at once: the run succeeds, the check of the key included, and no customer has two rows. -/
theorem both : Goals.program.runGoal [] [] ∧ Goals.program.postGoal [] oneRowPerCustomer [] := by
  refine Program.goals_of_one ?_
  refine Closure.Goal.tables fun E db _ _ _ given => ?_
  obtain ⟨a, ha, la⟩ := inputsConform_iff.1 given.1.1 _ List.mem_cons_self
  replace ha : db orders = some a := ha
  refine Closure.Steps.table largest fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he t ht => ?_⟩
  have la := fun r h => isOrder (la r h)
  have key := key_perm ht (grouped (scanned ha la) he)
  have rows : ∀ r ∈ t, IsCustomer r := fun r hr => customers (scanned ha la) r (ht.mem_iff.2 hr)
  exact .primaryKey "flowtract-fixture.mart.customers" 2 [0] (t := t) (by simp [Database.set])
    (fun r hr => by obtain ⟨_, _, rfl, -⟩ := rows r hr; rfl) key fun _ => ⟨t, rfl, oneRow_of_key key⟩

theorem oneRow_post : Goals.«CUSTOMERS-01.one-row».post := both.2

theorem normalExecution_run : Goals.normalExecution := both.1

/-- The premises hold of two orders of one customer. -/
theorem premises_sat : Goals.program.satShown [] [] .filled := by
  refine ⟨fun _ => ⟨true, false⟩, nofun, satShown_of_input (by decide) nofun (by decide) (fun _ => some [order 1 10 500, order 2 10 700])
    ⟨inputsConform_iff.2 fun t ht => ⟨_, rfl, ?_⟩, nofun⟩ (by unfold AllFilled; decide)⟩
  obtain rfl := List.mem_singleton.1 ht
  decide

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "CUSTOMERS-01.one-row", proof := ``ShopKeys.Dataform.oneRow_post, witness := ``ShopKeys.Dataform.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success
      proof := ``ShopKeys.Dataform.normalExecution_run, witness := ``ShopKeys.Dataform.premises_sat } ]

end ShopKeys.Dataform
