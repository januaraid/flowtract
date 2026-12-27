import ShopKeys.Dbt.Goals
import ShopKeys.Rows

/-!
# ShopKeys.Dbt.Proofs — the primary key an enforced contract declares

dbt creates the table with the columns of the contract, and with the key. The model makes an empty table (`mart.customers@0`), adds the rows of the
query, of which it checks that the customer is not NULL (`Rel.checked`), and then asks whether the rows satisfy the key (`mart.customers@2`, `mart.customers@2#keyed`).
-/

namespace ShopKeys.Dbt

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

abbrev table : String := "flowtract-fixture.mart.customers"

abbrev empty : String := "flowtract-fixture.mart.customers@0"

/-- NOT NULL of the contract, as the model asks it of a row. -/
abbrev missing : Expr := .ite (.lit .bool (some (.bool true))) (.ite (.call .isNull [.col 0]) (.lit .bool (some (.bool true))) (.lit .bool (some (.bool false)))) (.lit .bool (some (.bool false)))

/-- The columns of the contract, out of the query. -/
abbrev columns : Rel := .project [.col 0, .col 1] largest

/-- The rows of the query, with the check of NOT NULL. -/
abbrev written : Rel :=
  .checked 2 missing "a value does not fit the column it is written to: NULL where NOT NULL is demanded, or a value that is too long" [0, 1] columns [.lit .int64 none, .lit .int64 none]

/-- Taking both columns of a customer keeps the row. -/
theorem kept {w : World} {r : Row} (h : IsCustomer r) : rowOf (exprsOf w.env (Row.full []) [.col 0, .col 1]) r = r := by
  obtain ⟨c, v, rfl, -⟩ := h; rfl

/-- Every row the contract gets has a customer. -/
theorem chosen {w : World} {db : Database} {ch : Choice} {s : Site} {a : Table} (ha : db orders = some a) (la : ∀ r ∈ a, IsOrder r) :
    ∀ r ∈ (columns.den w db ch s (Row.full [])).rows, IsCustomer r := by
  intro r hr
  obtain ⟨r', h, rfl⟩ := List.mem_map.1 (Rel.project_sub.subset hr)
  have := customers ha la r' h
  rwa [kept this]

/-- Both goals at once: the run succeeds, the check of the key included, and no customer has two rows. -/
theorem both : Goals.program.runGoal [] [] ∧ Goals.program.postGoal [] oneRowPerCustomer [] := by
  refine Program.goals_of_one ?_
  refine Closure.Goal.tables fun E db _ _ _ given => ?_
  obtain ⟨a, ha, la⟩ := inputsConform_iff.1 given.1.1 _ List.mem_cons_self
  replace ha : db orders = some a := ha
  have la := fun r h => isOrder (la r h)
  -- the empty table
  refine Closure.Steps.table (.filter (.conn false [.lit .bool (some (.bool false))]) (.project [.lit .int64 none, .lit .int64 none] (.values [] [[]])))
    fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ z hz => ?_⟩
  rw [(Rel.settled_step (cs := [.lit .int64 none, .lit .int64 none]) rfl).1] at hz
  obtain rfl := hz.symm.eq_nil
  have hO : (db.set empty []) orders = some a := by simp [Database.set, ha, show orders ≠ empty by decide]
  have hZ : (db.set empty []) empty = some [] := by simp [Database.set]
  -- the rows of the query
  refine Closure.Steps.table (.union (.scan empty) written) fun ch => ⟨⟨trivial, ?_⟩, fun he t ht => ?_⟩
  · refine Rel.checked_risks (o := []) rfl (by decide) (Rel.quiet_risks _ (by decide) _ _ _) fun r hr => ?_
    obtain ⟨c, v, rfl, -⟩ := chosen hO la r hr
    exact ⟨rfl, rfl⟩
  obtain ⟨-, h1, e1⟩ := Rel.union_rows (o := []) he
  obtain ⟨h2, e2⟩ := Rel.checked_rows (o := []) rfl (fun r hr => by obtain ⟨c, v, rfl, -⟩ := chosen hO la r hr; rfl) (by decide) h1
  obtain ⟨h3, e3⟩ := Rel.project_rows (o := []) h2
  rw [e1, (Rel.scan_rows hZ).eq_nil, List.nil_append, e2, e3, List.map_map,
    List.map_congr_left (g := id) (fun r hr => by obtain ⟨c, v, rfl, -⟩ := customers hO la r hr; rfl), List.map_id] at ht
  have key := key_perm ht (grouped hO la h3)
  have rows : ∀ r ∈ t, IsCustomer r := fun r hr => customers hO la r (ht.mem_iff.2 hr)
  exact .primaryKey table 2 [0] (t := t) (by simp [Database.set]) (fun r hr => by obtain ⟨_, _, rfl, -⟩ := rows r hr; rfl) key
    fun _ => ⟨t, rfl, oneRow_of_key key⟩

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
