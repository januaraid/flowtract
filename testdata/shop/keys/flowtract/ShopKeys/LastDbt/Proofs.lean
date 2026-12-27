import ShopKeys.LastDbt.Goals
import ShopKeys.LastRows

/-!
# ShopKeys.LastDbt.Proofs — the key of a contract, for a table that a MERGE updates

dbt puts the new rows into a table `last_orders__dbt_tmp` first, which has the columns and the key of the contract as well, and then runs the MERGE. So an update asks the key
twice, of that table and of the final one, and NOT NULL of the rows that are written to each.
-/

namespace ShopKeys.LastDbt

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify ShopKeys.LastDbt.Goals

abbrev temp : String := "flowtract-fixture.mart.last_orders@after@1/flowtract-fixture.mart.last_orders__dbt_tmp"

/-- What is known of the rows a query of the contract gives. -/
abbrev Good (t : Table) : Prop := KeyHolds [0] t ∧ ∀ r ∈ t, IsCustomer r

theorem Good.perm {t u : Table} (h : Good t) (p : t.Perm u) : Good u := ⟨key_perm p h.1, fun r hr => h.2 r (p.mem_iff.2 hr)⟩

theorem Good.two {t : Table} (h : Good t) : ∀ r ∈ t, r.length = 2 := fun r hr => by obtain ⟨_, _, rfl, -⟩ := h.2 r hr; rfl

abbrev drawn : String := "flowtract-fixture.mart.last_orders@after@3/@1:flowtract_nulls_match"

/-- The source of the MERGE: the new rows, each with the value of the variable, which never matters because no customer is NULL. -/
theorem source {D : Decls} {w : World} {db : Database} {ch : Choice} {s : Site} {t : Table} {v : Value} (hT : db temp = some t) (hV : db drawn = some [[v]]) (good : Good t) :
    let q := Rel.project [.col 0, .col 1, .col 2] (.apply .scalar 2 (.scan drawn) (.scan temp))
    q.Risks D w db ch s (Row.full []) ∧ (∀ b ∈ (q.den w db ch s (Row.full [])).rows, ∃ c x y, b = [some c, x, y] ∧ Value.plain (some c) = true) ∧
      ((q.den w db ch s (Row.full [])).errs = [] → KeyedAt 0 (q.den w db ch s (Row.full [])).rows ∧ ∀ b ∈ (q.den w db ch s (Row.full [])).rows, IsCustomer (b.take 2)) := by
  intro q
  have mem : ∀ b ∈ (q.den w db ch s (Row.full [])).rows, ∃ c x y, b = [some c, x, y] ∧ Value.plain (some c) = true := by
    have h : (q.den w db ch s (Row.full [])).Keeps (·.take 2) (t.map fun r => (rowOf (exprsOf w.env (Row.full []) [.col 0, .col 1, .col 2]) r).take 2) :=
      .project <| .apply (.scan hT) fun r hr v => by obtain ⟨_, _, rfl, -⟩ := good.2 r ((Rel.scan_rows hT).mem_iff.1 hr); rfl
    intro b hb
    obtain ⟨r, h1, e⟩ := List.mem_map.1 (h.mem hb)
    obtain ⟨c, x, rfl, p⟩ := good.2 r h1
    obtain ⟨b', -, rfl⟩ := List.mem_map.1 (Rel.project_sub.subset hb)
    obtain ⟨e0, e1⟩ := List.cons.inj e
    exact ⟨c, x, _, by rw [← show _ = some c from e0.symm, ← show _ = x from (List.cons.inj e1).1.symm]; rfl, p⟩
  refine ⟨⟨Rel.variable_risks hV trivial, exprsSafe_static (by decide)⟩, mem, fun he => ⟨⟨fun b hb => ?_, ?_⟩, fun b hb => ?_⟩⟩
  · obtain ⟨c, x, y, rfl, p⟩ := mem b hb; exact ⟨_, rfl, p⟩
  · obtain ⟨h1, e1⟩ := Rel.project_rows (o := []) he
    obtain ⟨-, e2⟩ := Rel.variable_rows hV h1
    rw [e1, e2, List.map_map, List.map_map, List.map_congr_left (g := (·[0]?)) fun r hr => by obtain ⟨_, _, rfl, -⟩ := good.2 r ((Rel.scan_rows hT).mem_iff.1 hr); rfl]
    exact ((Rel.scan_rows hT).map _).nodup_iff.2 (keyedAt_of good.1).2
  · obtain ⟨c, x, y, rfl, p⟩ := mem b hb; exact ⟨c, x, rfl, p⟩

/-- Both goals, in every case. -/
theorem goal (b : Branch) : Closure.Goal ((program.at fun _ => b).decls []) (program.at fun _ => b).required (program.at fun _ => b).nodes
    (program.at fun _ => b).target (assumeOf (program.at fun _ => b) [earlierKeyed]) (postOf lastOneEach) := by
  rcases b with ⟨_ | _, _ | _⟩
  case true.false =>            -- the table is there: the MERGE
    refine Closure.Goal.tables fun E db _ _ _ given => ?_
    obtain ⟨a, ha, la⟩ := inputsConform_iff.1 given.1.1 _ List.mem_cons_self
    obtain ⟨old, hT, ho⟩ := inputsConform_iff.1 given.1.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    have la := fun r h => isOrder (la r h)
    have ko : OneEach old := stateSatisfies_holds.1 (given.1.2 earlierKeyed List.mem_cons_self) old hT
    refine Closure.Steps.checked (q := .project [.col 0, .col 1] (perCustomer 0 newer)) rfl Good (fun db' same ch s => ?_) fun rows t good ht => ?_
    · have hq := fun ch s => newer_orders (w := E.at temp) (ch := ch) (s := s) ((same orders (by decide)).trans ha) la
      exact ⟨Rel.quiet_risks _ (by decide) _ _ _, fun r hr => by obtain ⟨c, v, rfl, -⟩ := chosen (hq _ _) r hr; exact ⟨rfl, rfl⟩,
        fun he => ⟨chosen_key (hq _ _) he, chosen (hq _ _)⟩⟩
    replace good := good.perm ht
    refine .primaryKey "flowtract-fixture.mart.last_orders@after@1/flowtract-fixture.mart.last_orders__dbt_tmp" 2 [0] (t := t) (by simp [Database.set]) good.two good.1 fun _ => ?_
    -- the variable `flowtract_nulls_match`, whose value does not matter
    refine Closure.Steps.table (.project [.col 0] (.project [.call .lt [.col 0, .lit .float64 (some (.float (.ofBits 4602678819172646912)))]]
      (.window [] [] (.pos (.fresh .rand) 0 none []) [] (.values [] [[]])))) fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he v hv => ?_⟩
    obtain ⟨v, rfl⟩ := Rel.drawn_row he hv
    refine Merge.unique_key_checked (T := last) rfl 0 0 (·.take 2) (fun t => KeyedAt 0 t ∧ ∀ b ∈ t, IsCustomer (b.take 2)) [.int64, .int64] (by simpa [Database.set, last] using hT)
      (fun r h => (ho r h).stored.typed) (fun db' same ch s => ?_) (fun _ h => h.1) (Merge.each (n := 3) fun _ _ _ => ⟨rfl, rfl, Merge.each (n := 2) fun _ _ _ => rfl⟩)
      (Merge.each (n := 2) fun _ _ => rfl) fun src u _ _ hS h => ?_
    · obtain ⟨h1, h2, h3⟩ := source (t := t) (v := v) (w := E.at (last ++ "@after#acts")) (ch := ch) (s := s) ((same temp (by decide)).trans (by simp [Database.set, temp])) ((same drawn (by decide)).trans (by simp [Database.set, drawn])) good
      exact ⟨h1, fun b hb => by obtain ⟨c, x, y, rfl, p⟩ := h2 b hb; exact ⟨rfl, ⟨_, rfl, p⟩, fun _ _ => rfl⟩, h3⟩
    · obtain ⟨k, two⟩ := merged (fun r h => (ho r h).stored.typed) ko hS.2 h
      exact .primaryKey "flowtract-fixture.mart.last_orders@after" 2 [0] (t := u) (by simp [Database.set]) two k.holds fun _ => ⟨u, rfl, oneEach_of k⟩
  all_goals                     -- the creation, and the full refresh, which has the same query
    refine Closure.Goal.tables fun E db _ _ _ given => ?_
    obtain ⟨a, ha, la⟩ := inputsConform_iff.1 given.1.1 _ List.mem_cons_self
    have la := fun r h => isOrder (la r h)
    refine Closure.Steps.checked (q := .project [.col 0, .col 1] (perCustomer 0 (.scan orders))) rfl Good (fun db' same ch s => ?_) fun rows t good ht => ?_
    · have hq := fun ch s => scanned (w := E.at (last ++ "@after")) (ch := ch) (s := s) ((same orders (by decide)).trans ha) la
      exact ⟨Rel.quiet_risks _ (by decide) _ _ _, fun r hr => by obtain ⟨c, v, rfl, -⟩ := chosen (hq _ _) r hr; exact ⟨rfl, rfl⟩,
        fun he => ⟨chosen_key (hq _ _) he, chosen (hq _ _)⟩⟩
    replace good := good.perm ht
    exact .primaryKey "flowtract-fixture.mart.last_orders@after" 2 [0] (t := t) (by simp [Database.set]) good.two good.1 fun _ => ⟨t, rfl, oneEach_of (keyedAt_of good.1)⟩

theorem goals : program.runGoal [] [earlierKeyed] ∧ program.postGoal [] lastOneEach [earlierKeyed] :=
  Program.goals_by_branch last goal

theorem oneRow_post : Goals.«LAST-01.one-row».post := goals.2
theorem normalExecution_run : Goals.normalExecution := goals.1

/-- The premises hold of a run on empty tables. -/
theorem premises_sat : program.satShown [] [earlierKeyed] .empty := by
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide) nofun (by decide) fun a ha db empty => ?_⟩
  obtain rfl := List.mem_singleton.1 ha
  intro t h; rw [empty _ t h]; exact ⟨nofun, .nil⟩

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "LAST-01.one-row", proof := ``ShopKeys.LastDbt.oneRow_post, used := [``ShopKeys.earlierKeyed], witness := ``ShopKeys.LastDbt.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success
      proof := ``ShopKeys.LastDbt.normalExecution_run, used := [``ShopKeys.earlierKeyed], witness := ``ShopKeys.LastDbt.premises_sat } ]

end ShopKeys.LastDbt
