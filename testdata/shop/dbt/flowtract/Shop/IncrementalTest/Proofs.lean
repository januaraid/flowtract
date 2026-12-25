import Shop.IncrementalTest.Goals
import Flowtract.GoogleSql.Core.Merge.Forms
import Flowtract.Verify.Branches

/-!
# Shop.IncrementalTest.Proofs — the key of an incremental table stays unique

What has to be thought about is short: the source of the MERGE consists of rows of `raw.orders`, each used at most once
(`source_below`), so its key is unique (`keyed_of_below`); `Merge.upsert` says what the MERGE makes of it.
-/

namespace Shop.IncrementalTest

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify Shop.IncrementalTest.Goals

namespace ProofAux

/-- What the SQL selects from an order. -/
abbrev picked : List Expr := [.col 0, .col 1, .col 2, .col 3, .col 5]
abbrev pick (env : Env) : Row → Row := rowOf (exprsOf env [] picked)

/-- The source of the MERGE: the orders updated after the newest one in the table. -/
abbrev source : Rel :=
  .project picked (.project (Merge.cols 6) (.filter (.conn false [.call .lt [.col 6, .col 5]])
    (.apply .scalar 6 (.agg [] [⟨.max, [.col 4]⟩] (.scan "flowtract-fixture.mart.orders_current")) (.scan "flowtract-fixture.raw.orders"))))

/-- An order has six columns. -/
abbrev Six (r : Row) : Prop := ∃ a b c d e f, r = [a, b, c, d, e, f]

theorem six {r : Row} (h : r.length = 6) : Six r := by
  match r, h with
  | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, rfl⟩

/-- Some of the orders, each at most once, still have unique numbers. -/
theorem keyed_of_below {env : Env} {orders t : Table} (ht : ∀ r ∈ orders, Six r) (hk : Keyed orders) (h : Below t (orders.map (pick env))) :
    Keyed t := by
  have key : ∀ r ∈ orders, (pick env r)[0]? = r[0]? := fun r hr => by
    obtain ⟨a, b, c, d, e, f, rfl⟩ := ht r hr; rfl
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.1 (h.mem hr)
    rw [key r' hr']; exact hk.1 r' hr'
  · have h' := h.map (·[0]?)
    rw [List.map_map, List.map_congr_left (f := (·[0]?) ∘ pick env) (g := (·[0]?)) key] at h'
    exact h'.nodup hk.2

theorem keyedAt {t : Table} (h : Keyed t) : KeyedAt 0 t :=
  ⟨fun r hr => let ⟨_, e⟩ := h.1 r hr; ⟨_, e, rfl⟩, h.2⟩

/-- The rows of the source are orders, each at most once, whatever the engine chooses. -/
theorem source_below {w : World} {db : Database} {orders : Table} (ho : db "flowtract-fixture.raw.orders" = some orders)
    (ht : ∀ r ∈ orders, Six r) (ch : Choice) (s : Site) : Below (source.den w db ch s []).rows (orders.map (pick w.env)) := by
  have h : (source.den w db ch s []).Keeps id (orders.map fun r => pick w.env (rowOf (exprsOf w.env [] (Merge.cols 6)) r)) :=
    .project <| .project <| .filter <| .apply (.scan ho) fun r hr v => by
      obtain ⟨a, b, c, d, e, f, rfl⟩ := ht r ((Rel.scan_rows ho).mem_iff.1 hr); rfl
  rw [Den.Keeps, List.map_id] at h
  rwa [List.map_congr_left (g := pick w.env) fun r hr => by obtain ⟨a, b, c, d, e, f, rfl⟩ := ht r hr; rfl] at h

/-- So are the rows of the creation. -/
theorem creation_below {w : World} {db : Database} {orders : Table} (ho : db "flowtract-fixture.raw.orders" = some orders) (ch : Choice)
    (s : Site) : Below ((Rel.project picked (.scan "flowtract-fixture.raw.orders")).den w db ch s []).rows (orders.map (pick w.env)) := by
  have h : ((Rel.project picked (.scan "flowtract-fixture.raw.orders")).den w db ch s []).Keeps id (orders.map (pick w.env)) := .project (.scan ho)
  rwa [Den.Keeps, List.map_id] at h

abbrev assumptions : List AssumptionDef := [ordersKeyed, currentKeyed]

/-- Both goals, in every case. -/
theorem goal (b : Branch) : Closure.Goal ((program.at fun _ => b).decls []) (program.at fun _ => b).required (program.at fun _ => b).nodes
    (program.at fun _ => b).target (assumeOf (program.at fun _ => b) assumptions) (postOf outputKeyed) := by
  rcases b with ⟨_ | _, _ | _⟩
  case true.false =>            -- the table is there: the MERGE
    refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨orders, ho, hr⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    obtain ⟨old, hT, hr'⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    have ht : ∀ r ∈ orders, Six r := fun r h => six (hr r h).stored.typed.length
    have ko : Keyed orders := stateSatisfies_holds.1 (ha.1.2 ordersKeyed List.mem_cons_self) orders ho
    have kt : Keyed old := stateSatisfies_holds.1 (ha.1.2 currentKeyed (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))) old hT
    refine Merge.upsert (SRC := source) rfl 0 0 id Keyed hT (fun a h => (hr' a h).stored.typed.length)
      (fun db' same ch s => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ => ?_⟩) (keyedAt kt) (fun _ h => keyedAt h) ?_ ?_ ?_
    · have h := fun w => source_below (w := w) ((same _ (by decide)).trans ho) ht ch s
      refine ⟨fun b hb => ?_, keyed_of_below ht ko (h _)⟩
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 ((h _).mem hb); rfl
    · exact Merge.each (n := 5) fun _ _ _ _ _ => ⟨rfl, rfl, Merge.each (n := 5) fun _ _ _ _ _ => rfl⟩
    · exact Merge.each (n := 5) fun _ _ _ _ _ => rfl
    · intro src t _ _ hS hp hk
      refine ⟨t, rfl, fun r hr => ?_, hk.2⟩
      rcases List.mem_append.1 (hp.mem_iff.1 hr) with hr | hr
      · exact kt.1 r (List.mem_filter.1 hr).1
      · rw [List.map_id] at hr; exact hS.1 r hr
  all_goals                     -- the creation, and the full refresh, which has the same query
    refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨orders, ho, hr⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    have ht : ∀ r ∈ orders, Six r := fun r h => six (hr r h).stored.typed.length
    have ko : Keyed orders := stateSatisfies_holds.1 (ha.1.2 ordersKeyed List.mem_cons_self) orders ho
    refine Closure.Steps.table (.project picked (.scan "flowtract-fixture.raw.orders")) fun ch =>
      ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ t hp => ⟨t, rfl, ?_⟩⟩
    exact keyed_of_below ht ko ((Below.of_perm hp.symm).trans (creation_below ho _ _))

end ProofAux

theorem goals : program.runGoal [] ProofAux.assumptions ∧ program.postGoal [] outputKeyed ProofAux.assumptions :=
  Program.goals_by_branch "flowtract-fixture.mart.orders_current" ProofAux.goal

theorem keyed_post : Goals.«I-01.keyed».post := goals.2
theorem runs : Goals.normalExecution := goals.1

theorem premises_sat : program.satShown [] ProofAux.assumptions .empty := by
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide) nofun (by decide) fun a ha db empty => ?_⟩
  rcases List.mem_cons.1 ha with rfl | ha
  · intro t h; rw [empty _ t h]; exact ⟨nofun, .nil⟩
  · obtain rfl := List.mem_singleton.1 ha
    intro t h; rw [empty _ t h]; exact ⟨nofun, .nil⟩

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "I-01.keyed", proof := ``Shop.IncrementalTest.keyed_post, used := [``ordersKeyed, ``currentKeyed],
      witness := ``Shop.IncrementalTest.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success, proof := ``Shop.IncrementalTest.runs,
      used := [``ordersKeyed, ``currentKeyed], witness := ``Shop.IncrementalTest.premises_sat } ]

end Shop.IncrementalTest
