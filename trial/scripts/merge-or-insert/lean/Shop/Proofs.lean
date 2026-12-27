import Shop.Goals
import Flowtract.Verify.Toolbox
import Flowtract.Verify.Branches

namespace Shop
open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify Shop.Goals

abbrev T : String := "flowtract-fixture.mart.order_state"
abbrev R1 : String := "flowtract-fixture.raw.orders@flowtract-fixture.mart.order_state/flowtract-fixture.mart.order_state(1/2)"
abbrev R2 : String := "flowtract-fixture.raw.orders@flowtract-fixture.mart.order_state/flowtract-fixture.mart.order_state(2/2)"

def IsOrder (r : Row) : Prop := ∃ o s a d, r = [some o, s, a, d] ∧ Value.plain (some o) = true
def IsState (r : Row) : Prop := ∃ o s a, r = [some o, s, a] ∧ Value.plain (some o) = true

abbrev grouped (n : String) : Rel := .agg [.col 0] [⟨.max, [.col 1]⟩, ⟨.max, [.col 2]⟩] (.scan n)

theorem grouped_rows {w : World} {db : Database} {ch : Choice} {s : Site} {n : String} {a : Table} (ha : db n = some a) (la : ∀ r ∈ a, IsOrder r)
    (he : ((grouped n).den w db ch s (Row.full [])).errs = []) :
    KeyedAt 0 ((grouped n).den w db ch s (Row.full [])).rows ∧ ∀ r ∈ ((grouped n).den w db ch s (Row.full [])).rows, IsState r := by
  obtain ⟨h1, h2, -, h4⟩ := Rel.agg_nodup (o := []) (by simp) he
  have st : ∀ r ∈ ((grouped n).den w db ch s (Row.full [])).rows, IsState r := fun r hr => by
    obtain ⟨r', hr', e⟩ := h2 r hr
    obtain ⟨o, x, y, d, rfl, p⟩ := la r' ((Rel.scan_rows ha).mem_iff.1 hr')
    match r, h4 r hr, e with
    | [_, u, v], _, e => cases e; exact ⟨o, u, v, rfl, p⟩
  refine ⟨⟨fun r hr => ?_, List.pairwise_map.2 ((List.pairwise_map.1 h1).imp_of_mem fun ha hb ne e => ne ?_)⟩, st⟩
  · obtain ⟨o, u, v, rfl, p⟩ := st r hr; exact ⟨_, rfl, p⟩
  · obtain ⟨o, u, v, rfl, p⟩ := st _ ha; obtain ⟨o', u', v', rfl, p'⟩ := st _ hb; cases e; rfl

theorem isOrder {r : Row} (h : Row.Typed r [.int64, .string, .int64, .date]) (nn : r[0]? ≠ some none) : IsOrder r := by
  match r, h.length with
  | [none, _, _, _], _ => exact absurd rfl nn
  | [some o, s, a, d], _ =>
    simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at h
    exact ⟨o, s, a, d, rfl, (Value.plain_of_type (t := .int64) rfl h.1).resolve_left nofun⟩

theorem keyedAt {t : Table} (typed : ∀ r ∈ t, Row.Typed r [.int64, .string, .int64]) (h : OneEach t) : KeyedAt 0 t := by
  refine ⟨fun r hr => ?_, h.2⟩
  obtain ⟨v, hv, ht⟩ := (typed r hr).get (i := 0) rfl
  exact ⟨v, hv, (Value.plain_of_type (t := .int64) rfl ht).resolve_left fun e => h.1 r hr (e ▸ hv)⟩

theorem oneEach_of {t : Table} (h : KeyedAt 0 t) : OneEach t :=
  ⟨fun r hr e => (by obtain ⟨v, hv, p⟩ := h.1 r hr; rw [e] at hv; cases hv; cases p), h.2⟩

/-- What the MERGE leaves has one row per order. -/
theorem merged {old src t : Table} (k : KeyedAt 0 old) (ks : KeyedAt 0 src) (h : Merge.Upserted 0 0 id old src t) : KeyedAt 0 t :=
  ⟨fun r hr => (h.mem r hr).elim (k.1 r) fun ⟨b, hb, e⟩ => e ▸ ks.1 b hb, h.keyed k.2⟩

theorem perm_keyed {t u : Table} (p : t.Perm u) (h : KeyedAt 0 t) : KeyedAt 0 u :=
  ⟨fun r hr => h.1 r (p.mem_iff.2 hr), (p.map _).nodup_iff.1 h.2⟩

abbrev F1 : String := "flowtract-fixture.mart.order_state@after@1/@0:flowtract_if_0"
abbrev F2 : String := "flowtract-fixture.mart.order_state@after@2/@0:flowtract_if_1"

/-- `EXISTS (SELECT 1 FROM n)` as the condition of the IF. -/
abbrev someRow (n : String) : Rel := .project [.col 0] (.project [.call (.is true) [.col 0]] (.apply .exists 0 (.project [.lit .int64 (some (.int 1))] (.scan n)) (.values [] [[]])))

theorem someRow_rows {w : World} {db : Database} {ch : Choice} {s : Site} {n : String} {old : Table} (h : db n = some old)
    (he : ((someRow n).den w db ch s (Row.full [])).errs = []) :
    ((someRow n).den w db ch s (Row.full [])).rows = [[some (.bool !old.isEmpty)]] := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  obtain ⟨h2, r2⟩ := Rel.project_rows (o := []) h1
  obtain ⟨ch', s', h3, r3⟩ := Rel.exists_rows h2
  obtain ⟨-, r4⟩ := Rel.project_rows (o := []) h3
  have e : ((Rel.project [.lit .int64 (some (.int 1))] (.scan n)).den w db ch' s' (Row.full [])).rows.isEmpty = old.isEmpty := by
    rw [r4, List.isEmpty_map]; exact (Rel.scan_rows h).isEmpty_eq
  rw [r1, r2, r3, e]
  cases old.isEmpty <;> rfl

/-- `NOT` of the condition, for ELSE. -/
abbrev other (V : String) : Rel := .project [.col 0] (.project [.call .not [.col 0]] (.apply .scalar 0 (.scan V) (.values [] [[]])))

set_option hygiene false in
/-- The nodes after the table before the script, `$n`. The creation has an empty one. -/
macro "script " n:term : tactic => `(tactic| (
    refine Closure.Steps.table (someRow $n) fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he f hf => ?_⟩
    rw [someRow_rows hT he] at hf
    obtain rfl := List.perm_singleton.1 hf.symm
    refine Closure.Steps.table (other F1) fun ch => ⟨Rel.reads_variable (v := some (.bool !old.isEmpty)) (by simp [Database.set]), fun he f hf => ?_⟩
    rw [Rel.variable_select (o := []) (v := some (.bool !old.isEmpty)) (by simp [Database.set]) he] at hf
    obtain rfl := List.perm_singleton.1 hf.symm
    cases hold : old.isEmpty
    · refine Closure.Steps.opened (flag := F1) 3 (by simp [Database.set, F1]) ?_ (by decide)
      refine Merge.unique_key (T := $n) rfl 0 0 id (KeyedAt 0) [.int64, .string, .int64] (by simpa [Database.set, T] using hT) (fun r h => ho r h)
        (fun db' same ch s => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he => ?_⟩) (fun _ h => h) (Merge.each (n := 3) fun _ _ _ => ⟨rfl, rfl, Merge.each (n := 3) fun _ _ _ h => by cases h; rfl⟩)
        (Merge.each (n := 3) fun _ _ _ => rfl) fun src t _ _ hS h => ?_
      · have hq := grouped_rows (n := R1) ((same R1 (by decide)).trans (by simpa [Database.set, R1] using ha)) la he
        exact ⟨fun b hb => by obtain ⟨_, _, _, rfl, -⟩ := hq.2 b hb; rfl, hq.1⟩
      · refine Closure.Steps.skipped (rows := t) (by simp [Database.set, Expr.eval, Expr.evalList, cellAt, EDen.call, EDen.ofRes, Fn.app]; try decide) (by simp [Database.set]) fun u hu => ?_
        exact ⟨u, rfl, oneEach_of (perm_keyed hu (merged ko hS h))⟩
    · refine .skipped (rows := []) (by simp [Database.set]) rfl fun t₁ _ => .skipped (rows := []) (by simp [Database.set]) rfl fun t₂ _ =>
        .skipped (rows := old) (by simp [Database.set]) (by simpa [Database.set, T] using hT) fun t₃ h₃ => ?_
      obtain rfl : old = [] := by simpa using hold
      obtain rfl : t₃ = [] := by simpa using h₃.symm
      refine .gated (.union (.scan "flowtract-fixture.mart.order_state@3") (.project [.col 0, .col 1, .col 2] (grouped (R2)))) (rows := []) (by simp [Database.set]) (fun _ ch => Rel.quiet_risks _ (by decide) _ _ _) fun t h => ⟨t, rfl, ?_⟩
      rcases h with ⟨-, ch, he, h⟩ | ⟨-, h⟩
      · obtain ⟨-, h2, r⟩ := Rel.union_rows (o := []) he
        obtain ⟨h3, r'⟩ := Rel.project_rows (o := []) h2
        have hq := grouped_rows (n := R2) (by simpa [Database.set, R2] using hb) lb h3
        rw [r, r', List.map_congr_left (g := id) fun r hr => by obtain ⟨_, _, _, rfl, -⟩ := hq.2 r hr; rfl, List.map_id] at h
        exact oneEach_of (perm_keyed (((Rel.scan_rows (t := []) (by simp [Database.set])).append_right _).symm.trans h) hq.1)
      · obtain rfl : t = [] := by simpa using h.symm
        exact ⟨nofun, .nil⟩))

theorem goal (b : Branch) : Closure.Goal ((program.at fun _ => b).decls []) (program.at fun _ => b).required (program.at fun _ => b).nodes
    (program.at fun _ => b).target (assumeOf (program.at fun _ => b) [keyedBefore]) (postOf keyedAfter) := by
  rcases b with ⟨_ | _, _ | _⟩
  case true.false | true.true =>
    refine Closure.Goal.tables fun E db _ _ _ given => ?_
    obtain ⟨a, ha, la⟩ := inputsConform_iff.1 given.1.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨b, hb, lb⟩ := inputsConform_iff.1 given.1.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    obtain ⟨old, hT, ho⟩ := inputsConform_iff.1 given.1.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))))
    have la := fun r h => isOrder (la r h).stored.typed ((la r h).notNull (i := 0) (by decide))
    have lb := fun r h => isOrder (lb r h).stored.typed ((lb r h).notNull (i := 0) (by decide))
    have ko := keyedAt (fun r h => (ho r h).stored.typed) (stateSatisfies_holds.1 (given.1.2 keyedBefore List.mem_cons_self) old hT)
    have ho := fun r h => (ho r h).stored.typed
    script T
  all_goals
    refine Closure.Goal.tables fun E db _ _ _ given => ?_
    obtain ⟨a, ha, la⟩ := inputsConform_iff.1 given.1.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨b, hb, lb⟩ := inputsConform_iff.1 given.1.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have la := fun r h => isOrder (la r h).stored.typed ((la r h).notNull (i := 0) (by decide))
    have lb := fun r h => isOrder (lb r h).stored.typed ((lb r h).notNull (i := 0) (by decide))
    refine Closure.Steps.created ?_
    have ha : (db.set "flowtract-fixture.mart.order_state@0" []) R1 = some a := by simpa [Database.set, R1] using ha
    have hb : (db.set "flowtract-fixture.mart.order_state@0" []) R2 = some b := by simpa [Database.set, R2] using hb
    obtain ⟨old, hT, ko, ho⟩ : ∃ old, (db.set "flowtract-fixture.mart.order_state@0" []) "flowtract-fixture.mart.order_state@0" = some old ∧ KeyedAt 0 old ∧
      ∀ r ∈ old, Row.Typed r [.int64, .string, .int64] := ⟨[], by simp [Database.set], ⟨nofun, .nil⟩, nofun⟩
    generalize db.set "flowtract-fixture.mart.order_state@0" [] = db at ha hb hT ⊢
    script "flowtract-fixture.mart.order_state@0"

theorem goals : program.runGoal [] [keyedBefore] ∧ program.postGoal [] keyedAfter [keyedBefore] :=
  Program.goals_by_branch T goal

theorem oneRow_post : Goals.«S-01.one-row».post := goals.2
theorem normalExecution_run : Goals.normalExecution := goals.1

theorem premises_sat : program.satShown [] [keyedBefore] .empty := by
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide +kernel) nofun (by decide +kernel) fun a ha db empty => ?_⟩
  obtain rfl := List.mem_singleton.1 ha
  intro t h; rw [empty _ t h]; exact ⟨nofun, .nil⟩

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "S-01.one-row", proof := ``Shop.oneRow_post, used := [``Shop.keyedBefore], witness := ``Shop.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success
      proof := ``Shop.normalExecution_run, used := [``Shop.keyedBefore], witness := ``Shop.premises_sat } ]

end Shop
