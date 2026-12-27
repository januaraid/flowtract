import Shop.Goals
import Flowtract.Verify.Toolbox

namespace Shop
open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

abbrev raw : String := "flowtract-fixture.raw.customers"
abbrev snap : String := "flowtract-fixture.staging_mart.customers_snapshot"
abbrev made : String := "flowtract-fixture.staging_mart.customers_snapshot@after"
abbrev tmp : String := "flowtract-fixture.staging_mart.customers_snapshot@after@0/flowtract-fixture.staging_mart.customers_snapshot__dbt_tmp"
abbrev target : String := "flowtract-fixture.staging_mart.m6_current_customers"

abbrev int (n : Int) : Value := some (.int n)
abbrev at' (u : Int) : Value := some (.timestamp u)
abbrev str (s : String) : Value := some (.str s)
abbrev lit (s : String) : Expr := .lit .string (some (.str s))
abbrev nul (i : Nat) : Expr := .call .isNull [.col i]
abbrev lt (i j : Nat) : Expr := .call .lt [.col i, .col j]
abbrev scd : Expr := Snapshot.idOf (.call (.lib (.cast .intToString)) [.col 0]) (.col 3)

/-! ### The staging query of dbt -/

abbrev openPart : Rel := .project [.col 0, .col 1, .col 2, .col 3, .col 4, .col 5, .col 6, .col 7, .col 0] (.filter (.conn false [nul 7]) (.scan snap))
abbrev leftIns : List Expr := [.col 0, .col 1, .col 2, .col 3, .col 0, .col 3, .col 3, Snapshot.noEnd 3, scd]
abbrev leftUpd : List Expr := [.col 0, .col 1, .col 2, .col 3, .col 0, .col 3, .col 3, .col 3]
abbrev insPart : Rel :=
  .project [.col 0, .col 1, .col 2, .col 3, .col 4, .col 1, .col 4, .col 4, .col 8, .col 9]
    (.project [.col 0, .col 5, .col 2, .col 3, .col 7, .col 5, .col 7, .col 7, .col 8, .col 9]
      (.project [lit "insert", .col 4, .col 1, .col 2, .col 6, .col 4, .col 6, .col 6, .col 7, .col 8]
        (.filter (Snapshot.insertIf 17 (lt 15 6)) (.join .left 9 9 (.call .eq [.col 17, .col 4]) (.project leftIns (.scan raw)) openPart))))
abbrev updPart : Rel :=
  .project [.col 0, .col 1, .col 2, .col 3, .col 4, .col 1, .col 4, .col 4, .col 4, .col 9]
    (.project [.col 0, .col 5, .col 2, .col 3, .col 8, .col 5, .col 8, .col 8, .col 8, .col 9]
      (.project [lit "update", .col 4, .col 1, .col 2, .col 7, .col 4, .col 7, .col 7, .col 7, .col 12]
        (.join .inner 8 9 (Snapshot.endIf 16 4 (lt 14 7)) (.project leftUpd (.scan raw)) openPart)))
abbrev staging : Rel := .union insPart updPart

/-! ### The rows -/

structure Cust where (n u : Int) (e c : Value)
structure Rec where (n v : Int) (a b c e : Value)

def Dated (u : Int) : Prop := timestampMin ≤ u ∧ u ≤ timestampMax
abbrev Cust.row (x : Cust) : Row := [int x.n, x.e, x.c, at' x.u]
abbrev Rec.row (d : Rec) : Row := [int d.n, d.a, d.b, d.c, str (scdOf d.n d.v), at' d.v, at' d.v, d.e]
abbrev Rec.isOpen (d : Rec) : Bool := d.e.isNone
abbrev fresh (x : Cust) : Row := [str "insert", int x.n, x.e, x.c, at' x.u, int x.n, at' x.u, at' x.u, none, str (scdOf x.n x.u)]
abbrev ended (d : Rec) (x : Cust) : Row := [str "update", int x.n, x.e, x.c, at' x.u, int x.n, at' x.u, at' x.u, at' x.u, str (scdOf d.n d.v)]

/-- The premises, about the rows. -/
structure Known (cs : List Cust) (old : List Rec) : Prop where
  times : (∀ x ∈ cs, Dated x.u) ∧ ∀ d ∈ old, Dated d.v
  ids : (cs.map fun x => int x.n).Nodup
  opens : ((old.filter Rec.isOpen).map fun d => int d.n).Nodup
  apart : Hash.NoCollision Hash.md5 ((cs.map Cust.row).filterMap (textAt 3) ++ (old.map Rec.row).filterMap (textAt 5))

variable {w : World} {db : Database} {ch : Choice} {s : Site} {cs : List Cust} {old : List Rec}

/-- The identifiers: `x` a customer or a record, by its number and time. -/
theorem Known.inj (K : Known cs old) {n u m v : Int} (hx : (∃ x ∈ cs, x.n = n ∧ x.u = u) ∨ ∃ d ∈ old, d.n = n ∧ d.v = u)
    (hy : (∃ x ∈ cs, x.n = m ∧ x.u = v) ∨ ∃ d ∈ old, d.n = m ∧ d.v = v) (he : scdOf n u = scdOf m v) : int n = int m ∧ u = v := by
  have text : ∀ {n u : Int}, ((∃ x ∈ cs, x.n = n ∧ x.u = u) ∨ ∃ d ∈ old, d.n = n ∧ d.v = u) → Dated u ∧
      Snapshot.idText (String.ofList (intChars n)) u ∈ (cs.map Cust.row).filterMap (textAt 3) ++ (old.map Rec.row).filterMap (textAt 5) := by
    rintro n u (⟨x, h, rfl, rfl⟩ | ⟨d, h, rfl, rfl⟩)
    · exact ⟨K.times.1 x h, List.mem_append_left _ (List.mem_filterMap.2 ⟨_, List.mem_map_of_mem h, rfl⟩)⟩
    · exact ⟨K.times.2 d h, List.mem_append_right _ (List.mem_filterMap.2 ⟨_, List.mem_map_of_mem h, rfl⟩)⟩
  obtain ⟨h1, h2⟩ := Snapshot.recordId_inj K.apart (text hx).1 (text hy).1 (text hx).2 (text hy).2 he
  exact ⟨congrArg int (intChars_inj (String.ofList_injective h1)), h2⟩

theorem isTrue_dec {b : Bool} : Value.isTrue (some (.bool b)) = b := by cases b <;> rfl
theorem lt_eval {env : Env} {o : Cells} {r : Row} {i j : Nat} {v u : Int} (hi : r[i]? = some (at' v)) (hj : r[j]? = some (at' u)) :
    (lt i j).eval env o r.full = .pure (some (.bool (decide (v < u)))) := by
  simp only [Expr.eval, Expr.evalList, cellAt_full hi, cellAt_full hj]; rfl

/-- The two computed columns of the snapshot's query. -/
theorem computed {env : Env} (x : Cust) : (Snapshot.noEnd 3).eval env [] [some (int x.n), some x.e, some x.c, some (at' x.u)] = .pure none ∧
    scd.eval env [] [some (int x.n), some x.e, some x.c, some (at' x.u)] = .pure (str (scdOf x.n x.u)) :=
  ⟨Snapshot.noEnd_eval (r := x.row) rfl rfl, Snapshot.idOf_eval (r := x.row) rfl rfl⟩

theorem ins_row {env : Env} (x : Cust) :
    rowOf (exprsOf env (Row.full []) leftIns) x.row = [int x.n, x.e, x.c, at' x.u, int x.n, at' x.u, at' x.u, none, str (scdOf x.n x.u)] := by
  simp only [rowOf, exprsOf, List.map_cons, List.map_nil]
  rw [(computed x).1, (computed x).2]; rfl

theorem staged (K : Known cs old) (hC : db raw = some (cs.map Cust.row)) (hT : db snap = some (old.map Rec.row)) (h : (staging.den w db ch s (Row.full [])).errs = []) :
    ∃ ns es, (staging.den w db ch s (Row.full [])).rows.Perm (ns.map fresh ++ es.map fun x => ended x.1 x.2) ∧
      Snapshot.Staged old Rec.isOpen (fun d => int d.n) (fun x : Cust => int x.n) (fun d => scdOf d.n d.v) (fun x => scdOf x.n x.u) ns es :=
  let ⟨ns, es, p, S, _⟩ := Snapshot.staged (k := fun d : Rec => int d.n) (kc := fun x : Cust => int x.n) (isOpen := Rec.isOpen) (late := fun d x => decide (d.v < x.u))
    (idr := fun d => scdOf d.n d.v) (idc := fun x => scdOf x.n x.u) (row := Cust.row) (rec := Rec.row) (fresh := fresh) (ended := ended)
    (r := fun d => d.row ++ [int d.n]) (l₂ := fun x => [int x.n, x.e, x.c, at' x.u, int x.n, at' x.u, at' x.u, at' x.u]) h
    (fun _ _ _ => Rel.scan_rows hC) hT K.ids K.opens (fun ⟨n, v, a, b, c, e⟩ _ => by cases e <;> rfl) (fun x _ => ins_row x) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun x _ d _ _ => by rw [eq_cols (u := int d.n) (v := int x.n) rfl rfl rfl rfl])
    (fun x _ d _ _ _ => Bool.eq_iff_iff.2 ((Snapshot.insertIf_iff (c := int d.n) rfl nofun (lt_eval (v := d.v) (u := x.u) rfl rfl) rfl).trans (by rw [isTrue_dec])))
    (fun x _ d _ _ => (Snapshot.endIf_iff (c := int d.n) (d := int x.n) rfl rfl rfl (lt_eval (v := d.v) (u := x.u) rfl rfl) rfl).trans (by simp [isTrue_dec]))
    (fun _ _ => ⟨rfl, fun _ _ _ => rfl⟩) (fun _ _ _ _ _ => rfl)
    (fun x hx y hy e => (K.inj (.inl ⟨x, hx, rfl, rfl⟩) (.inl ⟨y, hy, rfl, rfl⟩) e).1) (fun x hx y hy _ _ e => (K.inj (.inr ⟨x, hx, rfl, rfl⟩) (.inr ⟨y, hy, rfl, rfl⟩) e).1)
    fun x hx d hd _ e => let ⟨h1, h2⟩ := K.inj (.inl ⟨x, hx, rfl, rfl⟩) (.inr ⟨d, hd, rfl, rfl⟩) e; ⟨h1.symm, by simp [h2]⟩
  ⟨ns, es, p, S⟩

theorem written : Snapshot.Written 4 0 Rec.row fresh ended Rec.isOpen (fun d => int d.n) (fun x => int x.n) (fun d => scdOf d.n d.v) (fun x => scdOf x.n x.u)
    (fun d x => { d with e := at' x.u }) (fun x => ⟨x.n, x.u, x.e, x.c, at' x.u, none⟩) :=
  ⟨fun d => ⟨rfl, rfl, rfl, by simp⟩, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, ⟨_, rfl, .inl rfl⟩, rfl, rfl, rfl, rfl⟩⟩

/-! ### The table that reads the snapshot -/

abbrev current : Rel := .project [.col 0, .col 1, .col 2, .col 6] (.filter (.conn false [nul 7]) (.scan made))

theorem current_good {l : List Rec} {out : Table} (ht : db made = some (l.map Rec.row)) (opens : ((l.filter Rec.isOpen).map fun d => int d.n).Nodup)
    (he : (current.den w db ch s (Row.full [])).errs = []) (hp : (current.den w db ch s (Row.full [])).rows.Perm out) : Good out := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  obtain ⟨-, r2⟩ := Rel.filter_rows (o := []) h1
  rw [r1, r2] at hp
  have p := (((Rel.scan_rows ht).filter _).map _).symm.trans hp
  rw [List.filter_map, List.map_map, List.filter_congr (q := Rec.isOpen) fun ⟨n, v, a, b, c, e⟩ _ => by cases e <;> rfl] at p
  refine ⟨fun r hr => ?_, (p.map _).nodup_iff.1 ?_⟩
  · obtain ⟨d, -, rfl⟩ := List.mem_map.1 (p.mem_iff.2 hr); exact ⟨d.n, rfl⟩
  · rw [List.map_map]; exact List.pairwise_map.2 ((List.pairwise_map.1 opens).imp fun h e => h (Option.some.inj e))

abbrev assumptions : List AssumptionDef := [customersKeyed, historyBefore, idsApart]
abbrev GoalOf (b : Branch) : Prop := Closure.Goal ((Goals.program.at fun _ => b).decls []) (Goals.program.at fun _ => b).required (Goals.program.at fun _ => b).nodes
    (Goals.program.at fun _ => b).target (assumeOf (Goals.program.at fun _ => b) assumptions) (postOf goodAfter target)

theorem cust_form {r : Row} (h : InputRow (Goals.program.inputs.head (by decide)) r) (h3 : ∃ u, r[3]? = some (at' u)) : ∃ x : Cust, r = x.row ∧ Dated x.u := by
  have nn := h.notNull (i := 0) (by decide)
  have ty : Row.Typed r [.int64, .string, .string, .timestamp] := h.stored.typed
  match r, ty.length with
  | [a, b, c, d], _ =>
    obtain ⟨u, h3⟩ := h3; cases h3
    simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at ty
    rcases Value.int_cases ty.1 with rfl | ⟨n, rfl, -⟩
    · exact absurd rfl nn
    · exact ⟨⟨n, u, b, c⟩, rfl, ty.2.2.2.1 _ rfl⟩

theorem record_form {r : Row} (h : r.Typed [.int64, .string, .string, .timestamp, .string, .timestamp, .timestamp, .timestamp])
    (k : ∃ n u, r[0]? = some (Value.int n) ∧ r[4]? = some (some (.str (scdOf n u))) ∧ r[5]? = some (some (.timestamp u)) ∧ r[6]? = some (some (.timestamp u))) :
    ∃ d : Rec, r = d.row ∧ Dated d.v := by
  match r, h.length with
  | [a, b, c, d, e, f, g, i], _ =>
    obtain ⟨n, u, h0, h4, h5, h6⟩ := k
    cases h0; cases h4; cases h5; cases h6
    simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at h
    exact ⟨⟨n, u, b, c, d, i⟩, rfl, h.2.2.2.2.2.1 _ rfl⟩

/-- The keys of a list of rows, from those of the values. -/
theorem keys {δ : Type} {l : List δ} {f : δ → Row} {k : δ → Value} (h : ((l.map f).map (·[0]?)).Nodup) (e : ∀ d, (f d)[0]? = some (k d)) : (l.map k).Nodup := by
  rw [List.map_map] at h
  exact List.pairwise_map.2 ((List.pairwise_map.1 h).imp fun h' e' => h' ((e _).trans ((congrArg some e').trans (e _).symm)))

theorem goal_there : GoalOf ⟨true, false⟩ := by
  refine Closure.Goal.tables fun E db _ _ _ ha => ?_
  obtain ⟨cs, hC, hi⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
  obtain ⟨old, hT, hold⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
  have a₁ := stateSatisfies_holds.1 (ha.1.2 customersKeyed (by simp)) cs hC
  have a₂ := stateSatisfies_holds.1 (ha.1.2 historyBefore (by simp)) old hT
  have a₃ := ha.1.2 idsApart (by simp) (by simp [idsApart, hC, hT])
  simp only [idsApart] at a₃
  rw [restrictTo_eq hC, restrictTo_eq hT] at a₃
  obtain ⟨cs, rfl, hu⟩ := Table.parsed fun r h => cust_form (hi r h) (a₁.1 r h)
  obtain ⟨old, rfl, hv⟩ := Table.parsed fun r h => record_form (hold r h).stored.typed (a₂.1 r h)
  have o := a₂.2
  rw [List.filter_map, List.filter_congr (q := Rec.isOpen) fun ⟨n, v, a, b, c, e⟩ _ => by cases e <;> rfl] at o
  have K : Known cs old := ⟨⟨hu, hv⟩, keys a₁.2 fun _ => rfl, keys o fun _ => rfl, a₃⟩
  refine Closure.Steps.table staging fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he src hp => ?_⟩
  obtain ⟨ns, es, p, S⟩ := staged K hC hT he
  refine Closure.Steps.table _ (hp := rfl) fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ _ _ => ?_⟩
  refine Closure.Steps.table _ (hp := rfl) fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ _ _ => ?_⟩
  refine Snapshot.merge_steps (T := snap) (U := tmp) (old := old) 4 0 [.int64, .string, .string, .timestamp] written hT rfl (hp.symm.trans p) S K.opens fun after _ _ _ opens _ _ => ?_
  exact Closure.Steps.table current fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he out hp => ⟨out, rfl, current_good (l := after) rfl opens he hp⟩⟩

abbrev creation : Rel := .project [.col 0, .col 1, .col 2, .col 3, .col 4, .col 3, .col 3, .col 7]
  (.project [.col 0, .col 1, .col 2, .col 3, scd, .col 3, .col 3, Snapshot.noEnd 3] (.scan raw))

theorem new_row {env : Env} (x : Cust) : rowOf (exprsOf env (Row.full []) [.col 0, .col 1, .col 2, .col 3, .col 4, .col 3, .col 3, .col 7])
    (rowOf (exprsOf env (Row.full []) [.col 0, .col 1, .col 2, .col 3, scd, .col 3, .col 3, Snapshot.noEnd 3]) x.row) =
      (⟨x.n, x.u, x.e, x.c, at' x.u, none⟩ : Rec).row := by
  have : rowOf (exprsOf env (Row.full []) [.col 0, .col 1, .col 2, .col 3, scd, .col 3, .col 3, Snapshot.noEnd 3]) x.row =
      [int x.n, x.e, x.c, at' x.u, str (scdOf x.n x.u), at' x.u, at' x.u, none] := by
    simp only [rowOf, exprsOf, List.map_cons, List.map_nil]
    rw [(computed x).1, (computed x).2]; rfl
  rw [this]; rfl

theorem goal_absent : GoalOf ⟨false, false⟩ := by
  refine Closure.Goal.tables fun E db _ _ _ ha => ?_
  obtain ⟨cs, hC, hi⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
  have a₁ := stateSatisfies_holds.1 (ha.1.2 customersKeyed (by simp)) cs hC
  obtain ⟨cs, rfl, -⟩ := Table.parsed fun r h => cust_form (hi r h) (a₁.1 r h)
  refine Closure.Steps.table creation fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he t hp => ?_⟩
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  obtain ⟨-, r2⟩ := Rel.project_rows (o := []) h1
  rw [r1, r2, List.map_map] at hp
  have p := ((Rel.scan_rows hC).map _).symm.trans hp
  rw [List.map_map] at p
  replace p := (List.Perm.of_eq (List.map_congr_left (l := cs) fun x _ => (new_row x).symm)).trans p
  obtain ⟨l, rfl, -⟩ := Table.parsed (f := Rec.row) (P := fun _ => True) fun r h => let ⟨x, _, e⟩ := List.mem_map.1 (p.mem_iff.2 h); ⟨_, e.symm, trivial⟩
  refine Closure.Steps.table current fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he out hp => ⟨out, rfl, ?_⟩⟩
  refine current_good (l := l) rfl ((List.filter_sublist.map _).nodup (keys (f := Rec.row) ((p.map _).nodup_iff.1 ?_) fun _ => rfl)) he hp
  have := a₁.2; rw [List.map_map] at this ⊢; exact this

theorem goal : ∀ b, GoalOf b
  | ⟨true, false⟩ | ⟨true, true⟩ => goal_there
  | ⟨false, false⟩ | ⟨false, true⟩ => goal_absent

theorem goals : Goals.program.runGoal [] assumptions ∧ Goals.program.postGoal [] goodAfter assumptions := Program.goals_by_branch snap goal
theorem good_post : Goals.«R-01.good».post := goals.2
theorem runs : Goals.normalExecution := goals.1

theorem premises_sat : Goals.program.satShown [] assumptions .empty := by
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide) nofun (by decide) fun a ha db empty => ?_⟩
  simp only [assumptions, List.mem_cons, List.not_mem_nil, or_false] at ha
  have get : ∀ n, (db n).getD [] = [] := fun n => by
    cases h : db n with
    | none => rfl
    | some t => exact empty _ t h
  rcases ha with rfl | rfl | rfl
  · intro t h; rw [empty _ t h]; exact ⟨nofun, .nil⟩
  · intro t h; rw [empty _ t h]; exact ⟨nofun, .nil⟩
  · simp only [idsApart, get]; exact nofun

abbrev names : List Lean.Name := [``customersKeyed, ``historyBefore, ``idsApart]
def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "R-01.good", proof := ``Shop.good_post, used := [``customersKeyed, ``historyBefore, ``idsApart], witness := ``Shop.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success, proof := ``Shop.runs, used := [``customersKeyed, ``historyBefore, ``idsApart], witness := ``Shop.premises_sat } ]

end Shop
