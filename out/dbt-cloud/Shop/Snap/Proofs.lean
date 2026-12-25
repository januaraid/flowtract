import Shop.Snap.Shape
import Shop.Snap.Goals
import Flowtract.Verify.Branches

/-!
# Shop.Snap.Proofs — the history of a snapshot stays a history
-/

namespace Shop.Snap

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify Shop.Snap.Goals

namespace ProofAux

theorem History.perm {t t' : Table} (h : History t) (p : t'.Perm t) : History t' :=
  ⟨fun r hr => h.1 r (p.mem_iff.1 hr), (p.map _).nodup_iff.2 h.2.1, ((p.filter _).map _).nodup_iff.2 h.2.2⟩

theorem ts_cases {v : Value} (h : v.HasType .timestamp) : v = none ∨ ∃ t, v = at' t ∧ Dated t := by
  rcases v with _ | d
  · exact .inl rfl
  · have := h d rfl
    cases d <;> simp_all [Datum.HasType, Dated]

/-- The form of an order. -/
theorem order_form {o : Row} (h : o.Typed [.int64, .int64, .int64, .bool, .timestamp, .timestamp])
    (k : ∃ n u, o[0]? = some (some (.int n)) ∧ o[5]? = some (some (.timestamp u))) : IsOrder o := by
  match o, h.length with
  | [a, c, m, b, d, e], _ =>
    obtain ⟨n, u, h1, h2⟩ := k
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2
    obtain ⟨x, e1, ht⟩ := h.get (i := 5) (t := .timestamp) rfl
    obtain ⟨y, e2, hm⟩ := h.get (i := 2) (t := .int64) rfl
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at e1 e2
    subst e1 e2
    exact ⟨n, u, m, c, b, d, rfl, ht _ rfl, (Value.int_cases hm).imp_right fun ⟨i, h, _⟩ => ⟨i, h⟩⟩

theorem record_form {r : Row} (h : r.Typed [.int64, .int64, .timestamp, .string, .timestamp, .timestamp, .timestamp])
    (k : ∃ n u, r[0]? = some (some (.int n)) ∧ r[4]? = some (some (.timestamp u)) ∧ r[3]? = some (some (.str (recordId n u)))) : IsRecord r := by
  match r, h.length with
  | [a, m, s, i, x, f, v], _ =>
    obtain ⟨n, u, h1, h2, h3⟩ := k
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1 h2 h3
    subst h1 h2 h3
    obtain ⟨x, e1, ht⟩ := h.get (i := 4) (t := .timestamp) rfl
    obtain ⟨y, e2, hm⟩ := h.get (i := 1) (t := .int64) rfl
    obtain ⟨z, e3, hv⟩ := h.get (i := 6) (t := .timestamp) rfl
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at e1 e2 e3
    subst e1 e2 e3
    exact ⟨n, u, m, s, f, v, rfl, ht _ rfl, (Value.int_cases hm).imp_right fun ⟨i, h, _⟩ => ⟨i, h⟩,
      (ts_cases hv).imp_right fun ⟨t, h, _⟩ => ⟨t, h⟩⟩

abbrev assumptions : List AssumptionDef := [ordersKeyed, historyKept, changesDated, orderIdsApart, idsApart]

abbrev GoalOf (b : Branch) : Prop := Closure.Goal ((program.at fun _ => b).decls []) (program.at fun _ => b).required
    (program.at fun _ => b).nodes (program.at fun _ => b).target (assumeOf (program.at fun _ => b) assumptions) (postOf outputHistory)

/-- The snapshot is there: the changes are staged and merged. -/
theorem goal_there : GoalOf ⟨true, false⟩ := by
    refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨orders, hO, hr⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    obtain ⟨old, hT, hr'⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    have a₁ := stateSatisfies_holds.1 (ha.1.2 ordersKeyed (by simp)) orders hO
    have a₂ := stateSatisfies_holds.1 (ha.1.2 historyKept (by simp)) old hT
    have a₃ := ha.1.2 changesDated (by simp) (by simp [changesDated, hO, hT]) orders old (restrictTo_eq hO) (restrictTo_eq hT)
    have a₄ := ha.1.2 idsApart (by simp) (by simp [idsApart, hO, hT])
    have K : Known orders old := ⟨fun o h => order_form (hr o h).stored.typed (a₁.1 o h), a₁.2, fun r h => record_form (hr' r h).stored.typed (a₂.1 r h),
      a₂.2.1, a₂.2.2, a₃, by
        simp only [idsApart] at a₄; rw [restrictTo_eq hO, restrictTo_eq hT] at a₄; exact a₄⟩
    refine Closure.Steps.table staging fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he src hp => ?_⟩
    have H := (staged K hO hT he).perm hp.symm
    refine Closure.Steps.table _ (hp := rfl) fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ t₁ _ => ?_⟩
    refine Closure.Steps.table _ (hp := rfl) fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ t₂ _ => ?_⟩
    refine Merge.by_key (T := histT) (x := shape) (SRC := .scan tmpT) rfl 3 8 (fun s => s.Perm src) hT (fun a h => (hr' a h).stored.typed.length)
      (fun db' same ch s => ⟨trivial, fun _ => ?_⟩) (fun a h => ?_) (fun s hs => ?_) fun s t _ _ hs hon ht => ?_
    · have p := Rel.scan_rows (w := E.at "flowtract-fixture.mart.orders_check@after#acts") (ch := ch) (s := s) (out := Row.full [])
        ((same tmpT (by decide)).trans rfl)
      refine ⟨fun b hb => ?_, p⟩
      obtain ⟨k, c1, c2, c3, c4, c5, c6, c7, j, rfl⟩ := H.shape K b (p.mem_iff.1 hb); rfl
    · obtain ⟨n, u, m, s, f, v, rfl, -⟩ := K.records a h; exact ⟨_, rfl, rfl⟩
    · refine ⟨fun b hb => ?_, (H.perm hs).key⟩
      obtain ⟨k, c1, c2, c3, c4, c5, c6, c7, j, rfl⟩ := (H.perm hs).shape K b hb; exact ⟨_, rfl, rfl⟩
    · exact ⟨t, rfl, History.perm (history_after rule hon K (H.perm hs)) ht⟩

abbrev creation : Rel := .project [.col 0, .col 1, .col 2, .col 3, .col 2, .col 2, .col 6]
  (.project [.col 0, .col 1, .col 2, idOf 0 2, .col 2, .col 2, noEnd 2] query)

theorem new_row {env : Env} (n u : Int) (m : Value) :
    rowOf (exprsOf env (Row.full []) [.col 0, .col 1, .col 2, idOf 0 2, .col 2, .col 2, noEnd 2]) [int n, m, at' u] =
      [int n, m, at' u, str (recordId n u), at' u, at' u, none] := by
  have h := eq_eval_ts (env := env) (out := Row.full []) (i := 2) (r := [int n, m, at' u]) rfl
  have e : (noEnd 2).eval env (Row.full []) (Row.full [int n, m, at' u]) = .ifNull (.ite ((eq' 2 2).eval env (Row.full [])
    (Row.full [int n, m, at' u])) (.pure none) (.pure (at' u))) (.pure none) := rfl
  rw [h] at e
  have g : rowOf (exprsOf env (Row.full []) [.col 0, .col 1, .col 2, idOf 0 2, .col 2, .col 2, noEnd 2]) [int n, m, at' u] =
    [int n, m, at' u, str (recordId n u), at' u, at' u, ((noEnd 2).eval env (Row.full []) (Row.full [int n, m, at' u])).val] := rfl
  rw [g, e]
  rfl

/-- The snapshot is not there: every order is a record. -/
theorem goal_absent : GoalOf ⟨false, false⟩ := by
  refine Closure.Goal.tables fun E db _ _ _ ha => ?_
  obtain ⟨orders, hO, hr⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
  have a₁ := stateSatisfies_holds.1 (ha.1.2 ordersKeyed (by simp)) orders hO
  have a₂ := stateSatisfies_holds.1 (ha.1.2 orderIdsApart (by simp)) orders hO
  have K : Known orders [] := ⟨fun o h => order_form (hr o h).stored.typed (a₁.1 o h), a₁.2, nofun, .nil, .nil, fun _ _ _ h => (nomatch h), by
    rw [List.filterMap_nil, List.append_nil]; exact a₂⟩
  refine Closure.Steps.table creation fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he t hp => ⟨t, rfl, ?_⟩⟩
  refine History.perm (t := (creation.den (E.at "flowtract-fixture.mart.orders_check@after") db ch ⟨"flowtract-fixture.mart.orders_check@after", []⟩ (Row.full [])).rows) ?_ hp.symm
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  obtain ⟨L, hL⟩ := order_rows K hO (fun n u m => [int n, m, at' u, str (recordId n u), at' u, at' u, none]) (fun n u m => ⟨new_row n u m, rfl⟩) h1
  have form : ∀ r ∈ (creation.den (E.at "flowtract-fixture.mart.orders_check@after") db ch ⟨"flowtract-fixture.mart.orders_check@after", []⟩ (Row.full [])).rows,
      ∃ n u m, Order orders n u m ∧ Dated u ∧ r = [int n, m, at' u, str (recordId n u), at' u, at' u, none] := by
    intro b hb
    rw [r1] at hb
    obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hb
    obtain ⟨n, u, m, c, x, d, ho, hu, -, rfl⟩ := (L r).1 hr'
    exact ⟨n, u, m, ⟨c, x, d, ho⟩, hu, rfl⟩
  have keyed : ((creation.den (E.at "flowtract-fixture.mart.orders_check@after") db ch ⟨"flowtract-fixture.mart.orders_check@after", []⟩ (Row.full [])).rows.map (·[0]?)).Nodup := by
    rw [r1, List.map_map, List.map_congr_left (g := (·[0]?)) fun r hr => ?_]
    · exact hL
    · obtain ⟨n, u, m, c, x, d, -, -, -, rfl⟩ := (L r).1 hr; rfl
  refine ⟨fun r hr => ?_, ?_, (List.filter_sublist.map _).nodup keyed⟩
  · obtain ⟨n, u, m, -, -, rfl⟩ := form r hr; exact ⟨n, u, rfl, rfl, rfl⟩
  · refine List.pairwise_map.2 ((List.pairwise_map.1 keyed).imp_of_mem fun {a b} ha hb hne e => hne ?_)
    obtain ⟨n, u, m, h, hu, rfl⟩ := form a ha
    obtain ⟨n', u', m', h', hu', rfl⟩ := form b hb
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Datum.str.injEq] at e ⊢
    rw [(K.id_inj (occurs_of_order h hu) (occurs_of_order h' hu') e).1]

/-- Both goals, in every case. A snapshot has no full refresh. -/
theorem goal : ∀ b, GoalOf b
  | ⟨true, false⟩ | ⟨true, true⟩ => goal_there
  | ⟨false, false⟩ | ⟨false, true⟩ => goal_absent

end ProofAux

theorem goals : program.runGoal [] ProofAux.assumptions ∧ program.postGoal [] outputHistory ProofAux.assumptions :=
  Program.goals_by_branch "flowtract-fixture.mart.orders_check" ProofAux.goal

theorem history_post : Goals.«S-01.history».post := goals.2
theorem runs : Goals.normalExecution := goals.1

theorem premises_sat : program.satShown [] ProofAux.assumptions .empty := by
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide) nofun (by decide) fun a ha db empty => ?_⟩
  simp only [ProofAux.assumptions, List.mem_cons, List.not_mem_nil, or_false] at ha
  have get : ∀ n, (db n).getD [] = [] := fun n => by
    cases h : db n with
    | none => rfl
    | some t => exact empty _ t h
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · intro t h; rw [empty _ t h]; exact ⟨nofun, .nil⟩
  · intro t h; rw [empty _ t h]; exact ⟨nofun, .nil, .nil⟩
  · intro o _ h _; rw [empty _ o h]; nofun
  · intro t h; rw [empty _ t h]; exact nofun
  · simp only [idsApart, get]; exact nofun

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "S-01.history", proof := ``Shop.Snap.history_post,
      used := [``ordersKeyed, ``historyKept, ``changesDated, ``orderIdsApart, ``idsApart], witness := ``Shop.Snap.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success, proof := ``Shop.Snap.runs,
      used := [``ordersKeyed, ``historyKept, ``changesDated, ``orderIdsApart, ``idsApart], witness := ``Shop.Snap.premises_sat } ]

end Shop.Snap
