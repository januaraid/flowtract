import ShopStorage.Log.Goals
import Flowtract.GoogleSql.Core.Several
import Flowtract.GoogleSql.Core.Merge.Rows
import Flowtract.GoogleSql.Tree.Kept
import Flowtract.Verify.Branches

/-!
# ShopStorage.Log.Proofs — the orders of the last two days are in the log after every run

What has to be thought about: `mart.orders_30d` is written no later than the log (`ordered`), and it keeps a day for 30 days. So an order that is
at most one day old when the log is written can have been lost neither then nor before (`Aging.stays_day`, `Aging.stays_before`). Everything
older may be missing; the proof uses nothing about it.
-/

namespace ShopStorage.Log

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify ShopStorage.Log.Goals
open Flowtract.GoogleSql.Tree (Aging)

namespace ProofAux

abbrev source : String := "flowtract-fixture.mart.orders_30d"
abbrev log : String := "flowtract-fixture.mart.order_log"
abbrev written : String := "flowtract-fixture.mart.order_log@after"

/-- 意味: `mart.orders_30d` の分割の期限。日ごとの分割で、30 日。 -/
abbrev month : Aging := ⟨"day", 2, .simple "DATE", .day, 2592000000000⟩

/-- 意味: 期限のある `mart.orders_30d` に残る行。 -/
abbrev stored : Rel := .project [.col 0, .col 1, .col 2] (month.survivors 2 3 (.scan "flowtract-fixture.raw.orders"))

/-- 意味: ログの文が `mart.orders_30d` から読む行。 -/
abbrev read : Rel := .project [.col 1, .col 2, .col 3] (month.survivors 0 4 (.project [.col 2, .col 0, .col 1, .col 2] (.scan source)))

/-- 意味: `DATE_SUB(CURRENT_DATE(), INTERVAL 1 DAY) <= day`。証明目標の中の条件は、1 つの AND にまとめてある。 -/
abbrev recent : Expr := .conn false [.call .le [.call (.lib (.time (.unshift .day))) [.call .currentDate [], .lit .int64 (some (.int 1))], .col 2]]

section
variable {w : World} {db : Database} {ch : Choice} {s : Site}

/-- An order whose day has not expired when `mart.orders_30d` is written gets into that table. -/
theorem stored_has {orders : Table} (hdb : db "flowtract-fixture.raw.orders" = some orders) (h : (stored.den w db ch s (Row.full [])).errs = [])
    {id amount : Value} {d : Int} (hm : [id, amount, some (.date d)] ∈ orders) (hd : Aging.Timed (some (.date d)))
    (hs : month.stays w.env.now (some (.date d)) = true) : [id, amount, some (.date d)] ∈ (stored.den w db ch s (Row.full [])).rows := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h
  obtain ⟨x, y, z, h2⟩ := Aging.survivors_mem rfl (by decide) h1 ((Rel.scan_rows hdb).mem_iff.2 hm) rfl hd hs
  rw [r1]
  exact List.mem_map.2 ⟨_, h2, rfl⟩

/-- A row of that table whose day has not expired when the log is written is read. -/
theorem read_has {e : Table} (hdb : db source = some e) (h : (read.den w db ch s (Row.full [])).errs = [])
    {id amount : Value} {d : Int} (hm : [id, amount, some (.date d)] ∈ e) (hd : Aging.Timed (some (.date d)))
    (hs : month.stays w.env.now (some (.date d)) = true) : [id, amount, some (.date d)] ∈ (read.den w db ch s (Row.full [])).rows := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h
  obtain ⟨-, r2⟩ := Rel.project_rows (o := []) (Aging.survivors_errs h1)
  obtain ⟨x, y, z, h2⟩ := Aging.survivors_mem (r := [some (.date d), id, amount, some (.date d)]) rfl (by decide) h1
    (by rw [r2]; exact List.mem_map.2 ⟨_, (Rel.scan_rows hdb).mem_iff.2 hm, rfl⟩) rfl hd hs
  rw [r1]
  exact List.mem_map.2 ⟨_, h2, rfl⟩

theorem read_risks {D : Decls} : read.Risks D w db ch s (Row.full []) :=
  ⟨Aging.survivors_risks rfl ⟨trivial, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩

end

/-- The day before the day of the run. -/
theorem yesterday {c : Clock} (h : c.InService) (env : Env) :
    Fn.app env (.lib (.time (.unshift .day))) [some (.date c.today), some (.int 1)] = .ok (some (.date (c.today - 1))) := by
  have := h.today
  have e := Checked.on_eq (f := TimeFn.unshift .day) (ds := [.date c.today, .int 1]) (ts := [.date, .int64]) (u := .date) (by decide)
    ⟨show dateMin ≤ c.today ∧ c.today ≤ dateMax by simp only [dateMin, dateMax]; omega, show InInt64 1 by decide, trivial⟩
  exact e.trans (ite_eq_left (show dateMin ≤ c.today + -1 ∧ c.today + -1 ≤ dateMax by simp only [dateMin, dateMax]; omega))

/-- The condition of the update does not fail, also not on a row that is only partly there. -/
theorem recent_errs {env : Env} (hc : env.toClock.InService) {o c : Cells} (h : CellsTyped c [.int64, .int64, .date]) : (recent.eval env o c).errs = [] := by
  have hn : Fn.app env .currentDate [] = .ok (some (.date env.today)) := rfl
  match c, h with
  | [x, y, none], _ =>
    simp [Expr.eval, Expr.evalList, cellAt, EDen.call, EDen.pure, EDen.ofRes, EDen.absent, hn, yesterday hc env, EDen.conn, EDen.is, Value.isBoolish]
  | [x, y, some none], _ =>
    simp [Expr.eval, Expr.evalList, cellAt, EDen.call, EDen.pure, EDen.ofRes, hn, yesterday hc env, show Fn.app env .le = cmp leD from rfl, cmp, strict2,
      EDen.conn, EDen.is, Value.isBoolish]
  | [x, y, some (some d)], h =>
    have hd := h.2.2.1 _ rfl
    cases d <;> first | (simp [Value.HasType, Datum.HasType] at hd; done) | skip
    simp [Expr.eval, Expr.evalList, cellAt, EDen.call, EDen.pure, EDen.ofRes, hn, yesterday hc env, show Fn.app env .le = cmp leD from rfl, cmp, strict2, leD,
      EDen.conn, EDen.is, Value.isBoolish]
    (repeat' split) <;> rfl

/-- The condition of the update is TRUE from the day before the run on. -/
theorem recent_true {env : Env} (hc : env.toClock.InService) {o : Cells} (id amount : Value) {d : Int} (h : env.today - 1 ≤ d) :
    (recent.eval env o (Row.full [id, amount, some (.date d)])).val.isTrue = true := by
  have hn : Fn.app env .currentDate [] = .ok (some (.date env.today)) := rfl
  simp [Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.pure, EDen.ofRes, hn, yesterday hc env, show Fn.app env .le = cmp leD from rfl,
    cmp, strict2, leD, EDen.conn, EDen.is, Value.isTrue, Value.isBoolish, h]

theorem set_self {db : Database} {t : Table} : db.set written t written = some t := by simp [Database.set]

abbrev table : List SqlType := [.int64, .int64, .date]

/-- `mart.orders_30d`, and what every statement of the log can use: its rows are orders, and it has every order that is at most one day old when the
log is written. -/
theorem upstream {E : RunWorld} {D : Decls} {db : Database} {inv : Database → Prop} {rest : Closure} {q : Rel} {orders : Table}
    (hq : (Views.plan [] q).push [] = stored) (hE : E.Conforms D.contracts) (hf : D.Fits db) (ht : stored.type? D [] = some table)
    (hdb : db "flowtract-fixture.raw.orders" = some orders)
    (he : (E.day source).InService) (hl : (E.day written).InService) (hle : (E.day source).now ≤ (E.day written).now)
    (next : ∀ e : Table, (D.set source table).Fits (db.set source e) →
      (∀ id amount d, [id, amount, some (.date d)] ∈ orders → (E.day written).today - 1 ≤ d → d ≤ 69395 →
        [id, amount, some (.date d)] ∈ e ∧ Aging.Timed (some (.date d)) ∧ month.stays (E.day written).now (some (.date d)) = true) →
      Closure.Steps E inv (D.set source table) [] rest (db.set source e)) :
    Closure.Steps E inv D [] ((source, .table q table) :: rest) db := by
  refine Closure.Steps.table stored (fun ch => ?_) hq
  refine ⟨⟨Aging.survivors_risks rfl trivial, exprsSafe_static (by decide)⟩, fun h e hs => next e (hf.set fun r hr => ?_) fun id amount d hm h1 h2 => ?_⟩
  · exact (Row.stored_asIs (by decide)).2 ((Rel.den_typed (hE source) hf stored (os := []) (o := []) ht ch _ trivial).rows r (hs.mem_iff.2 hr))
  · have late : month.stays (E.day written).now (some (.date d)) = true := Aging.stays_day (n := 30) rfl rfl (by decide) hl (by omega) h2
    have day : Aging.Timed (some (.date d)) := .inl (hasType_some.2 (by
      have := hl.today
      show dateMin ≤ d ∧ d ≤ dateMax
      simp only [dateMin, dateMax]; omega))
    exact ⟨hs.mem_iff.1 (stored_has hdb h hm day (Aging.stays_before rfl he (by decide) hle late)), day, late⟩

/-- Both goals, in every case. -/
theorem goal (b : Branch) : Closure.Goal ((program.at fun _ => b).decls []) (program.at fun _ => b).required (program.at fun _ => b).nodes
    (program.at fun _ => b).target (assumeOf (program.at fun _ => b) []) (postOf lastDays written) := by
  rcases b with ⟨_ | _, _ | _⟩
  case true.false =>            -- the table is there: the orders of the last two days are appended
    refine Closure.Goal.tables fun E db hE hf _ ha => ?_
    obtain ⟨orders, hdb, -⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    obtain ⟨old, hT, -⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    have hl : (E.day written).InService := ha.2.2.inService _ (by decide)
    refine upstream rfl hE hf (by decide) hdb (ha.2.2.inService _ (by decide)) hl (ha.2.2.ordered (source, written) (by decide)) fun e hf' has => ?_
    have he : (db.set source e) source = some e := by simp [Database.set]
    refine Closure.Steps.table (.union (.scan log) (.project [.col 0, .col 1] (.project [.col 0, .col 2] (.filter recent read)))) fun ch => ?_
    refine ⟨⟨trivial, ⟨⟨read_risks, ?_⟩, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩, fun h t ht => ⟨t, set_self, ?_⟩⟩
    · intro x hx _ c hc
      obtain rfl := List.mem_singleton.1 hx
      have typed := Rel.den_typed (D := ((program.at fun _ => ⟨true, false⟩).decls []).set source table) (hE written) hf' read (os := []) (ts := table)
        (by decide) _ _ (o := []) trivial c hc
      rw [recent_errs (env := (E.at written).env) hl typed]
      exact nofun
    · intro orders' ho id amount d hm h1 h2
      cases (hdb.symm.trans ho : some orders = some orders')
      obtain ⟨hm, day, late⟩ := has id amount d hm h1 h2
      obtain ⟨-, h, r0⟩ := Rel.union_rows (o := []) h
      obtain ⟨h, r1⟩ := Rel.project_rows (o := []) h
      obtain ⟨h, r2⟩ := Rel.project_rows (o := []) h
      obtain ⟨h, r3⟩ := Rel.filter_rows (o := []) h
      refine ht.mem_iff.1 ?_
      rw [r0, r1, r2, r3]
      exact List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨read_has he h hm day late, recent_true hl _ _ h1⟩, rfl⟩, rfl⟩)
  all_goals                     -- the creation, and the full refresh, which has the same query
    refine Closure.Goal.tables fun E db hE hf _ ha => ?_
    obtain ⟨orders, hdb, -⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    refine upstream rfl hE hf (by decide) hdb (ha.2.2.inService _ (by decide)) (ha.2.2.inService _ (by decide))
      (ha.2.2.ordered (source, written) (by decide)) fun e _ has => ?_
    have he : (db.set source e) source = some e := by simp [Database.set]
    refine Closure.Steps.table (.project [.col 0, .col 2] read) fun ch => ?_
    refine ⟨⟨read_risks, exprsSafe_static (by decide)⟩, fun h t ht => ⟨t, set_self, ?_⟩⟩
    intro orders' ho id amount d hm h1 h2
    cases (hdb.symm.trans ho : some orders = some orders')
    obtain ⟨hm, day, late⟩ := has id amount d hm h1 h2
    obtain ⟨h, r1⟩ := Rel.project_rows (o := []) h
    refine ht.mem_iff.1 ?_
    rw [r1]
    exact List.mem_map.2 ⟨_, read_has he h hm day late, rfl⟩

end ProofAux

theorem goals : program.runGoal [] [] ∧ program.postGoal [] lastDays [] := Program.goals_by_branch "flowtract-fixture.mart.order_log" ProofAux.goal

theorem days : Goals.«L-01.days».post := goals.2
theorem runs : Goals.normalExecution := goals.1

theorem premises_sat : program.satShown [] [] .empty :=
  ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide) nofun (by decide) nofun⟩

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "L-01.days", proof := ``ShopStorage.Log.days, used := [], witness := ``ShopStorage.Log.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success, proof := ``ShopStorage.Log.runs, used := [],
      witness := ``ShopStorage.Log.premises_sat } ]

end ShopStorage.Log
