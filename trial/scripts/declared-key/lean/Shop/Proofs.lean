import Shop.Goals
import Flowtract.Verify.Toolbox

namespace Shop
open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify Shop.Goals

abbrev T : String := "flowtract-fixture.mart.last_state"
abbrev R0 : String := "flowtract-fixture.raw.orders@flowtract-fixture.mart.last_state/flowtract_if_0"
abbrev R1 : String := "flowtract-fixture.raw.orders@flowtract-fixture.mart.last_state/flowtract-fixture.mart.last_state(1/2)"
abbrev R2 : String := "flowtract-fixture.raw.orders@flowtract-fixture.mart.last_state/flowtract-fixture.mart.last_state(2/2)"
abbrev F0 : String := "flowtract-fixture.mart.last_state@after@2/@0:flowtract_if_0"
abbrev F1 : String := "flowtract-fixture.mart.last_state@after@3/@0:flowtract_if_1"

def IsOrder (r : Row) : Prop := ∃ o s a d, r = [some o, s, a, d] ∧ Value.plain (some o) = true

theorem isOrder {r : Row} (h : Row.Typed r [.int64, .string, .int64, .date]) (nn : r[0]? ≠ some none) : IsOrder r := by
  match r, h.length with
  | [none, _, _, _], _ => exact absurd rfl nn
  | [some o, s, a, d], _ =>
    simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at h
    exact ⟨o, s, a, d, rfl, (Value.plain_of_type (t := .int64) rfl h.1).resolve_left nofun⟩

/-- What holds of the table after every statement: one row per order, with two columns. -/
def Good (t : Table) : Prop := KeyedAt 0 t ∧ ∀ r ∈ t, r.length = 2

theorem Good.perm {t u : Table} (h : Good t) (p : t.Perm u) : Good u := ⟨h.1.perm p.symm, fun r hr => h.2 r (p.mem_iff.2 hr)⟩
theorem good_nil : Good [] := ⟨⟨nofun, .nil⟩, nofun⟩

theorem Good.oneEach {t : Table} (h : Good t) : OneEach t :=
  ⟨fun r hr e => (by obtain ⟨v, hv, p⟩ := h.1.1 r hr; rw [e] at hv; cases hv; cases p), h.1.2⟩

theorem good {t : Table} (typed : ∀ r ∈ t, Row.Typed r [.int64, .string]) (h : OneEach t) : Good t := by
  refine ⟨⟨fun r hr => ?_, h.2⟩, fun r hr => (typed r hr).length⟩
  obtain ⟨v, hv, ht⟩ := (typed r hr).get (i := 0) rfl
  exact ⟨v, hv, (Value.plain_of_type (t := .int64) rfl ht).resolve_left fun e => h.1 r hr (e ▸ hv)⟩

/-- `SELECT order_id, MAX(status) FROM q GROUP BY order_id` -/
abbrev states (q : Rel) : Rel := .project [.col 0, .col 1] (.agg [.col 0] [⟨.max, [.col 1]⟩] q)

/-- `WHERE order_id NOT IN (SELECT order_id FROM t WHERE order_id IS NOT NULL)` -/
abbrev fresh (t n : String) : Rel := .project [.col 0, .col 1, .col 2, .col 3] (.filter (.conn false [.call .not [.col 5]])
  (.apply .scalar 5 (Rel.asksIn 4 (.project [.col 0] (.filter (.conn false [.call .not [.call .isNull [.col 0]]]) (.scan t))))
    (.project [.col 0, .col 1, .col 2, .col 3, .col 0] (.scan n))))

section
variable {w : World} {db : Database} {ch : Choice} {s : Site}

theorem states_rows {q : Rel} {P : Row → Prop} (h : ∀ ch s, (q.den w db ch s (Row.full [])).errs = [] → ∀ r ∈ (q.den w db ch s (Row.full [])).rows, IsOrder r ∧ P r)
    (he : ((states q).den w db ch s (Row.full [])).errs = []) :
    Good ((states q).den w db ch s (Row.full [])).rows ∧ ∀ r ∈ ((states q).den w db ch s (Row.full [])).rows, ∃ r', P r' ∧ r[0]? = r'[0]? := by
  obtain ⟨h0, r0⟩ := Rel.project_rows (o := []) he
  obtain ⟨h1, h2, -, h4⟩ := Rel.agg_nodup (o := []) (by simp) h0
  obtain ⟨h5, -, -⟩ := Rel.agg_rows (o := []) h0
  have st : ∀ r ∈ ((Rel.agg [.col 0] [⟨.max, [.col 1]⟩] q).den w db (ch.kid 0) (s.at 0) (Row.full [])).rows, ∃ o u, r = [some o, u] ∧ Value.plain (some o) = true ∧ ∃ r', P r' ∧ some (some o) = r'[0]? := fun r hr => by
    obtain ⟨r', hr', e⟩ := h2 r hr
    obtain ⟨⟨o, x, y, d, rfl, p⟩, hP⟩ := h _ _ h5 r' hr'
    match r, h4 r hr, e with
    | [_, u], _, e => cases e; exact ⟨o, u, rfl, p, _, hP, rfl⟩
  rw [r0, List.map_congr_left (g := id) fun r hr => by obtain ⟨_, _, rfl, -⟩ := st r hr; rfl, List.map_id]
  refine ⟨⟨⟨fun r hr => ?_, ?_⟩, h4⟩, fun r hr => ?_⟩
  · obtain ⟨o, u, rfl, p, -⟩ := st r hr; exact ⟨_, rfl, p⟩
  · refine List.pairwise_map.2 ((List.pairwise_map.1 h1).imp_of_mem ?_)
    intro x y hx hy ne e
    obtain ⟨o, u, rfl, -⟩ := st x hx; obtain ⟨o', u', rfl, -⟩ := st y hy; cases e; exact ne rfl
  · obtain ⟨o, u, rfl, -, r', h, e⟩ := st r hr; exact ⟨r', h, e⟩

theorem fresh_rows {t n : String} {old a : Table} (ht : db t = some old) (ha : db n = some a) (la : ∀ r ∈ a, IsOrder r) (ko : Good old)
    (he : ((fresh t n).den w db ch s (Row.full [])).errs = []) : ∀ r ∈ ((fresh t n).den w db ch s (Row.full [])).rows, IsOrder r ∧ ∀ y ∈ old, y[0]? ≠ r[0]? := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  obtain ⟨h2, r2⟩ := Rel.filter_rows (o := []) h1
  obtain ⟨h3, -, -⟩ := Rel.apply_rows (o := []) h2
  obtain ⟨-, r3⟩ := Rel.project_rows (o := []) h3
  intro r hr
  rw [r1, r2] at hr
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
  obtain ⟨hz, cond⟩ := List.mem_filter.1 hz
  obtain ⟨x, hx, ch', s', v, h4, rfl, apart⟩ := Rel.apply_in (o := []) h2 hz
  rw [r3] at hx
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
  obtain ⟨k, st, am, d, rfl, p⟩ := la _ ((Rel.scan_rows ha).mem_iff.1 ho)
  refine ⟨⟨k, st, am, d, rfl, p⟩, fun y hy e => ?_⟩
  have no := Expr.not_true (Expr.each_true (c := Row.full [some k, st, am, d, some k, v]) cond _ List.mem_cons_self)
  have no : v = some (.bool false) := no
  obtain ⟨h5, r5⟩ := Rel.project_rows h4
  obtain ⟨-, r6⟩ := Rel.filter_rows h5
  refine apart (by rw [no]; decide) (some k) rfl p (rowOf (exprsOf w.env (Row.full [some k, st, am, d, some k]) [.col 0]) y) ?_ ?_
  · rw [r5, r6]
    refine List.mem_map_of_mem (List.mem_filter.2 ⟨(Rel.scan_rows ht).mem_iff.2 hy, ?_⟩)
    match y, ko.2 y hy, e with
    | [_, _], _, e => cases e; rfl
  · match y, ko.2 y hy, e with
    | [_, _], _, e => cases e; rfl
end

theorem Good.append {old new t : Table} (ko : Good old) (kn : Good new) (apart : ∀ r ∈ new, ∀ y ∈ old, y[0]? ≠ r[0]?) (p : t.Perm (old ++ new)) : Good t :=
  Good.perm ⟨⟨fun r hr => (List.mem_append.1 hr).elim (ko.1.1 r) (kn.1.1 r), keyed_append ko.1.2 kn.1.2 fun a ha b hb => apart b hb a ha⟩,
    fun r hr => (List.mem_append.1 hr).elim (ko.2 r) (kn.2 r)⟩ p.symm

/-- `EXISTS (SELECT 1 FROM orders WHERE status = 'reset')` as the condition of the IF. -/
abbrev reset : Rel := .project [.col 0] (.project [.call (.is true) [.col 0]] (.apply .exists 0
  (.project [.lit .int64 (some (.int 1))] (.filter (.conn false [.call .eq [.col 1, .lit .string (some (.str "reset"))]]) (.scan R0))) (.values [] [[]])))
/-- `NOT` of the condition, for ELSE. -/
abbrev other (V : String) : Rel := .project [.col 0] (.project [.call .not [.col 0]] (.apply .scalar 0 (.scan V) (.values [] [[]])))
/-- `DELETE … WHERE TRUE` -/
abbrev none_ (n : String) : Rel := .project [.col 0, .col 1] (.filter (.conn false [.ite (.col 2) (.lit .bool (some (.bool false))) (.lit .bool (some (.bool true)))])
  (.project [.col 0, .col 1, .lit .bool (some (.bool true))] (.scan n)))

theorem reset_rows {w : World} {db : Database} {ch : Choice} {s : Site} (he : (reset.den w db ch s (Row.full [])).errs = []) : ∃ b, (reset.den w db ch s (Row.full [])).rows = [[some (.bool b)]] := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  obtain ⟨h2, r2⟩ := Rel.project_rows (o := []) h1
  obtain ⟨ch', s', -, r3⟩ := Rel.exists_rows h2
  rw [r1, r2, r3]
  generalize List.isEmpty _ = b
  exact ⟨!b, by cases b <;> rfl⟩

theorem none_rows {w : World} {db : Database} {ch : Choice} {s : Site} {n : String} (he : ((none_ n).den w db ch s (Row.full [])).errs = []) : ((none_ n).den w db ch s (Row.full [])).rows = [] := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  obtain ⟨h2, r2⟩ := Rel.filter_rows (o := []) h1
  obtain ⟨-, r3⟩ := Rel.project_rows (o := []) h2
  rw [r1, r2, r3, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  rintro x hx; obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  simp [rowOf, exprsOf, Row.full, Expr.eval, Expr.evalList, cellAt, EDen.pure, EDen.ite, EDen.conn, EDen.is, Value.isTrue, Value.isBoolish]

abbrev A4 : String := "flowtract-fixture.mart.last_state@4"
abbrev A5 : String := "flowtract-fixture.mart.last_state@5"
abbrev Z : String := "flowtract-fixture.mart.last_state@after"

set_option hygiene false in
/-- The nodes after the table before the script, `$n`. The creation has an empty one. -/
macro "script " n:term : tactic => `(tactic| (
    refine Closure.Steps.primaryKey $n 2 [0] hT ko.2 ko.1.holds fun t₁ => ?_
    refine Closure.Steps.table reset fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he f hf => ?_⟩
    obtain ⟨b, e⟩ := reset_rows he
    rw [e] at hf
    obtain rfl := List.perm_singleton.1 hf.symm
    refine Closure.Steps.table (other F0) fun ch => ⟨Rel.reads_variable (v := some (.bool b)) (by simp [Database.set]), fun he f hf => ?_⟩
    rw [Rel.variable_select (o := []) (v := some (.bool b)) (by simp [Database.set]) he] at hf
    obtain rfl := List.perm_singleton.1 hf.symm
    cases b
    · refine .skipped (rows := old) (by simp [Database.set]) (by simpa [Database.set, T] using hT) fun t₄ h₄ => .skipped (rows := t₄) (by simp [Database.set]) (by simp [Database.set]) fun t₅ h₅ =>
        .skipped (rows := []) (by simp [Database.set]) rfl fun _ _ => .skipped (rows := []) (by simp [Database.set]) rfl fun _ _ => ?_
      have k₅ := ko.perm (h₄.trans h₅)
      refine .opened (flag := F1) 3 (by simp [Database.set, F1]; rfl) ?_ (by decide)
      refine Merge.append_step (T := A5) (old := t₅) (states (fresh A5 R2)) (fun new => Good new ∧ ∀ r ∈ new, ∀ y ∈ t₅, y[0]? ≠ r[0]?) (by simp [Database.set, A5]) (fun ch s => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he => ?_⟩)
        fun new t hn p => ?_
      · obtain ⟨g, h⟩ := states_rows (fun ch s he => fresh_rows (old := t₅) (a := c) (by simp [Database.set, A5]) (by simpa [Database.set, R2] using hc) lc k₅ he) he
        exact ⟨g, fun r hr y hy e => by obtain ⟨r', h, e'⟩ := h r hr; exact h y hy (e.trans e')⟩
      · have k := k₅.append hn.1 hn.2 p
        exact Closure.Steps.primaryKey Z 2 [0] (by simp [Database.set]) k.2 k.1.holds fun _ => ⟨t, by simp [Database.set]; rfl, k.oneEach⟩
    · refine .opened (flag := F0) 4 (by simp [Database.set, F0]) ?_ (by decide)
      refine Closure.Steps.table (none_ $n) fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he t₄ h₄ => ?_⟩
      rw [none_rows he] at h₄
      obtain rfl : t₄ = [] := by simpa using h₄.symm
      refine Merge.append_step (T := A4) (old := []) (states (.scan R1)) Good (by simp [Database.set]) (fun ch s => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he => ?_⟩) fun new t hn p => ?_
      · exact (states_rows (P := fun _ => True) (fun ch s _ r hr => ⟨la r ((Rel.scan_rows (by simpa [Database.set, R1] using ha)).mem_iff.1 hr), trivial⟩) he).1
      · have k := hn.perm p.symm
        refine Closure.Steps.primaryKey A5 2 [0] (by simp [Database.set]) k.2 k.1.holds fun _ => ?_
        refine .skipped (rows := t) (by simp [Database.set, Expr.eval, Expr.evalList, cellAt, EDen.call, EDen.ofRes, Fn.app]; try decide) (by simp [Database.set]) fun u hu => .skipped (rows := []) (by simp [Database.set, Expr.eval, Expr.evalList, cellAt, EDen.call, EDen.ofRes, Fn.app]; try decide) rfl fun _ _ => .skipped (rows := []) (by simp [Database.set, Expr.eval, Expr.evalList, cellAt, EDen.call, EDen.ofRes, Fn.app]; try decide) rfl fun _ _ => ?_
        exact ⟨u, by simp [Database.set]; rfl, (k.perm hu).oneEach⟩))

theorem goal (b : Branch) : Closure.Goal ((program.at fun _ => b).decls []) (program.at fun _ => b).required (program.at fun _ => b).nodes
    (program.at fun _ => b).target (assumeOf (program.at fun _ => b) [keyedBefore]) (postOf keyedAfter) := by
  rcases b with ⟨_ | _, _ | _⟩
  case true.false | true.true =>
    refine Closure.Goal.tables fun E db _ _ _ given => ?_
    obtain ⟨a, ha, la⟩ := inputsConform_iff.1 given.1.1 _ (.tail _ (.tail _ (.head _)))
    obtain ⟨c, hc, lc⟩ := inputsConform_iff.1 given.1.1 _ (.tail _ (.tail _ (.tail _ (.head _))))
    obtain ⟨old, hT, ho⟩ := inputsConform_iff.1 given.1.1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    have la := fun r h => isOrder (la r h).stored.typed ((la r h).notNull (i := 0) (by decide))
    have lc := fun r h => isOrder (lc r h).stored.typed ((lc r h).notNull (i := 0) (by decide))
    have ko := good (fun r h => (ho r h).stored.typed) (stateSatisfies_holds.1 (given.1.2 keyedBefore List.mem_cons_self) old hT)
    script T
  all_goals
    refine Closure.Goal.tables fun E db _ _ _ given => ?_
    obtain ⟨a, ha, la⟩ := inputsConform_iff.1 given.1.1 _ (.tail _ (.tail _ (.head _)))
    obtain ⟨c, hc, lc⟩ := inputsConform_iff.1 given.1.1 _ (.tail _ (.tail _ (.tail _ (.head _))))
    have la := fun r h => isOrder (la r h).stored.typed ((la r h).notNull (i := 0) (by decide))
    have lc := fun r h => isOrder (lc r h).stored.typed ((lc r h).notNull (i := 0) (by decide))
    refine Closure.Steps.created ?_
    have ha : (db.set "flowtract-fixture.mart.last_state@0" []) R1 = some a := by simpa [Database.set, R1] using ha
    have hc : (db.set "flowtract-fixture.mart.last_state@0" []) R2 = some c := by simpa [Database.set, R2] using hc
    obtain ⟨old, hT, ko⟩ : ∃ old, (db.set "flowtract-fixture.mart.last_state@0" []) "flowtract-fixture.mart.last_state@0" = some old ∧ Good old := ⟨[], by simp [Database.set], good_nil⟩
    generalize db.set "flowtract-fixture.mart.last_state@0" [] = db at ha hc hT ⊢
    script "flowtract-fixture.mart.last_state@0"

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
