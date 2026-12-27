import Shop.Goals
import Flowtract.Verify.Toolbox

namespace Shop
open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify Flowtract.GoogleSql.Core.Merge

abbrev raw : String := "flowtract-fixture.raw.orders"
abbrev table : String := "flowtract-fixture.staging_mart.m2_customer_days"
abbrev staging : Rel := .project [.col 0, .col 1, .call (.builtin (.text .lower)) [.col 2], .col 3, .col 5, .call (.lib (.time .dateOf)) [.col 4]] (.scan raw)
abbrev present : List Expr := [.call .not [.call .isNull [.col 1]], .call .not [.call .isNull [.col 5]]]
abbrev byDay (q : Rel) : Rel := .agg [.col 1, .col 5] [⟨.countStar, []⟩, ⟨.max, [.col 3]⟩] q
abbrev newest : Rel := .agg [] [⟨.max, [.col 1]⟩] (.scan table)
abbrev back : Expr := .call (.lib (.time (.unshift .day))) [.col 0, .lit .int64 (some (.int 3))]
abbrev created : Rel := byDay (.filter (.conn false present) staging)
abbrev source : Rel := byDay (.project (Merge.cols 6) (.filter (.conn false (present ++ [.call .le [.col 6, .col 5]])) (.apply .scalar 6 (.project [back] newest) staging)))

variable {w : World} {db : Database} {ch : Choice} {s : Site} {rows old : Table}

/-! ### MAX(order_date) - 3 days cannot fail -/

theorem back_safe (hT : db table = some old) (ho : ∀ r ∈ old, r.Typed [.int64, .date, .int64, .numeric]) (go : Good old) {out : Cells} :
    ExprsSafe w.env out [back] (newest.den w db ch s out).reach := Rel.daysBack_safe hT fun r hr => by
  obtain ⟨-, d, -, h1, h2⟩ := go.1 r hr
  obtain ⟨v, e, h⟩ := (ho r hr).get (i := 1) rfl
  rw [h1] at e; cases e
  have := h _ rfl
  exact .inr ⟨d, h1, by simp only [dateMin]; omega, this.2⟩

theorem source_risks {D : Decls} (hT : db table = some old) (ho : ∀ r ∈ old, r.Typed [.int64, .date, .int64, .numeric]) (go : Good old) {out : Cells} :
    source.Risks D w db ch s out := by
  refine ⟨⟨⟨⟨Rel.quiet_risks _ (by decide) _ _ _, ⟨Rel.quiet_risks _ (by decide) _ _ _, back_safe hT ho go⟩, fun _ h => absurd h (by decide), fun _ _ _ =>
    ⟨⟨Rel.quiet_risks _ (by decide) _ _ _, back_safe hT ho go⟩, fun _ h => absurd h (by decide)⟩⟩, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩,
    exprsSafe_static (by decide), fun a ha => ?_⟩
  rcases List.mem_cons.1 ha with rfl | ha
  · exact ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  · obtain rfl := List.mem_singleton.1 ha; exact ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩

/-! ### The rows of GROUP BY customer_id, order_date -/

/-- An order of the input, and a row of the staging view. -/
def Order (r : Row) : Prop := ∃ (a b c d e f : Value), r = [a, b, c, d, e, f] ∧ b.HasType .int64 ∧ (e = none ∨ ∃ z, e = some (.timestamp z) ∧ 0 ≤ z ∧ timestampMin ≤ z ∧ z ≤ timestampMax)
def Staged (r : Row) : Prop := ∃ (a b c d e f : Value), r = [a, b, c, d, e, f] ∧ b.HasType .int64 ∧ (f = none ∨ ∃ z, f = some (.date z) ∧ 0 ≤ z)
def Keys (r : Row) : Prop := ∃ (c d : Int), r[1]? = some (Value.int c) ∧ r[5]? = some (some (.date d)) ∧ 0 ≤ d

theorem staged (hr : db raw = some rows) (ho : ∀ r ∈ rows, Order r) : ∀ r ∈ (staging.den w db ch s (Row.full [])).rows, Staged r := by
  intro r h
  obtain ⟨r', h', rfl⟩ := List.mem_map.1 (Rel.project_sub.subset h)
  obtain ⟨a, b, c, d, e, f, rfl, hb, he⟩ := ho r' ((Rel.scan_rows hr).mem_iff.1 h')
  refine ⟨_, _, _, _, _, _, rfl, hb, ?_⟩
  rcases he with rfl | ⟨z, rfl, hz, h1, h2⟩
  · exact .inl rfl
  · refine .inr ⟨z / dayMicros, ?_, Int.ediv_nonneg hz (by decide)⟩
    simp [exprsOf, Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.pure, EDen.ofRes, dateOf_timestamp (env := w.env) ⟨h1, h2⟩]

theorem keys_of {r : Row} (h : Staged r) {m : Row} (h1 : ((Expr.call .not [.call .isNull [.col 1]]).eval w.env (Row.full []) (r ++ m).full).val = some (.bool true))
    (h5 : ((Expr.call .not [.call .isNull [.col 5]]).eval w.env (Row.full []) (r ++ m).full).val = some (.bool true)) : Keys (r ++ m) := by
  obtain ⟨a, b, c, d, e, f, rfl, hb, hf⟩ := h
  obtain ⟨x, e1⟩ := Expr.notNull_true h1
  obtain ⟨y, e5⟩ := Expr.notNull_true h5
  replace e1 : b = some x := e1
  replace e5 : f = some y := e5
  rcases hf with rfl | ⟨z, rfl, hz⟩
  · cases e5
  rcases Value.int_cases hb with rfl | ⟨n, rfl, -⟩
  · cases e1
  exact ⟨n, z, rfl, rfl, hz⟩

theorem byDay_good {q : Rel} (he : ((byDay q).den w db ch s (Row.full [])).errs = [])
    (hq : (q.den w db (ch.kid 0) (s.at 0) (Row.full [])).errs = [] → ∀ r ∈ (q.den w db (ch.kid 0) (s.at 0) (Row.full [])).rows, Keys r) :
    (∀ r ∈ ((byDay q).den w db ch s (Row.full [])).rows, r.length = 4) ∧ Good ((byDay q).den w db ch s (Row.full [])).rows := by
  have hq := hq (Rel.agg_rows (o := []) he).1
  obtain ⟨nd, src, -, len⟩ := Rel.agg_nodup (o := []) (by simp) he
  have shape : ∀ r ∈ ((byDay q).den w db ch s (Row.full [])).rows, ∃ (c d : Int) (x y : Value), r = [Value.int c, some (.date d), x, y] ∧ 0 ≤ d := fun r hr => by
    obtain ⟨r', h', e⟩ := src r hr
    obtain ⟨c, d, h1, h5, h0⟩ := hq r' h'
    match r, len r hr with
    | [a, b, x, y], _ =>
      simp only [List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero, rowOf, exprsOf, List.map_cons, List.map_nil, Expr.eval, cellAt_full h1, cellAt_full h5] at e
      cases e; exact ⟨c, d, x, y, rfl, h0⟩
  refine ⟨len, fun r hr => ?_, ?_⟩
  · obtain ⟨c, d, x, y, rfl, h⟩ := shape r hr; exact ⟨c, d, rfl, rfl, h⟩
  · refine List.pairwise_map.2 ((List.pairwise_map.1 nd).imp_of_mem fun {a b} ha hb ne e => ne ?_)
    obtain ⟨c, d, x, y, rfl, -⟩ := shape a ha
    obtain ⟨c', d', x', y', rfl, -⟩ := shape b hb
    simpa using e

theorem created_good (hr : db raw = some rows) (ho : ∀ r ∈ rows, Order r) (he : (created.den w db ch s (Row.full [])).errs = []) :
    Good (created.den w db ch s (Row.full [])).rows := (byDay_good he fun he r h => by
  rw [(Rel.filter_rows (o := []) he).2] at h
  obtain ⟨h, t⟩ := List.mem_filter.1 h
  have t := Expr.each_true t
  simpa using keys_of (m := []) (staged hr ho r h) (by simpa using t _ List.mem_cons_self) (by simpa using t _ (List.mem_cons_of_mem _ List.mem_cons_self))).2

theorem source_good (hr : db raw = some rows) (ho : ∀ r ∈ rows, Order r) (he : (source.den w db ch s (Row.full [])).errs = []) :
    (∀ r ∈ (source.den w db ch s (Row.full [])).rows, r.length = 4) ∧ Good (source.den w db ch s (Row.full [])).rows := byDay_good he fun he r h => by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  obtain ⟨h2, r2⟩ := Rel.filter_rows (o := []) h1
  rw [r1, r2] at h
  obtain ⟨r, h', rfl⟩ := List.mem_map.1 h
  obtain ⟨h, t⟩ := List.mem_filter.1 h'
  rw [(Rel.apply_rows (o := []) h2).2.2] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  have t := Expr.each_true t
  have st := staged hr ho x.1 (List.fst_mem_of_mem_zipIdx hx)
  obtain ⟨c, d, k1, k5, k⟩ := keys_of st (t _ List.mem_cons_self) (t _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨_, _, _, _, _, _, e, -⟩ := st
  rw [e] at k1 k5 ⊢
  exact ⟨c, d, k1, k5, k⟩

/-! ### MERGE on two columns -/

abbrev key (r : Row) : Option Value × Option Value := (r[0]?, r[1]?)

theorem four {t : Table} (h : Good t) (hl : ∀ r ∈ t, r.length = 4) : ∀ r ∈ t, ∃ (c d : Int) (x y : Value), r = [Value.int c, some (.date d), x, y] ∧ 0 ≤ d := fun r hr => by
  obtain ⟨c, d, h0, h1, h2⟩ := h.1 r hr
  match r, hl r hr with
  | [a, b, x, y], _ => cases h0; cases h1; exact ⟨c, d, x, y, rfl, h2⟩

theorem merged {M : Rules} {src t : Table} (go : Good old) (gs : Good src)
    (hon : ∀ a ∈ old, ∀ b ∈ src, M.on a b = true ↔ key a = key b) (both : ∀ a ∈ old, ∀ b ∈ src, M.both a b = (1, b)) (free : ∀ a ∈ old, (M.target a).1 = 0)
    (new : ∀ b ∈ src, M.source b = (2, b)) (w0 : M.writes 0 = false) (w1 : M.writes 1 = true) (w2 : M.writes 2 = true) (ht : t.Perm (M.result old src)) : Good t := by
  have p := ht.trans (Rules.upsert_rows (sel := id) (fun a ha b hb _ => both a ha b hb) free new w0 w1 w2
    (Rules.one_of_key (k := key) (k' := key) gs.2 fun a ha b hb => (hon a ha b hb).1) (Rules.once_of_key (k := key) (k' := key) go.2 fun a ha b hb => (hon a ha b hb).1))
  rw [List.map_id] at p
  refine ⟨fun r hr => ?_, (p.map _).nodup_iff.2 (overwrite_keyed go.2 gs.2 fun a ha b hb e => List.any_eq_true.2 ⟨b, hb, (hon a ha b hb).2 e⟩)⟩
  rcases List.mem_append.1 (p.mem_iff.1 hr) with h | h
  · exact go.1 r (List.mem_filter.1 h).1
  · exact gs.1 r h

theorem on_two {env : Env} {c d c' d' : Int} {y z y' z' : Value} :
    ((Expr.conn false [.call .eq [.col 6, .col 0], .call .eq [.col 7, .col 1]]).eval env []
      (pair [Value.int c, some (.date d), y, z] [Value.int c', some (.date d'), y', z']).full).val.isTrue = true ↔ c = c' ∧ d = d' := by
  rw [eq_comm (a := c), eq_comm (a := d)]
  by_cases h : c' = c <;> by_cases h' : d' = d <;>
    simp [Expr.eval, Expr.evalList, cellAt, Row.full, pair, EDen.call, EDen.pure, EDen.ofRes, Fn.app, equal, cmp, strict2, eqD, EDen.conn, EDen.is, Value.isTrue, Value.isBoolish, Value.int, h, h']

/-- `Merge.unique_key` for this table: a key of two columns, a source of four. -/
theorem upsert_two {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {T O A N : String} {x : Shape} {SRC : Rel}
    (_hx : Shape.read ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC))
    (hT : db T = some old) (go : Good old) (wid : ∀ a ∈ old, a.length = 4)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = 4) ∧ Good (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (cells : ∀ (c d c' d' : Int) (y z y' z' : Value), let a := [Value.int c, some (.date d), y, z]; let b := [Value.int c', some (.date d'), y', z']
      ((x.rules (E.at A).env).on a b = true ↔ c = c' ∧ d = d') ∧ (x.rules (E.at A).env).both a b = (1, b) ∧ ((x.rules (E.at A).env).target a).1 = 0 ∧
        (x.rules (E.at A).env).source b = (2, b))
    (next : ∀ t t₁ t₂, Good t → Closure.Steps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2 && !x.ws.contains 0 && x.n == 4 && x.m == 4) = true := by decide) (hAO : O ≠ A := by decide)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.Steps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨ok1, ok2⟩, ok3⟩, w1⟩, w2⟩, w0⟩, hn⟩, hm⟩ := ok
  have hon : ∀ src, Good src → (∀ b ∈ src, b.length = 4) → ∀ a ∈ old, ∀ b ∈ src, (x.rules (E.at A).env).on a b = true ↔ key a = key b := fun src gs ls a ha b hb => by
    obtain ⟨c, d, y, z, rfl, -⟩ := four go wid a ha
    obtain ⟨c', d', y', z', rfl, -⟩ := four gs ls b hb
    rw [(cells c d c' d' y z y' z').1]; simp [key, Value.int]
  refine steps x SRC [] (fun src => (∀ b ∈ src, b.length = 4) ∧ Good src) hT (hn ▸ wid) (fun _ _ => by simp [List.isEmpty_iff.1 ok3])
    (fun db' h ch s => ⟨(hsrc db' h ch s).1, fun he => ⟨hm ▸ ((hsrc db' h ch s).2 he).1, (hsrc db' h ch s).2 he⟩⟩)
    (fun src hS a ha => .inl (Rules.one_of_key (k := key) (k' := key) hS.2.2 (fun a ha b hb => (hon src hS.2 hS.1 a ha b hb).1) a ha))
    (fun src t t₁ t₂ hS ht => next t t₁ t₂ (merged go hS.2 (hon src hS.2 hS.1) (fun a ha b hb => ?_) (fun a ha => ?_) (fun b hb => ?_) w0 w1 w2 ht)) (by simp [ok1, ok2]) hAO h₁ h₂ h₃
  · obtain ⟨c, d, y, z, rfl, -⟩ := four go wid a ha
    obtain ⟨c', d', y', z', rfl, -⟩ := four hS.2 hS.1 b hb
    exact (cells c d c' d' y z y' z').2.1
  · obtain ⟨c, d, y, z, rfl, -⟩ := four go wid a ha
    exact (cells c d c d y z y z).2.2.1
  · obtain ⟨c', d', y', z', rfl, -⟩ := four hS.2 hS.1 b hb
    exact (cells c' d' c' d' y' z' y' z').2.2.2

theorem order_of (h : ∀ r ∈ rows, InputRow (Goals.program.inputs.head (by decide)) r)
    (recent : ∀ r ∈ rows, ∀ z, r[4]? = some (some (.timestamp z)) → 0 ≤ z) : ∀ r ∈ rows, Order r := by
  intro r hr
  have ty : Row.Typed r [.int64, .int64, .string, .numeric, .timestamp, .timestamp] := (h r hr).stored.typed
  match r, ty.length, recent r hr with
  | [a, b, c, d, e, f], _, h0 =>
    simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at ty
    refine ⟨a, b, c, d, e, f, rfl, ty.2.1, ?_⟩
    rcases Value.timestamp_cases ty.2.2.2.2.1 with rfl | ⟨z, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨z, rfl, h0 z rfl, ty.2.2.2.2.1 _ rfl⟩

abbrev assumptions : List AssumptionDef := [ordersRecent, goodBefore]

theorem goal (b : Branch) : Closure.Goal ((Goals.program.at fun _ => b).decls []) (Goals.program.at fun _ => b).required (Goals.program.at fun _ => b).nodes
    (Goals.program.at fun _ => b).target (assumeOf (Goals.program.at fun _ => b) assumptions) (postOf goodAfter table) := by
  rcases b with ⟨_ | _, _ | _⟩
  case true.false =>
    refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨rows, hr, hi⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    obtain ⟨old, hT, hold⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    have ho := order_of hi (stateSatisfies_holds.1 (ha.1.2 ordersRecent List.mem_cons_self) rows hr)
    have go : Good old := stateSatisfies_holds.1 (ha.1.2 goodBefore (List.mem_cons_of_mem _ List.mem_cons_self)) old hT
    have ty : ∀ r ∈ old, r.Typed [.int64, .date, .int64, .numeric] := fun r h => (hold r h).stored.typed
    refine upsert_two (T := table) (SRC := source) rfl hT go (fun a h => (ty a h).length)
      (fun db' same ch s => ⟨source_risks ((same table (by decide)).trans hT) ty go, source_good ((same raw (by decide)).trans hr) ho⟩)
      (fun c d c' d' y z y' z' => ⟨on_two, rfl, rfl, rfl⟩) fun t _ _ h => ⟨t, rfl, h⟩
  all_goals
    refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨rows, hr, hi⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    have ho := order_of hi (stateSatisfies_holds.1 (ha.1.2 ordersRecent List.mem_cons_self) rows hr)
    refine Closure.Steps.table created fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he t hp => ⟨t, rfl, ?_⟩⟩
    have g := created_good hr ho he
    exact ⟨fun r h => g.1 r (hp.mem_iff.2 h), (hp.map _).nodup_iff.1 g.2⟩

theorem goals : Goals.program.runGoal [] assumptions ∧ Goals.program.postGoal [] goodAfter assumptions := Program.goals_by_branch table goal
theorem good_post : Goals.«R-01.good».post := goals.2
theorem runs : Goals.normalExecution := goals.1

theorem premises_sat : Goals.program.satShown [] assumptions .empty := by
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide) nofun (by decide) fun a ha db empty => ?_⟩
  rcases List.mem_cons.1 ha with rfl | ha
  · intro t h; rw [empty _ t h]; exact nofun
  · obtain rfl := List.mem_singleton.1 ha
    intro t h; rw [empty _ t h]; exact ⟨nofun, .nil⟩

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "R-01.good", proof := ``Shop.good_post, used := [``ordersRecent, ``goodBefore], witness := ``Shop.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success, proof := ``Shop.runs, used := [``ordersRecent, ``goodBefore], witness := ``Shop.premises_sat } ]

end Shop
