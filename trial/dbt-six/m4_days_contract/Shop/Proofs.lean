import Shop.Goals
import Flowtract.Verify.Toolbox

namespace Shop
open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify Flowtract.GoogleSql.Core.Merge

abbrev raw : String := "flowtract-fixture.raw.orders"
abbrev table : String := "flowtract-fixture.staging_mart.m4_days_contract"
abbrev made : String := "flowtract-fixture.staging_mart.m4_days_contract@after"
abbrev tmp : String := "flowtract-fixture.staging_mart.m4_days_contract@after@1/flowtract-fixture.staging_mart.m4_days_contract__dbt_tmp"
abbrev staging : Rel := .project [.col 0, .col 1, .call (.builtin (.text .lower)) [.col 2], .col 3, .col 5, .call (.lib (.time .dateOf)) [.col 4]] (.scan raw)
abbrev present : List Expr := [.call .not [.call .isNull [.col 1]], .call .not [.call .isNull [.col 5]]]
abbrev byDay (q : Rel) : Rel := .agg [.col 1, .col 5] [⟨.countStar, []⟩, ⟨.max, [.col 3]⟩] q
abbrev newest : Rel := .agg [] [⟨.max, [.col 1]⟩] (.scan table)
abbrev back : Expr := .call (.lib (.time (.unshift .day))) [.col 0, .lit .int64 (some (.int 3))]
/-- The rows a statement writes: the columns of the contract, out of the query. -/
abbrev written (q : Rel) : Rel := .project (Merge.cols 4) (byDay q)
abbrev all : Rel := .filter (.conn false present) staging
abbrev recent : Rel := (.project (Merge.cols 6) (.filter (.conn false (present ++ [.call .le [.col 6, .col 5]])) (.apply .scalar 6 (.project [back] newest) staging)))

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
    (written recent).Risks D w db ch s out := by
  refine ⟨⟨⟨⟨⟨Rel.quiet_risks _ (by decide) _ _ _, ⟨Rel.quiet_risks _ (by decide) _ _ _, back_safe hT ho go⟩, fun _ h => absurd h (by decide), fun _ _ _ =>
    ⟨⟨Rel.quiet_risks _ (by decide) _ _ _, back_safe hT ho go⟩, fun _ h => absurd h (by decide)⟩⟩, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩,
    exprsSafe_static (by decide), fun a ha => ?_⟩, exprsSafe_static (by decide)⟩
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

/-- A row of the table. -/
def Day (r : Row) : Prop := ∃ (c d : Int) (x y : Value), r = [Value.int c, some (.date d), x, y] ∧ 0 ≤ d

/-- NOT NULL of the contract holds, also of rows an engine computes early. -/
theorem written_rows {q : Rel} (hq : ∀ ch s, ∀ r ∈ (q.den w db ch s (Row.full [])).rows, Keys r) : ∀ r ∈ ((written q).den w db ch s (Row.full [])).rows, Day r := by
  intro r h
  obtain ⟨r, hx, rfl⟩ := List.mem_map.1 (Rel.project_sub.subset h)
  obtain ⟨len, r', h', e⟩ := Rel.agg_source (o := []) (keys := [.col 1, .col 5]) (by simp) hx
  obtain ⟨c, d, h1, h5, h0⟩ := hq _ _ r' h'
  match r, len with
  | [a, b, x, y], _ =>
    simp only [List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero, rowOf, exprsOf, List.map_cons, List.map_nil, Expr.eval, cellAt_full h1, cellAt_full h5] at e
    cases e; exact ⟨c, d, x, y, rfl, h0⟩

theorem written_good {q : Rel} (hq : ∀ ch s, ∀ r ∈ (q.den w db ch s (Row.full [])).rows, Keys r) (he : ((written q).den w db ch s (Row.full [])).errs = []) :
    Good ((written q).den w db ch s (Row.full [])).rows := by
  have day := written_rows (ch := ch) (s := s) hq
  refine ⟨fun r hr => by obtain ⟨c, d, x, y, rfl, h⟩ := day r hr; exact ⟨c, d, rfl, rfl, h⟩, ?_⟩
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  obtain ⟨nd, -, -, len⟩ := Rel.agg_nodup (o := []) (by simp) h1
  rw [List.map_congr_left (g := id) fun r h => by match r, len r h with | [_, _, _, _], _ => rfl, List.map_id] at r1
  rw [r1] at day ⊢
  refine List.pairwise_map.2 ((List.pairwise_map.1 nd).imp_of_mem fun {a b} ha hb ne e => ne ?_)
  obtain ⟨c, d, x, y, rfl, -⟩ := day a ha
  obtain ⟨c', d', x', y', rfl, -⟩ := day b hb
  simpa using e

theorem all_keys (hr : db raw = some rows) (ho : ∀ r ∈ rows, Order r) : ∀ r ∈ (all.den w db ch s (Row.full [])).rows, Keys r := fun r h => by
  obtain ⟨h, t⟩ := List.mem_filter.1 (Rel.filter_sub.subset h)
  have t := Expr.each_true t
  simpa using keys_of (m := []) (staged hr ho r h) (by simpa using t _ List.mem_cons_self) (by simpa using t _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem recent_keys (hr : db raw = some rows) (ho : ∀ r ∈ rows, Order r) : ∀ r ∈ (recent.den w db ch s (Row.full [])).rows, Keys r := fun r h => by
  obtain ⟨r, h', rfl⟩ := List.mem_map.1 (Rel.project_sub.subset h)
  obtain ⟨h, t⟩ := List.mem_filter.1 (Rel.filter_sub.subset h')
  have t := Expr.each_true t
  have k := (Den.Keeps.apply (k := .scalar) (n := 6) (sub := .project [back] newest) (f := (·.take 6)) (.refl _) fun r h v => by obtain ⟨_, _, _, _, _, _, rfl, -⟩ := staged hr ho r h; rfl).mem h
  obtain ⟨x, hx, e⟩ := List.mem_map.1 k
  have st := staged hr ho x hx
  obtain ⟨_, _, _, _, _, _, rfl, -⟩ := id st
  rw [← List.take_append_drop 6 r, ← e] at t ⊢
  obtain ⟨c, d, k1, k5, k⟩ := keys_of st (t _ List.mem_cons_self) (t _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact ⟨c, d, k1, k5, k⟩

theorem keyHolds {t : Table} (h : Good t) : KeyHolds [0, 1] t := .of_key (fun r hr k hk => by
  obtain ⟨c, d, h0, h1, -⟩ := h.1 r hr
  rcases List.mem_cons.1 hk with rfl | hk
  · exact ⟨_, h0, rfl⟩
  · obtain rfl := List.mem_singleton.1 hk; exact ⟨_, h1, rfl⟩) h.2 (by simp)

theorem good_perm {t t' : Table} (p : t.Perm t') (g : Good t) : Good t' := ⟨fun r h => g.1 r (p.mem_iff.2 h), (p.map _).nodup_iff.1 g.2⟩

/-! ### MERGE on two columns -/

abbrev key (r : Row) : Option Value × Option Value := (r[0]?, r[1]?)

theorem four {t : Table} (h : Good t) (hl : ∀ r ∈ t, r.length = 4) : ∀ r ∈ t, ∃ (c d : Int) (x y : Value), r = [Value.int c, some (.date d), x, y] ∧ 0 ≤ d := fun r hr => by
  obtain ⟨c, d, h0, h1, h2⟩ := h.1 r hr
  match r, hl r hr with
  | [a, b, x, y], _ => cases h0; cases h1; exact ⟨c, d, x, y, rfl, h2⟩

theorem merged {M : Rules} {src t : Table} (go : Good old) (gs : Good src)
    (hon : ∀ a ∈ old, ∀ b ∈ src, M.on a b = true ↔ key a = key b) (both : ∀ a ∈ old, ∀ b ∈ src, M.both a b = (1, b)) (free : ∀ a ∈ old, (M.target a).1 = 0)
    (new : ∀ b ∈ src, M.source b = (2, b)) (w0 : M.writes 0 = false) (w1 : M.writes 1 = true) (w2 : M.writes 2 = true) (ht : t.Perm (M.result old src)) :
    Good t ∧ ∀ r ∈ t, r ∈ old ∨ r ∈ src := by
  have p := ht.trans (Rules.upsert_rows (sel := id) (fun a ha b hb _ => both a ha b hb) free new w0 w1 w2
    (Rules.one_of_key (k := key) (k' := key) gs.2 fun a ha b hb => (hon a ha b hb).1) (Rules.once_of_key (k := key) (k' := key) go.2 fun a ha b hb => (hon a ha b hb).1))
  rw [List.map_id] at p
  refine ⟨⟨fun r hr => ?_, (p.map _).nodup_iff.2 (overwrite_keyed go.2 gs.2 fun a ha b hb e => List.any_eq_true.2 ⟨b, hb, (hon a ha b hb).2 e⟩)⟩, fun r hr => (List.mem_append.1 (p.mem_iff.1 hr)).imp (fun h => (List.mem_filter.1 h).1) id⟩
  rcases List.mem_append.1 (p.mem_iff.1 hr) with h | h
  · exact go.1 r (List.mem_filter.1 h).1
  · exact gs.1 r h

theorem on_two {env : Env} {c d c' d' : Int} {y z y' z' : Value} :
    ((Expr.conn false [.call .eq [.col 6, .col 0], .call .eq [.col 7, .col 1]]).eval env []
      (pair [Value.int c, some (.date d), y, z] [Value.int c', some (.date d'), y', z']).full).val.isTrue = true ↔ c = c' ∧ d = d' := by
  rw [eq_comm (a := c), eq_comm (a := d)]
  by_cases h : c' = c <;> by_cases h' : d' = d <;>
    simp [Expr.eval, Expr.evalList, cellAt, Row.full, pair, EDen.call, EDen.pure, EDen.ofRes, Fn.app, equal, cmp, strict2, eqD, EDen.conn, EDen.is, Value.isTrue, Value.isBoolish, Value.int, h, h']

/-- `Merge.unique_key_checked` for this table: a key of two columns, a source of four. -/
theorem upsert_two {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {T O A N : String} {x : Shape} {SRC : Rel} {bad : Expr} {m : String} {cs : List Expr} {new : Table}
    (_hx : Shape.readChecked ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC, bad, m, cs))
    (hT : db T = some old) (go : Good old) (wid : ∀ a ∈ old, a.length = 4) (gn : Good new) (dn : ∀ b ∈ new, Day b)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      (SRC.den (E.at A) db' ch s (Row.full [])).rows.Perm new)
    (cells : ∀ (c d c' d' : Int) (y z y' z' : Value), let a := [Value.int c, some (.date d), y, z]; let b := [Value.int c', some (.date d'), y', z']
      ((x.rules (E.at A).env).on a b = true ↔ c = c' ∧ d = d') ∧ (x.rules (E.at A).env).both a b = (1, b) ∧ ((x.rules (E.at A).env).target a).1 = 0 ∧
        (x.rules (E.at A).env).source b = (2, b) ∧ ∀ i k, (bad.eval (E.at A).env [] (line (i, k, b)).full).val = some (.bool false))
    (next : ∀ t t₁ t₂, Good t → (∀ r ∈ t, r.length = 4) → Closure.Steps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2 && !x.ws.contains 0 && x.n == 4 && x.m == 4 && bad.static && Expr.allLit cs) = true := by decide)
    (hAO : O ≠ A := by decide)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.checkedPlan O SRC bad m cs := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.Steps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ok1, ok2⟩, ok3⟩, w1⟩, w2⟩, w0⟩, hn⟩, hm⟩, hb⟩, hl⟩ := ok
  have hon : ∀ a ∈ old, ∀ b, Day b → ((x.rules (E.at A).env).on a b = true ↔ key a = key b) := fun a ha b hb => by
    obtain ⟨c, d, y, z, rfl, -⟩ := four go wid a ha
    obtain ⟨c', d', y', z', rfl, -⟩ := hb
    rw [(cells c d c' d' y z y' z').1]; simp [key, Value.int]
  have both : ∀ a ∈ old, ∀ b, Day b → (x.rules (E.at A).env).both a b = (1, b) := fun a ha b hb => by
    obtain ⟨c, d, y, z, rfl, -⟩ := four go wid a ha
    obtain ⟨c', d', y', z', rfl, -⟩ := hb
    exact (cells c d c' d' y z y' z').2.1
  have free : ∀ a ∈ old, ((x.rules (E.at A).env).target a).1 = 0 := fun a ha => by
    obtain ⟨c, d, y, z, rfl, -⟩ := four go wid a ha
    exact (cells c d c d y z y z).2.2.1
  have born : ∀ b, Day b → (x.rules (E.at A).env).source b = (2, b) := fun b hb => by
    obtain ⟨c', d', y', z', rfl, -⟩ := hb
    exact (cells c' d' c' d' y' z' y' z').2.2.2.1
  have fit : ∀ b, Day b → ∀ i k, (bad.eval (E.at A).env [] (line (i, k, b)).full).val = some (.bool false) := fun b hb => by
    obtain ⟨c', d', y', z', rfl, -⟩ := hb
    exact (cells c' d' c' d' y' z' y' z').2.2.2.2
  have len : ∀ b, Day b → b.length = 4 := fun b hb => by obtain ⟨_, _, _, _, rfl, -⟩ := hb; rfl
  refine steps_checked x SRC bad m cs [] (·.Perm new) hT (hn ▸ wid) (fun _ _ => by simp [List.isEmpty_iff.1 ok3])
    (fun db' h ch s => ⟨(hsrc db' h ch s).1, fun _ => (hsrc db' h ch s).2⟩)
    (fun db' h ch s => ⟨fun b hb => hm ▸ len b (dn b ((hsrc db' h ch s).2.mem_iff.1 hb)), fun r hr => ?_⟩)
    (fun src _ hS a ha => .inl (Rules.one_of_key (k := key) (k' := key) (good_perm hS.symm gn).2 (fun a ha b hb => (hon a ha b (dn b (hS.mem_iff.1 hb))).1) a ha))
    (fun src t t₁ t₂ _ hS ht => ?_) (by simp [ok1, ok2, hb, hl]) hAO h₁ h₂ h₃
  · have dy : ∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, Day b := fun b hb => dn b ((hsrc db' h ch s).2.mem_iff.1 hb)
    rcases hr with ⟨a, ha, b, hb, -, -, rfl⟩ | ⟨a, ha, h1, -⟩ | ⟨b, hb, -, rfl⟩
    · rw [both a ha b (dy b hb)]; exact fit b (dy b hb)
    · rw [free a ha] at h1; exact absurd (w0.symm.trans h1) nofun
    · rw [born b (dy b hb)]; exact fit b (dy b hb)
  · have ds : ∀ b ∈ src, Day b := fun b hb => dn b (hS.mem_iff.1 hb)
    have g := merged go (good_perm hS.symm gn) (fun a ha b hb => hon a ha b (ds b hb)) (fun a ha b hb => both a ha b (ds b hb)) free (fun b hb => born b (ds b hb)) w0 w1 w2 ht
    refine next t t₁ t₂ g.1 fun r hr => ?_
    rcases g.2 r hr with h | h
    · exact wid r h
    · exact len r (ds r h)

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

set_option maxRecDepth 4000 in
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
    have rk := fun (db' : Database) (h : db' raw = db raw) ch s => recent_keys (w := E.at tmp) (ch := ch) (s := s) (h.trans hr) ho
    refine Closure.Steps.checked (q := written recent) rfl (fun t => Good t ∧ ∀ r ∈ t, Day r)
      (fun db' same ch s => ⟨source_risks ((same table (by decide)).trans hT) ty go, fun r h => ?_, fun he => ⟨written_good (rk db' (same raw (by decide))) he, written_rows (rk db' (same raw (by decide)))⟩⟩)
      fun new t g p => ?_
    · obtain ⟨_, _, _, _, rfl, -⟩ := written_rows (rk db' (same raw (by decide))) r h; exact ⟨rfl, rfl⟩
    have gn := good_perm p g.1
    have dn : ∀ r ∈ t, Day r := fun r h => g.2 r (p.mem_iff.2 h)
    refine .primaryKey tmp 4 [0, 1] (t := t) (by simp [Database.set, tmp]) (fun r hr => by obtain ⟨_, _, _, _, rfl, -⟩ := dn r hr; rfl) (keyHolds gn) fun _ => ?_
    refine upsert_two (T := table) (SRC := .scan tmp) (old := old) (new := t) rfl (by simpa [Database.set, table] using hT) go (fun a h => (ty a h).length) gn dn
      (fun db' same ch s => ⟨trivial, Rel.scan_rows ((same tmp (by decide)).trans (by simp [Database.set, tmp]))⟩)
      (fun c d c' d' y z y' z' => ⟨on_two, rfl, rfl, rfl, fun _ _ => rfl⟩) fun t' _ _ h hl => ?_
    exact .primaryKey made 4 [0, 1] (t := t') (by simp [Database.set, made]) hl (keyHolds h) fun _ => ⟨t', rfl, h⟩
  all_goals
    refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨rows, hr, hi⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    have ho := order_of hi (stateSatisfies_holds.1 (ha.1.2 ordersRecent List.mem_cons_self) rows hr)
    refine Closure.Steps.checked (q := written all) rfl (fun t => Good t ∧ ∀ r ∈ t, Day r)
      (fun db' same ch s => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun r h => ?_, fun he => ⟨written_good (fun _ _ => all_keys ((same raw (by decide)).trans hr) ho) he, written_rows fun _ _ => all_keys ((same raw (by decide)).trans hr) ho⟩⟩)
      fun new t g p => ?_
    · obtain ⟨_, _, _, _, rfl, -⟩ := written_rows (fun _ _ => all_keys ((same raw (by decide)).trans hr) ho) r h; exact ⟨rfl, rfl⟩
    exact .primaryKey made 4 [0, 1] (t := t) (by simp [Database.set, made]) (fun r hr => by obtain ⟨_, _, _, _, rfl, -⟩ := g.2 r (p.mem_iff.2 hr); rfl)
      (keyHolds (good_perm p g.1)) fun _ => ⟨t, rfl, good_perm p g.1⟩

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
