import Flowtract.GoogleSql.Core.Bridge.Expr
import Flowtract.GoogleSql.Core.Push
import Flowtract.GoogleSql.Core.Lemmas
import Flowtract.GoogleSql.Exact

/-!
# Flowtract.GoogleSql.Core.Bridge.Query — one query, over a table or over views

A typed query of the one-table model reads the rows `T` of its source. When the source is a
view, its expressions may also be evaluated on the rows of the view without any filter, `U`.
Both models say the same about it:

* `old_failure`, `old_success` — the one-table model permits a failure if an expression may fail
  on a row; otherwise its results are the orders of one table;
* `Reads.query` — the core reports a possible error if an expression may fail on a row of `U`,
  and otherwise computes that same table.
-/

namespace Flowtract.GoogleSql.Bridge

/-! ## What a query computes on a row -/

/-- Some day: no expression of the one-table model depends on it. -/
def env₀ : Core.Env := ⟨0, by decide⟩

/-- Some context of a run: likewise. -/
def ctx₀ : Ctx := ⟨0, "UTC", "", fun _ => none⟩

/-- The expression on a row, computed by the core. -/
def ev (e : Expr) (r : Row) : Core.EDen := (toExpr e).eval env₀ [] (toRow r).full

theorem lit_eval (env : Core.Env) (c : Core.Cells) : (Core.Expr.lit .bool none).eval env [] c = .pure none := rfl

mutual
theorem toExpr_env (env : Core.Env) (c : Core.Cells) : ∀ e : Expr, (toExpr e).eval env [] c = (toExpr e).eval env₀ [] c
  | .col _ => rfl
  | .lit _ _ => rfl
  | .call f _ args => by
    have h := toExprs_env env c args
    unfold toExpr
    dsimp only
    split <;> simp only [Core.Expr.eval, h] <;> rfl
theorem toExprs_env (env : Core.Env) (c : Core.Cells) : ∀ es : List Expr,
    Core.Expr.evalList env [] c (toExprs es) = Core.Expr.evalList env₀ [] c (toExprs es)
  | [] => rfl
  | e :: es => by simp only [toExprs, Core.Expr.evalList, toExpr_env env c e, toExprs_env env c es]
end

theorem toExprs_eq : ∀ es : List Expr, toExprs es = es.map toExpr
  | [] => rfl
  | e :: es => by simp [toExprs, toExprs_eq es]

def ofValue : Core.Value → Value
  | some (.bool b) => some (.bool b)
  | some (.int i) => some (.int i)
  | _ => none

@[simp] theorem ofValue_toValue : ∀ v : Value, ofValue (toValue v) = v
  | none | some (.bool _) | some (.int _) => rfl

theorem toRow_inj {a b : Row} (h : toRow a = toRow b) : a = b := by
  have := congrArg (List.map ofValue) h
  simpa [toRow, List.map_map, Function.comp_def] using this

theorem full_inj {a b : Core.Row} (h : a.full = b.full) : a = b := by
  have := congrArg (List.filterMap id) h
  simpa [Core.Row.full, List.filterMap_map] using this

/-- 意味: 行 `r` を WHERE が残すか。 -/
def keep (q : Query) (r : Row) : Bool := (ev q.filter r).val.isTrue

/-- 意味: 行 `r` から SELECT が作る行。 -/
def out (q : Query) (r : Row) : Row := q.select.map fun e => ofValue (ev e r).val

/-- 意味: 行 `r` の上で、WHERE にも SELECT にもエラーが起こりえないこと。 -/
def Fine (q : Query) (r : Row) : Prop := (ev q.filter r).errs = [] ∧ ∀ e ∈ q.select, (ev e r).errs = []

/-! ## The one-table model -/

section
variable {c : Ctx} {s os : Schema} {r : Row} {q : Query}

theorem select_error (hr : r.HasSchema s) : ∀ {es : List Expr} {ts : List SqlType}, Expr.typesOf Registry.core s es = some ts →
    (∃ rs, Expr.SemAll ⟨Registry.core, c⟩ r es rs) ∧
    ((∃ rs e, Expr.SemAll ⟨Registry.core, c⟩ r es rs ∧ .error e ∈ rs) ↔ ∃ e ∈ es, (ev e r).errs ≠ [])
  | [], _, _ => by simp [Expr.SemAll]
  | e' :: es, ts, h => by
    obtain ⟨t, us, h1, h2, -⟩ := Expr.typesOf_cons h
    have ha := toExpr_agrees c env₀ hr e' h1
    obtain ⟨⟨rs, hrs⟩, ih⟩ := select_error hr h2
    obtain ⟨x, hx⟩ := ha.some
    refine ⟨⟨_, x, rs, hx, hrs, rfl⟩, ?_⟩
    constructor
    · rintro ⟨_, er, ⟨y, rest, hy, hrest, rfl⟩, hm⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨e', List.mem_cons_self, ha.errs _ hy⟩
      · obtain ⟨x', hx', h⟩ := ih.1 ⟨rest, er, hrest, hm⟩
        exact ⟨x', List.mem_cons_of_mem _ hx', h⟩
    · rintro ⟨x', hx', hn⟩
      rcases List.mem_cons.1 hx' with rfl | hx'
      · obtain ⟨er, her⟩ := ha.error hn
        exact ⟨_, er, ⟨_, _, her, hrs, rfl⟩, List.mem_cons_self⟩
      · obtain ⟨rs', er, h1, h2⟩ := ih.2 ⟨x', hx', hn⟩
        exact ⟨_, er, ⟨x, rs', hx, h1, rfl⟩, List.mem_cons_of_mem _ h2⟩

theorem select_value (hr : r.HasSchema s) : ∀ {es : List Expr} {ts : List SqlType}, Expr.typesOf Registry.core s es = some ts →
    (∀ e ∈ es, (ev e r).errs = []) →
    (∀ rs, Expr.SemAll ⟨Registry.core, c⟩ r es rs ↔ rs = okAll (es.map fun e => ofValue (ev e r).val)) ∧
      ArgsTyped (es.map fun e => ofValue (ev e r).val) ts ∧
      ∀ e ∈ es, toValue (ofValue (ev e r).val) = (ev e r).val
  | [], _, h, _ => by cases h; exact ⟨fun rs => by simp [Expr.SemAll, okAll], trivial, nofun⟩
  | e :: es, ts, h, he => by
    obtain ⟨t, us, h1, h2, rfl⟩ := Expr.typesOf_cons h
    obtain ⟨v, ht, hv, hu⟩ := (toExpr_agrees c env₀ hr e h1).sure (he e List.mem_cons_self)
    change (ev e r).val = _ at hv
    obtain ⟨hrs, hty, hof⟩ := select_value hr h2 fun x hx => he x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, hv, ofValue_toValue]
    refine ⟨fun rs => ?_, ⟨ht, hty⟩, fun x hx => ?_⟩
    · simp only [Expr.SemAll]
      constructor
      · rintro ⟨x, rest, h1, h2, rfl⟩
        rw [(hu _).1 h1, (hrs _).1 h2]; rfl
      · rintro rfl; exact ⟨_, _, (hu _).2 rfl, (hrs _).2 rfl, rfl⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · rw [hv, ofValue_toValue]
      · exact hof x hx

/-- The query is typed over a source with the columns `s`; its result has the columns `os`. -/
structure Typed (q : Query) (s os : Schema) : Prop where
  orderFree : q.OrderFree
  filter : q.filter.typeOf Registry.core s = some .bool
  select : Expr.typesOf Registry.core s q.select = some os

theorem rowErr_iff (hr : r.HasSchema s) (hq : Typed q s os) :
    (∃ e, q.RowErr ⟨Registry.core, c⟩ r e) ↔ ¬ Fine q r := by
  have ha := toExpr_agrees c env₀ hr _ hq.filter
  have hb := (select_error (c := c) hr hq.select).2
  unfold Query.RowErr Fine
  constructor
  · rintro ⟨e, h | ⟨v, hv, h⟩ | ⟨rs, h1, h2⟩⟩ ⟨h3, h4⟩
    · exact ha.errs e h h3
    · obtain ⟨b, hb, -⟩ := Value.asBool_of_hasType (ha.typed v hv)
      rw [hb] at h; cases h
    · obtain ⟨x, hx, hn⟩ := hb.1 ⟨rs, e, h1, h2⟩
      exact hn (h4 x hx)
  · intro h
    by_cases h1 : (ev q.filter r).errs = []
    · have : ∃ e ∈ q.select, (ev e r).errs ≠ [] :=
        Classical.byContradiction fun hn => h ⟨h1, fun x hx => Classical.byContradiction fun h2 => hn ⟨x, hx, h2⟩⟩
      obtain ⟨rs, e, h2, h3⟩ := hb.2 this
      exact ⟨e, .inr (.inr ⟨rs, h2, h3⟩)⟩
    · obtain ⟨e, he⟩ := ha.error h1; exact ⟨e, .inl he⟩

/-- On a row without a possible error the one-table model has one result. -/
theorem rowSem_iff (hr : r.HasSchema s) (hq : Typed q s os) (hf : Fine q r) (y : Option Row) :
    q.RowSem ⟨Registry.core, c⟩ r y ↔ y = if keep q r then some (out q r) else none := by
  obtain ⟨v, hv, hval, hu⟩ := (toExpr_agrees c env₀ hr _ hq.filter).sure hf.1
  change (ev q.filter r).val = _ at hval
  have hrs := (select_value (c := c) hr hq.select hf.2).1
  unfold keep Query.RowSem
  rw [hval]
  constructor
  · rintro ⟨v', hv', ⟨h, out', h', rfl⟩ | ⟨b, h, hne, rfl⟩⟩ <;> cases (hu _).1 hv'
    · rw [okAll_inj ((hrs _).1 h')]
      rcases boolish hv with rfl | ⟨_ | _, rfl⟩
      · cases h
      · cases h
      · rfl
    · rcases boolish hv with rfl | ⟨_ | _, rfl⟩
      · rfl
      · rfl
      · cases h; exact absurd rfl hne
  · rintro rfl
    refine ⟨v, (hu _).2 rfl, ?_⟩
    rcases boolish hv with rfl | ⟨_ | _, rfl⟩
    · exact .inr ⟨none, rfl, by simp, rfl⟩
    · exact .inr ⟨some false, rfl, by simp, rfl⟩
    · exact .inl ⟨rfl, _, (hrs _).2 rfl, rfl⟩

theorem out_schema (c : Ctx) (hr : r.HasSchema s) (hq : Typed q s os) (hf : Fine q r) : (out q r).HasSchema os :=
  argsTyped_hasSchema (select_value (c := c) hr hq.select hf.2).2.1

theorem pointwise_unique {R : Row → Option Row → Prop} {g : Row → Option Row} : ∀ {rows : List Row}
    {xs : List (Option Row)}, (∀ r ∈ rows, ∀ y, R r y ↔ y = g r) → (Pointwise R rows xs ↔ xs = rows.map g)
  | [], xs, _ => ⟨fun h => by cases h; rfl, fun h => by subst h; exact .nil⟩
  | r :: rows, xs, h => by
    constructor
    · intro hp
      cases hp with
      | cons h1 h2 =>
        rw [(h r List.mem_cons_self _).1 h1,
          (pointwise_unique fun r hr => h r (List.mem_cons_of_mem _ hr)).1 h2]; rfl
    · rintro rfl
      exact .cons ((h r List.mem_cons_self _).2 rfl)
        ((pointwise_unique fun r hr => h r (List.mem_cons_of_mem _ hr)).2 rfl)

/-- The rows of the result, in the order of the input. -/
def result (q : Query) (T : Table) : Table := (T.filter (keep q)).map (out q)

theorem result_eq (q : Query) : ∀ T : Table,
    T.filterMap (fun r => if keep q r then some (out q r) else none) = result q T
  | [] => rfl
  | r :: T => by
    have ih := result_eq q T
    simp only [result, List.filterMap_cons, List.filter_cons] at ih ⊢
    cases keep q r <;> simp [ih]

variable {db : Database} {T : Table}

/-- **The one-table model permits a failure exactly if an expression may fail on a row.** -/
theorem old_failure (hq : Typed q s os) (ht : db q.source = some T) (hT : ∀ r ∈ T, r.HasSchema s) :
    srcSem ⟨Registry.core, c⟩ q db .failure ↔ ¬ ∀ r ∈ T, Fine q r := by
  rw [srcSem_failure hq.orderFree]
  constructor
  · rintro ⟨e, ⟨h, -⟩ | ⟨rows, h, r, hr, he⟩⟩ hall
    · rw [ht] at h; cases h
    · rw [ht] at h; cases h
      exact (rowErr_iff (hT r hr) hq).1 ⟨e, he⟩ (hall r hr)
  · intro h
    obtain ⟨r, hr⟩ := Classical.not_forall.1 h
    obtain ⟨hr, hn⟩ := Classical.not_imp.1 hr
    obtain ⟨e, he⟩ := (rowErr_iff (c := c) (hT r hr) hq).2 hn
    exact ⟨e, .inr ⟨T, ht, r, hr, he⟩⟩

/-- **Otherwise its results are the orders of one table.** -/
theorem old_success (hq : Typed q s os) (ht : db q.source = some T) (hT : ∀ r ∈ T, r.HasSchema s)
    (hf : ∀ r ∈ T, Fine q r) (t : Table) :
    srcSem ⟨Registry.core, c⟩ q db (.success t) ↔ (result q T).Perm t := by
  rw [srcSem_success hq.orderFree, ← result_eq]
  have hu {xs} := pointwise_unique (xs := xs) fun r hr => rowSem_iff (c := c) (hT r hr) hq (hf r hr)
  constructor
  · rintro ⟨rows, xs, h, hp, hperm⟩
    rw [ht] at h; cases h
    rw [hu.1 hp] at hperm
    simpa [List.filterMap_map, Function.comp_def] using hperm
  · intro h
    exact ⟨T, _, ht, hu.2 rfl, by simpa [List.filterMap_map, Function.comp_def] using h⟩

theorem old_divergence (hq : Typed q s os) : ¬ srcSem ⟨Registry.core, c⟩ q db .divergence := by
  simp [srcSem, hq.orderFree, srcCore]

end

/-! ## The core -/

/-- What an operator of the core reads: the rows `T`; the operators above may be evaluated on
the rows `U`. No error is possible in it.

意味: 演算の入力が、行の順を除いて `T` であり、上の式がその上で評価されうる行がちょうど `U` の行であること。 -/
structure Reads (d : Core.Den) (T U : Table) : Prop where
  ok : d.ok = true
  errs : d.errs = []
  rows : d.rows.Perm (toTable T)
  reach : ∀ c, c ∈ d.reach ↔ ∃ r ∈ U, (toRow r).full = c

mutual
theorem conjs_sound (env : Core.Env) (o c : Core.Cells) : ∀ e : Core.Expr, (e.eval env o c).errs = [] →
    (e.eval env o c).val.isBoolish = true → ∀ x ∈ e.conjs, (x.eval env o c).errs = [] ∧ (x.eval env o c).val.isBoolish = true
  | .conn false es, h, _, x, hx => by
    unfold Core.Expr.eval at h
    rw [Core.Expr.evalList_eq] at h
    exact conjsAll_sound env o c es (fun e he => Core.EDen.conn_errs_nil.1 h _ (List.mem_map_of_mem he)) x hx
  | .conn true es, h, hb, x, hx => by
    simp only [Core.Expr.conjs, List.mem_singleton] at hx; subst hx; exact ⟨h, hb⟩
  | .col _, h, hb, x, hx | .outer _, h, hb, x, hx | .call _ _, h, hb, x, hx | .safe _ _, h, hb, x, hx
  | .ite _ _ _, h, hb, x, hx | .ifNull _ _, h, hb, x, hx => by
    simp only [Core.Expr.conjs, List.mem_singleton] at hx; subst hx; exact ⟨h, hb⟩
  | .lit _ _, h, hb, x, hx => by
    unfold Core.Expr.conjs at hx
    split at hx
    · contradiction
    · cases hx
    · rw [List.mem_singleton.1 hx]; exact ⟨h, hb⟩
theorem conjsAll_sound (env : Core.Env) (o c : Core.Cells) : ∀ es : List Core.Expr,
    (∀ e ∈ es, (e.eval env o c).errs = [] ∧ (e.eval env o c).val.isBoolish = true) →
    ∀ x ∈ Core.Expr.conjsAll es, (x.eval env o c).errs = [] ∧ (x.eval env o c).val.isBoolish = true
  | [], _, x, hx => by cases hx
  | e :: es, h, x, hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact conjs_sound env o c e (h e List.mem_cons_self).1 (h e List.mem_cons_self).2 x hx
    · exact conjsAll_sound env o c es (fun e he => h e (List.mem_cons_of_mem _ he)) x hx
end

/-- The placed condition of a WHERE says on a row what the condition says. -/
theorem placed_iff (env : Core.Env) {s : Schema} {r : Row} (hr : r.HasSchema s) {f : Expr}
    (hf : f.typeOf Registry.core s = some .bool) :
    (((Core.Expr.conn false (toExpr f).conjs).eval env [] (toRow r).full).errs = [] ↔ (ev f r).errs = []) ∧
    ((ev f r).errs = [] → ((Core.Expr.conn false (toExpr f).conjs).eval env [] (toRow r).full).val.isTrue = (ev f r).val.isTrue) := by
  have he : (toExpr f).eval env [] (toRow r).full = ev f r := toExpr_env env _ f
  have key : (∀ x ∈ (toExpr f).conjs, Core.Sound env [] (toRow r).full x) → (ev f r).errs = [] ∧
      ((Core.Expr.conn false (toExpr f).conjs).eval env [] (toRow r).full).errs = [] ∧
      ((Core.Expr.conn false (toExpr f).conjs).eval env [] (toRow r).full).val.isTrue = (ev f r).val.isTrue := by
    intro h
    obtain ⟨h1, h2⟩ := (toExpr f).conjs_spec env [] _ h
    obtain ⟨h3, h4⟩ := Core.sound_conn h
    rw [← he]
    exact ⟨h1.1, h3.1, h4.trans h2.symm⟩
  have down : (ev f r).errs = [] → ∀ x ∈ (toExpr f).conjs, Core.Sound env [] (toRow r).full x := by
    intro h x hx
    obtain ⟨v, hv, hval, -⟩ := (toExpr_agrees ctx₀ env₀ hr f hf).sure h
    change (ev f r).val = _ at hval
    have hb : (ev f r).val.isBoolish = true := by
      rw [hval]; rcases boolish hv with rfl | ⟨_, rfl⟩ <;> rfl
    have := conjs_sound env [] _ (toExpr f) (he ▸ h) (he ▸ hb) x hx
    exact ⟨this.1, x.eval_good env [] _ this.1, this.2⟩
  refine ⟨⟨fun h => (key (Core.sound_of_conn (o := []) h)).1, fun h => (key (down h)).2.1⟩, fun h => (key (down h)).2.2⟩

section
variable {w : Core.World} {db : Core.Database} {st : Core.Site} {inner : Core.Rel} {T U : Table} {s os : Schema} {q : Query} {ch : Core.Choice}

theorem Reads.good {d : Core.Den} (h : Reads d T U) {p : Core.CellFn} (hp : Core.GoodFn p)
    (he : ∀ r ∈ U, (p (toRow r).full).errs = []) : Core.errsOn [p] d.reach = [] ∧ d.ready [p] = true := by
  have h1 : Core.errsOn [p] d.reach = [] := by
    refine Core.errsOn_nil.2 fun c hc f hf => ?_
    obtain ⟨r, hr, rfl⟩ := (h.reach c).1 hc
    rw [List.mem_singleton.1 hf]; exact he r hr
  exact ⟨h1, Core.Den.ready_of (fun _ => h.ok) (fun f hf => List.mem_singleton.1 hf ▸ hp) h.errs h1⟩

/-- A WHERE above a source: the conditions, each at its place. -/
theorem Reads.where (h : ∀ ch, Reads (inner.den w db ch st []) T U) (hU : ∀ r ∈ U, r.HasSchema s) {f : Expr}
    (hf : f.typeOf Registry.core s = some .bool) (ch : Core.Choice) :
    ((∀ r ∈ U, (ev f r).errs = []) →
      Reads ((Core.Rel.where (toExpr f).conjs inner).den w db ch st []) (T.filter fun r => (ev f r).val.isTrue) U) ∧
    (((Core.Rel.where (toExpr f).conjs inner).den w db ch st []).errs = [] → ∀ r ∈ U, (ev f r).errs = []) := by
  have hp := fun r hr => placed_iff w.env (hU r hr) hf
  unfold Core.Rel.where
  split
  · rename_i hc
    rw [hc] at hp
    have hall : ∀ r ∈ U, (ev f r).errs = [] := fun r hr => (hp r hr).1.1 rfl
    refine ⟨fun _ => ?_, fun _ => hall⟩
    have hsub : ∀ r ∈ (inner.den w db ch st []).rows, ∃ r' ∈ U, toRow r' = r := by
      intro r hr
      obtain ⟨r', hr', he⟩ := ((h ch).reach _).1 (Core.Den.rows_reach hr)
      exact ⟨r', hr', full_inj he⟩
    have hT : (T.filter fun r => (ev f r).val.isTrue) = T := by
      refine List.filter_eq_self.2 fun r hr => ?_
      obtain ⟨r', hr', he⟩ := hsub (toRow r) ((h ch).rows.mem_iff.2 (List.mem_map_of_mem hr))
      rw [← toRow_inj he, ← (hp r' hr').2 (hall r' hr')]; rfl
    rw [hT]; exact h ch
  · simp only [Core.Rel.den, Core.Den.filter, Core.Den.settle_errs, List.append_eq_nil_iff]
    have hg : Core.GoodFn ((Core.Expr.conn false (toExpr f).conjs).eval w.env []) := fun r => Core.Expr.eval_good w.env [] r _
    refine ⟨fun hall => ?_, fun he r hr => ?_⟩
    · obtain ⟨he, hy⟩ := (h (ch.kid 0)).good hg fun r hr => (hp r hr).1.2 (hall r hr)
      have hi := h (ch.kid 0)
      have hm := fun c => Core.Den.filter_reach (p := (Core.Expr.conn false (toExpr f).conjs).eval w.env [])
        (part := ch.here.part) (d := inner.den w db (ch.kid 0) st []) (c := c)
      generalize inner.den w db (ch.kid 0) st [] = d at *
      simp only [Core.Den.filter, hy, Core.Den.settle, ↓reduceIte] at hm
      refine ⟨by simpa only [hy, Core.Den.settle, ↓reduceIte] using hi.ok, List.append_eq_nil_iff.2 ⟨hi.errs, he⟩, ?_, fun c => ?_⟩
      · simp only [hy, Core.Den.settle, ↓reduceIte]
        refine (hi.rows.filter _).trans (.of_eq ?_)
        simp only [toTable, List.filter_map]
        congr 1
        refine List.filter_congr fun r hr => ?_
        obtain ⟨r', hr', he'⟩ := (hi.reach _).1 (Core.Den.rows_reach (hi.rows.mem_iff.2 (List.mem_map_of_mem hr)))
        rw [← toRow_inj (full_inj he')]
        exact (hp r' hr').2 (hall r' hr')
      · rw [← hi.reach]
        refine ⟨fun hc => ?_, fun hc => ?_⟩
        · have he : ∀ x ∈ (d.rows.filter fun r => !((Core.Expr.conn false (toExpr f).conjs).eval w.env [] r.full).val.isTrue).map
              Core.Row.full ++ d.late, x ∈ d.reach := by
            intro x hx
            rcases List.mem_append.1 hx with hx | hx
            · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
              exact Core.Den.rows_reach (List.mem_filter.1 hr).1
            · exact Core.Den.mem_reach.2 (.inr (.inl hx))
          simp only [hy, Core.Den.settle, ↓reduceIte] at hc
          rcases Core.Den.mem_reach.1 hc with ⟨r, hr, rfl⟩ | hc | hc
          · exact Core.Den.rows_reach (List.mem_filter.1 hr).1
          · exact he _ (((ch.here.part 0).sub _).subset hc)
          · rcases List.mem_append.1 hc with hc | hc
            · exact he _ hc
            · exact Core.Den.mem_reach.2 (.inr (.inr hc))
        · simp only [hy, Core.Den.settle, ↓reduceIte]
          exact hm c hc
    · exact (hp r hr).1.1 (Core.errsOn_nil.1 he.2 _ (((h (ch.kid 0)).reach _).2 ⟨r, hr, rfl⟩) _ List.mem_cons_self)

/-- A select list above a source. -/
theorem Reads.project (h : Reads (inner.den w db (ch.kid 0) (st.at 0) []) T U) (hU : ∀ r ∈ U, r.HasSchema s) {es : List Expr}
    (hes : Expr.typesOf Registry.core s es = some os) :
    ((∀ r ∈ U, ∀ e ∈ es, (ev e r).errs = []) → Reads ((Core.Rel.project (toExprs es) inner).den w db ch st [])
      (T.map fun r => es.map fun e => ofValue (ev e r).val) (U.map fun r => es.map fun e => ofValue (ev e r).val)) ∧
    (((Core.Rel.project (toExprs es) inner).den w db ch st []).errs = [] → ∀ r ∈ U, ∀ e ∈ es, (ev e r).errs = []) := by
  simp only [Core.Rel.den, Core.Den.project, Core.Den.settle_errs, List.append_eq_nil_iff]
  have hev : ∀ (r : Row) (e : Expr), (toExpr e).eval w.env [] (toRow r).full = ev e r := fun r e => toExpr_env _ _ e
  refine ⟨fun hall => ?_, fun he r hr e hm => ?_⟩
  · generalize inner.den w db (ch.kid 0) (st.at 0) [] = d at *
    have he : Core.errsOn (Core.exprsOf w.env [] (toExprs es)) d.reach = [] := by
      refine Core.errsOn_nil.2 fun c hc f hf => ?_
      obtain ⟨r, hr, rfl⟩ := (h.reach c).1 hc
      simp only [Core.exprsOf, toExprs_eq, List.map_map, List.mem_map] at hf
      obtain ⟨e, hm, rfl⟩ := hf
      exact (congrArg Core.EDen.errs (hev r e)).trans (hall r hr e hm)
    have hy : d.ready (Core.exprsOf w.env [] (toExprs es)) = true := Core.Den.ready_of (fun _ => h.ok) (Core.exprsOf_good w.env [] (toExprs es)) h.errs he
    have hrow : ∀ r ∈ U, Core.rowOf (Core.exprsOf w.env [] (toExprs es)) (toRow r) =
        toRow (es.map fun e => ofValue (ev e r).val) := by
      intro r hr
      have := (select_value (c := ctx₀) (hU r hr) hes (hall r hr)).2.2
      simp only [Core.rowOf, Core.exprsOf, toExprs_eq, List.map_map]
      refine (List.map_congr_left fun e hm => ?_).trans (List.map_map (g := toValue) (l := es)).symm
      exact (congrArg Core.EDen.val (hev r e)).trans (this e hm).symm
    have hcell : ∀ r ∈ U, Core.cellsOf (Core.exprsOf w.env [] (toExprs es)) (toRow r).full =
        (toRow (es.map fun e => ofValue (ev e r).val)).full := by
      intro r hr
      rw [← hrow r hr]
      refine Core.Den.cellsOf_full (List.all_eq_true.2 fun f hf => ?_)
      exact Core.exprsOf_good w.env [] _ f hf _ (Core.errsOn_nil.1 he _ ((h.reach _).2 ⟨r, hr, rfl⟩) f hf)
    simp only [hy, Core.Den.settle, ↓reduceIte]
    refine ⟨h.ok, List.append_eq_nil_iff.2 ⟨h.errs, he⟩, (h.rows.map _).trans (.of_eq ?_), fun c => ?_⟩
    · simp only [toTable, List.map_map]
      refine List.map_congr_left fun r hr => ?_
      obtain ⟨r', hr', he'⟩ := (h.reach _).1 (Core.Den.rows_reach (h.rows.mem_iff.2 (List.mem_map_of_mem hr)))
      rw [← toRow_inj (full_inj he')]
      exact hrow r' hr'
    · have : c ∈ Core.Den.reach ⟨d.rows.map (Core.rowOf (Core.exprsOf w.env [] (toExprs es))), d.ok,
          d.errs ++ Core.errsOn (Core.exprsOf w.env [] (toExprs es)) d.reach,
          d.late.map (Core.cellsOf (Core.exprsOf w.env [] (toExprs es))),
          d.lone.map (Core.cellsOf (Core.exprsOf w.env [] (toExprs es)))⟩ ↔
          ∃ c' ∈ d.reach, Core.cellsOf (Core.exprsOf w.env [] (toExprs es)) c' = c := by
        have hro : ∀ r ∈ d.rows, (Core.rowOf (Core.exprsOf w.env [] (toExprs es)) r).full =
            Core.cellsOf (Core.exprsOf w.env [] (toExprs es)) r.full := fun r hr =>
          (Core.Den.cellsOf_full (List.all_eq_true.1 (Bool.and_eq_true_iff.1 hy).2 r hr)).symm
        simp only [Core.Den.reach, List.mem_append, List.mem_map, or_and_right, exists_or]
        refine or_congr (or_congr ?_ .rfl) .rfl
        constructor
        · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨_, ⟨r, hr, rfl⟩, (hro r hr).symm⟩
        · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨_, ⟨r, hr, rfl⟩, hro r hr⟩
      rw [this]
      constructor
      · rintro ⟨c', hc, rfl⟩
        obtain ⟨r, hr, rfl⟩ := (h.reach _).1 hc
        exact ⟨_, List.mem_map_of_mem hr, (hcell r hr).symm⟩
      · rintro ⟨_, hr, rfl⟩
        obtain ⟨r, hm, rfl⟩ := List.mem_map.1 hr
        exact ⟨_, (h.reach _).2 ⟨r, hm, rfl⟩, hcell r hm⟩
  · have := Core.errsOn_nil.1 he.2 _ ((h.reach _).2 ⟨r, hr, rfl⟩) (fun c => (toExpr e).eval w.env [] c)
      (by simp only [Core.exprsOf, toExprs_eq, List.map_map, List.mem_map]; exact ⟨e, hm, rfl⟩)
    exact (congrArg Core.EDen.errs (hev r e)).symm.trans this

/-- 意味: `SELECT … FROM inner WHERE …`。 -/
def relOf (q : Query) (inner : Core.Rel) : Core.Rel := .project (toExprs q.select) (.filter (toExpr q.filter) inner)

/-- 意味: 1 表モデルのクエリを、新しい中核の問い合わせで書いたもの。 -/
def toRel (q : Query) : Core.Rel := relOf q (.scan q.source)

/-- **One query over a source.** If no expression can fail on any row the source reads, with or
without its filters, the core gives the table of the one-table model; otherwise it reports a
possible error, whatever the engine chooses. -/
theorem Reads.query {plan : Core.Rel} (hplan : ∀ cs, plan.push cs = .where cs (plan.push []))
    (h : ∀ ch st, Reads ((plan.push []).den w db ch st []) T U) (hU : ∀ r ∈ U, r.HasSchema s) (hq : Typed q s os)
    (ch : Core.Choice) (st : Core.Site) :
    ((∀ r ∈ U, Fine q r) → Reads (((relOf q plan).push []).den w db ch st []) (result q T) (U.map (out q))) ∧
    ((((relOf q plan).push []).den w db ch st []).errs = [] → ∀ r ∈ U, Fine q r) := by
  have he : (relOf q plan).push [] = .project (toExprs q.select) (.where (toExpr q.filter).conjs (plan.push [])) := by
    simp only [relOf, Core.Rel.push, List.append_nil, hplan (toExpr q.filter).conjs]; rfl
  rw [he]
  have hw := Reads.where (fun ch => h ch (st.at 0)) hU hq.filter (ch.kid 0)
  constructor
  · intro hf
    exact (Reads.project (hw.1 fun r hr => (hf r hr).1) hU hq.select).1 fun r hr => (hf r hr).2
  · intro he
    have h1 : ((Core.Rel.where (toExpr q.filter).conjs (plan.push [])).den w db (ch.kid 0) (st.at 0) []).errs = [] := by
      simp only [Core.Rel.den, Core.Den.project, Core.Den.settle_errs, List.append_eq_nil_iff] at he
      exact he.1
    have h2 := hw.2 h1
    have h3 := (Reads.project (hw.1 h2) hU hq.select).2 he
    exact fun r hr => ⟨h2 r hr, h3 r hr⟩

end

end Flowtract.GoogleSql.Bridge
