import Flowtract.GoogleSql.Tree.SimExpr

/-!
# Flowtract.GoogleSql.Tree.Over — one value over the rows of a subquery

`x IN (SELECT …)` and `ARRAY(SELECT …)` become one aggregation over the rows of the subquery and an
expression on what it gives (`over`). What such a plan gives where it is read as written, and that
it meets no error only if its parts meet none.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Source Value Table Each Shuffle AggCall Rel)

variable {w : World} {db : Source} {node : String} {o : Row}

abbrev argRows (w : World) (o : Row) (a : AggCall) (u : Table) : List Row := u.map (Core.rowOf (Core.exprsOf w.env o.full a.args))

theorem over_doc {e : Core.Expr} {aggs : List AggCall} {q : Rel} {u : Table} {vs : List Value} (h : q.Doc w db node o u)
    (hv : Each (fun (a : AggCall) v => a.fn.Gives w node (argRows w o a u) v) aggs vs) :
    (over e aggs q).Doc w db node o [[valOf w.env o vs e]] :=
  ⟨[vs], ⟨u, h, [vs], ⟨⟨vs, rfl, hv⟩, trivial⟩, .refl _⟩, .refl _⟩

theorem over_clean {e : Core.Expr} {aggs : List AggCall} {q : Rel} (h : (over e aggs q).DocClean w db node o) :
    q.DocClean w db node o ∧ ∀ u, q.Doc w db node o u →
      (∀ a ∈ aggs, ∀ r ∈ u, ∀ e ∈ a.args, Fine w.env o r e) ∧
      (∀ a ∈ aggs, ∀ (s : Site) (sh : Shuffle Row), s.node = node → (a.fn.run w s sh (argRows w o a u)).errs = []) ∧
      ∀ vs, Each (fun (a : AggCall) v => a.fn.Gives w node (argRows w o a u) v) aggs vs → Fine w.env o vs e := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun u hu => ⟨fun a ha r hr e he => (h2 u hu).1 r hr e (List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨a, ha, he⟩))),
    fun a ha s sh hs => (h2 u hu).2 ([], u) (.head _) a ha s sh hs, fun vs hv => ?_⟩⟩
  exact h3 [vs] ⟨u, hu, [vs], ⟨⟨vs, rfl, hv⟩, trivial⟩, .refl _⟩ vs (.head _) e (.head _)

/-! ## The largest of some BOOL values -/

/-- 意味: BOOL の値の並びの最大値は、BOOL か NULL であり、TRUE になるのは、TRUE が 1 つでもあるとき、かつそのときに限る。 -/
theorem max_bools {vs : List Value} (h : ∀ v ∈ vs, v.isBoolish = true) :
    (Core.extreme (fun a b => b.le a) vs).isBoolish = true ∧
      ((Core.extreme (fun a b => b.le a) vs).isTrue = true ↔ some (.bool true) ∈ vs) := by
  have hp := Core.sortBy_perm (fun a b : Value => b.le a) (Core.nonNull vs)
  have hs := Core.sortBy_sorted (le := fun a b : Value => b.le a) (fun _ => True) (fun a b => Core.Value.le_total b a)
    (fun a b c _ _ _ h1 h2 => Core.Value.le_trans h2 h1) (l := Core.nonNull vs) fun _ _ => trivial
  have hm : ∀ v, v ∈ Core.sortBy (fun a b : Value => b.le a) (Core.nonNull vs) ↔ v ∈ vs ∧ v.isSome = true := fun v => by
    rw [hp.mem_iff]; simp [Core.nonNull]
  unfold Core.extreme
  generalize Core.sortBy (fun a b : Value => b.le a) (Core.nonNull vs) = l at hs hm
  cases l with
  | nil => exact ⟨rfl, ⟨fun h => by simp [Core.Value.isTrue] at h, fun h => absurd ((hm _).2 ⟨h, rfl⟩) (by simp)⟩⟩
  | cons a l =>
    have ha := (hm a).1 (.head _)
    refine ⟨h a ha.1, fun ht => Core.Value.isTrue_iff.1 ht ▸ ha.1, fun ht => ?_⟩
    rcases List.mem_cons.1 ((hm _).2 ⟨ht, rfl⟩) with rfl | hl
    · rfl
    · have h1 := (List.pairwise_cons.1 hs).1 _ hl
      rcases Core.boolish_cases (h a ha.1) true with rfl | rfl | rfl
      · simp at ha
      · rfl
      · exact absurd h1 (by decide)

/-! ## `x IN (SELECT …)` -/

/-- The value of a comparison that meets no error. -/
def eqV (v u : Value) : Value := (do Core.eqD (← v) (← u) : Option Bool).map .bool

theorem eqV_boolish (v u : Value) : (eqV v u).isBoolish = true := by
  unfold eqV; cases (do Core.eqD (← v) (← u) : Option Bool) <;> rfl

theorem inEq_val {n : Nat} {v x : Value} (hn : o[n]? = some v) (h : ((inEq n).eval w.env o.full (Row.full [x])).ok = true) :
    valOf w.env o [x] (inEq n) = eqV v x := by
  have h1 : (inEq n).eval w.env o.full (Row.full [x]) = Core.EDen.call (Core.cmp Core.eqD) [.pure v, .pure x] := by
    have h1 : Core.cellAt (Core.Row.full [x]) 0 = .pure x := Core.cellAt_full rfl
    simp only [inEq, Core.Expr.eval, Core.Expr.evalList, Core.cellAt_full hn, h1]; rfl
  unfold valOf
  rw [h1] at h ⊢
  match v, x with
  | none, none | none, some _ | some _, none => rfl
  | some a, some b =>
    simp only [eqV, Option.bind_eq_bind, Option.bind_some]
    cases e : Core.eqD a b <;> simp [Core.EDen.call, Core.EDen.ofRes, Core.EDen.pure, Core.cmp, Core.strict2, e] at h ⊢

theorem isNull_val {env : Core.Env} {d : Core.EDen} (h : d.ok = true) :
    (Core.EDen.call (Core.Fn.isNull.app env) [d]).val = some (.bool d.val.isNone) := by
  obtain ⟨v, ok, errs⟩ := d
  cases h; cases v <;> rfl

theorem inPick_val {m1 m2 : Value} (h1 : m1.isBoolish = true) (h2 : m2.isBoolish = true) :
    (inPick.eval w.env o.full (Row.full [m1, m2])).ok = true ∧
      valOf w.env o [m1, m2] inPick = if m1.isTrue then some (.bool true) else if m2.isTrue then none else some (.bool false) := by
  rcases Core.boolish_cases h1 true with rfl | rfl | rfl <;> rcases Core.boolish_cases h2 true with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- **The value of `x IN (SELECT …)`**, from the two largest values. -/
theorem inSub_val {n : Nat} {v m1 m2 : Value} {us : List Value} (hn : o[n]? = some v)
    (hok : ∀ x ∈ us, ((inEq n).eval w.env o.full (Row.full [x])).ok = true)
    (h1 : Core.AggFn.max.Gives w node (argRows w o ⟨.max, [inEq n]⟩ (us.map fun x => [x])) m1)
    (h2 : Core.AggFn.max.Gives w node (argRows w o ⟨.max, [.call .isNull [inEq n]]⟩ (us.map fun x => [x])) m2) :
    ((inPick).eval w.env o.full (Row.full [m1, m2])).ok = true ∧ valOf w.env o [m1, m2] inPick = inValue v us := by
  have hmax : ∀ {e : Core.Expr} {m : Value} (f : Value → Value), (∀ x ∈ us, valOf w.env o [x] e = f x) → (∀ x, (f x).isBoolish = true) →
      Core.AggFn.max.Gives w node (argRows w o ⟨.max, [e]⟩ (us.map fun x => [x])) m → m.isBoolish = true ∧ (m.isTrue = true ↔ ∃ x ∈ us, f x = some (.bool true)) := by
    rintro e m f hf hb ⟨s, sh, -, rfl⟩
    have hrows : argRows w o ⟨.max, [e]⟩ (us.map fun x => [x]) = us.map fun x => [f x] := by
      simp only [argRows, List.map_map]
      exact List.map_congr_left fun x hx => by simp only [Function.comp, Core.rowOf, Core.exprsOf, List.map_cons, List.map_nil]; exact congrArg (fun y => [y]) (hf x hx)
    have hm : ∀ y, y ∈ Core.firstCol (sh.run (us.map fun x => [f x])) ↔ ∃ x ∈ us, f x = y := fun y => by
      rw [Core.firstCol, List.mem_map]
      constructor
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((sh.perm _).mem_iff.1 hr)
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨[f x], (sh.perm _).mem_iff.2 (List.mem_map.2 ⟨x, hx, rfl⟩), rfl⟩
    rw [hrows]
    obtain ⟨h3, h4⟩ := max_bools (vs := Core.firstCol (sh.run (us.map fun x => [f x]))) fun y hy => by
      obtain ⟨x, _, rfl⟩ := (hm y).1 hy; exact hb x
    exact ⟨h3, h4.trans (hm _)⟩
  obtain ⟨a1, a2⟩ := hmax (eqV v) (fun x hx => inEq_val hn (hok x hx)) (eqV_boolish v) h1
  obtain ⟨b1, b2⟩ := hmax (fun x => some (.bool (eqV v x).isNone)) (fun x hx => by
    have h3 := hok x hx
    have h4 := inEq_val hn h3
    unfold valOf at h4 ⊢
    rw [Core.Expr.eval, Core.Expr.evalList_eq, ← h4]; exact isNull_val h3) (fun _ => rfl) h2
  have hv : ∀ x, (eqV v x = some (.bool true) ↔ (do Core.eqD (← v) (← x) : Option Bool) = some true) ∧
      ((eqV v x).isNone = true ↔ (do Core.eqD (← v) (← x) : Option Bool) = none) := fun x => by
    unfold eqV; cases (do Core.eqD (← v) (← x) : Option Bool) <;> simp
  have h5 : m1.isTrue = us.any fun x => (do Core.eqD (← v) (← x) : Option Bool) == some true := by
    rw [Bool.eq_iff_iff, a2, List.any_eq_true]; simp only [(hv _).1, beq_iff_eq]
  have h6 : m2.isTrue = us.any fun x => (do Core.eqD (← v) (← x) : Option Bool) == none := by
    rw [Bool.eq_iff_iff, b2, List.any_eq_true]; simp only [Option.some.injEq, Core.Datum.bool.injEq, (hv _).2, beq_iff_eq]
  obtain ⟨c1, c2⟩ := inPick_val (w := w) (o := o) a1 b1
  refine ⟨c1, c2.trans ?_⟩
  unfold inValue
  rw [h5, h6]

/-! ## `ARRAY(SELECT …)` -/

theorem arrArgs {vs : List Value} : argRows w o ⟨.arrayAgg, [.col 0]⟩ (vs.map fun x => [x]) = vs.map fun x => [x] := by
  simp only [argRows, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  have h : valOf w.env o [x] (.col 0) = x := by simp only [valOf, Core.Expr.eval]; rw [Core.cellAt_full (r := [x]) (i := 0) rfl]; rfl
  simp only [Function.comp, Core.rowOf, Core.exprsOf, List.map_cons, List.map_nil]
  exact congrArg (fun y => [y]) h

theorem arrPick {t : Core.SqlType} {m : Value} :
    ((Core.Expr.ifNull (.col 0) (.lit t (some (.arr [])))).eval w.env o.full (Row.full [m])).ok = true ∧
      valOf w.env o [m] (.ifNull (.col 0) (.lit t (some (.arr [])))) = if m = none then some (.arr []) else m := by
  have h : Core.cellAt (Core.Row.full [m]) 0 = .pure m := Core.cellAt_full rfl
  simp only [valOf, Core.Expr.eval, h]
  cases m <;> exact ⟨rfl, rfl⟩

theorem firstCol_ones (vs : List Value) : Core.firstCol (vs.map fun x => [x]) = vs := by
  simp [Core.firstCol, Function.comp_def]

/-- The array of all rows in the order of `sh`, or NULL if there is no row. -/
theorem arrayAgg_val {rows : List Row} {s : Site} {sh : Shuffle Row} (h : (Core.AggFn.arrayAgg.run w s sh rows).ok = true) :
    (Core.AggFn.arrayAgg.run w s sh rows).val = if rows.isEmpty then none else some (.arr (Core.firstCol (sh.run rows))) := by
  simp only [Core.AggFn.run] at h ⊢
  split
  · rfl
  · rename_i hr
    simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hi; rw [ite_eq_left hi]; rfl
    · cases h

/-! ## What the tree permits, the plan gives -/

section
variable {M : Meaning} {x : Ctx} {to : Asn} {ρo : Row} {cur : Slots}

/-- The rows of a subquery with one column, as the plan has them. -/
theorem one_column {P : Plan} {l : List Asn} {t : Core.Table} {s : Scan} {vs : List Value} (hl : P.cols.length = 1) (hcols : P.cols = s.head.cols)
    (h : Each (Reads (slots P.cols)) l t) (hv : l.mapM (Asn.vals · s.head.ids) = some (vs.map fun v => [v])) : t = vs.map fun v => [v] := by
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 hl
  have h1 := mapM_some.1 hv
  rw [hc] at h
  simp only [Head.ids, ← hcols, hc] at h1
  clear hv
  induction l generalizing t vs with
  | nil =>
    match vs, t, h1, h with
    | [], [], _, _ => rfl
  | cons a l ih =>
    match vs, t, h, h1 with
    | v :: vs, ρ :: t, h, h1 =>
      rw [ih h.2 h1.2, List.map_cons]
      have h2 := mapM_some.1 h1.1
      simp only [List.map_cons, List.map_nil, Each, and_true] at h2
      have h3 := h.1.2 0 c rfl
      rw [h2] at h3
      match ρ, h.1.1, h3 with
      | [v'], _, h3 => cases h3; rfl

theorem esim_in {t : Ty} {kind : String} (hk : kind = "IN") {ps : List (Col × Bool)} {a : Expr} {e : Core.Expr} {s : Scan} {cols : List (Col × Nat)} {types : List Core.SqlType} {P : Plan}
    {hs outs : List Hoist} (ha : ESim M x to w db node ρo cur a e hs) (hl : P.cols.length = 1) (hcols : P.cols = s.head.cols)
    (hc : Handing to ρo cur (cur.length + hs.length + 1) ps cols outs)
    (h : SSim M x w db node ⟨cols, types⟩ s P) :
    ESim M x to w db node ρo cur (.subquery t kind ps (some a) s) (.col (cur.length + (hs ++ .value e :: outs).length))
      (hs ++ .value e :: outs ++ [.sub .scalar (inSub (cur.length + hs.length) P.rel)]) := by
  intro ρ hcl r res hr hv
  -- the rows below, after what the operand needs has given `ρ1`
  have rest : ∀ ρ1, Hoists w db node ρo hs ρ ρ1 → ∃ ρ2, Hoists w db node ρo (hs ++ .value e :: outs) ρ ρ2 ∧ Fine w.env ρo ρ1 e ∧
      ρ2[cur.length + hs.length]? = some (valOf w.env ρo ρ1 e) ∧ Hands to r ρ2 ps cols ∧ (inSub (cur.length + hs.length) P.rel).DocClean w db node ρ2 := fun ρ1 h1 => by
    obtain ⟨hf, h2⟩ := hcl.left.right h1
    obtain ⟨ρ2, h3⟩ := HClean.exists (h2 _ rfl)
    have h4 : Hoists w db node ρo (hs ++ .value e :: outs) ρ ρ2 := h1.append ⟨_, rfl, h3⟩
    obtain ⟨⟨h5, -⟩, -⟩ := hcl.right h4
    obtain ⟨ext, rfl, hx⟩ := h1.ext
    obtain ⟨more, e2, -⟩ := h3.ext
    refine ⟨ρ2, h4, hf, ?_, hc.sim (ext := ext ++ [valOf w.env ρo (ρ ++ ext) e]) hr (by simp [hr.1, hx]; omega) (by rw [← List.append_assoc]; exact h3), h5⟩
    rw [e2, List.append_assoc, List.getElem?_append_right (by simp [hr.1, hx]), List.length_append, hr.1, hx, Nat.sub_self]; rfl
  cases hv with
  | «in» h4 hp h5 h6 =>
    rename_i p l v vs
    obtain ⟨ρ1, e0, h7⟩ := ha ρ hcl.left.left r _ hr h4
    obtain ⟨ρ2, hh, hf, hn, hands, h1⟩ := rest ρ1 e0
    obtain ⟨h2, h3⟩ := over_clean h1
    have h8 := h7 [] (by simpa using hf)
    rw [List.append_nil] at h8
    cases h8
    obtain ⟨l', t', e1, h9, h10, -⟩ := h _ _ _ (hands.sees hp) h2 h5
    cases e1
    obtain rfl := one_column hl hcols h10 h6
    obtain ⟨h11, -, -⟩ := h3 _ h9
    have hg : ∀ a : AggCall, ∃ v, a.fn.Gives w node (argRows w ρ2 a (vs.map fun v => [v])) v := fun a => ⟨_, ⟨node, []⟩, default, rfl, rfl⟩
    obtain ⟨m1, h12⟩ := hg ⟨.max, [inEq (cur.length + hs.length)]⟩
    obtain ⟨m2, h13⟩ := hg ⟨.max, [.call .isNull [inEq (cur.length + hs.length)]]⟩
    have h14 := (inSub_val hn (fun x hx => Core.Expr.eval_good _ _ _ _ (h11 _ (.head _) [x] (List.mem_map.2 ⟨x, hx, rfl⟩) _ (.head _))) h12 h13).2
    have h15 := over_doc (e := inPick) h9 (aggs := [⟨.max, [inEq (cur.length + hs.length)]⟩, ⟨.max, [.call .isNull [inEq (cur.length + hs.length)]]⟩]) (vs := [m1, m2]) ⟨h12, h13, trivial⟩
    rw [h14] at h15
    exact ⟨_, hh.append ⟨_, ⟨_, h15, rfl⟩, rfl⟩, fun tail => has_val fun _ => val_last hr.1 hh _ tail⟩
  | inErr h4 | inNone h4 =>
    obtain ⟨ρ1, e0, h7⟩ := ha ρ hcl.left.left r _ hr h4
    obtain ⟨_, _, hf, _⟩ := rest ρ1 e0
    cases h7 [] (by simpa using hf)
  | subErr hp h5 =>
    obtain ⟨ρ1, e0⟩ := HClean.exists hcl.left.left
    obtain ⟨ρ2, _, _, _, hands, h1⟩ := rest ρ1 e0
    obtain ⟨h2, -⟩ := over_clean h1
    obtain ⟨l, t', h6, _⟩ := h _ _ _ (hands.sees hp) h2 h5
    cases h6

theorem esim_array {t : Ty} {kind : String} (hk : kind = "ARRAY") {ty : Core.SqlType} {ps : List (Col × Bool)} {s : Scan} {cols : List (Col × Nat)} {types : List Core.SqlType} {P : Plan}
    (hl : P.cols.length = 1) (hcols : P.cols = s.head.cols)
    {outs : List Hoist} (hc : Handing to ρo cur cur.length ps cols outs)
    (h : SSim M x w db node ⟨cols, types⟩ s P) :
    ESim M x to w db node ρo cur (.subquery t kind ps none s) (.col (cur.length + outs.length)) (outs ++ [.sub .scalar (arraySub ty P.rel)]) := by
  intro ρ hcl r res hr hv
  obtain ⟨ρ1, h0⟩ := HClean.exists hcl.left
  obtain ⟨⟨h1, -⟩, -⟩ := hcl.right h0
  have hands := hc.sim (ext := []) hr (by simpa using hr.1) (by simpa using h0)
  obtain ⟨h2, h3⟩ := over_clean h1
  cases hv with
  | array hp h5 h6 =>
    rename_i p l vs
    obtain ⟨l', t', e1, h9, h10, -⟩ := h _ _ _ (hands.sees hp) h2 h5
    cases e1
    obtain rfl := one_column hl hcols h10 h6
    obtain ⟨-, h11, -⟩ := h3 _ h9
    have h12 := Core.AggFn.run_good w ⟨node, []⟩ default _ _ (h11 _ (.head _) ⟨node, []⟩ default rfl)
    have h13 := arrayAgg_val h12
    have h15 := over_doc (e := .ifNull (.col 0) (.lit ty (some (.arr [])))) h9 (aggs := [⟨.arrayAgg, [.col 0]⟩]) (vs := [_]) ⟨⟨⟨node, []⟩, default, rfl, rfl⟩, trivial⟩
    rw [arrPick.2, h13, arrArgs, show ∀ l : List Row, (default : Shuffle Row).run l = l from fun _ => rfl, firstCol_ones] at h15
    have h16 : (arraySub ty P.rel).Doc w db node ρ1 [[some (.arr vs)]] := by
      cases vs <;> exact h15
    exact ⟨_, h0.append ⟨_, ⟨_, h16, rfl⟩, rfl⟩, fun tail => has_val fun _ => val_last hr.1 h0 (some (.arr vs)) tail⟩
  | arrayMany hp h5 h6 =>
    obtain ⟨l', t', e1, h9, h10, -⟩ := h _ _ _ (hands.sees hp) h2 h5
    cases e1
    obtain ⟨-, h11, -⟩ := h3 _ h9
    have h12 := Core.AggFn.run_good w ⟨node, []⟩ default _ _ (h11 _ (.head _) ⟨node, []⟩ default rfl)
    have h13 : ¬ Core.InInt64 (Core.firstCol (argRows w ρ1 ⟨.arrayAgg, [.col 0]⟩ t')).length := by
      simpa [Core.firstCol, argRows, ← Each.length h10] using h6
    simp only [Core.AggFn.run, show ∀ l : List Row, (default : Shuffle Row).run l = l from fun _ => rfl, h13, ↓reduceIte] at h12
    split at h12
    · rename_i h14
      exact absurd (by rw [List.isEmpty_iff.1 h14]; decide) h13
    · cases h12
  | subErr hp h5 =>
    obtain ⟨l, t', h6, _⟩ := h _ _ _ (hands.sees hp) h2 h5
    cases h6
  | _ => simp at hk
end

end Flowtract.GoogleSql.Tree
