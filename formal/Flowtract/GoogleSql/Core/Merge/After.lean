import Flowtract.GoogleSql.Core.Merge.Rows
import Flowtract.GoogleSql.Core.Exact

/-!
# Flowtract.GoogleSql.Core.Merge.After — the third query of a MERGE

It keeps the rows no clause applies to and adds the rows the clauses write. Its two scalar subqueries are there to let the
MERGE fail where a row of the table has several partners; `Alone` says that this is not so.
-/

namespace Flowtract.GoogleSql.Core.Merge

section
variable {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row} {env : Env} {out : Cells}

/-- 意味: 句の当てはまる組には、同じ行番号の組がほかに無いこと。 -/
def Alone (X : List (Option Int × Int × Row)) : Prop :=
  ∀ y ∈ X, y.2.1 ≠ 0 → ∀ k, y.1 = some k → (X.filter fun z => z.1 == some k).length ≤ 1

theorem Alone.perm {X Y : List (Option Int × Int × Row)} (h : Alone X) (p : Y.Perm X) : Alone Y :=
  fun y hy h0 k hk => (p.filter _).length_eq ▸ h y (p.mem_iff.1 hy) h0 k hk

/-! ## What the conditions of the subqueries say -/

theorem touch_true {i : Nat} {a : Option Int} {b : Int}
    (h : ((touchE i).eval env out (Row.full [a.map Datum.int, some (.int b)])).val.isTrue = true) :
    ∃ k, a = some k ∧ out[i]? = some (some (some (.int k))) ∧ b ≠ 0 := by
  cases ho : out[i]? with
  | none => cases a <;> simp [touchE, no, yes, num, Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, EDen.conn,
      EDen.is, EDen.ite, Value.isTrue, Value.isBoolish, ho] at h
  | some c => cases c with
    | none => cases a <;> simp [touchE, no, yes, num, Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, EDen.conn,
        EDen.is, EDen.ite, EDen.absent, Value.isTrue, Value.isBoolish, ho] at h
    | some v =>
      rcases a with _ | k
      · simp [touchE, no, yes, num, Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, EDen.conn,
          EDen.is, EDen.ite, Fn.app, cmp, strict2, Value.isTrue, Value.isBoolish, ho] at h
      · rcases v with _ | d
        · simp [touchE, no, yes, num, Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, EDen.conn,
            EDen.is, EDen.ite, Fn.app, cmp, strict2, Value.isTrue, Value.isBoolish, ho] at h
        · cases d <;> simp [touchE, no, yes, num, Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, EDen.conn,
            EDen.is, EDen.ite, Fn.app, cmp, eqD, strict2, Value.isTrue, Value.isBoolish, ho] at h
          rename_i j
          by_cases e : k = j
          · subst e
            by_cases e0 : b = 0
            · simp [e0] at h
            · exact ⟨k, rfl, rfl, e0⟩
          · simp [e] at h

theorem touch_full {i : Nat} {a : Option Int} {b k : Int} (ho : out[i]? = some (some (some (.int k)))) :
    ((touchE i).eval env out (Row.full [a.map Datum.int, some (.int b)])).val.isTrue = (a == some k && b != 0) := by
  rcases a with _ | j
  · simp [touchE, no, yes, num, Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, EDen.conn,
      EDen.is, EDen.ite, Fn.app, cmp, strict2, Value.isTrue, Value.isBoolish, ho]
  · by_cases e : j = k <;> by_cases e0 : b = 0 <;>
      simp [touchE, no, yes, num, Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, EDen.conn,
        EDen.is, EDen.ite, Fn.app, cmp, eqD, strict2, Value.isTrue, Value.isBoolish, ho, e, e0]

/-- The condition of the first subquery, for the outer cells of a pair, or for missing ones. -/
theorem partner_true {y : Option Int × Int × Row} {a : Option Int}
    (h : ((partnerE).eval env (line y).full (Row.full [a.map Datum.int])).val.isTrue = true) :
    ∃ k, a = some k ∧ y.1 = some k ∧ y.2.1 ≠ 0 := by
  obtain ⟨n, b, v⟩ := y
  by_cases e0 : b = 0
  · simp [partnerE, line, no, yes, num, Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, EDen.conn,
      EDen.is, EDen.ite, Fn.app, cmp, eqD, strict2, Value.isTrue, Value.isBoolish, e0] at h
  · rcases a with _ | k <;> rcases n with _ | j <;>
      simp [partnerE, line, no, yes, num, Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, EDen.conn,
        EDen.is, EDen.ite, Fn.app, cmp, eqD, strict2, Value.isTrue, Value.isBoolish, e0] at h
    by_cases e : k = j
    · exact ⟨k, rfl, by rw [e], e0⟩
    · simp [e] at h

theorem partner_absent {r : Cells} {n : Nat} : (partnerE.eval env (absent (n + 2)) r).val.isTrue = false := by
  simp [partnerE, Expr.eval, Expr.evalList, cellAt, absent, List.replicate_succ, EDen.call, EDen.ofRes, EDen.pure, EDen.conn,
    EDen.is, EDen.ite, EDen.absent, num, Value.isTrue, Value.isBoolish]

/-! ## The subqueries find at most one row -/

theorem first_two (y : Option Int × Int × Row) :
    rowOf (exprsOf env out [.col 0, .col 1]) (line y) = [y.1.map Datum.int, some (.int y.2.1)] := rfl

theorem touching_one {A : String} {X : List (Option Int × Int × Row)} (hA : db A = some (X.map line)) (hX : Alone X) (i : Nat) (out : Cells) :
    ((touching i A).den w db ch s out).rows.length ≤ 1 := by
  refine Nat.le_trans Rel.project_sub.length_le ?_
  rw [List.length_map]
  refine Nat.le_trans Rel.filter_sub.length_le ?_
  refine Nat.le_trans ((Rel.project_sub (w := w)).filter _).length_le ?_
  obtain ⟨Y, hY, e⟩ := perm_map_inv (Rel.scan_rows (w := w) (out := out) hA).symm X rfl
  rw [← e, List.map_map, List.filter_map, List.length_map]
  show (Y.filter fun y => ((touchE i).eval w.env out (Row.full [y.1.map Datum.int, some (.int y.2.1)])).val.isTrue).length ≤ 1
  cases hf : Y.filter fun y => ((touchE i).eval w.env out (Row.full [y.1.map Datum.int, some (.int y.2.1)])).val.isTrue with
  | nil => simp
  | cons y l =>
    rw [← hf]
    obtain ⟨hy, h1⟩ := List.mem_filter.1 (hf ▸ List.mem_cons_self : y ∈ Y.filter fun y =>
      ((touchE i).eval w.env out (Row.full [y.1.map Datum.int, some (.int y.2.1)])).val.isTrue)
    obtain ⟨k, h2, h3, h4⟩ := touch_true h1
    refine Nat.le_trans ?_ (hX.perm hY y hy h4 k h2)
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left fun z _ hz => ?_
    obtain ⟨j, h5, h6, -⟩ := touch_true hz
    rw [h3] at h6
    cases h6
    simp [h5]

theorem partners_one {A : String} {X : List (Option Int × Int × Row)} (hA : db A = some (X.map line)) (hX : Alone X)
    {y : Option Int × Int × Row} (hy : y ∈ X) : ((partners A).den w db ch s (line y).full).rows.length ≤ 1 := by
  refine Nat.le_trans Rel.filter_sub.length_le ?_
  refine Nat.le_trans ((Rel.project_sub (w := w)).filter _).length_le ?_
  obtain ⟨Y, hY, e⟩ := perm_map_inv (Rel.scan_rows (w := w) (out := (line y).full) hA).symm X rfl
  rw [← e, List.map_map, List.filter_map, List.length_map]
  show (Y.filter fun z => (partnerE.eval w.env (line y).full (Row.full [z.1.map Datum.int])).val.isTrue).length ≤ 1
  cases hf : Y.filter fun z => (partnerE.eval w.env (line y).full (Row.full [z.1.map Datum.int])).val.isTrue with
  | nil => simp
  | cons z l =>
    rw [← hf]
    have hz : z ∈ Y.filter fun z => (partnerE.eval w.env (line y).full (Row.full [z.1.map Datum.int])).val.isTrue := by
      rw [hf]; exact List.mem_cons_self
    obtain ⟨k, -, h2, h3⟩ := partner_true (List.mem_filter.1 hz).2
    refine Nat.le_trans ?_ (hX.perm hY y (hY.mem_iff.2 hy) h3 k h2)
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left fun u _ hu => ?_
    obtain ⟨j, h5, h6, -⟩ := partner_true hu
    rw [h2] at h6
    cases h6
    simp [h5]

theorem partners_absent {A : String} {n : Nat} : ((partners A).den w db ch s (absent (n + 2))).rows.length ≤ 1 := by
  refine Nat.le_trans Rel.filter_sub.length_le ?_
  rw [List.filter_eq_nil_iff.2 fun r _ => by rw [partner_absent]; simp]
  exact Nat.zero_le _

theorem writesE_static : ∀ ws : List Int, (writesE ws).static = true
  | [] => rfl
  | k :: ws => by
    have := writesE_static ws
    simp only [writesE, List.foldr_cons] at this ⊢
    simp only [Expr.static, Expr.staticAll, this]
    rfl

theorem cols_static {k : Nat} : (cols k).all (·.static) = true := by simp [cols, Expr.static]

/-- **The third query does not fail**, if every row of the table a clause applies to has one partner. -/
theorem after_risks {D : Decls} {x : Shape} {O A : String} {X : List (Option Int × Int × Row)} (hA : db A = some (X.map line)) (hX : Alone X) :
    (x.afterPlan O A).Risks D w db ch s (Row.full []) := by
  have t1 : ∀ i ch s c, (touching i A).Risks D w db ch s c := fun i ch s c => Rel.total_risks _ rfl ch s c
  have t2 : ∀ ch s c, (partners A).Risks D w db ch s c := fun ch s c => Rel.total_risks _ rfl ch s c
  refine ⟨⟨⟨⟨⟨trivial, t1 _ _ _ _, nofun, fun i c _ => ⟨t1 _ _ _ _, nofun⟩⟩, exprsSafe_static cols_static⟩, exprsSafe_static rfl⟩,
    exprsSafe_static cols_static⟩, ⟨⟨⟨⟨⟨⟨trivial, t2 _ _ _, fun _ _ _ _ => partners_absent, fun i c hc => ⟨t2 _ _ _, fun _ _ _ => ?_⟩⟩,
    exprsSafe_static ?_⟩, t1 _ _ _ _, fun _ _ _ _ => touching_one hA hX _ _, fun i c _ => ⟨t1 _ _ _ _, fun _ _ _ => touching_one hA hX _ _⟩⟩,
    exprsSafe_static ?_⟩, exprsSafe_static ?_⟩, exprsSafe_static ?_⟩⟩
  · obtain ⟨r, hr, rfl⟩ := Rel.scan_reach hA hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
    exact partners_one hA hX hy
  · simp only [List.all_append, cols_static, Bool.true_and]; rfl
  · simp only [List.all_append, cols_static, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, Expr.static, writesE_static]; rfl
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Expr.static, Expr.staticAll, writesE_static]
  · simp [Expr.static]

/-! ## The rows -/

theorem touching_val {i : Nat} {A : String} {X : List (Option Int × Int × Row)} {k : Int} (hA : db A = some (X.map line))
    (ho : o[i]? = some (some (.int k))) (h : (Den.subVal .exists ((touching i A).den w db ch s o.full)).errs = []) :
    (Den.subVal .exists ((touching i A).den w db ch s o.full)).val = some (.bool (X.any fun z => z.1 == some k && z.2.1 != 0)) := by
  have he : ((touching i A).den w db ch s o.full).errs = [] := by
    unfold Den.subVal at h; split at h <;> exact h
  have hok := Rel.den_good w db (touching i A) ch s o he
  simp only [Den.subVal, hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨h1, r1⟩ := Rel.project_rows he
  obtain ⟨h2, r2⟩ := Rel.filter_rows h1
  obtain ⟨-, r3⟩ := Rel.project_rows h2
  obtain ⟨Y, hY, e⟩ := perm_map_inv (Rel.scan_rows (w := w) (out := o.full) hA).symm X rfl
  rw [show ((touching i A).den w db ch s o.full).rows = _ from r1, r2, r3, ← e, List.isEmpty_map, List.map_map, List.filter_map, List.isEmpty_map]
  rw [List.filter_congr (q := fun z => z.1 == some k && z.2.1 != 0) fun z _ =>
    touch_full (a := z.1) (b := z.2.1) (by simp [Row.full, List.getElem?_map, ho])]
  congr 2
  rw [← hY.any_eq, Bool.eq_iff_iff]
  simp

theorem writes_val : ∀ (ws : List Int) {y : Option Int × Int × Row} {l : Row},
    (writesE ws).eval env out (Row.full (line y ++ l)) = ⟨some (.bool (ws.contains y.2.1)), true, []⟩
  | [], _, _ => rfl
  | k :: ws, y, l => by
    have := writes_val ws (y := y) (l := l)
    simp only [writesE, List.foldr_cons] at this ⊢
    rw [Expr.eval, this]
    by_cases e : y.2.1 = k <;>
      simp [yes, num, line, Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, EDen.ite, Fn.app, cmp, eqD, strict2,
        Value.isTrue, Value.isBoolish, e]

/-- 意味: 組の行の後ろに `k` 個の列を足したもの。足した列の値は問わない。 -/
def Behind (rows : List Row) (X : List (Option Int × Int × Row)) (k : Nat) : Prop :=
  ∃ Z : List ((Option Int × Int × Row) × Row), Z.map (·.1) = X ∧ (∀ p ∈ Z, p.2.length = k) ∧ rows = Z.map fun p => line p.1 ++ p.2

theorem Behind.apply {kind : SubKind} {n k : Nat} {sub q : Rel} {X : List (Option Int × Int × Row)}
    (h : ((Rel.apply kind n sub q).den w db ch s o.full).errs = [])
    (hq : (q.den w db (ch.kid 0) (s.at 0) o.full).errs = [] → Behind (q.den w db (ch.kid 0) (s.at 0) o.full).rows X k) :
    Behind ((Rel.apply kind n sub q).den w db ch s o.full).rows X (k + 1) := by
  obtain ⟨h1, -, h2⟩ := Rel.apply_rows h
  obtain ⟨Z, rfl, hk, hr⟩ := hq h1
  rw [h2, hr, List.zipIdx_map, List.map_map]
  refine ⟨Z.zipIdx.map fun z => (z.1.1, z.1.2 ++ [(Den.subVal kind (sub.den w db (ch.kid (z.2 + 1 + 1)) ((s.at 1).at (z.2 + 1)) (Row.full (line z.1.1 ++ z.1.2)))).val]),
    ?_, ?_, ?_⟩
  · rw [List.map_map]
    exact zipIdx_map_fst' (·.1) Z
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
    have := hk z.1 (List.fst_mem_of_mem_zipIdx hz)
    simp [this]
  · rw [List.map_map]
    exact List.map_congr_left fun z _ => by simp [Prod.map]

theorem Behind.project {n k : Nat} {e : Expr} {q : Rel} {X : List (Option Int × Int × Row)} (wid : ∀ y ∈ X, y.2.2.length = n)
    (h : ((Rel.project (cols (n + 2 + k) ++ [e]) q).den w db ch s o.full).errs = [])
    (hq : (q.den w db (ch.kid 0) (s.at 0) o.full).errs = [] → Behind (q.den w db (ch.kid 0) (s.at 0) o.full).rows X (k + 1)) :
    Behind ((Rel.project (cols (n + 2 + k) ++ [e]) q).den w db ch s o.full).rows X (k + 1) := by
  obtain ⟨h1, h2⟩ := Rel.project_rows h
  obtain ⟨Z, rfl, hk, hr⟩ := hq h1
  rw [h2, hr, List.map_map]
  refine ⟨Z.map fun z => (z.1, z.2.take k ++ [(e.eval w.env o.full (Row.full (line z.1 ++ z.2))).val]), ?_, ?_, ?_⟩
  · rw [List.map_map]; rfl
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
    simp [hk z hz]
  · rw [List.map_map]
    refine List.map_congr_left fun z hz => ?_
    have h3 : (line z.1).length = n + 2 := by simp [line, wid z.1 (List.mem_map_of_mem hz)]
    simp only [Function.comp_def]
    rw [rowOf_cols_snoc (by simp [h3, hk z hz]), ← h3, List.take_length_add_append, List.append_assoc]

theorem written_rows {x : Shape} {A : String} {X : List (Option Int × Int × Row)} (hA : db A = some (X.map line))
    (wid : ∀ y ∈ X, y.2.2.length = x.n) (h : ((x.writtenPlan A).den w db ch s o.full).errs = []) :
    ((x.writtenPlan A).den w db ch s o.full).rows.Perm ((X.filter fun y => x.ws.contains y.2.1).map (·.2.2)) := by
  obtain ⟨h1, r1⟩ := Rel.project_rows h
  obtain ⟨h2, r2⟩ := Rel.filter_rows h1
  obtain ⟨Y, hY, e⟩ := perm_map_inv (Rel.scan_rows (w := w) (ch := (((((ch.kid 0).kid 0).kid 0).kid 0).kid 0).kid 0)
    (s := ((((((s.at 0).under (Expr.conn false [writesE x.ws]).drops).at 0).at 0).at 0).at 0)) (out := o.full) hA).symm X rfl
  have wid' : ∀ y ∈ Y, y.2.2.length = x.n := fun y hy => wid y (hY.mem_iff.1 hy)
  have hb := Behind.project (n := x.n) (k := 1) wid' h2 fun h3 => Behind.apply h3 fun h4 => Behind.project (n := x.n) (k := 0) wid' h4 fun h5 =>
    Behind.apply h5 fun _ => ⟨Y.map fun y => (y, []), by simp [Function.comp_def], by simp, by rw [← e]; simp [Function.comp_def]⟩
  obtain ⟨Z, hZ, hk, hr⟩ := hb
  rw [show ((x.writtenPlan A).den w db ch s o.full).rows = _ from r1, r2, hr, List.filter_map, List.map_map]
  refine .trans (.of_eq ?_) ((hY.filter _).map _)
  rw [← hZ, List.filter_map, List.map_map]
  rw [List.filter_congr (q := (fun y : Option Int × Int × Row => x.ws.contains y.2.1) ∘ (·.1)) fun z _ => by
    simp only [Function.comp_def, Expr.eval, Expr.evalList, writes_val]
    cases x.ws.contains z.1.2.1 <;> rfl]
  refine List.map_congr_left fun z hz => ?_
  have hn := wid' z.1 (hZ ▸ List.mem_map_of_mem (List.mem_filter.1 hz).1)
  simp only [Function.comp_def]
  refine List.ext_getElem (by simp [rowOf, exprsOf, hn]) fun i i1 i2 => ?_
  simp [rowOf, exprsOf, Expr.eval, cellAt, Row.full, line, List.getElem?_append, i2, EDen.pure]

theorem kept_rows {x : Shape} {O A : String} {L : List (Row × Int)} {X : List (Option Int × Int × Row)} (hO : db O = some (L.map numbered))
    (hA : db A = some (X.map line)) (wid : ∀ y ∈ L, y.1.length = x.n) (h : ((x.keptPlan O A).den w db ch s o.full).errs = []) :
    ((x.keptPlan O A).den w db ch s o.full).rows.Perm ((L.filter fun y => !X.any fun z => z.1 == some y.2 && z.2.1 != 0).map (·.1)) := by
  obtain ⟨h1, r1⟩ := Rel.project_rows h
  obtain ⟨h2, r2⟩ := Rel.filter_rows h1
  obtain ⟨h3, r3⟩ := Rel.project_rows h2
  obtain ⟨-, h4, r4⟩ := Rel.apply_rows h3
  have hp := Rel.scan_rows (w := w) (ch := ((((ch.kid 0).kid 0)).kid 0).kid 0) (s := (((s.at 0).under (Expr.conn false [(Expr.col (x.n + 1)).ite no yes]).drops).at 0).at 0) (out := o.full) hO
  obtain ⟨M, hM, e⟩ := perm_map_inv hp.symm L rfl
  have wid' : ∀ y ∈ M, y.1.length = x.n := fun y hy => wid y (hM.mem_iff.1 hy)
  rw [show ((x.keptPlan O A).den w db ch s o.full).rows = _ from r1, r2, r3, r4]
  rw [← e] at h4 ⊢
  rw [List.zipIdx_map] at h4 ⊢
  refine .trans (.of_eq ?_) ((hM.filter _).map _)
  have step : (M.zipIdx.map (Prod.map numbered id)).map (fun y => y.1 ++ [(Den.subVal .exists ((touching x.n A).den w db
      ((((ch.kid 0).kid 0).kid 0).kid (y.2 + 1 + 1)) (((((s.at 0).under (Expr.conn false [(Expr.col (x.n + 1)).ite no yes]).drops).at 0).at 1).at (y.2 + 1)) y.1.full)).val]) =
      M.map fun y => numbered y ++ [some (.bool (X.any fun z => z.1 == some y.2 && z.2.1 != 0))] := by
    rw [List.map_map]
    refine .trans (List.map_congr_left fun y hy => ?_)
      (zipIdx_map_fst' (fun y => numbered y ++ [some (.bool (X.any fun z => z.1 == some y.2 && z.2.1 != 0))]) M)
    have hw := wid' y.1 (List.fst_mem_of_mem_zipIdx hy)
    simp only [Function.comp_def, Prod.map, id]
    have h5 := h4 (numbered y.1, y.2) (List.mem_map_of_mem (f := Prod.map numbered id) hy)
    have h6 : (numbered y.1)[x.n]? = some (some (.int y.1.2)) := by simp [numbered, ← hw]
    rw [touching_val hA h6 h5]
  rw [step, List.map_map, List.filter_map, List.map_map]
  have full : ∀ y ∈ M, rowOf (exprsOf w.env o.full (cols (x.n + 2))) (numbered y ++ [some (.bool (X.any fun z => z.1 == some y.2 && z.2.1 != 0))]) =
      numbered y ++ [some (.bool (X.any fun z => z.1 == some y.2 && z.2.1 != 0))] := fun y hy =>
    rowOf_cols (by simp [numbered, wid' y hy])
  rw [List.filter_congr (q := fun y => !X.any fun z => z.1 == some y.2 && z.2.1 != 0) fun y hy => ?_]
  · refine List.map_congr_left fun y hy => ?_
    have hy := (List.mem_filter.1 hy).1
    simp only [Function.comp_def]
    rw [full y hy, rowOf_cols_take (by simp [numbered, wid' y hy])]
    simp [numbered, ← wid' y hy]
  · simp only [Function.comp_def]
    rw [full y hy]
    have hw := wid' y hy
    cases X.any fun z => z.1 == some y.2 && z.2.1 != 0 <;>
      simp [Expr.eval, Expr.evalList, cellAt, Row.full, numbered, hw, EDen.pure, EDen.ite, EDen.conn, EDen.is, yes, no,
        Value.isTrue, Value.isBoolish]

/-! ## The pairs of one row -/

theorem of_number {α : Type} {g : Row × Int → List α} : ∀ {L : List (Row × Int)}, (L.map (·.2)).Nodup → ∀ {x}, x ∈ L →
    ((L.flatMap fun y => (g y).map fun a => (some y.2, a)).filter fun z => z.1 == some x.2) = (g x).map fun a => (some x.2, a)
  | y :: L, hn, x, hx => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [List.flatMap_cons, List.filter_append]
    have none : ∀ (k : Int) (y : Row × Int), y.2 ≠ k → ((g y).map fun a => (some y.2, a)).filter (fun z => z.1 == some k) = [] := fun k y h =>
      List.filter_eq_nil_iff.2 fun z hz => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz; simp [h]
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [List.filter_eq_self.2 fun z hz => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz; simp,
        List.filter_eq_nil_iff.2 fun z hz => ?_, List.append_nil]
      obtain ⟨u, hu, hz⟩ := List.mem_flatMap.1 hz
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
      have : u.2 ≠ x.2 := fun e => hn.1 (e ▸ List.mem_map_of_mem hu)
      simp [this]
    · rw [none _ y fun e => hn.1 (e ▸ List.mem_map_of_mem hx), List.nil_append]
      exact of_number hn.2 hx

theorem lines_of {M : Rules} {L : List (Row × Int)} {src : Table} (hn : (L.map (·.2)).Nodup) {x : Row × Int} (hx : x ∈ L) :
    ((lines M L src).filter fun z => z.1 == some x.2) = (M.acts src x.1).map (some x.2, ·) := by
  unfold lines
  rw [List.filter_append, of_number (g := fun x => M.acts src x.1) hn hx,
    List.filter_eq_nil_iff.2 fun z hz => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz; simp, List.append_nil]

theorem lines_alone {M : Rules} {L : List (Row × Int)} {src : Table} (hn : (L.map (·.2)).Nodup) (one : M.Single (L.map (·.1)) src) :
    Alone (lines M L src) := by
  intro y hy h0 k hk
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    cases hk
    rw [lines_of hn hx, List.length_map]
    unfold Rules.acts at ha ⊢
    split at ha
    · rename_i h; simp [h]
    · rename_i h
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_map]
      rcases one x.1 (List.mem_map_of_mem hx) with h1 | h1
      · exact h1
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        exact absurd (h1 b (List.mem_filter.1 hb).1 (List.mem_filter.1 hb).2) h0
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    cases hk

/-- **The third query gives the rows of the MERGE.** -/
theorem after_rows {x : Shape} {M : Rules} {O A : String} {L : List (Row × Int)} {src : Table} {X : List (Option Int × Int × Row)}
    (hO : db O = some (L.map numbered)) (hA : db A = some (X.map line)) (hX : X.Perm (lines M L src)) (hn : (L.map (·.2)).Nodup)
    (wid : ∀ y ∈ L, y.1.length = x.n) (widX : ∀ y ∈ X, y.2.2.length = x.n) (hw : ∀ k, M.writes k = x.ws.contains k)
    (h : ((x.afterPlan O A).den w db ch s o.full).errs = []) :
    ((x.afterPlan O A).den w db ch s o.full).rows.Perm (M.result (L.map (·.1)) src) := by
  obtain ⟨h1, h2, r⟩ := Rel.union_rows h
  rw [show ((x.afterPlan O A).den w db ch s o.full).rows = _ from r]
  refine ((kept_rows hO hA wid h1).append ((written_rows hA widX h2).trans ((hX.filter _).map _))).trans ?_
  have e1 : (L.filter fun y => !X.any fun z => z.1 == some y.2 && z.2.1 != 0) = L.filter fun y => (M.acts src y.1).all fun a => a.1 == 0 := by
    refine List.filter_congr fun y hy => ?_
    rw [hX.any_eq, ← List.any_filter, lines_of hn hy, List.any_map, List.not_any_eq_all_not]
    exact congrArg (List.all _) (funext fun a => by simp [bne])
  have e2 : ((lines M L src).filter fun y => x.ws.contains y.2.1).map (·.2.2) =
      (L.flatMap fun y => M.written (M.acts src y.1)) ++ (M.unmatched (L.map (·.1)) src).flatMap M.born := by
    simp only [lines, List.filter_append, List.map_append, List.filter_flatMap, List.map_flatMap, Rules.written, hw, List.filter_map, List.map_map,
      Function.comp_def]
    congr 1
    have : ∀ l : Table, (l.filter fun b => x.ws.contains (M.source b).1).map (fun b => (M.source b).2) = l.flatMap M.born := by
      intro l
      rw [← flatMap_if]
      refine congrArg (l.flatMap ·) (funext fun b => ?_)
      cases hc : x.ws.contains (M.source b).1 <;> simp only [Rules.born, Rules.written, hw, hc, List.filter_cons, List.filter_nil,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
    exact this _
  rw [e1, e2, ← List.append_assoc]
  refine .append_right _ ?_
  rw [← flatMap_if (fun y : Row × Int => (M.acts src y.1).all fun a => a.1 == 0) (·.1), List.flatMap_map]
  exact (flatMap_append_perm _ _ L).symm

end

end Flowtract.GoogleSql.Core.Merge
