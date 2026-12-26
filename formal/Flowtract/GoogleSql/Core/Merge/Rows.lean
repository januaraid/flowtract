import Flowtract.GoogleSql.Core.Merge.Plan

/-!
# Flowtract.GoogleSql.Core.Merge.Rows — the rows of the three queries of a MERGE

`acts_rows` and `after_rows` say what the second and the third query of a MERGE give, if no error is possible. `touching_one` and
`partners_one` say that the two subqueries of the third find at most one row; from that the MERGE does not fail.
-/

namespace Flowtract.GoogleSql.Core

section
variable {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row}

theorem Rel.union_rows {l r : Rel} (h : ((Rel.union l r).den w db ch s o.full).errs = []) :
    (l.den w db (ch.kid 0) (s.at 0) o.full).errs = [] ∧ (r.den w db (ch.kid 1) (s.at 1) o.full).errs = [] ∧
      ((Rel.union l r).den w db ch s o.full).rows =
        (l.den w db (ch.kid 0) (s.at 0) o.full).rows ++ (r.den w db (ch.kid 1) (s.at 1) o.full).rows := by
  simp only [Rel.den, Den.union, List.append_eq_nil_iff] at h ⊢
  exact ⟨h.1, h.2, trivial⟩

/-- The rows of a FULL JOIN. -/
theorem Rel.full_rows {wl wr : Nat} {on : Expr} {l r : Rel} (h : ((Rel.join .full wl wr on l r).den w db ch s o.full).errs = []) :
    (l.den w db (ch.kid 0) (s.left .full) o.full).errs = [] ∧ (r.den w db (ch.kid 1) (s.right .full) o.full).errs = [] ∧
      ((Rel.join .full wl wr on l r).den w db ch s o.full).rows =
        ((l.den w db (ch.kid 0) (s.left .full) o.full).rows.flatMap fun a =>
          Den.leftRows true wr a (Den.matched (on.eval w.env o.full) a (r.den w db (ch.kid 1) (s.right .full) o.full).rows)) ++
        ((r.den w db (ch.kid 1) (s.right .full) o.full).rows.filter fun b => (l.den w db (ch.kid 0) (s.left .full) o.full).rows.all fun a =>
          !(on.eval w.env o.full (Row.full (a ++ b))).val.isTrue).map (nulls wl ++ ·) := by
  have hg := Rel.den_good w db (.join .full wl wr on l r) ch s o h
  simp only [Rel.den, Den.join, List.append_eq_nil_iff] at h hg ⊢
  refine ⟨h.1.1, h.1.2, ?_⟩
  simp only [Den.settle_rows, hg, ↓reduceIte, JoinKind.outerLeft, JoinKind.outerRight]

/-- The rows of a LEFT JOIN. -/
theorem Rel.left_rows {wl wr : Nat} {on : Expr} {l r : Rel} (h : ((Rel.join .left wl wr on l r).den w db ch s o.full).errs = []) :
    (l.den w db (ch.kid 0) (s.left .left) o.full).errs = [] ∧ (r.den w db (ch.kid 1) (s.right .left) o.full).errs = [] ∧
      ((Rel.join .left wl wr on l r).den w db ch s o.full).rows =
        (l.den w db (ch.kid 0) (s.left .left) o.full).rows.flatMap fun a =>
          Den.leftRows true wr a (Den.matched (on.eval w.env o.full) a (r.den w db (ch.kid 1) (s.right .left) o.full).rows) := by
  have hg := Rel.den_good w db (.join .left wl wr on l r) ch s o h
  simp only [Rel.den, Den.join, List.append_eq_nil_iff] at h hg ⊢
  refine ⟨h.1.1, h.1.2, ?_⟩
  simp only [Den.settle_rows, hg, ↓reduceIte, JoinKind.outerLeft, JoinKind.outerRight, Bool.false_eq_true, List.append_nil]

/-- No expression of a select list fails on a row it is computed on. -/
theorem Rel.project_clean {es : List Expr} {q : Rel} (h : ((Rel.project es q).den w db ch s o.full).errs = []) :
    ∀ r ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows, ∀ e ∈ es, (e.eval w.env o.full r.full).errs = [] := by
  simp only [Rel.den, Den.project, List.append_eq_nil_iff] at h
  exact fun r hr e he => errsOn_nil.1 h.2 r.full (Den.rows_reach hr) _ (List.mem_map_of_mem (f := fun e c => e.eval w.env o.full c) he)

/-! ### The rows as soon as they can be computed

A query can have an error on a row that a condition drops and still give its rows. What is said here of `rows` asks only that they are there (`ok`); the check of
what a MERGE writes reads them before anything is known about errors. -/

theorem Rel.project_ok {es : List Expr} {q : Rel} (h : ((Rel.project es q).den w db ch s o.full).ok = true) :
    (q.den w db (ch.kid 0) (s.at 0) o.full).ok = true ∧ ((Rel.project es q).den w db ch s o.full).rows =
      (q.den w db (ch.kid 0) (s.at 0) o.full).rows.map (rowOf (exprsOf w.env o.full es)) ∧
      ∀ r ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows, ∀ e ∈ es, (e.eval w.env o.full r.full).ok = true := by
  simp only [Rel.den, Den.project, Den.settle_ok] at h ⊢
  have hr : Den.ready (exprsOf w.env o.full es) (q.den w db (ch.kid 0) (s.at 0) o.full) = true := by
    cases e : Den.ready (exprsOf w.env o.full es) (q.den w db (ch.kid 0) (s.at 0) o.full) <;> simp_all
  simp only [Den.settle_rows, hr, ↓reduceIte, true_and]
  simp only [Den.ready, Bool.and_eq_true, List.all_eq_true, rowOk] at hr
  exact ⟨hr.1, fun r h e he => hr.2 r h _ (List.mem_map_of_mem (f := fun e c => e.eval w.env o.full c) he)⟩

/-- A projection that gives a row could be computed on every row. -/
theorem Rel.project_mem_ok {es : List Expr} {q : Rel} {r : Row} (h : r ∈ ((Rel.project es q).den w db ch s o.full).rows) :
    ((Rel.project es q).den w db ch s o.full).ok = true := by
  simp only [Rel.den, Den.project, Den.settle_ok, Den.settle_rows] at h ⊢
  generalize q.den w db (ch.kid 0) (s.at 0) o.full = d at h ⊢
  cases e : Den.ready (exprsOf w.env o.full es) d with
  | false => rw [e] at h; simp at h
  | true => simp only [Den.ready, Bool.and_eq_true] at e; simp [e.1]

theorem Rel.full_ok {wl wr : Nat} {on : Expr} {l r : Rel} (h : ((Rel.join .full wl wr on l r).den w db ch s o.full).ok = true) :
    (l.den w db (ch.kid 0) (s.left .full) o.full).ok = true ∧ (r.den w db (ch.kid 1) (s.right .full) o.full).ok = true ∧
      ((Rel.join .full wl wr on l r).den w db ch s o.full).rows =
        ((l.den w db (ch.kid 0) (s.left .full) o.full).rows.flatMap fun a =>
          Den.leftRows true wr a (Den.matched (on.eval w.env o.full) a (r.den w db (ch.kid 1) (s.right .full) o.full).rows)) ++
        ((r.den w db (ch.kid 1) (s.right .full) o.full).rows.filter fun b => (l.den w db (ch.kid 0) (s.left .full) o.full).rows.all fun a =>
          !(on.eval w.env o.full (Row.full (a ++ b))).val.isTrue).map (nulls wl ++ ·) := by
  simp only [Rel.den, Den.join] at h ⊢
  have h' := h
  simp only [Bool.and_eq_true] at h'
  refine ⟨h'.1.1, h'.1.2, ?_⟩
  simp only [Den.settle_rows, h, ↓reduceIte, JoinKind.outerLeft, JoinKind.outerRight]

/-- For any outer cells, missing ones too, a filter keeps only rows on which the condition is TRUE. -/
theorem Rel.filter_sub {p : Expr} {q : Rel} {out : Cells} : ((Rel.filter p q).den w db ch s out).rows.Sublist
    ((q.den w db (ch.kid 0) (s.under p.drops) out).rows.filter fun r => (p.eval w.env out r.full).val.isTrue) := by
  simp only [Rel.den, Den.filter, Den.settle_rows]
  split
  · exact .refl _
  · exact List.nil_sublist _

theorem Rel.project_sub {es : List Expr} {q : Rel} {out : Cells} : ((Rel.project es q).den w db ch s out).rows.Sublist
    ((q.den w db (ch.kid 0) (s.at 0) out).rows.map (rowOf (exprsOf w.env out es))) := by
  simp only [Rel.den, Den.project, Den.settle_rows]
  split
  · exact .refl _
  · exact List.nil_sublist _

/-- An IF that has a value is one of its branches. -/
theorem EDen.ite_ok {c a b : EDen} (h : (EDen.ite c a b).ok = true) :
    ((EDen.ite c a b).val = a.val ∧ a.ok = true) ∨ ((EDen.ite c a b).val = b.val ∧ b.ok = true) := by
  unfold EDen.ite at h ⊢
  cases h2 : c.ok <;> cases h3 : c.val.isBoolish <;> cases h4 : c.val.isTrue <;> simp_all

mutual
/-- An expression that does not read the column `i` has the same value on rows that differ only there. -/
theorem Expr.eval_except (env : Env) (out : Cells) {i : Nat} {c c' : Cells} (h : ∀ k, k ≠ i → c[k]? = c'[k]?) :
    ∀ e : Expr, e.colsAll (· != i) = true → e.eval env out c = e.eval env out c'
  | .col k, hk => by
    simp only [Expr.colsAll, bne_iff_ne] at hk
    simp only [Expr.eval, cellAt, h k hk]
  | .outer _, _ | .lit _ _, _ => rfl
  | .call f as, hk => by simp only [Expr.eval, Expr.evalList_except env out h as hk]
  | .safe f as, hk => by simp only [Expr.eval, Expr.evalList_except env out h as hk]
  | .conn _ as, hk => by simp only [Expr.eval, Expr.evalList_except env out h as hk]
  | .ite q x y, hk => by
    simp only [Expr.colsAll, Bool.and_eq_true] at hk
    simp only [Expr.eval, q.eval_except env out h hk.1.1, x.eval_except env out h hk.1.2, y.eval_except env out h hk.2]
  | .ifNull x y, hk => by
    simp only [Expr.colsAll, Bool.and_eq_true] at hk
    simp only [Expr.eval, x.eval_except env out h hk.1, y.eval_except env out h hk.2]
theorem Expr.evalList_except (env : Env) (out : Cells) {i : Nat} {c c' : Cells} (h : ∀ k, k ≠ i → c[k]? = c'[k]?) :
    ∀ es : List Expr, Expr.colsAllList (· != i) es = true → Expr.evalList env out c es = Expr.evalList env out c' es
  | [], _ => rfl
  | e :: es, hk => by
    simp only [Expr.colsAllList, Bool.and_eq_true] at hk
    simp only [Expr.evalList, e.eval_except env out h hk.1, Expr.evalList_except env out h es hk.2]
end

/-- A constant subquery of one row: a script variable. -/
theorem Rel.var_val {v : String} {x : Value} (h : db v = some [[x]]) {out : Cells} :
    Den.subVal .scalar ((Rel.scan v).den w db ch s out) = ⟨x, true, []⟩ := by
  obtain ⟨t, hp, he⟩ := Rel.scan_den (w := w) (ch := ch) (s := s) (out := out) h
  rw [he, List.perm_singleton.1 hp]; rfl

theorem zipIdx_map_fst' {α β : Type} (f : α → β) (l : List α) : (l.zipIdx.map fun x => f x.1) = l.map f := by
  rw [show (fun x : α × Nat => f x.1) = f ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]

theorem Rel.apply_ok {k : SubKind} {n : Nat} {sub q : Rel} (h : ((Rel.apply k n sub q).den w db ch s o.full).ok = true) :
    (q.den w db (ch.kid 0) (s.at 0) o.full).ok = true ∧ ((Rel.apply k n sub q).den w db ch s o.full).rows =
      (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx.map fun x =>
        x.1 ++ [(Den.subVal k (sub.den w db (ch.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1.full)).val] := by
  simp only [Rel.den, Den.apply, Den.append] at h ⊢
  generalize q.den w db (ch.kid 0) (s.at 0) o.full = d at h ⊢
  simp only [Den.settle_ok, Bool.and_eq_true, List.all_eq_true] at h
  have hb : (d.ok && d.rows.zipIdx.all fun x => (Den.subVal k (sub.den w db (ch.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1.full)).ok) = true := by
    simp only [Bool.and_eq_true, List.all_eq_true]; exact h.1
  simp only [hb, Den.settle_true]
  exact ⟨h.1.1, trivial⟩

/-! ## The numbers of the rows -/

theorem Den.keysOf_const {α β : Type} [DecidableEq β] {key : α → β} {k : β} (hk : ∀ r, key r = k) (rows : List α) :
    Den.keysOf key rows = [] ∨ Den.keysOf key rows = [k] := by
  have h1 : ∀ x ∈ Den.keysOf key rows, x = k := fun x hx => by obtain ⟨r, -, rfl⟩ := Den.mem_keysOf.1 hx; exact hk r
  have h2 : (Den.keysOf key rows).Nodup := Den.keysOf_nodup
  match h : Den.keysOf key rows with
  | [] => exact .inl rfl
  | [x] => rw [h] at h1; exact .inr (by rw [h1 x List.mem_cons_self])
  | x :: y :: l =>
    rw [h] at h1 h2
    exact absurd ((h1 x List.mem_cons_self).trans (h1 y (List.mem_cons_of_mem _ List.mem_cons_self)).symm)
      (List.ne_of_not_mem_cons (List.nodup_cons.1 h2).1)

namespace Merge

/-- 意味: 行に、最後の列として番号を付けたもの。 -/
def numbered (x : Row × Int) : Row := x.1 ++ [some (.int x.2)]

/-- **ROW_NUMBER() OVER ()** gives every row of the table a number of its own. -/
theorem old_rows {T : String} {t : Table} (hT : db T = some t) (h : ((oldPlan T).den w db ch s o.full).errs = []) :
    ∃ L : List (Row × Int), (L.map (·.1)).Perm t ∧ (L.map (·.2)).Nodup ∧ ((oldPlan T).den w db ch s o.full).rows = L.map numbered := by
  obtain ⟨-, h2, h3⟩ := Rel.window_rows h
  simp only [winRun_rowNumber] at h2 h3
  rw [show ((oldPlan T).den w db ch s o.full).rows = _ from h3]
  have hs := Rel.scan_rows (w := w) (ch := ch.kid 0) (s := s.at 0) (out := o.full) hT
  revert h2
  generalize ((Rel.scan T).den w db (ch.kid 0) (s.at 0) o.full).rows = R at hs ⊢
  unfold Den.windowOf Den.groups
  have hk : ∀ r : Row, rowOf (exprsOf w.env o.full []) r = [] := fun _ => rfl
  rcases Den.keysOf_const hk R with e | e
  · rw [e]
    have : R = [] := by
      cases R with
      | nil => rfl
      | cons r R => exact absurd (Den.mem_keysOf.2 ⟨r, List.mem_cons_self, rfl⟩) (by rw [e]; exact List.not_mem_nil)
    subst this
    exact fun _ => ⟨[], hs, .nil, rfl⟩
  · rw [e]
    have hg : Den.groupOf (rowOf (exprsOf w.env o.full [])) R [] = R := List.filter_eq_self.2 fun r _ => by simp [hk]
    simp only [List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, hg]
    generalize hS : Den.sorted _ _ _ R = S
    have hp : S.Perm R := by rw [← hS]; exact Den.sorted_perm _ _ _ _
    intro h2
    refine ⟨S.zipIdx.map fun y => (y.1, (y.2 : Int) + 1), ?_, ?_, ?_⟩
    · rw [List.map_map]
      exact (List.Perm.of_eq (by simp [Function.comp_def])).trans (hp.trans hs)
    · rw [List.map_map, show ((·.2) ∘ fun y : Row × Nat => (y.1, (y.2 : Int) + 1)) = (fun i : Nat => (i : Int) + 1) ∘ Prod.snd from rfl,
        ← List.map_map, List.zipIdx_map_snd]
      exact List.pairwise_map.2 (List.Pairwise.imp (fun h e => h (by omega)) List.nodup_range')
    · rw [List.map_map, List.map_map]
      refine List.map_congr_left fun y hy => ?_
      have := h2 _ (List.mem_map_of_mem hy)
      exact congrArg (fun v => y.1 ++ [v]) (number_val y.2 this)

/-! ## The pairs -/

/-- 意味: 組の 1 行。行番号（テーブルの行が無ければ NULL）、当てはまる句の番号、句の書く値。 -/
def line (y : Option Int × Int × Row) : Row := y.1.map Datum.int :: some (.int y.2.1) :: y.2.2

/-- 意味: 番号の付いたテーブルの行 `L` とソースの行 `src` から、MERGE の規則が作る組。 -/
def lines (M : Rules) (L : List (Row × Int)) (src : Table) : List (Option Int × Int × Row) :=
  (L.flatMap fun x => (M.acts src x.1).map (some x.2, ·)) ++ (M.unmatched (L.map (·.1)) src).map fun b => (none, M.source b)

theorem lines_perm {M : Rules} {L L' : List (Row × Int)} {src : Table} (h : L'.Perm L) : (lines M L' src).Perm (lines M L src) := by
  unfold lines Rules.unmatched
  refine (h.flatMap_right _).append (.of_eq ?_)
  rw [List.filter_congr fun b _ => (h.map (·.1)).all_eq]

variable {env : Env} {out : Cells}

theorem rowOf_cols_snoc {k : Nat} {e : Expr} {r : Row} (h : k ≤ r.length) :
    rowOf (exprsOf env out (cols k ++ [e])) r = r.take k ++ [(e.eval env out r.full).val] := by
  rw [rowOf_append]
  congr 1
  refine List.ext_getElem (by simp [rowOf, exprsOf, cols]; omega) fun i h1 h2 => ?_
  have : i < r.length := by simp at h2; omega
  simp [rowOf, exprsOf, cols, Expr.eval, cellAt, Row.full, this, EDen.pure]

theorem rowOf_cols_take {k : Nat} {r : Row} (h : k ≤ r.length) : rowOf (exprsOf env out (cols k)) r = r.take k := by
  refine List.ext_getElem (by simp [rowOf, exprsOf, cols]; omega) fun i h1 h2 => ?_
  have : i < r.length := by simp at h2; omega
  simp [rowOf, exprsOf, cols, Expr.eval, cellAt, Row.full, this, EDen.pure]

theorem picks_int : ∀ {e : Expr}, picksInt e = true → ∀ {o r : Row}, (e.eval env o.full r.full).ok = true →
    (e.eval env o.full r.full).val = some (.int (intOf (e.eval env o.full r.full).val))
  | .lit _ (some (.int _)), _, _, _, _ => rfl
  | .ite c a b, h, o, r, he => by
    simp only [picksInt, Bool.and_eq_true] at h
    unfold Expr.eval at he ⊢
    rcases EDen.ite_ok he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1]
    · exact picks_int h.1 h2
    · exact picks_int h.2 h2

/-- The variables of a script are the last columns of every row. -/
theorem vars_rows : ∀ {vars : List String} {vs : Row} {k : Nat} {q : Rel} {ch : Choice} {s : Site},
    vars.map db = (vs.map fun v => some [[v]]) → ((varsOver vars k q).den w db ch s o.full).ok = true →
    ∃ ch' s', (((varsOver vars k q).den w db ch s o.full).errs = [] → (q.den w db ch' s' o.full).errs = []) ∧ (q.den w db ch' s' o.full).ok = true ∧
      ((varsOver vars k q).den w db ch s o.full).rows = (q.den w db ch' s' o.full).rows.map (· ++ vs)
  | [], [], _, _, ch, s, _, h => ⟨ch, s, id, h, by simp [varsOver]⟩
  | v :: vars, x :: vs, k, q, ch, s, hv, h => by
    simp only [List.map_cons, List.cons.injEq] at hv
    obtain ⟨ch', s', h0, h1, h2⟩ := vars_rows (vars := vars) (vs := vs) hv.2 h
    obtain ⟨h3, h4⟩ := Rel.apply_ok h1
    refine ⟨_, _, fun he => (Rel.apply_rows (h0 he)).1, h3, ?_⟩
    rw [show ((varsOver (v :: vars) k q).den w db ch s o.full).rows = _ from h2, h4]
    simp only [Rel.var_val hv.1, List.map_map]
    rw [show ((· ++ vs) ∘ fun x_1 : Row × Nat => x_1.1 ++ [x]) = fun y : Row × Nat => y.1 ++ x :: vs from by
      funext y; simp, zipIdx_map_fst' (· ++ x :: vs)]
  | [], _ :: _, _, _, _, _, hv, _ => by simp at hv
  | _ :: _, [], _, _, _, _, hv, _ => by simp at hv

theorem Shape.cell_eq {x : Shape} (ok : x.formed = true) {vs r r' : Row} (hl : r.length = x.n + x.m + 3)
    (hr : ∀ k, k ≠ x.n → r[k]? = r'[k]?) (hl' : r'.length = x.n + x.m + 3)
    (h1 : ∀ e ∈ cols (x.n + x.m + 3) ++ [x.act], (e.eval env (Row.full []) (r ++ vs).full).ok = true) :
    rowOf (exprsOf env [] (.col x.n :: .col (x.n + x.m + 3) :: x.vals))
        (rowOf (exprsOf env [] (cols (x.n + x.m + 3) ++ [x.act])) (r ++ vs)) =
      (r[x.n]?.getD none) :: some (.int (x.cell env vs r').1) :: (x.cell env vs r').2 := by
  rw [show ([] : Cells) = Row.full [] from rfl]
  simp only [Shape.formed, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨ok1, -⟩, -⟩, -⟩, ok2⟩, ok3⟩ := ok
  have look : ∀ (u : Row) (k : Nat), k ≠ x.n → (Row.full (r ++ u))[k]? = (Row.full (r' ++ u))[k]? := fun u k hk => by
    simp only [Row.full, List.getElem?_map, List.getElem?_append, hl, hl', hr k hk]
  have hv := picks_int ok1 (h1 _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))
  rw [rowOf_cols_snoc (by simp [hl]), List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have e1 : x.act.eval env (Row.full []) (r ++ vs).full = x.act.eval env (Row.full []) (r' ++ vs).full :=
    Expr.eval_except env _ (look vs) _ ok2
  rw [e1] at hv ⊢
  have e2 : ∀ e ∈ x.vals, e.eval env (Row.full []) (r ++ [(x.act.eval env (Row.full []) (r' ++ vs).full).val]).full =
      e.eval env (Row.full []) (r' ++ [(x.act.eval env (Row.full []) (r' ++ vs).full).val]).full := fun e he => by
    have : ∀ es : List Expr, Expr.colsAllList (· != x.n) es = true → ∀ e ∈ es, e.colsAll (· != x.n) = true := by
      intro es
      induction es with
      | nil => exact fun _ _ h => nomatch h
      | cons a es ih =>
        intro h e he
        simp only [Expr.colsAllList, Bool.and_eq_true] at h
        rcases List.mem_cons.1 he with rfl | he
        · exact h.1
        · exact ih h.2 e he
    exact Expr.eval_except env _ (look _) _ (this _ ok3 e he)
  have p0 : x.n < r.length := by omega
  simp only [rowOf, exprsOf, List.map_cons, Shape.cell]
  congr 1
  · simp [Expr.eval, cellAt, Row.full, List.getElem?_append, p0, EDen.pure]
  congr 1
  · rw [← show Row.full [] = ([] : Cells) from rfl, ← hv]
    simp [Expr.eval, cellAt, Row.full, hl, EDen.pure]
  · simp only [List.map_map]
    exact List.map_congr_left fun e he => congrArg EDen.val (e2 e he)

theorem get_except {a l : Row} {i j : Value} : ∀ k, k ≠ a.length → (a ++ i :: l)[k]? = (a ++ j :: l)[k]? := by
  intro k hk
  rw [List.getElem?_append, List.getElem?_append]
  split
  · rfl
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k - a.length ≠ 0 by omega)
    rw [hm]; rfl

theorem pair_get (a b : Row) (i j : Value) : ∀ k, k ≠ a.length → (pair a b i)[k]? = (pair a b j)[k]? := by
  intro k hk
  rw [pair, pair, List.append_assoc, List.append_assoc]
  exact get_except k hk

theorem half_get (m : Nat) (a : Row) (i j : Value) : ∀ k, k ≠ a.length → (half m a i)[k]? = (half m a j)[k]? := by
  intro k hk
  rw [half, half, List.append_assoc, List.append_assoc]
  exact get_except k hk

/-- **The second query**: every row of the table with the clauses for it, and the rows of the source without a partner. Its rows are these as soon as
it has any (`ok`), also where the source has an error on a row it drops. -/
theorem acts_rows {x : Shape} {O : String} {SRC : Rel} {L : List (Row × Int)} {vs : Row} (ok : x.formed = true)
    (hO : db O = some (L.map numbered)) (hv : x.vars.map db = vs.map fun v => some [[v]]) (wid : ∀ y ∈ L, y.1.length = x.n)
    (h : ((x.actsPlan O SRC).den w db ch s (Row.full [])).ok = true) :
    ∃ ch' s' L', L'.Perm L ∧ (((x.actsPlan O SRC).den w db ch s (Row.full [])).errs = [] → (SRC.den w db ch' s' (Row.full [])).errs = []) ∧
      ((∀ b ∈ (SRC.den w db ch' s' (Row.full [])).rows, b.length = x.m) → ((x.actsPlan O SRC).den w db ch s (Row.full [])).rows =
        (lines (x.rules w.env vs) L' (SRC.den w db ch' s' (Row.full [])).rows).map line) := by
  obtain ⟨h1, r1, -⟩ := Rel.project_ok (o := []) h
  obtain ⟨h2, r2, c2⟩ := Rel.project_ok (o := []) h1
  obtain ⟨ch₂, s₂, e3, h3, r3⟩ := vars_rows (o := []) hv h2
  obtain ⟨h4, h5, r4⟩ := Rel.full_ok (o := []) h3
  obtain ⟨-, r5, -⟩ := Rel.project_ok (o := []) h4
  obtain ⟨-, r6, -⟩ := Rel.project_ok (o := []) h5
  have hp := Rel.scan_rows (w := w) (ch := (ch₂.kid 0).kid 0) (s := (s₂.left .full).at 0) (out := Row.full []) hO
  obtain ⟨L', hL', e⟩ := perm_map_inv hp.symm L rfl
  refine ⟨(ch₂.kid 1).kid 0, (s₂.right .full).at 0, L', hL', fun he => ?_, fun hS => ?_⟩
  · obtain ⟨he, -⟩ := Rel.project_rows (o := []) he
    obtain ⟨he, -⟩ := Rel.project_rows (o := []) he
    exact (Rel.project_rows (o := []) (Rel.full_rows (o := []) (e3 he)).2.1).1
  have wid : ∀ y ∈ L', y.1.length = x.n := fun y hy => wid y (hL'.mem_iff.1 hy)
  rw [show ((x.actsPlan O SRC).den w db ch s (Row.full [])).rows = _ from r1, r2]
  rw [r3] at c2 ⊢
  rw [r4, r5, r6, ← e] at c2 ⊢
  clear r1 r2 r3 r4 r5 r6 e3 h1 h2 h3 h4 h5 hp h e hL' hO
  generalize (SRC.den w db _ _ (Row.full [])).rows = S at c2 hS ⊢
  have hl : (L'.map numbered).map (rowOf (exprsOf w.env (Row.full []) (cols (x.n + 1) ++ [yes]))) =
      L'.map fun y : Row × Int => y.1 ++ [some (.int y.2), tt] := by
    rw [List.map_map]
    refine List.map_congr_left fun y hy => ?_
    rw [Function.comp_apply, rowOf_cols_snoc (by simp [numbered, wid y hy]), List.take_of_length_le (by simp [numbered, wid y hy])]
    simp [numbered, yes, Expr.eval, EDen.pure, tt]
  have hr : S.map (rowOf (exprsOf w.env (Row.full []) (cols x.m ++ [yes]))) = S.map (· ++ [tt]) := List.map_congr_left fun b hb => by
    rw [rowOf_cols_snoc (by simp [hS b hb]), List.take_of_length_le (by simp [hS b hb])]
    simp [yes, Expr.eval, EDen.pure, tt]
  rw [hl, hr] at c2 ⊢
  have okon : x.on.colsAll (· != x.n) = true := by
    simp only [Shape.formed, Bool.and_eq_true] at ok; exact ok.1.1.2
  have on : ∀ y ∈ L', ∀ b, (x.on.eval w.env (Row.full []) (Row.full ((y.1 ++ [some (.int y.2), tt]) ++ (b ++ [tt])))).val.isTrue =
      (x.rules w.env vs).on y.1 b := fun y hy b => by
    have : x.on.eval w.env (Row.full []) (Row.full (pair y.1 b (some (.int y.2)))) = x.on.eval w.env (Row.full []) (Row.full (pair y.1 b)) :=
      Expr.eval_except w.env _ (i := x.n) (fun k hk => by
        simp only [Row.full, List.getElem?_map]
        rw [pair_get y.1 b _ none k (by rw [wid y hy]; exact hk)]) _ okon
    exact congrArg (fun d => d.val.isTrue) this
  have hm : ∀ y ∈ L', Den.matched (x.on.eval w.env (Row.full [])) (y.1 ++ [some (.int y.2), tt]) (S.map (· ++ [tt])) =
      (S.filter ((x.rules w.env vs).on y.1)).map (· ++ [tt]) := fun y hy => by
    unfold Den.matched
    rw [List.filter_map]
    exact congrArg _ (List.filter_congr fun b _ => on y hy b)
  have hu : ((S.map (· ++ [tt])).filter fun b => (L'.map fun y : Row × Int => y.1 ++ [some (.int y.2), tt]).all fun a =>
      !(x.on.eval w.env (Row.full []) (Row.full (a ++ b))).val.isTrue) = ((x.rules w.env vs).unmatched (L'.map (·.1)) S).map (· ++ [tt]) := by
    rw [List.filter_map]
    refine congrArg _ (List.filter_congr fun b _ => ?_)
    simp only [Function.comp_def, List.all_map]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall_congr' fun y => forall_congr' fun hy => by rw [on y hy b]
  rw [hu] at c2 ⊢
  simp only [List.map_append, List.map_flatMap, List.flatMap_map, List.map_map, lines] at c2 ⊢
  congr 1
  · simp only [List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun y hy => ?_)
    have hw := wid y hy
    have mem : ∀ r ∈ Den.leftRows true (x.m + 1) (y.1 ++ [some (.int y.2), tt])
        (Den.matched (x.on.eval w.env (Row.full [])) (y.1 ++ [some (.int y.2), tt]) (S.map (· ++ [tt]))),
        ∀ e ∈ cols (x.n + x.m + 3) ++ [x.act], (e.eval w.env (Row.full []) (r ++ vs).full).ok = true := fun r hr =>
      c2 (r ++ vs) (List.mem_append_left _ (List.mem_flatMap.2 ⟨y, hy, List.mem_map_of_mem (f := (· ++ vs)) hr⟩))
    rw [hm y hy] at mem ⊢
    unfold Den.leftRows Rules.acts at *
    simp only [List.isEmpty_map, Bool.and_true] at mem ⊢
    split
    · rename_i he
      simp only [he, ↓reduceIte, List.mem_singleton, forall_eq] at mem
      simp only [List.map_cons, List.map_nil, Function.comp_def, line]
      have := Shape.cell_eq ok (r := half x.m y.1 (some (.int y.2))) (r' := half x.m y.1) (vs := vs) (by simp [half, nulls, hw]; omega)
        (fun k hk => half_get _ _ _ _ k (by rw [hw]; exact hk)) (by simp [half, nulls, hw]; omega) mem
      rw [show (y.1 ++ [some (Datum.int y.2), tt] ++ nulls (x.m + 1)) = half x.m y.1 (some (.int y.2)) from rfl, this]
      congr 2
      simp [half, ← hw]
    · rename_i he
      simp only [he, Bool.false_eq_true, ↓reduceIte, List.map_map, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at mem ⊢
      refine List.map_congr_left fun b hb => ?_
      have hbl := hS b (List.mem_filter.1 hb).1
      have := Shape.cell_eq ok (r := pair y.1 b (some (.int y.2))) (r' := pair y.1 b) (vs := vs) (by simp [pair, hw, hbl]; omega)
        (fun k hk => pair_get _ _ _ _ k (by rw [hw]; exact hk)) (by simp [pair, hw, hbl]; omega) (mem b hb)
      simp only [Function.comp_def, line]
      refine Eq.trans this ?_
      congr 2
      simp [pair, ← hw]
  · refine List.map_congr_left fun b hb => ?_
    have hbl := hS b (List.mem_filter.1 hb).1
    have := Shape.cell_eq ok (r := lone x.n b) (r' := lone x.n b) (vs := vs) (by simp [lone, nulls, hbl]; omega)
      (fun _ _ => rfl) (by simp [lone, nulls, hbl]; omega) (c2 _ (List.mem_append_right _ (List.mem_map_of_mem hb)))
    simp only [Function.comp_def, line]
    refine Eq.trans this ?_
    congr 1
    simp [lone, nulls, List.getElem?_append]

end Merge

end

end Flowtract.GoogleSql.Core
