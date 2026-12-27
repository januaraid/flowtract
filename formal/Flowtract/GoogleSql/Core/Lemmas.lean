import Flowtract.GoogleSql.Core.Closure

/-!
# Flowtract.GoogleSql.Core.Lemmas — what proofs of requirements use

A proof about a pipeline goes in three steps.

1. **One table at a time**: `Closure.Goal.single` for a pipeline of one table, otherwise
   `Closure.holds_table` with `Closure.good_table`; `Closure.holds_view` for a view.
2. **Normal execution**: `Rel.run_errs`. For a typed plan only its `Rel.Risks` are left
   (`exprsSafe_static`: none for expressions that cannot fail), and
   `SumFits` with `Den.Adds` settles the risk of a SUM from a premise about the table.
3. **The rows**: without a possible error the rows of an operator are the documented ones
   (`Rel.filter_rows`, `Rel.join_rows`, …). What a grouping or ROW_NUMBER does to them is
   said by the lemmas at the end.
-/

namespace Flowtract.GoogleSql.Core

section
variable {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row}

/-! ## Normal execution -/

/-- **What is left to prove for normal execution of a query**: its risks. The type is that of
the query as written.

**型の付いた問い合わせは、残された項目（`Rel.Risks`）が満たされ、環境の大きさの上限を超えなければ、エラーにならない。** -/
theorem Rel.run_errs {D : Decls} (hw : w.Conforms D.contracts) (hdb : D.Fits db) {q : Rel} {ts : List SqlType}
    (hq : q.type? D [] = some ts) {node : String} (hr : (q.push []).Risks D w db ch (.top node) [])
    (hn : NoSize (q.run w db ch node).errs) : (q.run w db ch node).errs = [] :=
  (q.push []).no_errors hw hdb (q.push_type hq nofun) ch _ (o := []) trivial hr hn

/-- The same for a subquery that measures no size, for an outer row. -/
theorem Rel.sub_errs {D : Decls} (hw : w.Conforms D.contracts) (hdb : D.Fits db) {q : Rel} {os ts : List SqlType}
    (hq : q.type? D os = some ts) (hs : q.sizes = []) (ho : o.Typed os) (hr : q.Risks D w db ch s o.full) :
    (q.den w db ch s o.full).errs = [] :=
  q.no_errors hw hdb hq ch s (cellsTyped_full.2 ho) hr fun k hk => by
    have := q.size_errs w db ch s o.full k hk; rw [hs] at this; cases this

/-- Expressions that cannot fail have nothing to show. -/
theorem exprsSafe_static {env : Env} {out : Cells} {es : List Expr} {cs : List Cells} (h : es.all (·.static) = true) :
    ExprsSafe env out es cs := fun e he hs => absurd (List.all_eq_true.1 h e he) (by simp [hs])

/-! ## The rows of an operator, when no error is possible -/

/-- A scan gives the rows of the table in some order. -/
theorem Rel.scan_den {n : String} {t : Table} (h : db n = some t) {out : Cells} :
    ∃ t' : Table, t'.Perm t ∧ (Rel.scan n).den w db ch s out = ⟨t', true, [], [], []⟩ :=
  ⟨_, (ch.here.order 0).perm t, by unfold Rel.den; rw [h]⟩

theorem Rel.scan_rows {n : String} {t : Table} (h : db n = some t) {out : Cells} :
    ((Rel.scan n).den w db ch s out).rows.Perm t := by
  obtain ⟨t', ht, he⟩ := Rel.scan_den (w := w) (ch := ch) (s := s) (out := out) h
  rw [he]; exact ht

theorem Rel.filter_rows {p : Expr} {q : Rel} (h : ((Rel.filter p q).den w db ch s o.full).errs = []) :
    (q.den w db (ch.kid 0) (s.under p.drops) o.full).errs = [] ∧ ((Rel.filter p q).den w db ch s o.full).rows =
      (q.den w db (ch.kid 0) (s.under p.drops) o.full).rows.filter fun r => (p.eval w.env o.full r.full).val.isTrue := by
  simp only [Rel.den, Den.filter, Den.settle_errs, List.append_eq_nil_iff] at h ⊢
  have hr := Den.ready_of (q.den_good w db (ch.kid 0) (s.under p.drops) o) (fs := [p.eval w.env o.full])
    (fun f hf r => by rw [List.mem_singleton.1 hf]; exact p.eval_good w.env o r) h.1 h.2
  exact ⟨h.1, by simp only [Den.settle_rows, hr, ↓reduceIte]⟩

/-- 題名: 条件が TRUE になる行では、AND で並べた条件のどれもが TRUE である

変数:
* `ps` — 計画の `.conn false […]` に並ぶ条件
* `o` — 外側の問い合わせの行
* `c` — 条件を計算する行

`Rel.filter_rows` が残す行から、条件を 1 つずつ取り出すのに使う。 -/
theorem Expr.each_true {ps : List Expr} {env : Env} {o c : Cells} (h : ((Expr.conn false ps).eval env o c).val.isTrue = true) :
    ∀ p ∈ ps, (p.eval env o c).val = some (.bool true) := by
  intro p hp
  have hm : p.eval env o c ∈ Expr.evalList env o c ps := by rw [Expr.evalList_eq]; exact List.mem_map_of_mem hp
  rw [Expr.eval] at h
  generalize p.eval env o c = d at hm ⊢
  generalize Expr.evalList env o c ps = ds at h hm
  unfold EDen.conn at h
  simp only [Bool.not_false] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i ha
    have := List.all_eq_true.1 ha d hm
    simp only [EDen.is, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  · cases h

theorem Rel.project_rows {es : List Expr} {q : Rel} (h : ((Rel.project es q).den w db ch s o.full).errs = []) :
    (q.den w db (ch.kid 0) (s.at 0) o.full).errs = [] ∧ ((Rel.project es q).den w db ch s o.full).rows =
      (q.den w db (ch.kid 0) (s.at 0) o.full).rows.map (rowOf (exprsOf w.env o.full es)) := by
  simp only [Rel.den, Den.project, Den.settle_errs, List.append_eq_nil_iff] at h ⊢
  have hr := Den.ready_of (q.den_good w db (ch.kid 0) (s.at 0) o) (exprsOf_good w.env o es) h.1 h.2
  exact ⟨h.1, by simp only [Den.settle_rows, hr, ↓reduceIte]⟩

/-- The rows of an inner join. -/
theorem Rel.join_rows {wl wr : Nat} {on : Expr} {l r : Rel}
    (h : ((Rel.join .inner wl wr on l r).den w db ch s o.full).errs = []) :
    (l.den w db (ch.kid 0) (s.left .inner) o.full).errs = [] ∧ (r.den w db (ch.kid 1) (s.right .inner) o.full).errs = [] ∧
      ((Rel.join .inner wl wr on l r).den w db ch s o.full).rows =
        (l.den w db (ch.kid 0) (s.left .inner) o.full).rows.flatMap fun a =>
          (Den.matched (on.eval w.env o.full) a (r.den w db (ch.kid 1) (s.right .inner) o.full).rows).map (a ++ ·) := by
  have hg := Rel.den_good w db (.join .inner wl wr on l r) ch s o h
  simp only [Rel.den, Den.join, List.append_eq_nil_iff] at h hg ⊢
  refine ⟨h.1.1, h.1.2, ?_⟩
  simp only [Den.settle_rows, hg, ↓reduceIte, Den.leftRows, JoinKind.outerLeft, JoinKind.outerRight, Bool.and_false,
    Bool.false_eq_true, List.append_nil]

/-- What the aggregates of a GROUP BY read and compute, group by group. -/
theorem Rel.agg_rows {keys : List Expr} {aggs : List AggCall} {q : Rel}
    (h : ((Rel.agg keys aggs q).den w db ch s o.full).errs = []) :
    (q.den w db (ch.kid 0) (s.at 0) o.full).errs = [] ∧
      (∀ x ∈ (Den.keptGroups (exprsOf w.env o.full keys) (q.den w db (ch.kid 0) (s.at 0) o.full).rows).zipIdx,
        ∀ d ∈ (aggSpec w aggs ch s o.full).kept x.2 x.1.2, d.errs = []) ∧
      ((Rel.agg keys aggs q).den w db ch s o.full).rows =
      (Den.keptGroups (exprsOf w.env o.full keys) (q.den w db (ch.kid 0) (s.at 0) o.full).rows).zipIdx.map fun x =>
        x.1.1 ++ ((aggSpec w aggs ch s o.full).kept x.2 x.1.2).map (·.val) := by
  have hg := Rel.den_good w db (.agg keys aggs q) ch s o h
  simp only [Rel.den, Den.agg, Den.settle_errs, List.append_eq_nil_iff] at h hg ⊢
  simp only [Den.settle_ok, Bool.and_eq_true] at hg
  simp only [Den.settle_ok, Den.settle_rows, hg.1.1, hg.1.2, Bool.and_self, ↓reduceIte, List.map_map] at h ⊢
  refine ⟨h.1.1.1, fun x hx d hd => ?_, rfl⟩
  have := List.flatMap_eq_nil_iff.1 h.1.2 _ (List.mem_map_of_mem hx)
  exact List.flatMap_eq_nil_iff.1 this d hd

theorem Rel.window_rows {part : List Expr} {order : List (Expr × Dir)} {f : WinFn} {args : List Expr} {q : Rel}
    (h : ((Rel.window part order f args q).den w db ch s o.full).errs = []) :
    let kept := Den.windowOf (rowOf (exprsOf w.env o.full part)) (rowOf (exprsOf w.env o.full (order.map (·.1))))
      (order.map (·.2)) (fun j => ch.here.order (2 * j))
      (fun j g i => winRun w f ch s j (g.map (rowOf (exprsOf w.env o.full args))) i) id (q.den w db (ch.kid 0) (s.at 0) o.full).rows
    (q.den w db (ch.kid 0) (s.at 0) o.full).errs = [] ∧ (∀ x ∈ kept, x.2.errs = []) ∧
      ((Rel.window part order f args q).den w db ch s o.full).rows = kept.map fun x => x.1 ++ [x.2.val] := by
  intro kept
  have hg := Rel.den_good w db (.window part order f args q) ch s o h
  simp only [Rel.den, Den.window, Den.settle_errs, List.append_eq_nil_iff] at h hg ⊢
  simp only [Den.settle_ok, Bool.and_eq_true] at hg
  simp only [Den.settle_rows, hg.1.1, ↓reduceIte] at h ⊢
  exact ⟨h.1.1.1, List.flatMap_eq_nil_iff.1 h.1.2, rfl⟩

theorem Den.rowOf_eq : ∀ {fs : List CellFn} {r r' : Row}, fullRow? (cellsOf fs r.full) = some r' → r' = rowOf fs r
  | [], _, _, h => by cases h; rfl
  | f :: fs, r, r', h => by
    simp only [cellsOf, List.map_cons, EDen.cell] at h
    split at h
    · simp only [fullRow?, Option.map_eq_some_iff] at h
      obtain ⟨r'', h, rfl⟩ := h
      rw [Den.rowOf_eq (fs := fs) h]; rfl
    · cases h

/-- What is computed above a scan are the rows of the table. -/
theorem Rel.scan_reach {n : String} {t : Table} (h : db n = some t) {out : Cells} {c : Cells}
    (hc : c ∈ ((Rel.scan n).den w db ch s out).reach) : ∃ r ∈ t, c = r.full := by
  obtain ⟨t', hp, he⟩ := Rel.scan_den (w := w) (ch := ch) (s := s) (out := out) h
  rw [he] at hc
  simp only [Den.reach, List.append_nil, List.mem_map] at hc
  obtain ⟨r, hr, rfl⟩ := hc
  exact ⟨r, hp.mem_iff.1 hr, rfl⟩

/-- What is computed above a select list, for the result or early, are its expressions on what
was computed below it. -/
theorem Rel.project_reach {es : List Expr} {q : Rel} {out : Cells} {c : Cells}
    (hc : c ∈ ((Rel.project es q).den w db ch s out).reach) :
    ∃ c' ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach, c = cellsOf (exprsOf w.env out es) c' := by
  simp only [Rel.den, Den.project] at hc
  generalize q.den w db (ch.kid 0) (s.at 0) out = d at hc ⊢
  generalize exprsOf w.env out es = fs at hc ⊢
  rcases Den.mem_reach.1 hc with ⟨r, hr, rfl⟩ | h | h
  · change r ∈ (d.settle (d.ready fs) (ch.here.part 1)).rows.map (rowOf fs) at hr
    obtain ⟨r, hm, rfl⟩ := List.mem_map.1 hr
    cases hb : d.ready fs
    · rw [hb] at hm; cases hm
    · rw [hb] at hm
      have hok := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hb).2 r hm
      refine ⟨r.full, Den.mem_reach.2 (.inl ⟨r, hm, rfl⟩), ?_⟩
      exact (Den.cellsOf_full hok).symm
  · change c ∈ (d.settle (d.ready fs) (ch.here.part 1)).late.map (cellsOf fs) at h
    obtain ⟨c', hm, rfl⟩ := List.mem_map.1 h
    exact ⟨c', Den.settle_late_mem hm, rfl⟩
  · change c ∈ (d.settle (d.ready fs) (ch.here.part 1)).lone.map (cellsOf fs) at h
    obtain ⟨c', hm, rfl⟩ := List.mem_map.1 h
    exact ⟨c', Den.settle_reach_mem (Den.mem_reach.2 (.inr (.inr hm))), rfl⟩

/-- The rows of an external scalar function: every input row with the value that the world gives
for its arguments. -/
theorem Rel.call_rows {f : Callee} {consts : Row} {args : List Expr} {q : Rel}
    (h : ((Rel.call f consts args q).den w db ch s o.full).errs = []) :
    (q.den w db (ch.kid 0) (s.at 0) o.full).errs = [] ∧ ∃ v : Nat → Value,
      (∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx,
        extRun w f consts s x.2 [rowOf (exprsOf w.env o.full args) x.1] = .ok [[v x.2]]) ∧
      ((Rel.call f consts args q).den w db ch s o.full).rows =
        (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx.map fun x => x.1 ++ [v x.2] := by
  have hg := (Rel.call f consts args q).den_good w db ch s o h
  have hd : (Rel.call f consts args q).den w db ch s o.full =
      let d := q.den w db (ch.kid 0) (s.at 0) o.full
      let fs := exprsOf w.env o.full args
      let a := Den.append (callAt w f consts fs s) (fun _ _ => []) ch.here.part ch.here.place d
      { a with errs := a.errs ++ errsOn fs d.reach } := rfl
  rw [hd] at h hg ⊢
  clear hd
  generalize q.den w db (ch.kid 0) (s.at 0) o.full = d at h hg ⊢
  generalize exprsOf w.env o.full args = fs at h hg ⊢
  simp only [Den.append] at h hg ⊢
  have hq : d.errs = [] := by
    simp only [Den.settle_errs, List.append_eq_nil_iff] at h; exact h.1.1.1
  simp only [Den.settle_ok, Bool.and_eq_true, List.all_eq_true] at hg
  have hb : (d.ok && d.rows.zipIdx.all fun x => (callAt w f consts fs s x.2 x.1.full).ok) = true := by
    simp only [Bool.and_eq_true, List.all_eq_true]; exact hg.1
  have hv : ∀ x ∈ d.rows.zipIdx, callAt w f consts fs s x.2 x.1.full = oneValue (extRun w f consts s x.2 [rowOf fs x.1]) ∧
      ∃ v, extRun w f consts s x.2 [rowOf fs x.1] = .ok [[v]] := by
    intro x hx
    have hok := hg.1.2 x hx
    unfold callAt at hok ⊢
    cases hr : fullRow? (cellsOf fs x.1.full) with
    | none => rw [hr] at hok; cases hok
    | some r =>
      obtain rfl := Den.rowOf_eq hr
      rw [hr] at hok
      refine ⟨rfl, ?_⟩
      match he : extRun w f consts s x.2 [rowOf fs x.1] with
      | .ok [[v]] => exact ⟨v, rfl⟩
      | .error _ | .ok [] | .ok ([] :: _) | .ok (_ :: _ :: _) | .ok [_ :: _ :: _] => simp [he, oneValue] at hok
  simp only [hb, Den.settle_true]
  refine ⟨hq, fun i => (oneValue (extRun w f consts s i [rowOf fs (d.rows.getD i [])])).val, fun x hx => ?_,
    List.map_congr_left fun x hx => ?_⟩
  all_goals
    obtain ⟨h1, v, h2⟩ := hv x hx
    have h3 : d.rows.getD x.2 [] = x.1 := by
      rw [List.getD_eq_getElem?_getD, List.mk_mem_zipIdx_iff_getElem?.1 hx]; rfl
    simp only [h1, h3, h2, oneValue, EDen.pure]

/-- The rows of a subquery in an expression: every outer row with the value of the subquery that is
evaluated for it, in which no error is possible. -/
theorem Rel.apply_rows {k : SubKind} {n : Nat} {sub q : Rel}
    (h : ((Rel.apply k n sub q).den w db ch s o.full).errs = []) :
    let one := fun (x : Row × Nat) => sub.den w db (ch.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1.full
    (q.den w db (ch.kid 0) (s.at 0) o.full).errs = [] ∧
      (∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx, (Den.subVal k (one x)).errs = []) ∧
      ((Rel.apply k n sub q).den w db ch s o.full).rows =
        (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx.map fun x => x.1 ++ [(Den.subVal k (one x)).val] := by
  intro one
  have hg := (Rel.apply k n sub q).den_good w db ch s o h
  simp only [Rel.den, Den.apply, Den.append] at h hg ⊢
  generalize q.den w db (ch.kid 0) (s.at 0) o.full = d at h hg ⊢
  simp only [Den.settle_errs, List.append_eq_nil_iff] at h
  simp only [Den.settle_ok, Bool.and_eq_true, List.all_eq_true] at hg
  have hb : (d.ok && d.rows.zipIdx.all fun x => (Den.subVal k (one x)).ok) = true := by
    simp only [Bool.and_eq_true, List.all_eq_true]; exact hg.1
  refine ⟨h.1.1.1, List.flatMap_eq_nil_iff.1 h.1.1.2, ?_⟩
  simp only [one] at hb ⊢
  simp only [hb, Den.settle_true]

/-- The rows of a row-wise table function: for every input row the world gives a result, whose
rows are appended to it. -/
theorem Rel.rowwise_rows {f : Callee} {consts : Row} {is : List Nat} {n : Nat} {q : Rel}
    (h : ((Rel.rowwise f consts is n q).den w db ch s o.full).errs = []) :
    (q.den w db (ch.kid 0) (s.at 0) o.full).errs = [] ∧
      (∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx, ∃ t, extRun w f consts s x.2 [Den.argRow is x.1] = .ok t) ∧
      ((Rel.rowwise f consts is n q).den w db ch s o.full).rows =
        (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx.flatMap fun x =>
          (Den.outRows (extRun w f consts s x.2 [Den.argRow is x.1])).map (x.1 ++ ·) := by
  simp only [Rel.den, Den.rowwise, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h ⊢
  refine ⟨h.1.1, fun x hx => ?_, trivial⟩
  have := h.1.2 x hx
  cases he : extRun w f consts s x.2 [Den.argRow is x.1] with
  | ok t => exact ⟨t, rfl⟩
  | error e => rw [he] at this; cases this

end

/-! ## Rows computed early come from the table -/

/-- `xs` is `ys` without some of its elements, in some order.

意味: `xs` は、`ys` からいくつかの要素を除いて並べ替えたもの。 -/
def Below {α : Type} (xs ys : List α) : Prop := ∃ l, l.Perm ys ∧ xs.Sublist l

namespace Below
variable {α β : Type} {xs ys zs : List α}

theorem refl (xs : List α) : Below xs xs := ⟨xs, .refl _, .refl _⟩
theorem of_sublist (h : xs.Sublist ys) : Below xs ys := ⟨ys, .refl _, h⟩
theorem of_perm (h : xs.Perm ys) : Below xs ys := ⟨xs, h, .refl _⟩

theorem trans (h : Below xs ys) (h' : Below ys zs) : Below xs zs := by
  obtain ⟨l, hl, hs⟩ := h
  obtain ⟨m, hm, hs'⟩ := h'
  obtain ⟨r, hr⟩ := hs'.exists_perm_append
  exact ⟨l ++ r, ((hl.append_right r).trans hr.symm).trans hm, hs.trans (List.sublist_append_left _ _)⟩

theorem mem (h : Below xs ys) {x : α} (hx : x ∈ xs) : x ∈ ys := by
  obtain ⟨l, hl, hs⟩ := h; exact hl.mem_iff.1 (hs.subset hx)

theorem map (f : α → β) (h : Below xs ys) : Below (xs.map f) (ys.map f) := by
  obtain ⟨l, hl, hs⟩ := h; exact ⟨l.map f, hl.map f, hs.map f⟩

theorem filterMap (f : α → Option β) (h : Below xs ys) : Below (xs.filterMap f) (ys.filterMap f) := by
  obtain ⟨l, hl, hs⟩ := h; exact ⟨l.filterMap f, hl.filterMap f, hs.filterMap f⟩

theorem append {xs' ys' : List α} (h : Below xs ys) (h' : Below xs' ys') : Below (xs ++ xs') (ys ++ ys') := by
  obtain ⟨l, hl, hs⟩ := h
  obtain ⟨l', hl', hs'⟩ := h'
  exact ⟨l ++ l', hl.append hl', hs.append hs'⟩

theorem left (h : Below (xs ++ ys) zs) : Below xs zs := (of_sublist (List.sublist_append_left _ _)).trans h
theorem right (h : Below (xs ++ ys) zs) : Below ys zs := (of_sublist (List.sublist_append_right _ _)).trans h

theorem group [DecidableEq β] {key : α → β} {g : β × List α} (h : g ∈ Den.groups key xs) (hx : Below xs ys) :
    Below g.2 ys := (of_sublist (Den.groups_sublist h)).trans hx

end Below

/-- **What an aggregate above may add up**: the values of the expression `f` on the kept rows and
on the early rows together are values of the list `vs`, each at most as often as there.

意味: 式 `f` の値を、結果の行と、早く計算されうる行の全体で集めても、値の並び `vs` にある回数より多くは現れない。
`vs` はふつう、元のテーブルの列の値である。 -/
def Den.Adds (d : Den) (f : CellFn) (vs : List Value) : Prop :=
  Below ((d.rows.map Row.full ++ d.late).filterMap fun c => (f c).cell) vs

theorem Den.Adds.settle {d : Den} {f : CellFn} {vs : List Value} (h : d.Adds f vs) (b : Bool) (p : Part) :
    (d.settle b p).Adds f vs := by
  cases b
  · exact (Below.of_sublist (by simpa only [Den.settle, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.nil_append] using (p.sub _).filterMap _)).trans h
  · exact h

section
variable {w : World} {db : Database} {ch : Choice} {s : Site} {out : Cells} {f : CellFn} {vs : List Value}

theorem Rel.scan_adds {n : String} {t : Table} (h : db n = some t) :
    ((Rel.scan n).den w db ch s out).Adds f (t.map fun r => (f r.full).val) := by
  obtain ⟨t', ht, he⟩ := Rel.scan_den (w := w) (ch := ch) (s := s) (out := out) h
  rw [he]; unfold Den.Adds
  simp only [List.append_nil, List.filterMap_map]
  refine .trans (.of_perm (ht.filterMap _)) (.of_sublist ?_)
  clear h he ht
  induction t with
  | nil => exact .slnil
  | cons r t ih =>
    simp only [List.filterMap_cons, List.map_cons, Function.comp_apply, EDen.cell]
    cases (f r.full).ok
    · exact ih.cons _
    · exact ih.cons_cons _

theorem Rel.filter_adds {p : Expr} {q : Rel} (h : (q.den w db (ch.kid 0) (s.under p.drops) out).Adds f vs) :
    ((Rel.filter p q).den w db ch s out).Adds f vs := by
  simp only [Rel.den, Den.filter, Den.Adds]
  generalize hd : (q.den w db (ch.kid 0) (s.under p.drops) out).settle _ _ = d
  have h : d.Adds f vs := hd ▸ h.settle _ _
  refine .trans (.filterMap _ ?_) h
  refine (Below.of_sublist ((List.Sublist.refl _).append ((ch.here.part 0).sub _))).trans (.of_perm ?_)
  rw [← List.append_assoc, ← List.map_append]
  exact ((List.filter_append_perm _ _).map _).append_right _

end

theorem Below.flatMap_both {α β : Type} {R F G : α → List β} : ∀ {xs : List α}, (∀ a ∈ xs, Below (R a ++ F a) (G a)) →
    Below (xs.flatMap R ++ xs.flatMap F) (xs.flatMap G)
  | [], _ => .refl _
  | a :: xs, h => by
    refine .trans (.of_perm ?_) ((h a List.mem_cons_self).append (Below.flatMap_both fun x hx => h x (List.mem_cons_of_mem _ hx)))
    simp only [List.flatMap_cons, List.append_assoc]
    exact .append_left _ (List.perm_append_comm_assoc _ _ _)

section
variable {w : World} {db : Database} {ch : Choice} {s : Site} {out : Cells} {f : CellFn} {vs : List Value}

/-- Left rows with at most one partner each: the values of the pairs, and of the rows without a
partner, are the values of the left rows. -/
theorem adds_left {outer : Bool} {wr : Nat} {m : Row → List Row} {xs : List Row}
    (hf : ∀ a ∈ xs, ∀ b : Cells, (f (a.full ++ b)).cell = (f a.full).cell) (hm : ∀ a ∈ xs, (m a).length ≤ 1) :
    Below (((xs.flatMap fun a => Den.leftRows outer wr a (m a)).map Row.full).filterMap (fun c => (f c).cell) ++
      ((if outer then [] else xs.filter fun a => (m a).isEmpty).map Row.full).filterMap fun c => (f c).cell)
      ((xs.map Row.full).filterMap fun c => (f c).cell) := by
  have h1 : ((xs.flatMap fun a => Den.leftRows outer wr a (m a)).map Row.full).filterMap (fun c => (f c).cell) =
      xs.flatMap fun a => ((Den.leftRows outer wr a (m a)).map Row.full).filterMap fun c => (f c).cell := by
    simp only [List.map_flatMap, List.filterMap_flatMap]
  have h2 : ((if outer then [] else xs.filter fun a => (m a).isEmpty).map Row.full).filterMap (fun c => (f c).cell) =
      xs.flatMap fun a => if !outer && (m a).isEmpty then (f a.full).cell.toList else [] := by
    clear hf hm h1
    cases outer <;> induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.filter_cons, Bool.not_false, Bool.true_and,
        Bool.not_true, Bool.false_and, List.map_nil, List.filterMap_nil, List.nil_append] at ih ⊢
      first
        | exact ih
        | (rw [← ih]; cases (m a).isEmpty <;> simp [List.filterMap_cons]; cases (f a.full).cell <;> rfl)
  have h3 : (xs.map Row.full).filterMap (fun c => (f c).cell) = xs.flatMap fun a => (f a.full).cell.toList := by
    clear hf hm h1 h2
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons, List.filterMap_cons, List.flatMap_cons, ← ih]; cases (f a.full).cell <;> rfl
  rw [h1, h2, h3]
  refine Below.flatMap_both fun a ha => .of_perm (.of_eq ?_)
  have hf := hf a ha
  have hfull : ∀ b : Row, Row.full (a ++ b) = a.full ++ b.full := fun b => by simp [Row.full]
  match hma : m a, hm a ha with
  | [], _ =>
    cases outer
    · simp [Den.leftRows]
    · simp only [Den.leftRows, List.isEmpty_nil, Bool.and_self, ↓reduceIte, List.map_cons, List.map_nil, hfull,
        List.filterMap_cons, List.filterMap_nil, hf, Bool.not_true, Bool.false_and, Bool.false_eq_true, List.append_nil]
      cases (f a.full).cell <;> rfl
  | [b], _ =>
    simp only [Den.leftRows, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      hfull, List.filterMap_cons, List.filterMap_nil, hf, Bool.and_false, List.append_nil]
    cases (f a.full).cell <;> rfl
  | _ :: _ :: _, h => simp at h

/-- A row finds at most one partner, if every partner has the key `k` and keys are unique.

**結合する相手の側のキーが一意なら、相手は高々 1 行である。** -/
theorem Den.matched_unique {β : Type} {on : CellFn} {a : Row} {ys : List Row} {key : Row → β} {k : β}
    (hn : (ys.map key).Nodup) (h : ∀ b ∈ ys, (on (Row.full (a ++ b))).val.isTrue = true → key b = k) :
    (Den.matched on a ys).length ≤ 1 := by
  have h1 : ((Den.matched on a ys).map key).Nodup := (List.filter_sublist.map key).nodup hn
  have h2 : ∀ b ∈ Den.matched on a ys, key b = k := fun b hb => h b (List.mem_filter.1 hb).1 (List.mem_filter.1 hb).2
  match hm : Den.matched on a ys with
  | [] => simp
  | [_] => simp
  | x :: y :: l =>
    rw [hm] at h1 h2
    have := (List.nodup_cons.1 h1).1
    exact absurd (List.mem_cons.2 (.inl ((h2 x (by simp)).trans (h2 y (by simp)).symm))) this

/-- The values of rows that all start with a row whose value is `v`, if there is at most one of them. -/
theorem adds_one {ps : List Cells} {v : Cell} (h : ∀ c ∈ ps, (f c).cell = v) (one : ps.length ≤ 1) :
    (ps.filterMap fun c => (f c).cell).Sublist v.toList := by
  match ps, one with
  | [], _ => exact List.nil_sublist _
  | [c], _ => rw [List.filterMap_cons, h c List.mem_cons_self]; cases v <;> exact .refl _
  | _ :: _ :: _, h => simp at h

theorem adds_each {α : Type} {xs : List α} {G : α → List Cells} {v : α → Cell}
    (h : ∀ a ∈ xs, ((G a).filterMap fun c => (f c).cell).Sublist (v a).toList) :
    ((xs.flatMap G).filterMap fun c => (f c).cell).Sublist (xs.filterMap v) := by
  induction xs with
  | nil => exact .refl _
  | cons a xs ih =>
    have e : (a :: xs).filterMap v = (v a).toList ++ xs.filterMap v := by rw [List.filterMap_cons]; cases v a <;> rfl
    rw [e, List.flatMap_cons, List.filterMap_append]
    exact (h a List.mem_cons_self).append (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem filterMap_lists {α : Type} {xs : List α} {v : α → Cell} : xs.filterMap v = xs.flatMap fun a => (v a).toList := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.filterMap_cons, List.flatMap_cons, ← ih]; cases v a <;> rfl

theorem Den.partners_append {on : CellFn} {a : Cells} {xs ys : List Cells} :
    Den.partners on a (xs ++ ys) = Den.partners on a xs ++ Den.partners on a ys := by simp only [Den.partners, List.map_append, List.filter_append]

/-- The rows of the right side that a row of the left side may be joined to, in this join or when this join is made before another: the result of the
right side, and for an inner join also its early rows. -/
def Den.others (k : JoinKind) (r : Den) : List Cells := r.rows.map Row.full ++ if k.outerLeft then [] else r.late

theorem Den.partners_rows {on : CellFn} {a : Row} {ys : List Row} :
    Den.partners on a.full (ys.map Row.full) = (Den.matched on a ys).map fun b => (a ++ b : Row).full := by
  have full : ∀ b : Row, a.full ++ b.full = (a ++ b : Row).full := fun b => by simp [Row.full]
  simp only [Den.partners, Den.matched, List.map_map, List.filter_map, Function.comp_def, full]

/-- Without early rows the partners are those of the result. A scan has none (`Rel.scan_late`). -/
theorem Den.others_rows {k : JoinKind} {r : Den} (h : r.late = []) : r.others k = r.rows.map Row.full := by
  rw [Den.others, h, ite_self, List.append_nil]

@[simp] theorem Rel.scan_late {n : String} : ((Rel.scan n).den w db ch s out).late = [] := by unfold Rel.den; split <;> rfl

/-- **A join that finds at most one partner for a row multiplies nothing**: an expression over
the left side can be added up above the join as in the left side. `hf`, `h0`: `f` reads
columns of the left side, and has no value without them. `one`: a row finds at most one partner, among the rows of the right side and, for an inner
join, those something in the right side drops: this join may be made first.

**相手が高々 1 つの結合（ディメンションの結合）は、左の行を増やさない。左の列の合計は、結合の上でも、早く計算される
場合も、元のテーブルの合計の一部である。** -/
theorem Rel.join_adds {k : JoinKind} {wl wr : Nat} {on : Expr} {l r : Rel} (hk : k.outerRight = false)
    (hl : (l.den w db (ch.kid 0) (s.left k) out).Adds f vs)
    (hf : ∀ a ∈ (l.den w db (ch.kid 0) (s.left k) out).rows.map Row.full ++ (l.den w db (ch.kid 0) (s.left k) out).late,
      ∀ b : Cells, (f (a ++ b)).cell = (f a).cell)
    (h0 : ∀ b : Cells, (f (absent wl ++ b)).cell = none)
    (one : ∀ a ∈ (l.den w db (ch.kid 0) (s.left k) out).rows.map Row.full ++ (l.den w db (ch.kid 0) (s.left k) out).late,
      (Den.partners (on.eval w.env out) a ((r.den w db (ch.kid 1) (s.right k) out).others k)).length ≤ 1) :
    ((Rel.join k wl wr on l r).den w db ch s out).Adds f vs := by
  simp only [Rel.den, Den.join, Den.Adds, hk, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  generalize l.den w db (ch.kid 0) (s.left k) out = l₀ at *
  generalize r.den w db (ch.kid 1) (s.right k) out = r₀ at *
  generalize (l₀.ok && r₀.ok && _) = ready
  have few : ∀ a ∈ l₀.rows, (Den.matched (on.eval w.env out) a r₀.rows).length ≤ 1 := fun a ha => by
    have h := one _ (List.mem_append_left _ (List.mem_map_of_mem ha))
    simp only [Den.others, Den.partners, List.map_append, List.filter_append, List.length_append] at h
    have e := congrArg List.length (Den.partners_rows (on := on.eval w.env out) (a := a) (ys := r₀.rows))
    simp only [Den.partners, List.length_map] at e
    omega
  cases hj : ch.here.joined
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have one' : ∀ a ∈ (l₀.settle ready (ch.here.part 1)).rows,
        (Den.matched (on.eval w.env out) a (r₀.settle ready (ch.here.part 2)).rows).length ≤ 1 := by
      cases ready
      · intro a ha; cases ha
      · exact few
    have hmem : ∀ a ∈ (l₀.settle ready (ch.here.part 1)).rows.map Row.full ++ (l₀.settle ready (ch.here.part 1)).late,
        a ∈ l₀.rows.map Row.full ++ l₀.late := by
      cases ready
      · intro a ha; exact ((ch.here.part 1).sub _).subset (by simpa [Den.settle] using ha)
      · exact fun _ h => h
    have hl' := hl.settle ready (ch.here.part 1)
    generalize l₀.settle ready (ch.here.part 1) = L at *
    generalize r₀.settle ready (ch.here.part 2) = R at *
    refine .trans (.filterMap _ (.append (.refl _) (.of_sublist ((ch.here.part 0).sub _)))) (.trans ?_ hl')
    have hr : ∀ (on : CellFn) (rows : List Row) (xs : List Cells),
        (xs.map (Den.fillR false wl on rows)).filterMap (fun c => (f c).cell) = [] := fun on rows xs => by
      simp [Den.fillR, List.filterMap_map, Function.comp_def, h0]
    have hb : ∀ (keep : Bool) (on : CellFn) (rows : List Row) (xs : List Cells), (∀ a ∈ xs, a ∈ L.rows.map Row.full ++ L.late) →
        (xs.map (Den.fillL keep wr on rows)).filterMap (fun c => (f c).cell) = xs.filterMap fun c => (f c).cell := fun keep on rows xs h => by
      rw [List.filterMap_map]
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        rw [List.filterMap_cons, List.filterMap_cons, ih fun a ha => h a (List.mem_cons_of_mem _ ha), Function.comp_apply, Den.fillL,
          hf a (hmem a (h a List.mem_cons_self))]
    simp only [List.filterMap_append, hr, List.append_nil]
    rw [hb _ _ _ _ (by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · split at ha
        · cases ha
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
          exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.1 hx).1)
      · exact List.mem_append_right _ ha)]
    have := adds_left (outer := k.outerLeft) (wr := wr) (f := f) (m := fun a => Den.matched (on.eval w.env out) a R.rows)
      (fun a ha b => hf _ (hmem _ (List.mem_append_left _ (List.mem_map_of_mem ha))) b) one'
    rw [List.filterMap_append, ← List.append_assoc]
    refine .append ?_ (.refl _)
    cases hko : k.outerLeft <;> simpa [hko] using this
  · -- this join made before another one
    simp only [↓reduceIte]
    refine .trans ?_ hl
    have hp : ∀ a ∈ l₀.rows.map Row.full ++ l₀.late, ∀ bs, ∀ c ∈ Den.partners (on.eval w.env out) a bs, (f c).cell = (f a).cell := fun a ha bs c hc => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hc).1; exact hf a ha b
    have hr : Below ((((l₀.settle ready (ch.here.part 1)).rows.flatMap fun a => Den.leftRows k.outerLeft wr a
          (Den.matched (on.eval w.env out) a (r₀.settle ready (ch.here.part 2)).rows)).map Row.full).filterMap (fun c => (f c).cell))
        (((l₀.rows.flatMap fun a => Den.leftRows k.outerLeft wr a (Den.matched (on.eval w.env out) a r₀.rows)).map Row.full).filterMap fun c => (f c).cell) := by
      cases ready
      · exact .of_sublist (List.nil_sublist _)
      · exact .refl _
    rw [List.filterMap_append]
    refine .trans (.append hr (.of_sublist (((ch.here.part 0).sub _).filterMap _))) ?_
    rw [List.map_flatMap, List.filterMap_append, List.filterMap_map]
    have hw : ∀ a ∈ l₀.rows, ∀ c ∈ (Den.leftRows k.outerLeft wr a (Den.matched (on.eval w.env out) a r₀.rows)).map Row.full,
        (f c).cell = (f a.full).cell := fun a ha c hc => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      obtain ⟨b, rfl⟩ : ∃ b, x = a ++ b := by
        unfold Den.leftRows at hx; split at hx
        · exact ⟨_, List.mem_singleton.1 hx⟩
        · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; exact ⟨b, rfl⟩
      rw [show (a ++ b : Row).full = a.full ++ b.full from List.map_append]
      exact hf _ (List.mem_append_left _ (List.mem_map_of_mem ha)) _
    have inL : ∀ {a}, a ∈ l₀.rows → a.full ∈ l₀.rows.map Row.full ++ l₀.late := fun ha => List.mem_append_left _ (List.mem_map_of_mem ha)
    cases k with
    | full => cases hk
    | inner =>
      simp only [Den.reordered, List.flatMap_map, List.filterMap_append, Den.others, JoinKind.outerLeft, Bool.false_eq_true, ↓reduceIte] at one hw ⊢
      rw [← List.append_assoc]
      refine .append ?_ (.of_sublist (adds_each fun x hx => adds_one (hp x (List.mem_append_right _ hx) _) (one x (List.mem_append_right _ hx))))
      rw [List.filterMap_flatMap, List.filterMap_flatMap, filterMap_lists]
      refine Below.flatMap_both fun a ha => ?_
      rw [← List.filterMap_append]
      refine .of_sublist (adds_one (fun c hc => (List.mem_append.1 hc).elim (hw a ha c) (hp _ (inL ha) _ c)) ?_)
      have := one _ (inL ha)
      rw [Den.partners_append, Den.partners_rows, List.length_append, List.length_map] at this
      simpa [Den.leftRows] using this
    | left =>
      simp only [Den.reordered, Den.others, JoinKind.outerLeft, ↓reduceIte, List.append_nil] at one hw ⊢
      refine .of_sublist (.append (adds_each fun a ha => adds_one (hw a ha) ?_) (adds_each fun x hx => adds_one (fun c hc => ?_) ?_))
      · have := few a ha
        unfold Den.leftRows; split <;> simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.length_map] <;> omega
      · rcases List.mem_append.1 hc with hc | hc
        · exact hp x (List.mem_append_right _ hx) _ c hc
        · split at hc
          · rw [List.mem_singleton.1 hc]; exact hf x (List.mem_append_right _ hx) _
          · cases hc
      · have := one x (List.mem_append_right _ hx)
        split
        · rename_i hu
          have : Den.partners (on.eval w.env out) x (r₀.rows.map Row.full) = [] := by
            refine List.filter_eq_nil_iff.2 fun c hc => ?_
            simp only [Den.unmatched, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hu
            obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
            rw [(hu.2 _ (List.mem_map_of_mem hy)).2]; exact Bool.false_ne_true
          simp [this]
        · simpa using this

end

/-! ## Sums -/

/-- **Every sum of values from this column fits INT64**, in whatever order it is formed.

意味: 列の値のうち正のものの合計と、負のものの合計が、どちらも INT64 に収まること。このとき、列のどの一部の
合計も、どの順序で足しても、桁あふれしない。 -/
def SumFits (vs : List Value) : Prop := InInt64 (posSum vs) ∧ InInt64 (negSum vs)

theorem sum_perm {l l' : List Int} (h : l.Perm l') : l.sum = l'.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ h h' => exact h.trans h'

theorem sums_nonNull : ∀ vs : List Value, posSum (nonNull vs) = posSum vs ∧ negSum (nonNull vs) = negSum vs ∧
    sumInt (nonNull vs) = sumInt vs
  | [] => ⟨rfl, rfl, rfl⟩
  | v :: vs => by
    have ih := sums_nonNull vs
    cases v <;> simp_all [nonNull, posSum, negSum, sumInt, intOf]

theorem SumFits.below {vs us : List Value} (h : Below vs us) (hu : SumFits us) : SumFits vs := by
  obtain ⟨l, hp, hs⟩ := h
  have h1 : posSum l = posSum us := sum_perm (hp.map _)
  have h2 : negSum l = negSum us := sum_perm (hp.map _)
  have h3 := sum_mono hs
  have h4 := sum_signs vs
  unfold SumFits InInt64 int64Min int64Max at *
  omega

theorem SumFits.safe {D : Decls} {rows : List Row} (h : SumFits (firstCol rows)) : AggFn.sum.Safe D rows := by
  simp only [AggFn.Safe, (sums_nonNull _).1, (sums_nonNull _).2.1]; exact h

/-- 題名: INT64 の列の SUM が桁あふれしなければ、AVG も桁あふれしない -/
theorem SumFits.avg {D : Decls} {rows : List Row} (ht : ∀ r ∈ rows, r.Typed [.int64]) (h : SumFits (firstCol rows)) :
    (AggFn.lib .openAvg).Safe D rows :=
  errUnless_nil.2 (Bool.and_eq_true_iff.2 ⟨allSmall_exact (.inl rfl) ht, decide_eq_true h⟩)

/-- The value of SUM as a number (NULL counts as 0) is the sum of the values. -/
theorem sumDen_val {vs : List Value} (h : (sumDen vs).errs = []) : intOf (sumDen vs).val = sumInt vs := by
  have hg := sumDen_good vs h
  rw [← (sums_nonNull vs).2.2]
  unfold sumDen at h hg ⊢
  simp only at h hg ⊢
  split at h
  · cases h
  · rename_i h1
    rw [ite_eq_right h1] at hg ⊢
    split
    · rename_i h2; rw [List.isEmpty_iff.1 h2]; rfl
    · rename_i h2
      rw [ite_eq_right h2] at hg
      simp only [decide_eq_true_eq] at hg
      simp only [hg, ↓reduceIte]; rfl

theorem fullRows_cells {f : CellFn} : ∀ {g : List Cells} {rows : List Row}, fullRows? (g.map (cellsOf [f])) = some rows →
    firstCol rows = g.filterMap fun c => (f c).cell
  | [], rows, h => by simp only [List.map_nil, fullRows?, Option.some.injEq] at h; subst h; rfl
  | c :: g, rows, h => by
    simp only [List.map_cons, fullRows?] at h
    split at h
    · rename_i r rs h1 h2
      cases h
      have ih := fullRows_cells (g := g) h2
      simp only [firstCol, List.map_cons, List.filterMap_cons] at ih ⊢
      simp only [cellsOf, List.map_cons, List.map_nil] at h1
      cases hc : (f c).cell with
      | none => rw [hc] at h1; cases h1
      | some v => rw [hc] at h1; simp only [fullRow?, Option.map_some, Option.some.injEq] at h1; subst h1; rw [← ih]; rfl
    · cases h

/-- **The risk of a SUM.** If every part of `vs` can be summed, and the rows below add up to
values of `vs` only, no SUM fails, neither for the groups of the result nor for early ones.
`f` is the argument of the SUM.

**元の列全体の合計が収まるという前提だけで、どのグループの合計も、早く計算される合計も、桁あふれしない。** -/
theorem SumFits.risks {D : Decls} {d : Den} {f : CellFn} {vs : List Value} (h : d.Adds f vs) (hf : SumFits vs)
    (keys : List CellFn) (p : Part) {fs : List CellFn} (hfs : f ∈ fs) :
    (d.ready fs = true → ∀ g ∈ Den.keptGroups keys d.rows, AggFn.sum.Safe D (g.2.map (rowOf [f]))) ∧
      ∀ g ∈ Den.groups (cellsOf keys) (d.settle (d.ready fs) p).late, ∀ rows, fullRows? (g.2.map (cellsOf [f])) = some rows →
        AggFn.sum.Safe D rows := by
  constructor
  · intro hr g hg
    apply SumFits.safe
    have hb : Below g.2 d.rows := by
      unfold Den.keptGroups at hg
      split at hg
      · rw [List.mem_singleton.1 hg]; exact .refl _
      · exact Below.group hg (.refl _)
    have hs := ((hb.map Row.full).filterMap fun c => (f c).cell).trans
      ((Below.of_sublist (List.sublist_append_left _ (d.late.filterMap fun c => (f c).cell))).trans
        (by simpa only [Den.Adds, List.filterMap_append] using h))
    refine SumFits.below ?_ hf
    have he : firstCol (g.2.map (rowOf [f])) = (g.2.map Row.full).filterMap fun c => (f c).cell := by
      have : ∀ r ∈ g.2, (f r.full).ok = true := fun r hr' => by
        simp only [Den.ready, Bool.and_eq_true, List.all_eq_true, rowOk] at hr
        exact hr.2 r (hb.mem hr') f hfs
      clear hs hb hg
      generalize g.2 = xs at this ⊢
      induction xs with
      | nil => rfl
      | cons r xs ih =>
        have h1 := this r List.mem_cons_self
        simp only [firstCol, List.map_cons, List.filterMap_cons, EDen.cell, h1, ↓reduceIte] at ih ⊢
        rw [ih fun r hr => this r (List.mem_cons_of_mem _ hr)]; rfl
    rw [he]; exact hs
  · intro g hg rows hr
    apply SumFits.safe
    rw [fullRows_cells hr]
    have hall : Below ((d.settle (d.ready fs) p).late.filterMap fun c => (f c).cell) vs :=
      (Below.of_sublist (List.sublist_append_right (((d.settle (d.ready fs) p).rows.map Row.full).filterMap fun c => (f c).cell) _)).trans
        (by simpa only [Den.Adds, List.filterMap_append] using h.settle (d.ready fs) p)
    exact SumFits.below (((Below.group hg (.refl _)).filterMap _).trans hall) hf

/-! ## Groups -/

theorem sum_filter_split {α : Type} (f : α → Int) (p : α → Bool) : ∀ l : List α,
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter fun r => !p r).map f).sum
  | [] => rfl
  | r :: l => by
    have := sum_filter_split f p l
    cases h : p r <;> simp [h, this] <;> omega

/-- **The rows of a table, group by group, add up to the table**: nothing is counted twice and
nothing is lost.

**グループごとの合計を足し合わせると、表全体の合計になる。二重に数えることも、漏れることも無い。** -/
theorem sum_groups {α β : Type} [DecidableEq β] (f : α → Int) (key : α → β) : ∀ (ks : List β) (rows : List α), ks.Nodup →
    (∀ r ∈ rows, key r ∈ ks) → (ks.map fun k => ((Den.groupOf key rows k).map f).sum).sum = (rows.map f).sum
  | [], rows, _, h => by
    cases rows with
    | nil => rfl
    | cons r _ => simpa using h r List.mem_cons_self
  | k :: ks, rows, hn, h => by
    have hn := List.nodup_cons.1 hn
    have hrec := sum_groups f key ks (rows.filter fun r => !decide (key r = k)) hn.2 fun r hr => by
      have := List.mem_filter.1 hr
      have hk := h r this.1
      simp only [List.mem_cons] at hk
      exact hk.resolve_left (by simpa using this.2)
    rw [sum_filter_split f (fun r => decide (key r = k)) rows, ← hrec, List.map_cons, List.sum_cons]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun k' hk' => ?_)
    congr 2
    simp only [Den.groupOf, List.filter_filter]
    refine List.filter_congr fun r _ => ?_
    by_cases hr : key r = k'
    · have : k' ≠ k := fun he => hn.1 (he ▸ hk')
      simp [hr, this]
    · simp [hr]

theorem zipIdx_map_with {α β : Type} (f : α → β) (l : List α) (n : Nat) :
    ((l.zipIdx n).map fun x => f x.1) = l.map f := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => simp only [List.zipIdx_cons, List.map_cons, ih]

/-- The rows of a GROUP BY whose aggregates do not depend on the number of the group (no
external call and no order among them): one row for every key. -/
theorem keptGroups_rows {keys : List CellFn} (hk : keys ≠ []) {vals : List Row → Row} {v : Nat → List Row → Row}
    (hv : ∀ i g, v i g = vals g) (rows : List Row) :
    ((Den.keptGroups keys rows).zipIdx.map fun x => x.1.1 ++ v x.2 x.1.2) =
      (Den.keysOf (rowOf keys) rows).map fun k => k ++ vals (Den.groupOf (rowOf keys) rows k) := by
  have : keys.isEmpty = false := by cases keys <;> simp_all
  simp only [Den.keptGroups, this, Bool.false_eq_true, ↓reduceIte, hv]
  rw [zipIdx_map_with (fun x : Row × List Row => x.1 ++ vals x.2)]
  simp only [Den.groups, List.map_map]; rfl

/-! ## ROW_NUMBER() = 1 -/

theorem numbered_filter (n : Nat) (f : Nat → EDen) :
    ∀ (s : List Row) (i : Nat), (∀ r ∈ s, r.length = n) → (∀ j < i + s.length, (f j).val = some (.int (j + 1))) →
      ((s.zipIdx i).map fun x => x.1 ++ [(f x.2).val]).filter (fun r => decide (r[n]? = some (some (.int 1)))) =
        if i = 0 then (s.head?.toList.map (· ++ [some (.int 1)])) else []
  | [], i, _, _ => by simp
  | r :: s, i, h, hf => by
    have hr := h r List.mem_cons_self
    have ih := numbered_filter n f s (i + 1) (fun r hr => h r (List.mem_cons_of_mem _ hr))
      fun j hj => hf j (by simp only [List.length_cons]; omega)
    have hi := hf i (by simp only [List.length_cons]; omega)
    simp only [List.zipIdx_cons, List.map_cons, List.filter_cons, ih, hi]
    have : (r ++ [some (Datum.int ((i : Int) + 1))])[n]? = some (some (.int ((i : Int) + 1))) := by
      rw [← hr]; simp
    simp only [this]
    by_cases hi : i = 0
    · subst hi; simp
    · have : ¬ ((i : Int) + 1 = 1) := by omega
      simp [hi, this]

theorem sizeDen_val {k : SizeKind} {n : Nat} (h : (sizeDen k n).errs = []) : (sizeDen k n).val = some (.int n) := by
  unfold sizeDen at h ⊢; split at h
  · simp [*, EDen.pure]
  · cases h

/-- The number of the row at position `i` of a partition. -/
def numberDen (i : Nat) : EDen := sizeDen .rowNumber (i + 1)

theorem number_val (i : Nat) (h : (numberDen i).errs = []) : (numberDen i).val = some (.int ((i : Int) + 1)) := by
  unfold numberDen at h ⊢; rw [sizeDen_val h]; simp

section
attribute [local irreducible] numberDen

/-- What ROW_NUMBER() = 1 keeps, partition by partition. `n` is the number of columns before the
number, `num` computes the numbers. -/
theorem first_rows {part order : Row → Row} {dirs : List Dir} {sh : Nat → Shuffle Row} {rows : List Row} {n : Nat}
    {num : Nat → EDen} (hv : ∀ i, (num i).errs = [] → (num i).val = some (.int ((i : Int) + 1)))
    (hf : ∀ x ∈ Den.windowOf part order dirs sh (fun _ _ i => num i) id rows, x.2.errs = [])
    (hn : ∀ r ∈ rows, r.length = n) :
    ((Den.windowOf part order dirs sh (fun _ _ i => num i) id rows).map fun x => x.1 ++ [x.2.val]).filter
        (fun r => decide (r[n]? = some (some (.int 1)))) =
      (Den.keysOf part rows).zipIdx.flatMap fun k =>
        (Den.sorted order dirs (sh k.2) (Den.groupOf part rows k.1)).head?.toList.map (· ++ [some (.int 1)]) := by
  have hf' : ∀ a d, (a, d) ∈ Den.windowOf part order dirs sh (fun _ _ i => num i) id rows →
      d.errs = [] := fun a d h => hf _ h
  have hval : ∀ k ∈ (Den.keysOf part rows).zipIdx, ∀ j < (Den.sorted order dirs (sh k.2) (Den.groupOf part rows k.1)).length,
      (num j).val = some (.int (j + 1)) := by
    intro k hk j hj
    refine hv _ (hf' (Den.sorted order dirs (sh k.2) (Den.groupOf part rows k.1))[j] _ (List.mem_flatMap.2 ⟨((k.1, Den.groupOf part rows k.1), k.2), ?_,
      List.mem_map.2 ⟨(_, j), List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hj), rfl⟩⟩))
    have := List.mk_mem_zipIdx_iff_getElem?.1 (show (k.1, k.2) ∈ _ from hk)
    exact List.mk_mem_zipIdx_iff_getElem?.2 (by simp [Den.groups, this])
  simp only [Den.windowOf, Den.groups, List.map_flatMap, List.filter_flatMap, List.zipIdx_map, List.flatMap_map]
  refine congrArg List.flatten (List.map_congr_left fun k hk => ?_)
  have hp := Den.sorted_perm order dirs (sh k.2) (Den.groupOf part rows k.1)
  have := numbered_filter n num (Den.sorted order dirs (sh k.2) (Den.groupOf part rows k.1)) 0
    (fun r hr => hn r (Den.mem_groupOf.1 (hp.mem_iff.1 hr)).1) fun j hj => hval k hk j (by simpa using hj)
  simpa [Function.comp_def] using this

theorem winRun_rowNumber {w : World} {ch : Choice} {s : Site} {j : Nat} {rows : List Row} {i : Nat} :
    winRun w .rowNumber ch s j rows i = numberDen i := by simp only [winRun, WinFn.run, numberDen]

/-- `col k = 1` on a row whose column `k` is the number `i`. -/
theorem rowNumber_cond {env : Env} {out : Cells} {r : Row} {k : Nat} {i : Int} (h : r[k]? = some (some (.int i))) :
    ((Expr.conn false [.call .eq [.col k, .lit .int64 (some (.int 1))]]).eval env out r.full).val.isTrue = decide (i = 1) := by
  have hc : cellAt r.full k = .pure (some (.int i)) := by simp [cellAt, Row.full, h]
  by_cases hi : i = 1 <;>
    simp [Expr.eval, Expr.evalList, hc, EDen.call, EDen.ofRes, EDen.pure, Fn.app, cmp, strict2, eqD, EDen.conn,
      EDen.is, Value.isBoolish, Value.isTrue, hi]

/-- The rows that carry the number 1: what `Rel.first_rows` and `Rel.first_rows_named` have in common. `p` is TRUE on the number 1 only. -/
private theorem window_firsts {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row} {part : List Expr}
    {order : List (Expr × Dir)} {q : Rel} {n : Nat} {p : Row → Bool}
    (h : ((Rel.window part order .rowNumber [] q).den w db ch s o.full).errs = [])
    (hn : ∀ r ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows, r.length = n)
    (hp : ∀ r : Row, r.length = n → ∀ i : Int, p (r ++ [some (.int i)]) = decide (i = 1)) :
    let rows := (q.den w db (ch.kid 0) (s.at 0) o.full).rows
    let key := rowOf (exprsOf w.env o.full part)
    (q.den w db (ch.kid 0) (s.at 0) o.full).errs = [] ∧
    ∃ kept : Table, (((Rel.window part order .rowNumber [] q).den w db ch s o.full).rows.filter p) = kept.map (· ++ [some (.int 1)]) ∧
      (kept.map key).Nodup ∧ (∀ r ∈ rows, ∃ k ∈ kept, key k = key r) ∧
      ∀ k ∈ kept, k ∈ rows ∧ ∀ r ∈ rows, key r = key k →
        keysLe (order.map (·.2)) (rowOf (exprsOf w.env o.full (order.map (·.1))) k)
          (rowOf (exprsOf w.env o.full (order.map (·.1))) r) = true := by
  intro rows key
  obtain ⟨h3, h4, h5⟩ := Rel.window_rows h
  simp only [winRun_rowNumber] at h4 h5
  refine ⟨h3, ?_⟩
  let ord := rowOf (exprsOf w.env o.full (order.map (·.1)))
  let sorted := fun k : Row × Nat => Den.sorted ord (order.map (·.2)) (ch.here.order (2 * k.2)) (Den.groupOf key rows k.1)
  have hrows := Core.first_rows (part := key) (order := ord) (dirs := order.map (·.2))
    (sh := fun j => ch.here.order (2 * j)) (rows := rows) number_val h4 hn
  -- the first row of a partition
  have hhead : ∀ k ∈ (Den.keysOf key rows).zipIdx, ∃ f, (sorted k).head? = some f ∧ f ∈ rows ∧ key f = k.1 ∧
      ∀ r ∈ rows, key r = k.1 → keysLe (order.map (·.2)) (ord f) (ord r) = true := by
    intro k hk
    obtain ⟨r, hr, hrk⟩ := Den.mem_keysOf.1 (List.fst_mem_of_mem_zipIdx hk)
    have hp := Den.sorted_perm ord (order.map (·.2)) (ch.here.order (2 * k.2)) (Den.groupOf key rows k.1)
    have hs := Den.sorted_pairwise (order := ord) (dirs := order.map (·.2)) (fun a => by simp [ord, rowOf, exprsOf])
      (ch.here.order (2 * k.2)) (Den.groupOf key rows k.1)
    cases hc : sorted k with
    | nil => exact absurd (hp.mem_iff.2 (Den.mem_groupOf.2 ⟨hr, hrk⟩)) (by rw [show Den.sorted .. = [] from hc]; simp)
    | cons f rest =>
      rw [show Den.sorted .. = f :: rest from hc] at hp hs
      have hf := Den.mem_groupOf.1 (hp.mem_iff.1 List.mem_cons_self)
      refine ⟨f, rfl, hf.1, hf.2, fun r hr hrk => ?_⟩
      rcases List.mem_cons.1 (hp.mem_iff.2 (Den.mem_groupOf.2 ⟨hr, hrk⟩)) with rfl | hm
      · rcases keysLe_total (order.map (·.2)) (ord r) (ord r) with h | h <;> exact h
      · exact (List.pairwise_cons.1 hs).1 r hm
  refine ⟨(Den.keysOf key rows).zipIdx.flatMap fun k => (sorted k).head?.toList, ?_, ?_, ?_, ?_⟩
  · rw [h5, List.map_flatMap]
    refine .trans (List.filter_congr fun r hr => ?_) hrows
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    have hl : x.1.length = n := by
      obtain ⟨j, k, g, i, hg, hi, -⟩ := Den.mem_windowOf hx
      exact hn _ (Den.sorted_group hg _ (List.mem_of_getElem? hi))
    obtain ⟨i, hi⟩ : ∃ i : Int, x.2.val = some (.int i) := by
      obtain ⟨j, k, g, i, -, -, hv⟩ := Den.mem_windowOf hx
      have he := h4 x hx
      rw [hv] at he ⊢
      exact ⟨(i : Int) + 1, number_val _ he⟩
    rw [hi, hp x.1 hl i]; by_cases h1 : i = 1 <;> simp [← hl, h1]
  · have : ((Den.keysOf key rows).zipIdx.flatMap fun k => (sorted k).head?.toList).map key = Den.keysOf key rows := by
      refine .trans ?_ (List.zipIdx_map_fst 0 (Den.keysOf key rows))
      rw [List.map_flatMap, List.map_eq_flatMap]
      refine congrArg List.flatten (List.map_congr_left fun k hk => ?_)
      obtain ⟨f, hf, -, hk', -⟩ := hhead k hk
      simp [hf, hk']
    rw [this]; exact Den.keysOf_nodup
  · intro r hr
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ((Den.mem_keysOf (key := key)).2 ⟨r, hr, rfl⟩)
    have hk : (key r, i) ∈ (Den.keysOf key rows).zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 hi
    obtain ⟨f, hf, -, hk', -⟩ := hhead _ hk
    exact ⟨f, List.mem_flatMap.2 ⟨_, hk, by simp [hf]⟩, hk'⟩
  · intro f hf
    obtain ⟨k, hk, hf⟩ := List.mem_flatMap.1 hf
    obtain ⟨f', hf', h1, h2, h3⟩ := hhead k hk
    obtain rfl : f = f' := by simpa [hf'] using hf
    exact ⟨h1, fun r hr he => h3 r hr (he.trans h2)⟩

/-- **ROW_NUMBER() = 1 keeps one first row of every partition.** `n` is the number of columns of
`q`. Which of several first rows is kept is not determined.

**`QUALIFY ROW_NUMBER() OVER (PARTITION BY … ORDER BY …) = 1` は、区画ごとに 1 行だけを残す。残る行は、その区画の行の
うち、並べる順で他のどの行にも後れない行である。同順位の行が複数あるとき、どれが残るかは決まらない。**

It asks that no error is possible (`h`) and that the condition is the comparison of the number with 1 and nothing else.

`one` is the number 1 as the plan writes it. -/
theorem Rel.first_rows {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row} {part : List Expr}
    {order : List (Expr × Dir)} {q : Rel} {n : Nat} {one : Value}
    (h : ((Rel.filter (.conn false [.call .eq [.col n, .lit .int64 one]])
      (.window part order .rowNumber [] q)).den w db ch s o.full).errs = [])
    (hn : ∀ r ∈ (q.den w db ((ch.kid 0).kid 0) ((s.under true).at 0) o.full).rows, r.length = n) (h1 : one = some (.int 1) := by rfl) :
    let rows := (q.den w db ((ch.kid 0).kid 0) ((s.under true).at 0) o.full).rows
    let key := rowOf (exprsOf w.env o.full part)
    (q.den w db ((ch.kid 0).kid 0) ((s.under true).at 0) o.full).errs = [] ∧
    ∃ kept : Table, ((Rel.filter (.conn false [.call .eq [.col n, .lit .int64 one]])
        (.window part order .rowNumber [] q)).den w db ch s o.full).rows = kept.map (· ++ [some (.int 1)]) ∧
      (kept.map key).Nodup ∧ (∀ r ∈ rows, ∃ k ∈ kept, key k = key r) ∧
      ∀ k ∈ kept, k ∈ rows ∧ ∀ r ∈ rows, key r = key k →
        keysLe (order.map (·.2)) (rowOf (exprsOf w.env o.full (order.map (·.1))) k)
          (rowOf (exprsOf w.env o.full (order.map (·.1))) r) = true := by
  subst h1
  obtain ⟨h1, h2⟩ := Rel.filter_rows h
  rw [h2]
  exact window_firsts h1 hn fun r hr i => rowNumber_cond (by simp [← hr])

/-- 題名: `WITH x AS (SELECT …, ROW_NUMBER() OVER (…) AS rn …) … WHERE rn = 1` は、区画ごとに 1 行だけを残す

**`Rel.first_rows` where a SELECT list stands between the condition and the window**, which is how a WITH query with a named row number is written.

エラーが起こりえないこと（`h`）と、条件が「番号の列 = 1」だけであることを求める。

残る行は、その区画の行のうち、並べる順で他のどの行にも後れない行である。同順位の行が複数あるとき、どれが残るかは決まらない。

変数:
* `q`、`n` — 番号を付ける前の問い合わせと、その列の数。番号は、位置 `n` の列になる
* `es`、`k` — 間の SELECT の式の並びと、その中の番号の列の位置
* `kept` — 残った、`q` の行。結果の行は、それぞれに番号 1 を足してから `es` を計算したものである
* `hk` — `es` の `k` 番目が番号の列であること。`rfl` で決まる
* `one` — 計画の書く数 1 -/
theorem Rel.first_rows_named {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row} {part es : List Expr}
    {order : List (Expr × Dir)} {q : Rel} {n k : Nat} {one : Value}
    (h : ((Rel.filter (.conn false [.call .eq [.col k, .lit .int64 one]])
      (.project es (.window part order .rowNumber [] q))).den w db ch s o.full).errs = [])
    (hn : ∀ r ∈ (q.den w db (((ch.kid 0).kid 0).kid 0) (((s.under true).at 0).at 0) o.full).rows, r.length = n)
    (hk : es[k]? = some (.col n) := by rfl) (h1 : one = some (.int 1) := by rfl) :
    let rows := (q.den w db (((ch.kid 0).kid 0).kid 0) (((s.under true).at 0).at 0) o.full).rows
    let key := rowOf (exprsOf w.env o.full part)
    (q.den w db (((ch.kid 0).kid 0).kid 0) (((s.under true).at 0).at 0) o.full).errs = [] ∧
    ∃ kept : Table, ((Rel.filter (.conn false [.call .eq [.col k, .lit .int64 one]])
        (.project es (.window part order .rowNumber [] q))).den w db ch s o.full).rows =
          kept.map (fun r => rowOf (exprsOf w.env o.full es) (r ++ [some (.int 1)])) ∧
      (kept.map key).Nodup ∧ (∀ r ∈ rows, ∃ k ∈ kept, key k = key r) ∧
      ∀ k ∈ kept, k ∈ rows ∧ ∀ r ∈ rows, key r = key k →
        keysLe (order.map (·.2)) (rowOf (exprsOf w.env o.full (order.map (·.1))) k)
          (rowOf (exprsOf w.env o.full (order.map (·.1))) r) = true := by
  subst h1
  obtain ⟨h1, h2⟩ := Rel.filter_rows h
  obtain ⟨h3, h4⟩ := Rel.project_rows h1
  obtain ⟨h5, kept, hr, hh⟩ := window_firsts h3 hn (p := fun r => ((Expr.conn false [.call .eq [.col k, .lit .int64 (some (.int 1))]]).eval w.env o.full
    (Row.full (rowOf (exprsOf w.env o.full es) r))).val.isTrue) fun r hr i =>
      rowNumber_cond (by simp [rowOf, exprsOf, hk, Expr.eval, cellAt, Row.full, ← hr, EDen.pure])
  refine ⟨h5, kept, ?_, hh⟩
  rw [h2, h4, List.filter_map]
  exact (congrArg _ hr).trans (by rw [List.map_map]; rfl)

end

/-! ## A pipeline of one table -/

theorem Rel.inline_none : ∀ q : Rel, q.inline (fun _ => none) = q
  | .scan _ | .values _ _ => rfl
  | .filter _ q | .project _ q | .agg _ _ q | .window _ _ _ _ q | .unnest _ _ q | .distinct q | .limit _ _ q
  | .call _ _ _ q | .rowwise _ _ _ _ q | .table _ _ q => by simp only [Rel.inline, Rel.inline_none q]
  | .join _ _ _ _ l r | .union l r => by simp only [Rel.inline, Rel.inline_none l, Rel.inline_none r]
  | .apply _ _ sub q => by simp only [Rel.inline, Rel.inline_none sub, Rel.inline_none q]
  | .recur _ b st => by simp only [Rel.inline, ite_self, Rel.inline_none b, Rel.inline_none st]

/-- A run of a pipeline of one table. -/
theorem Closure.run_single {E : RunWorld} {n : String} {q : Rel} {ts : List SqlType} {b : Bool} {db : Database} (st : Nat → Step) :
    let cols : Delivery := ⟨ts, b, none⟩
    ((Views.plan [] q).answer cols (E.at n) db (st 0).choice n).errs ⊆ (Closure.run E [(n, .result q cols)] n st db).errs ∧
    (((Views.plan [] q).answer cols (E.at n) db (st 0).choice n).errs = [] →
      (Closure.run E [(n, .result q cols)] n st db).errs = [] ∧
      ((Views.plan [] q).answer cols (E.at n) db (st 0).choice n).rows.Perm (Closure.run E [(n, .result q cols)] n st db).rows) := by
  intro cols
  have hg : ((Views.plan [] q).answer cols (E.at n) db (st 0).choice n).errs = [] →
      ((Views.plan [] q).answer cols (E.at n) db (st 0).choice n).ok = true := Rel.answer_good
  have hp : cols.pick db (Views.plan [] q) = Views.plan [] q := rfl
  simp only [hp, Closure.run, List.all_cons, Node.isView, List.all_nil, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Closure.hasTable, List.any_cons, decide_true, Bool.not_false, Bool.and_self, Bool.true_or, Closure.runNodes]
  generalize (Views.plan [] q).answer cols (E.at n) db (st 0).choice n = d at hg
  constructor
  · split <;> cases d.ok <;> simp [Closure.subset_noTable]
  · intro h
    simp only [hg h, ↓reduceIte, Database.set, h, List.append_nil]
    exact ⟨trivial, ((st 0).stored.perm _).symm⟩

/-- **The goal of a pipeline of one table with an array among its columns.** Besides what
`Goal.single` asks for: every row can be written, and the statement is about the rows as they
are written (`Row.write`).

**配列の列があるテーブルでは、NULL の要素を持つ配列が結果に無いことも示す。要件は、書き込まれた後の行について述べる。** -/
theorem Closure.Goal.single_write {D : Decls} {required : String → List Nat} {n : String} {q plan : Rel} {ts : List SqlType}
    {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop}
    (hq : q.type? D [] = some ts) (hp : q.push [] = plan)
    (h : ∀ E db, E.Conforms D.contracts → D.Fits db → Required required db → assume E db → ∀ ch,
      plan.Risks D (E.at n) db ch (.top n) (Row.full []) ∧
      ((plan.den (E.at n) db ch (.top n) (Row.full [])).errs = [] →
        (∀ r ∈ (plan.den (E.at n) db ch (.top n) (Row.full [])).rows, r.write ts ≠ none) ∧
        ∀ t, ((plan.den (E.at n) db ch (.top n) (Row.full [])).rows.filterMap (·.write ts)).Perm t → post E db t)) :
    Closure.Goal D required [(n, .result q ts)] n assume post := by
  intro E db hE hf hr ha st hs
  have hi : Views.plan [] q = q := by unfold Views.plan; simpa using q.inline_none
  have hsize := Closure.sizes_enough.1 hs
  obtain ⟨h3, h4⟩ := Closure.run_single (E := E) (n := n) (q := q) (ts := ts) (b := false) (db := db) st
  rw [hi] at h3 h4
  subst hp
  obtain ⟨h1, h2⟩ := h E db hE hf hr ha (st 0).choice
  have he : (q.run (E.at n) db (st 0).choice n).errs = [] :=
    Rel.run_errs (hE n) hf hq h1 fun k hk => hsize k (h3 (List.mem_append_left _ hk))
  obtain ⟨h5, h6⟩ := h2 he
  have ha := h4 (Rel.answer_errs.2 ⟨he, h5⟩)
  exact ⟨ha.1, h6 _ ha.2⟩

/-- **The goal of a pipeline of one table.** What is left: the type of the query (computed), its
risks, and the statement about the rows of the plan in any order. `plan` is the query with its
conditions in place; `hp` is `rfl`. `hc`: no column has an array or a FLOAT64 (computed; otherwise
`Goal.single_write`).

**テーブル 1 つのパイプラインでは、示すことは 3 つに分かれる。問い合わせに型が付くこと（計算で分かる）、残された
失敗の可能性が起こらないこと、結果の行をどの順に並べても要件を満たすこと。** -/
theorem Closure.Goal.single {D : Decls} {required : String → List Nat} {n : String} {q plan : Rel} {ts : List SqlType}
    {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop}
    (hq : q.type? D [] = some ts) (hp : q.push [] = plan)
    (h : ∀ E db, E.Conforms D.contracts → D.Fits db → Required required db → assume E db → ∀ ch,
      plan.Risks D (E.at n) db ch (.top n) (Row.full []) ∧
      ((plan.den (E.at n) db ch (.top n) (Row.full [])).errs = [] →
        ∀ t, (plan.den (E.at n) db ch (.top n) (Row.full [])).rows.Perm t → post E db t))
    (hc : ts.all SqlType.storedAsIs = true := by decide) :
    Closure.Goal D required [(n, .result q ts)] n assume post := by
  refine Closure.Goal.single_write hq hp fun E db h1 h2 h3 h4 ch => ?_
  obtain ⟨h5, h6⟩ := h E db h1 h2 h3 h4 ch
  refine ⟨h5, fun he => ⟨fun r _ => by simp [Row.write_asIs hc], fun t ht => h6 he t ?_⟩⟩
  rwa [show (fun r : Row => r.write ts) = some from funext (Row.write_asIs hc), List.filterMap_some] at ht

/-- What follows from a proved statement about the target is proved. -/
theorem Closure.Goal.imp {D : Decls} {required : String → List Nat} {nodes : Closure} {target : String}
    {assume : RunWorld → Database → Prop} {post post' : RunWorld → Database → Table → Prop}
    (h : Closure.Goal D required nodes target assume post) (hp : ∀ E db t, post E db t → post' E db t) :
    Closure.Goal D required nodes target assume post' := fun E db h1 h2 h3 h4 st h5 =>
  let g := h E db h1 h2 h3 h4 st h5
  ⟨g.1, hp E db _ g.2⟩

/-- 題名: 示した主張と前提とから導けることは、同じ前提のもとで示せている

`Closure.Goal.imp` that also hands over the premises: `hp` may use what the goal assumes of the input, which a statement about the target often needs
only at the end (an assumption about the rows before the run, for example).

変数:
* `h` — 示した主張。前提 `assume` は同じものにする
* `hp` — 前提と示した主張から、求める主張を導くこと -/
theorem Closure.Goal.imp_of {D : Decls} {required : String → List Nat} {nodes : Closure} {target : String}
    {assume : RunWorld → Database → Prop} {post post' : RunWorld → Database → Table → Prop}
    (h : Closure.Goal D required nodes target assume post) (hp : ∀ E db t, assume E db → post E db t → post' E db t) :
    Closure.Goal D required nodes target assume post' := fun E db h1 h2 h3 h4 st h5 =>
  let g := h E db h1 h2 h3 h4 st h5
  ⟨g.1, hp E db _ h4 g.2⟩

end Flowtract.GoogleSql.Core
