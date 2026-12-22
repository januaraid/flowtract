import Flowtract.GoogleSql.Core.Closure

/-!
# Flowtract.GoogleSql.Core.Lemmas — what proofs of requirements use

A proof about a pipeline goes in three steps.

1. **One table at a time**: `Closure.Goal.single` for a pipeline of one table, otherwise
   `Closure.holds_table` with `Closure.good_table`; `Closure.holds_view` for a view.
2. **Normal execution**: `Rel.run_errs`. For a typed plan only its `Rel.Risks` are left
   (`exprsSafe_static`: none for expressions that cannot fail), and
   `SumFits` with `Den.From` settles the risk of a SUM from a premise about the table.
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
    (hq : q.type? D [] = some ts) {node : String} (hr : (q.push []).Risks D w db ch ⟨node, []⟩ [])
    (hn : NoSize (q.run w db ch node).errs) : (q.run w db ch node).errs = [] :=
  (q.push []).no_errors hw hdb (q.push_type hq nofun) ch _ (o := []) trivial hr hn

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
    (q.den w db (ch.kid 0) s o.full).errs = [] ∧ ((Rel.filter p q).den w db ch s o.full).rows =
      (q.den w db (ch.kid 0) s o.full).rows.filter fun r => (p.eval w.env o.full r.full).val.isTrue := by
  simp only [Rel.den, Den.filter, Den.settle_errs, List.append_eq_nil_iff] at h ⊢
  have hr := Den.ready_of (q.den_good w db (ch.kid 0) s o) (fs := [p.eval w.env o.full])
    (fun f hf r => by rw [List.mem_singleton.1 hf]; exact p.eval_good w.env o r) h.1 h.2
  exact ⟨h.1, by simp only [Den.settle_rows, hr, ↓reduceIte]⟩

theorem Rel.project_rows {es : List Expr} {q : Rel} (h : ((Rel.project es q).den w db ch s o.full).errs = []) :
    (q.den w db (ch.kid 0) (s.at 0) o.full).errs = [] ∧ ((Rel.project es q).den w db ch s o.full).rows =
      (q.den w db (ch.kid 0) (s.at 0) o.full).rows.map (rowOf (exprsOf w.env o.full es)) := by
  simp only [Rel.den, Den.project, Den.settle_errs, List.append_eq_nil_iff] at h ⊢
  have hr := Den.ready_of (q.den_good w db (ch.kid 0) (s.at 0) o) (exprsOf_good w.env o es) h.1 h.2
  exact ⟨h.1, by simp only [Den.settle_rows, hr, ↓reduceIte]⟩

/-- The rows of an inner join. -/
theorem Rel.join_rows {wl wr : Nat} {on : Expr} {l r : Rel}
    (h : ((Rel.join .inner wl wr on l r).den w db ch s o.full).errs = []) :
    (l.den w db (ch.kid 0) (s.at 0) o.full).errs = [] ∧ (r.den w db (ch.kid 1) (s.at 1) o.full).errs = [] ∧
      ((Rel.join .inner wl wr on l r).den w db ch s o.full).rows =
        (l.den w db (ch.kid 0) (s.at 0) o.full).rows.flatMap fun a =>
          (Den.matched (on.eval w.env o.full) a (r.den w db (ch.kid 1) (s.at 1) o.full).rows).map (a ++ ·) := by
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

/-- The rows of a row-wise table function: for every input row the world gives a result, whose
rows are appended to it. -/
theorem Rel.rowwise_rows {f : Callee} {consts : Row} {n : Nat} {q : Rel}
    (h : ((Rel.rowwise f consts n q).den w db ch s o.full).errs = []) :
    (q.den w db (ch.kid 0) (s.at 0) o.full).errs = [] ∧
      (∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx, ∃ t, extRun w f consts s x.2 [x.1] = .ok t) ∧
      ((Rel.rowwise f consts n q).den w db ch s o.full).rows =
        (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx.flatMap fun x =>
          (Den.outRows (extRun w f consts s x.2 [x.1])).map (x.1 ++ ·) := by
  simp only [Rel.den, Den.rowwise, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h ⊢
  refine ⟨h.1.1, fun x hx => ?_, trivial⟩
  have := h.1.2 x hx
  cases he : extRun w f consts s x.2 [x.1] with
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

theorem left (h : Below (xs ++ ys) zs) : Below xs zs := (of_sublist (List.sublist_append_left _ _)).trans h
theorem right (h : Below (xs ++ ys) zs) : Below ys zs := (of_sublist (List.sublist_append_right _ _)).trans h

theorem group [DecidableEq β] {key : α → β} {g : β × List α} (h : g ∈ Den.groups key xs) (hx : Below xs ys) :
    Below g.2 ys := (of_sublist (Den.groups_sublist h)).trans hx

end Below

/-- The rows and the early rows of `d` together are rows of `t`, each at most as often as there.

意味: 結果の行と、早く計算されうる行の全体が、テーブル `t` の行であり、`t` にある回数より多くは現れない。1 つの
テーブルを絞り込むだけの問い合わせでは、いつも成り立つ。 -/
def Den.From (d : Den) (t : Table) : Prop := Below (d.rows.map Row.full ++ d.late) (t.map Row.full)

theorem Den.From.settle {d : Den} {t : Table} (h : d.From t) (b : Bool) (p : Part) : (d.settle b p).From t := by
  cases b
  · exact (Below.of_sublist (by simpa [Den.settle] using p.sub _)).trans h
  · exact h

section
variable {w : World} {db : Database} {ch : Choice} {s : Site} {out : Cells} {t : Table}

theorem Rel.scan_from {n : String} (h : db n = some t) : ((Rel.scan n).den w db ch s out).From t := by
  obtain ⟨t', ht, he⟩ := Rel.scan_den (w := w) (ch := ch) (s := s) (out := out) h
  rw [he]; unfold Den.From; simp only [List.append_nil]; exact .of_perm (ht.map _)

theorem Rel.filter_from {p : Expr} {q : Rel} (h : (q.den w db (ch.kid 0) s out).From t) :
    ((Rel.filter p q).den w db ch s out).From t := by
  simp only [Rel.den, Den.filter, Den.From]
  generalize hd : (q.den w db (ch.kid 0) s out).settle _ _ = d
  have h : d.From t := hd ▸ h.settle _ _
  refine .trans ?_ h
  refine (Below.of_sublist ((List.Sublist.refl _).append ((ch.here.part 0).sub _))).trans (.of_perm ?_)
  rw [← List.append_assoc, ← List.map_append]
  exact ((List.filter_append_perm _ _).map _).append_right _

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

theorem fullRows_firstCol {f : CellFn} : ∀ {g : List Cells} {rows : List Row}, fullRows? (g.map (cellsOf [f])) = some rows →
    firstCol rows = g.map fun c => (f c).val
  | [], rows, h => by simp only [List.map_nil, fullRows?, Option.some.injEq] at h; subst h; rfl
  | c :: g, rows, h => by
    simp only [List.map_cons, fullRows?] at h
    split at h
    · rename_i r rs h1 h2
      cases h
      have ih := fullRows_firstCol (g := g) h2
      simp only [firstCol, List.map_cons] at ih ⊢
      rw [ih]
      congr 1
      simp only [cellsOf, List.map_cons, List.map_nil, EDen.cell] at h1
      split at h1
      · simp only [fullRow?, Option.map_some, Option.some.injEq] at h1; subst h1; rfl
      · cases h1
    · cases h

/-- **The risk of a SUM over rows of one table.** If every part of the column of `t` can be
summed, no SUM fails, neither for the groups of the result nor for early ones. `f` is the
argument of the SUM.

**集約する行が 1 つのテーブルから来るなら、列全体の合計が収まるという前提だけで、どのグループの合計も、早く計算される
合計も、桁あふれしない。** -/
theorem SumFits.risks {D : Decls} {d : Den} {t : Table} (h : d.From t) {f : CellFn}
    (hf : SumFits (t.map fun r => (f r.full).val)) (keys : List CellFn) (b : Bool) (p : Part) :
    (∀ g ∈ Den.keptGroups keys d.rows, AggFn.sum.Safe D (g.2.map (rowOf [f]))) ∧
      ∀ g ∈ Den.groups (cellsOf keys) (d.settle b p).late, ∀ rows, fullRows? (g.2.map (cellsOf [f])) = some rows →
        AggFn.sum.Safe D rows := by
  have hf' : SumFits ((t.map Row.full).map fun c => (f c).val) := by simpa [List.map_map, Function.comp_def] using hf
  constructor
  · intro g hg
    apply SumFits.safe
    have hb : Below g.2 d.rows := by
      unfold Den.keptGroups at hg
      split at hg
      · rw [List.mem_singleton.1 hg]; exact .refl _
      · exact Below.group hg (.refl _)
    have := ((hb.map Row.full).trans h.left).map fun c => (f c).val
    refine SumFits.below ?_ hf'
    simpa [firstCol, rowOf, List.map_map, Function.comp_def] using this
  · intro g hg rows hr
    apply SumFits.safe
    rw [fullRows_firstCol hr]
    exact SumFits.below ((Below.group hg (h.settle b p).right).map _) hf'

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

theorem rowNumber_cond {env : Env} {out : Cells} {r : Row} {i : Int} :
    ((Expr.conn false [.call .eq [.col r.length, .lit .int64 (Value.int 1)]]).eval env out (Row.full (r ++ [some (.int i)]))).val.isTrue =
      decide ((r ++ [some (Datum.int i)])[r.length]? = some (some (.int 1))) := by
  by_cases h : i = 1 <;>
    simp [Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, Fn.app, cmp, strict2, eqD, EDen.conn,
      EDen.is, Value.isBoolish, Value.isTrue, Value.int, h]

/-- **ROW_NUMBER() = 1 keeps one first row of every partition.** `n` is the number of columns of
`q`. Which of several first rows is kept is not determined.

**`QUALIFY ROW_NUMBER() OVER (PARTITION BY … ORDER BY …) = 1` は、区画ごとに 1 行だけを残す。残る行は、その区画の行の
うち、並べる順で他のどの行にも後れない行である。同順位の行が複数あるとき、どれが残るかは決まらない。** -/
theorem Rel.first_rows {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row} {part : List Expr}
    {order : List (Expr × Dir)} {q : Rel} {n : Nat}
    (h : ((Rel.filter (.conn false [.call .eq [.col n, .lit .int64 (Value.int 1)]])
      (.window part order .rowNumber [] q)).den w db ch s o.full).errs = [])
    (hn : ∀ r ∈ (q.den w db ((ch.kid 0).kid 0) (s.at 0) o.full).rows, r.length = n) :
    let rows := (q.den w db ((ch.kid 0).kid 0) (s.at 0) o.full).rows
    let key := rowOf (exprsOf w.env o.full part)
    (q.den w db ((ch.kid 0).kid 0) (s.at 0) o.full).errs = [] ∧
    ∃ kept : Table, ((Rel.filter (.conn false [.call .eq [.col n, .lit .int64 (Value.int 1)]])
        (.window part order .rowNumber [] q)).den w db ch s o.full).rows = kept.map (· ++ [some (.int 1)]) ∧
      (kept.map key).Nodup ∧ (∀ r ∈ rows, ∃ k ∈ kept, key k = key r) ∧
      ∀ k ∈ kept, k ∈ rows ∧ ∀ r ∈ rows, key r = key k →
        keysLe (order.map (·.2)) (rowOf (exprsOf w.env o.full (order.map (·.1))) k)
          (rowOf (exprsOf w.env o.full (order.map (·.1))) r) = true := by
  intro rows key
  obtain ⟨h1, h2⟩ := Rel.filter_rows h
  obtain ⟨h3, h4, h5⟩ := Rel.window_rows h1
  simp only [winRun_rowNumber] at h4 h5
  refine ⟨h3, ?_⟩
  let ord := rowOf (exprsOf w.env o.full (order.map (·.1)))
  let sorted := fun k : Row × Nat => Den.sorted ord (order.map (·.2)) ((ch.kid 0).here.order (2 * k.2)) (Den.groupOf key rows k.1)
  have hrows := Core.first_rows (part := key) (order := ord) (dirs := order.map (·.2))
    (sh := fun j => (ch.kid 0).here.order (2 * j)) (rows := rows) number_val h4 hn
  -- the first row of a partition
  have hhead : ∀ k ∈ (Den.keysOf key rows).zipIdx, ∃ f, (sorted k).head? = some f ∧ f ∈ rows ∧ key f = k.1 ∧
      ∀ r ∈ rows, key r = k.1 → keysLe (order.map (·.2)) (ord f) (ord r) = true := by
    intro k hk
    obtain ⟨r, hr, hrk⟩ := Den.mem_keysOf.1 (List.fst_mem_of_mem_zipIdx hk)
    have hp := Den.sorted_perm ord (order.map (·.2)) ((ch.kid 0).here.order (2 * k.2)) (Den.groupOf key rows k.1)
    have hs := Den.sorted_pairwise (order := ord) (dirs := order.map (·.2)) (fun a => by simp [ord, rowOf, exprsOf])
      ((ch.kid 0).here.order (2 * k.2)) (Den.groupOf key rows k.1)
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
  · rw [h2, h5, List.map_flatMap]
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
    rw [hi, ← hl]; exact rowNumber_cond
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

end

/-! ## A pipeline of one table -/

theorem Rel.inline_none : ∀ q : Rel, q.inline (fun _ => none) = q
  | .scan _ | .values _ _ => rfl
  | .filter _ q | .project _ q | .agg _ _ q | .window _ _ _ _ q | .unnest _ _ q | .distinct q | .limit _ _ q
  | .call _ _ _ q | .rowwise _ _ _ q | .table _ _ q => by simp only [Rel.inline, Rel.inline_none q]
  | .join _ _ _ _ l r | .union l r => by simp only [Rel.inline, Rel.inline_none l, Rel.inline_none r]
  | .apply _ _ sub q => by simp only [Rel.inline, Rel.inline_none sub, Rel.inline_none q]

theorem Closure.single_errs {E : RunWorld} {n : String} {q : Rel} {db : Database} {ch : Choice} {sh : Shuffle Row} :
    ((Views.plan [] q).run (E.at n) db ch n).errs ⊆ (Closure.run E [(n, .table q)] n (fun _ => ⟨ch, sh⟩) db).errs := by
  simp only [Closure.run, List.all_cons, Node.isView, List.all_nil, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Closure.hasTable, List.any_cons, decide_true, Bool.not_false, Bool.and_self, Bool.true_or, Closure.runNodes]
  generalize (Views.plan [] q).run (E.at n) db ch n = d
  split <;> cases d.ok <;> simp

/-- **The goal of a pipeline of one table.** What is left: the type of the query (computed), its
risks, and the statement about the rows of the plan in any order. `plan` is the query with its
conditions in place; `hp` is `rfl`.

**テーブル 1 つのパイプラインでは、示すことは 3 つに分かれる。問い合わせに型が付くこと（計算で分かる）、残された
失敗の可能性が起こらないこと、結果の行をどの順に並べても要件を満たすこと。** -/
theorem Closure.Goal.single {D : Decls} {required : String → List Nat} {n : String} {q plan : Rel} {ts : List SqlType}
    {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop}
    (hq : q.type? D [] = some ts) (hp : q.push [] = plan)
    (h : ∀ E db, E.Conforms D.contracts → D.Fits db → Required required db → assume E db → ∀ ch,
      plan.Risks D (E.at n) db ch ⟨n, []⟩ (Row.full []) ∧
      ((plan.den (E.at n) db ch ⟨n, []⟩ (Row.full [])).errs = [] →
        ∀ t, (plan.den (E.at n) db ch ⟨n, []⟩ (Row.full [])).rows.Perm t → post E db t)) :
    Closure.Goal D required [(n, .table q)] n assume post := by
  intro E db hE hf hr ha hs
  have hi : Views.plan [] q = q := by unfold Views.plan; simpa using q.inline_none
  have hsize := Closure.sizes_enough.1 hs
  rw [Closure.holds_single, hi]
  intro ch
  subst hp
  obtain ⟨h1, h2⟩ := h E db hE hf hr ha ch
  have he : (q.run (E.at n) db ch n).errs = [] := Rel.run_errs (hE n) hf hq h1 (by
    have := Closure.single_errs (E := E) (n := n) (q := q) (db := db) (ch := ch) (sh := default)
    rw [hi] at this
    exact fun k hk => hsize _ k (this hk))
  exact ⟨he, h2 he⟩

/-- What follows from a proved statement about the target is proved. -/
theorem Closure.Goal.imp {D : Decls} {required : String → List Nat} {nodes : Closure} {target : String}
    {assume : RunWorld → Database → Prop} {post post' : RunWorld → Database → Table → Prop}
    (h : Closure.Goal D required nodes target assume post) (hp : ∀ E db t, post E db t → post' E db t) :
    Closure.Goal D required nodes target assume post' := fun E db h1 h2 h3 h4 h5 =>
  let g := h E db h1 h2 h3 h4 h5
  ⟨g.succeeds, g.noFailure, fun t ht => hp E db t (g.post t ht)⟩

end Flowtract.GoogleSql.Core
