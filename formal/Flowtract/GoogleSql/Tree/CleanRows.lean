import Flowtract.GoogleSql.Tree.Doc

/-!
# Flowtract.GoogleSql.Tree.CleanRows — the rows of a plan that meets no error as written

`Rel.den` computes early rows and errors beside the rows of the result. For a plan that is clean
(`Rel.Clean`) the rows are the plain ones: every operator applied to the rows of its input.
-/

namespace Flowtract.GoogleSql.Tree

open Core

variable {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row}

theorem ready_of_ok {q : Rel} {es : List Expr} (hk : (q.den w db ch s o.full).ok = true)
    (h : ∀ r ∈ (q.den w db ch s o.full).rows, ∀ e ∈ es, (e.eval w.env o.full r.full).errs = []) :
    (q.den w db ch s o.full).ready (exprsOf w.env o.full es) = true := by
  simp only [Den.ready, hk, Bool.true_and, List.all_eq_true, rowOk]
  intro r hr f hf
  obtain ⟨e, hm, rfl⟩ := mem_exprsOf hf
  exact e.eval_good w.env o r (h r hr e hm)

theorem ready_one {q : Rel} {e : Expr} (hk : (q.den w db ch s o.full).ok = true)
    (h : ∀ r ∈ (q.den w db ch s o.full).rows, (e.eval w.env o.full r.full).errs = []) :
    (q.den w db ch s o.full).ready [e.eval w.env o.full] = true :=
  ready_of_ok (es := [e]) hk fun r hr e' he => by rw [List.mem_singleton.1 he]; exact h r hr

theorem subVal_ok {k : SubKind} {d : Den} (hk : d.ok = true) (h : (Den.subVal k { d with errs := [] }).errs = []) :
    (Den.subVal k d).ok = true := by
  unfold Den.subVal at h ⊢
  simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases k with
  | «exists» => rfl
  | scalar =>
    simp only at h ⊢
    split
    · rfl
    · rfl
    · rename_i h1 h2
      split at h
      · exact absurd ‹_› h1
      · exact absurd ‹_› (h2 _)
      · simp at h

/-- **A plan that meets no error succeeds.** -/
theorem _root_.Flowtract.GoogleSql.Core.Rel.clean_ok {db : Database} : ∀ (q : Rel) {ch : Choice} {s : Site} {o : Row},
    q.Clean w db ch s o → (q.den w db ch s o.full).ok = true
  | .scan n, _, _, _, h => by
    obtain ⟨t, ht⟩ := h; obtain ⟨_, _, e⟩ := Rel.scan_den (w := w) ht; rw [e]
  | .values _ _, _, _, _, _ => rfl
  | .filter p q, _, _, _, h => by
    have hk := q.clean_ok h.1
    simp only [Rel.den, Den.filter, Den.settle_ok, ready_one hk fun r hr => (h.2 r hr).1, hk, Bool.and_self]
  | .project es q, _, _, _, h => by
    have hk := q.clean_ok h.1
    simp only [Rel.den, Den.project, Den.settle_ok, ready_of_ok hk h.2, hk, Bool.and_self]
  | .join k wl wr on l r, _, _, _, h => by
    simp only [Rel.den, Den.join, l.clean_ok h.1, r.clean_ok h.2.1, Bool.true_and, List.all_eq_true, Den.pairs,
      List.mem_flatMap, List.mem_map]
    rintro x ⟨a, ha, b, hb, rfl⟩
    exact on.eval_good w.env _ _ (h.2.2 a ha b hb)
  | .agg keys aggs q, ch, s, o, h => by
    have hk := q.clean_ok h.1
    have hr := ready_of_ok hk h.2.1
    rw [exprsOf_append, ← aggSpec_args (w := w) (ch := ch) (s := s)] at hr
    simp only [Rel.den, Den.agg, Den.settle_ok, Den.settle_rows, hr, hk, Bool.and_self, ↓reduceIte, Bool.true_and,
      List.all_eq_true, List.mem_map]
    rintro x ⟨y, hy, rfl⟩ d hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 ha
    exact AggFn.run_good _ _ _ _ _ (h.2.2 y hy _ hd)
  | .window part order f args q, ch, s, o, h => by
    have hk := q.clean_ok h.1
    have hr := ready_of_ok hk h.2.1
    rw [exprsOf_append, exprsOf_append] at hr
    simp only [Rel.den, Den.window, Den.settle_ok, Den.settle_rows, hr, hk, Bool.and_self, ↓reduceIte, Bool.true_and,
      List.all_eq_true]
    intro x hx
    obtain ⟨g, _, hx'⟩ := List.mem_flatMap.1 hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx'
    exact WinFn.run_good _ _ _ _ _ _ (h.2.2 _ hx)
  | .unnest e outer q, _, _, _, h => by
    have hk := q.clean_ok h.1
    simp only [Rel.den, Den.unnest, Den.settle_ok, ready_one hk h.2, hk, Bool.and_self]
  | .union l r, _, _, _, h => by simp only [Rel.den, Den.union, l.clean_ok h.1, r.clean_ok h.2, Bool.and_self]
  | .distinct q, _, _, _, h => q.clean_ok h
  | .limit order n q, _, _, _, h => by
    have hk := q.clean_ok h.1
    simp only [Rel.den, Den.limit, Den.settle_ok, ready_of_ok hk h.2, hk, Bool.and_self]
  | .apply k n sub q, _, _, _, h => by
    simp only [Rel.den, Den.apply, Den.append, Den.settle_ok, q.clean_ok h.1, Bool.true_and, Bool.and_true, List.all_eq_true]
    exact fun x hx => subVal_ok (sub.clean_ok (h.2 x hx).1) (h.2 x hx).2
  | .call f consts args q, _, _, o, h => by
    simp only [Rel.den, Den.call, Den.append, Den.settle_ok, q.clean_ok h.1, Bool.true_and, Bool.and_true, List.all_eq_true]
    intro x hx
    have ha : ∀ g ∈ exprsOf w.env o.full args, (g x.1.full).ok = true := fun g hg => by
      obtain ⟨e, hm, rfl⟩ := mem_exprsOf hg
      exact e.eval_good w.env _ x.1 (h.2.1 _ (List.fst_mem_of_mem_zipIdx hx) e hm)
    simp only [fullRow_cellsOf ha]
    exact oneValue_good _ (h.2.2 x hx)
  | .rowwise f consts is n q, _, _, _, h => by
    simp only [Rel.den, Den.rowwise, q.clean_ok h.1, Bool.true_and, List.all_eq_true]
    intro x hx
    obtain ⟨t, ht⟩ := h.2 x hx
    simp only [ht, Den.extErrs, List.isEmpty_nil]
  | .table f consts q, _, _, _, h => by
    obtain ⟨t, ht⟩ := h.2
    simp only [Rel.den, Den.table, q.clean_ok h.1, ↓reduceIte, ht, Den.extErrs, List.isEmpty_nil, Bool.and_self]
  | .recur d b st, ch, s, o, h => by
    refine Classical.byContradiction fun hn => ?_
    rw [Rel.den] at hn
    rcases Den.recur_stop (Bool.eq_false_iff.2 hn) with h1 | ⟨j, seen, new, hj, hx, h1⟩
    · rw [b.clean_ok h.1] at h1; cases h1
    · obtain ⟨h2, h3⟩ := h.2 j seen new hj hx
      rcases h1 with ⟨-, h1⟩ | h1
      · exact Bool.noConfusion ((st.clean_ok h3).symm.trans h1)
      · omega

/-! ## The rows, operator by operator -/

section
variable {q l r : Rel}

theorem clean_filter {p : Expr} (h : (Rel.filter p q).Clean w db ch s o) : ((Rel.filter p q).den w db ch s o.full).rows =
    (q.den w db (ch.kid 0) (s.under p.drops) o.full).rows.filter fun r => (p.eval w.env o.full r.full).val.isTrue := by
  simp only [Rel.den, Den.filter, Den.settle_rows, ready_one (q.clean_ok h.1) fun r hr => (h.2 r hr).1, ↓reduceIte]

theorem clean_project {es : List Expr} (h : (Rel.project es q).Clean w db ch s o) :
    ((Rel.project es q).den w db ch s o.full).rows =
      (q.den w db (ch.kid 0) (s.at 0) o.full).rows.map (rowOf (exprsOf w.env o.full es)) := by
  simp only [Rel.den, Den.project, Den.settle_rows, ready_of_ok (q.clean_ok h.1) h.2, ↓reduceIte]

theorem clean_join {k : JoinKind} {wl wr : Nat} {on : Expr} (h : (Rel.join k wl wr on l r).Clean w db ch s o) :
    ((Rel.join k wl wr on l r).den w db ch s o.full).rows = joinRows k wl wr (on.eval w.env o.full)
      (l.den w db (ch.kid 0) (s.left k) o.full).rows (r.den w db (ch.kid 1) (s.right k) o.full).rows := by
  have hk := (Rel.join k wl wr on l r).clean_ok h
  simp only [Rel.den, Den.join] at hk ⊢
  simp only [Den.settle_rows, hk, ↓reduceIte, joinRows]

theorem clean_agg {keys : List Expr} {aggs : List AggCall} (h : (Rel.agg keys aggs q).Clean w db ch s o) :
    ((Rel.agg keys aggs q).den w db ch s o.full).rows =
      (Den.keptGroups (exprsOf w.env o.full keys) (q.den w db (ch.kid 0) (s.at 0) o.full).rows).zipIdx.map fun x =>
        x.1.1 ++ ((aggSpec w aggs ch s o.full).kept x.2 x.1.2).map (·.val) := by
  have hk := q.clean_ok h.1
  have hr := ready_of_ok hk h.2.1
  rw [exprsOf_append, ← aggSpec_args (w := w) (ch := ch) (s := s)] at hr
  simp only [Rel.den, Den.agg, Den.settle_ok, Den.settle_rows, hr, hk, Bool.and_self, ↓reduceIte, List.map_map]
  rfl

theorem clean_window {part : List Expr} {order : List (Expr × Dir)} {f : WinFn} {args : List Expr}
    (h : (Rel.window part order f args q).Clean w db ch s o) :
    ((Rel.window part order f args q).den w db ch s o.full).rows =
      (Den.windowOf (rowOf (exprsOf w.env o.full part)) (rowOf (exprsOf w.env o.full (order.map (·.1))))
        (order.map (·.2)) (fun j => ch.here.order (2 * j))
        (fun j g i => winRun w f ch s j (g.map (rowOf (exprsOf w.env o.full args))) i) id
        (q.den w db (ch.kid 0) (s.at 0) o.full).rows).map fun x => x.1 ++ [x.2.val] := by
  have hr := ready_of_ok (q.clean_ok h.1) h.2.1
  rw [exprsOf_append, exprsOf_append] at hr
  simp only [Rel.den, Den.window, Den.settle_rows, hr, ↓reduceIte]

theorem clean_unnest {e : Expr} {outer : Bool} (h : (Rel.unnest e outer q).Clean w db ch s o) :
    ((Rel.unnest e outer q).den w db ch s o.full).rows =
      (q.den w db (ch.kid 0) ((s.at 0).under (!outer)) o.full).rows.flatMap (Den.unnestRow (e.eval w.env o.full) outer) := by
  simp only [Rel.den, Den.unnest, Den.settle_rows, ready_one (q.clean_ok h.1) h.2, ↓reduceIte]

theorem clean_limit {order : List (Expr × Dir)} {n : Span} (h : (Rel.limit order n q).Clean w db ch s o) :
    ((Rel.limit order n q).den w db ch s o.full).rows =
      n.cut (Den.sorted (rowOf (exprsOf w.env o.full (order.map (·.1)))) (order.map (·.2)) (ch.here.order 0)
        (q.den w db (ch.kid 0) (s.at 0) o.full).rows) := by
  simp only [Rel.den, Den.limit, Den.settle_rows, ready_of_ok (q.clean_ok h.1) h.2, ↓reduceIte]

theorem clean_apply {k : SubKind} {n : Nat} {sub : Rel} (h : (Rel.apply k n sub q).Clean w db ch s o) :
    ((Rel.apply k n sub q).den w db ch s o.full).rows = (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx.map fun x =>
      x.1 ++ [(Den.subVal k (sub.den w db (ch.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1.full)).val] := by
  have hk := (Rel.apply k n sub q).clean_ok h
  simp only [Rel.den, Den.apply, Den.append, Den.settle_ok, q.clean_ok h.1, Bool.true_and, Bool.and_true] at hk ⊢
  simp only [Den.settle_rows, hk, ↓reduceIte]

theorem clean_call {f : Callee} {consts : Row} {args : List Expr} (h : (Rel.call f consts args q).Clean w db ch s o) :
    ((Rel.call f consts args q).den w db ch s o.full).rows = (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx.map fun x =>
      x.1 ++ [(oneValue (extRun w f consts s x.2 [rowOf (exprsOf w.env o.full args) x.1])).val] := by
  have hk := (Rel.call f consts args q).clean_ok h
  simp only [Rel.den, Den.call, Den.append, Den.settle_ok, q.clean_ok h.1, Bool.true_and, Bool.and_true] at hk ⊢
  simp only [Den.settle_rows, hk, ↓reduceIte]
  refine List.map_congr_left fun x hx => ?_
  have ha : ∀ g ∈ exprsOf w.env o.full args, (g x.1.full).ok = true := fun g hg => by
    obtain ⟨e, hm, rfl⟩ := mem_exprsOf hg
    exact e.eval_good w.env _ x.1 (h.2.1 _ (List.fst_mem_of_mem_zipIdx hx) e hm)
  simp only [fullRow_cellsOf ha]

theorem clean_rowwise {f : Callee} {consts : Row} {is : List Nat} {n : Nat} :
    ((Rel.rowwise f consts is n q).den w db ch s o.full).rows = (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx.flatMap
      fun x => (Den.outRows (extRun w f consts s x.2 [Den.argRow is x.1])).map (x.1 ++ ·) := rfl

theorem clean_table {f : Callee} {consts : Row} (h : (Rel.table f consts q).Clean w db ch s o) :
    ((Rel.table f consts q).den w db ch s o.full).rows =
      Den.outRows (tableRun w f consts ch s 0 (q.den w db (ch.kid 0) (s.at 0) o.full).rows) := by
  simp only [Rel.den, Den.table, q.clean_ok h.1, ↓reduceIte]

end

end Flowtract.GoogleSql.Tree
