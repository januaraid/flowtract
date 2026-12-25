import Flowtract.GoogleSql.Tree.Runs
import Flowtract.GoogleSql.Tree.Clean

/-!
# Flowtract.GoogleSql.Tree.Near — a run asks external processing only well-typed questions

`Near`: another answerer that answers every well-typed call as the world does. `den_runs`: the rows of a successful run of the core are
a table of `Rel.Runs`, also in the world with that answerer. So what the answers to ill-typed calls are, of which no contract says
anything, does not matter to the way back from the core to the trees.
-/

namespace Flowtract.GoogleSql.Core

variable {w : World} {node : String} {x' : Site → Callee → Args → Except Err Table}

/-- 意味: 型の合うどの呼び出しにも、`w` と同じように答えること。 -/
def Near (D : Decls) (w : World) (x' : Site → Callee → Args → Except Err Table) : Prop :=
  ∀ c ∈ D.contracts, ∀ s a, c.TypedArgs a → x' s c.callee a = w.ext s c.callee a

theorem Near.call {D : Decls} (h : Near D w x') {f : Callee} {c : Contract} (hc : D.contract? f = some c) {s : Site} {a : Args} (ha : c.TypedArgs a) :
    x' s f a = w.ext s f a := by
  obtain ⟨h1, rfl⟩ := D.contract?_mem hc; exact h c h1 s a ha

theorem AggFn.run_near {D : Decls} (h : Near D w x') {f : AggFn} {ts : List SqlType} {t : SqlType} (ht : f.type? D ts = some t) {rows : List Row}
    (hr : ∀ r ∈ rows, r.Typed ts) (s : Site) (sh : Shuffle Row) : f.run ⟨w.env, x'⟩ s sh rows = f.run w s sh rows := by
  cases f with
  | ext f consts =>
    simp only [AggFn.type?] at ht
    split at ht; rotate_left; · cases ht
    rename_i hc
    split at ht; rotate_left; · cases ht
    split at ht; rotate_left; · cases ht
    rename_i hk _ _ _ hform
    split at ht; rotate_left; · cases ht
    rename_i he; subst he
    simp only [AggFn.run]
    rw [h.call hc ⟨hk, by rw [hform]; exact fun r hm => hr r (((sh.perm rows).mem_iff).1 hm), by simp [hform, Form.oneRow]⟩]
  | of m a =>
    simp only [AggFn.type?] at ht
    split at ht; rotate_left; · cases ht
    rename_i hm
    exact AggFn.run_world (a := .of m a) hm.2
  | _ => rfl

theorem WinFn.run_near {D : Decls} (h : Near D w x') {f : WinFn} {ts : List SqlType} {t : SqlType} (ht : f.type? D ts = some t) {rows : List Row}
    (hr : ∀ r ∈ rows, r.Typed ts) (s : Site) (sh : Shuffle Row) (i : Nat) : f.run ⟨w.env, x'⟩ s sh rows i = f.run w s sh rows i := by
  cases f with
  | whole a => exact AggFn.run_near h (by simpa only [WinFn.type?] using ht) hr s _
  | frame a args fr dirs => exact AggFn.run_near h (WinFn.frame_type ht).2.2 (frameOf_typed hr) s _
  | ext f consts =>
    simp only [WinFn.type?] at ht
    split at ht; rotate_left; · cases ht
    rename_i hc
    split at ht; rotate_left; · cases ht
    split at ht; rotate_left; · cases ht
    rename_i hk _ _ _ hform
    split at ht; rotate_left; · cases ht
    rename_i he; subst he
    simp only [WinFn.run]
    rw [h.call hc ⟨hk, by rw [hform]; exact hr, by simp [hform, Form.oneRow]⟩]
  | _ => rfl

/-- The arguments of a call on a typed row. -/
theorem args_typed {o r : Row} {os ts ps : List SqlType} {es : List Expr} (ho : o.Typed os) (hr : r.Typed ts) (h : Expr.types? os ts es = some ps)
    (hok : ∀ e ∈ es, (e.eval w.env o.full r.full).ok = true) : (rowOf (exprsOf w.env o.full es) r).Typed ps :=
  fullRow_typed (cellsOf_typed (cellsTyped_full.2 ho) (cellsTyped_full.2 hr) h)
    (Tree.fullRow_cellsOf fun g hg => by obtain ⟨e, he, rfl⟩ := Tree.mem_exprsOf hg; exact hok e he)

theorem agg_near {D : Decls} (h : Near D w x') {o : Row} {os ts us : List SqlType} {keys : List Expr} {aggs : List AggCall} (ha : aggTypes? D os ts aggs = some us)
    (ho : o.Typed os) {u : Table} (hu : ∀ ρ ∈ u, ρ.Typed ts) (hok : OkOn w o (keys ++ aggs.flatMap (·.args)) u) {a : AggCall} (hm : a ∈ aggs) {fs : List CellFn}
    {g : Row × List Row} (hg : g ∈ Den.keptGroups fs u) (s : Site) (sh : Shuffle Row) :
    a.fn.run ⟨w.env, x'⟩ s sh (g.2.map (rowOf (exprsOf w.env o.full a.args))) = a.fn.run w s sh (g.2.map (rowOf (exprsOf w.env o.full a.args))) := by
  obtain ⟨ps, t, h1, h2⟩ := (aggTypes?_args ha).2 a hm
  refine AggFn.run_near h h2 (fun r hr => ?_) s sh
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hr
  have hρ : ρ ∈ u := by
    unfold Den.keptGroups at hg
    split at hg
    · cases List.mem_singleton.1 hg; exact hρ
    · rw [(Den.mem_groups hg).2] at hρ; exact (Den.mem_groupOf.1 hρ).1
  exact args_typed ho (hu ρ hρ) h1 fun e he => hok ρ hρ e (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, hm, he⟩))

theorem window_near {D : Decls} (h : Near D w x') {o : Row} {os ts us : List SqlType} {t : SqlType} {es args : List Expr} {f : WinFn}
    (ha : Expr.types? os ts args = some us) (hf : f.type? D us = some t)
    (ho : o.Typed os) {u : Table} (hu : ∀ ρ ∈ u, ρ.Typed ts) (hok : OkOn w o (es ++ args) u) {key : Row → Row}
    {g : Row × List Row} (hg : g ∈ Den.groups key u) {p : List Row} (hp : p.Perm g.2) (s : Site) (sh : Shuffle Row) (i : Nat) :
    f.run ⟨w.env, x'⟩ s sh (p.map (rowOf (exprsOf w.env o.full args))) i = f.run w s sh (p.map (rowOf (exprsOf w.env o.full args))) i := by
  refine WinFn.run_near h hf (fun r hr => ?_) s sh i
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hr
  have hρ : ρ ∈ u := by have := hp.mem_iff.1 hρ; rw [(Den.mem_groups hg).2] at this; exact (Den.mem_groupOf.1 this).1
  exact args_typed ho (hu ρ hρ) ha fun e he => hok ρ hρ e (List.mem_append_right _ he)

/-- **The rows of a successful run are one of the tables of `Rel.Runs`**, for tables whose rows are typed only. -/
theorem Rel.den_runs_near_given {D : Decls} {db : Database} (hw : w.Conforms D.contracts) (hx' : Near D w x') (hdb : D.Given db) : ∀ (q : Rel) {os ts : List SqlType} {ch : Choice} {s : Site} {o : Row},
    q.type? D os = some ts → o.Typed os → s.node = node →
    (q.den w db ch s o.full).ok = true → q.Runs ⟨w.env, x'⟩ (D.reading db) node o (q.den w db ch s o.full).rows
  | .scan n, _, _, ch, _, _, _, _, _, h => by
    unfold Rel.den at h ⊢
    split at h
    · rename_i t e; exact ⟨t, e, ((ch.here.order 0).perm t).symm⟩
    · simp at h
  | .values _ _, _, _, _, _, _, _, _, _, _ => .refl _
  | .filter p q, _, _, _, s, _, ht, ho, hs, h => by
    kid ht with ts hq
    simp only [Rel.den, Den.filter, Den.settle_ok, Den.settle_rows, Bool.and_eq_true] at h ⊢
    simp only [h.1, ↓reduceIte]
    exact ⟨_, q.den_runs_near_given hw hx' hdb (s := s.under p.drops) hq ho hs h.2, okOn_of_ready (es := [p]) h.1, .refl _⟩
  | .project es q, _, _, _, s, _, ht, ho, hs, h => by
    kid ht with ts hq
    simp only [Rel.den, Den.project, Den.settle_ok, Den.settle_rows, Bool.and_eq_true] at h ⊢
    simp only [h.1, ↓reduceIte]
    exact ⟨_, q.den_runs_near_given hw hx' hdb (s := s.at 0) hq ho hs h.2, okOn_of_ready h.1, .refl _⟩
  | .unnest e outer q, _, _, _, s, _, ht, ho, hs, h => by
    kid ht with ts hq
    simp only [Rel.den, Den.unnest, Den.settle_ok, Den.settle_rows, Bool.and_eq_true] at h ⊢
    simp only [h.1, ↓reduceIte]
    exact ⟨_, q.den_runs_near_given hw hx' hdb (s := (s.at 0).under (!outer)) hq ho hs h.2, okOn_of_ready (es := [e]) h.1, .refl _⟩
  | .distinct q, _, _, _, s, _, ht, ho, hs, h => by
    kid ht with ts hq
    exact ⟨_, q.den_runs_near_given hw hx' hdb (s := s.at 0) hq ho hs h, .refl _⟩
  | .limit order n q, _, _, ch, s, _, ht, ho, hs, h => by
    kid ht with ts hq
    simp only [Rel.den, Den.limit, Den.settle_ok, Den.settle_rows, Bool.and_eq_true] at h ⊢
    simp only [h.1, ↓reduceIte]
    exact ⟨_, q.den_runs_near_given hw hx' hdb (s := s.at 0) hq ho hs h.2, okOn_of_ready h.1, _, Den.sorted_perm _ _ _ _,
      Den.sorted_pairwise (fun a => by simp [rowOf, exprsOf]) _ _, .refl _⟩
  | .union l r, _, _, _, s, _, ht, ho, hs, h => by
    simp only [Rel.type?] at ht; split at ht; rotate_left; · cases ht
    rename_i hl hr
    simp only [Rel.den, Den.union, Bool.and_eq_true] at h ⊢
    exact ⟨_, _, l.den_runs_near_given hw hx' hdb (s := s.at 0) hl ho hs h.1, r.den_runs_near_given hw hx' hdb (s := s.at 1) hr ho hs h.2, .refl _⟩
  | .join k wl wr on l r, _, _, _, s, _, ht, ho, hs, h => by
    simp only [Rel.type?] at ht; split at ht; rotate_left; · cases ht
    rename_i hl hr
    simp only [Rel.den, Den.join] at h ⊢
    simp only [Den.settle_rows, h, ↓reduceIte]
    simp only [Bool.and_eq_true, List.all_eq_true, Den.pairs, List.mem_flatMap, List.mem_map] at h
    exact ⟨_, _, l.den_runs_near_given hw hx' hdb (s := s.left k) hl ho hs h.1.1, r.den_runs_near_given hw hx' hdb (s := s.right k) hr ho hs h.1.2, fun x hx y hy => h.2 _ ⟨x, hx, y, hy, rfl⟩, .refl _⟩
  | .agg keys aggs q, _, _, ch, s, o, ht, ho, hs, h => by
    kid ht with ts hq
    split at ht; rotate_left; · cases ht
    rename_i hty
    simp only [Rel.den, Den.agg, Den.settle_ok, Den.settle_rows, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [h1, h2, and_self, ↓reduceIte, List.all_eq_true, List.mem_map, List.map_map] at h3 ⊢
    rw [aggSpec_args, ← exprsOf_append] at h1
    refine ⟨_, q.den_runs_near_given hw hx' hdb (s := s.at 0) hq ho hs h2, okOn_of_ready h1, _, Each.of_zipIdx 0 fun x hx => ⟨_, rfl, ?_⟩, .refl _⟩
    simp only [Den.AggSpec.kept, aggSpec, List.map_map]
    refine Each.of_zipIdx 0 fun a ha => ?_
    have e := agg_near hx' hty ho (q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows (okOn_of_ready h1) (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 ha))
      (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hx)) ((s.at (1 + a.2)).at x.2) (ch.here.order (x.2 * aggs.length + a.2))
    refine ⟨(s.at (1 + a.2)).at x.2, ch.here.order (x.2 * aggs.length + a.2), hs, (congrArg EDen.ok e).trans (h3 _ ⟨x, hx, rfl⟩ _ ?_), congrArg EDen.val e⟩
    simp only [Den.AggSpec.kept, aggSpec, List.map_map]
    exact List.mem_map.2 ⟨a, ha, rfl⟩
  | .window part order f args q, _, _, ch, s, o, ht, ho, hs, h => by
    kid ht with ts hq
    split at ht; rotate_left; · cases ht
    rename_i h6
    obtain ⟨us, h6, h7⟩ := Option.bind_eq_some_iff.1 h6
    simp only [Rel.den, Den.window, Den.settle_ok, Den.settle_rows, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [h1, ↓reduceIte, List.all_eq_true] at h3 ⊢
    rw [← exprsOf_append, ← exprsOf_append] at h1
    refine ⟨_, q.den_runs_near_given hw hx' hdb (s := s.at 0) hq ho hs h2, okOn_of_ready h1, _, Each.of_zipIdx (f := fun x => List.map (fun y => y.1 ++ [(winRun w f ch s x.2
      ((Den.sorted (rowOf (exprsOf w.env o.full (order.map (·.1)))) (order.map (·.2)) (ch.here.order (2 * x.2)) x.1.2).map
        (rowOf (exprsOf w.env o.full args))) y.2).val])
      (Den.sorted (rowOf (exprsOf w.env o.full (order.map (·.1)))) (order.map (·.2)) (ch.here.order (2 * x.2)) x.1.2).zipIdx) 0
      fun x hx => ?_, .of_eq ?_⟩
    · have e := window_near hx' h6 h7 ho (q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows (okOn_of_ready h1) (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hx))
        (Den.sorted_perm (rowOf (exprsOf w.env o.full (order.map (·.1)))) (order.map (·.2)) (ch.here.order (2 * x.2)) _) ((s.at 1).at x.2) (ch.here.order (2 * x.2 + 1))
      refine ⟨_, _, Den.sorted_perm _ _ (ch.here.order (2 * x.2)) _, Den.sorted_pairwise (fun a => by simp [rowOf, exprsOf]) _ _,
        ⟨(s.at 1).at x.2, ch.here.order (2 * x.2 + 1), hs, fun i hi => ?_, rfl⟩, ?_⟩
      · rw [List.length_map] at hi
        exact (congrArg EDen.ok (e i)).trans <| h3 _ (List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨(_, i), List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi), rfl⟩⟩)
      · simp only [e]
        rw [List.length_map, List.range_eq_range']
        exact Flowtract.GoogleSql.Tree.zip_values (fun r v => r ++ [v]) (fun i => (winRun w f ch s x.2 _ i).val) _ 0
    · unfold Den.windowOf
      rw [List.flatMap_def, List.map_flatten, List.map_map]
      simp only [Function.comp_def, List.map_map, id]
  | .apply k n sub q, _, _, ch, s, o, ht, ho, hs, h => by
    kid ht with ts hq
    have hsub : ∃ vs, sub.type? D ts = some vs := by
      split at ht; rotate_left; · cases ht
      split at ht <;> first | exact ⟨_, ‹_›⟩ | cases ht
    obtain ⟨_, hsub⟩ := hsub
    simp only [Rel.den, Den.apply, Den.append, Den.settle_ok, Den.settle_rows, Bool.and_eq_true] at h ⊢
    simp only [h.1, and_self, ↓reduceIte]
    simp only [List.all_eq_true] at h
    have typed : ∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx, x.1.Typed ts := fun x hx =>
      (q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hx))
    refine ⟨_, q.den_runs_near_given hw hx' hdb (s := s.at 0) hq ho hs h.2, _, Each.of_zipIdx 0 fun x hx => ?_, .refl _⟩
    obtain ⟨h1, h2, h3⟩ := subVal_plain (h.1.2 x hx)
    exact ⟨_, sub.den_runs_near_given hw hx' hdb (s := (s.at 1).at (x.2 + 1)) hsub (typed x hx) hs h1, h2, by rw [h3]⟩
  | .call f consts args q, _, _, ch, s, o, ht, ho, hs, h => by
    simp only [Rel.type?] at ht; split at ht; rotate_left; · cases ht
    rename_i hq hc
    split at ht; rotate_left; · cases ht
    split at ht; rotate_left; · cases ht
    split at ht; rotate_left; · cases ht
    rename_i hk _ _ _ hform hps
    simp only [Rel.den, Den.call, Den.append, Den.settle_ok, Den.settle_rows, Bool.and_eq_true] at h ⊢
    simp only [h.1, and_self, ↓reduceIte]
    simp only [List.all_eq_true] at h
    have key : ∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx, (∀ e ∈ args, (e.eval w.env o.full x.1.full).ok = true) := by
      intro x hx e he
      have h1 := h.1.2 x hx
      split at h1
      · rename_i r e'; exact fullRow_ok e' _ (List.mem_map_of_mem he)
      · simp [EDen.absent] at h1
    have ha : ∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx, ∀ g ∈ exprsOf w.env o.full args, (g x.1.full).ok = true :=
      fun x hx g hg => by obtain ⟨e, he, rfl⟩ := Tree.mem_exprsOf hg; exact key x hx e he
    refine ⟨_, q.den_runs_near_given hw hx' hdb (s := s.at 0) hq ho hs h.2, fun r hr e he => ?_, _, Each.of_zipIdx 0 fun x hx => ?_, .refl _⟩
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
      exact key (r, i) (List.mem_zipIdx_iff_getElem?.2 hi) e he
    · have h1 := h.1.2 x hx
      simp only [Tree.fullRow_cellsOf (ha x hx)] at h1 ⊢
      have e := hx'.call hc (s := (s.at 1).at x.2) (a := ⟨consts, [rowOf (exprsOf w.env o.full args) x.1]⟩) ⟨hk, by
        rw [hform]; intro r hr; cases List.mem_singleton.1 hr
        exact args_typed ho ((q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hx))) hps (key x hx), fun _ => rfl⟩
      exact ⟨_, ⟨(s.at 1).at x.2, hs, e.trans (oneValue_runs h1)⟩, rfl⟩
  | .rowwise f consts is n q, _, _, ch, s, o, ht, ho, hs, h => by
    simp only [Rel.type?] at ht; split at ht; rotate_left; · cases ht
    rename_i hq hc
    split at ht; rotate_left; · cases ht
    split at ht; rotate_left; · cases ht
    split at ht; rotate_left; · cases ht
    rename_i hk _ _ _ hform hn
    simp only [Rel.den, Den.rowwise, Bool.and_eq_true, List.all_eq_true] at h ⊢
    rw [List.flatMap_def]
    have typed : ∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx, Contract.TypedArgs _ ⟨consts, [Den.argRow is x.1]⟩ := fun x hx =>
      ⟨hk, by rw [hform]; simpa [Form.input] using Den.argRow_typed ((q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hx))) hn.1, fun _ => rfl⟩
    refine ⟨_, q.den_runs_near_given hw hx' hdb (s := s.at 0) hq ho hs h.1, _, Each.of_zipIdx 0 fun x hx => ⟨_, ⟨(s.at 1).at x.2, hs, (hx'.call hc (typed x hx)).trans (extErrs_ok (h.2 x hx))⟩, fun v hv => ?_, rfl⟩, .refl _⟩
    have := outRows_typed hw hc s x.2 (typed x hx) v hv
    simpa [Decls.reading, Decls.width, hc] using this.length
  | .table f consts q, _, _, ch, s, o, ht, ho, hs, h => by
    simp only [Rel.type?] at ht; split at ht; rotate_left; · cases ht
    rename_i hq hc
    split at ht; rotate_left; · cases ht
    split at ht; rotate_left; · cases ht
    split at ht; rotate_left; · cases ht
    rename_i hk _ _ _ hform hn
    simp only [Rel.den, Den.table, Bool.and_eq_true] at h ⊢
    obtain ⟨h1, h2⟩ := h
    simp only [h1, ↓reduceIte] at h2 ⊢
    have ha : ∀ r ∈ (ch.here.order 0).run (q.den w db (ch.kid 0) (s.at 0) o.full).rows, r.Typed _ := fun r hr =>
      (q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows _ (((ch.here.order 0).perm _).mem_iff.1 hr)
    have ht : Contract.TypedArgs _ ⟨consts, (ch.here.order 0).run (q.den w db (ch.kid 0) (s.at 0) o.full).rows⟩ := ⟨hk, by rw [(Form.whole_spec hform).1]; exact hn ▸ ha, by simp [(Form.whole_spec hform).2.2]⟩
    refine ⟨_, (q.den_runs_near_given hw hx' hdb (s := s.at 0) hq ho hs h1).perm _ _ _ ((ch.here.order 0).perm _).symm, _, ⟨(s.at 1).at 0, hs, (hx'.call hc ht).trans (extErrs_ok h2)⟩, fun v hv => ?_, .refl _⟩
    have := outRows_typed hw hc s 0 ht v hv
    simpa [Decls.reading, Decls.width, hc] using this.length
  | .recur d b st, _, ts, ch, s, o, ht, ho, hs, h => by
    obtain ⟨hb, hst, -⟩ := Rel.type?_recur ht
    rw [Rel.den] at h ⊢
    have typed := (b.den_given hw hdb hb (ch.kid 0) (s.at 0) (cellsTyped_full.2 ho)).rows
    refine ⟨_, b.den_runs_near_given hw hx' hdb (s := s.at 0) hb ho hs (Den.recur_base_ok h), _,
      Den.recur_loop (T := fun t => ∀ r ∈ t, r.Typed ts) (fun i t hT ho' => ?_) (fun i seen t hT _ r hr => ?_) (fun r hr => typed r (Den.mem_fresh hr)) h, .refl _⟩
    · exact (Rel.runs_alike (w := ⟨w.env, x'⟩) (G := (D.set workName ts).reading (db.set workName t)) (G' := (D.reading db).bind t) st rfl
        (fun n _ => Decls.reading_set n) _ _).1
        (st.den_runs_near_given (D := D.set workName ts) hw hx' (hdb.set hT) (s := (s.at 1).at i) hst ho hs ho')
    · exact (st.den_given (D := D.set workName ts) hw (hdb.set hT) hst _ _ (cellsTyped_full.2 ho)).rows r (Den.mem_fresh hr)

theorem Rel.den_runs_near {D : Decls} {db : Database} (hw : w.Conforms D.contracts) (hx' : Near D w x') (hdb : D.Fits db) (q : Rel) {os ts : List SqlType}
    {ch : Choice} {s : Site} {o : Row} (ht : q.type? D os = some ts) (ho : o.Typed os) (hs : s.node = node) (h : (q.den w db ch s o.full).ok = true) :
    q.Runs ⟨w.env, x'⟩ (D.reading db) node o (q.den w db ch s o.full).rows := q.den_runs_near_given hw hx' hdb.given ht ho hs h

theorem Rel.den_runs {D : Decls} {db : Database} (hw : w.Conforms D.contracts) (hdb : D.Fits db) (q : Rel) {os ts : List SqlType} {ch : Choice} {s : Site} {o : Row}
    (ht : q.type? D os = some ts) (ho : o.Typed os) (hs : s.node = node) (h : (q.den w db ch s o.full).ok = true) :
    q.Runs w (D.reading db) node o (q.den w db ch s o.full).rows :=
  q.den_runs_near (x' := w.ext) hw (fun _ _ _ _ _ => rfl) hdb ht ho hs h

end Flowtract.GoogleSql.Core
