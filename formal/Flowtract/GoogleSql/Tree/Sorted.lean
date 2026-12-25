import Flowtract.GoogleSql.Tree.SimNode
import Flowtract.GoogleSql.Tree.Over

/-!
# Flowtract.GoogleSql.Tree.Sorted — a scan whose rows have an order

`ARRAY(SELECT … ORDER BY … LIMIT …)`: the plan of such a scan has the rows and, beside them, the keys that say in which order they come
(`OrderedPlan`). What the tree permits, the plan gives.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Source Value Err Res Table Each Shuffle AggCall Rel)

variable {D : Decls} {w : World} {db : Source} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots} {O : Outer}

/-- 意味: テーブルの行が、キーの順に並んでいること。 -/
def InOrder (w : World) (ρo : Row) (os : List (Core.Expr × Core.Dir)) (t : Table) : Prop :=
  t.Pairwise fun a b => Core.keysLe (os.map (·.2)) (Core.rowOf (Core.exprsOf w.env ρo.full (os.map (·.1))) a)
    (Core.rowOf (Core.exprsOf w.env ρo.full (os.map (·.1))) b) = true

/-- 意味: 並べるキーが、計画の行の列か、外側の行の列であること。 -/
def OrderedPlan.Keys (P : OrderedPlan) : Prop := ∀ y ∈ P.order, (∃ i < P.cur.length, y.1 = .col i) ∨ ∃ i, y.1 = .outer i

/-- 意味: 順序のある走査に許される結果が、計画の行をキーの順に並べたものであること。 -/
def SortedSim (M : Meaning) (x : Ctx) (w : World) (db : Source) (node : String) (O : Outer) (s : Scan) (P : OrderedPlan) : Prop :=
  P.Keys ∧ ∀ o ρo res, Sees O o ρo → P.rel.DocClean w db node ρo → Scan.Ev M x o s res →
    ∃ l t, res = .ok l ∧ P.rel.Doc w db node ρo t ∧ Rows P.cur l t ∧ InOrder w ρo P.order t

/-! ## Rows -/

@[simp] theorem shown_length {cols : List Col} : (shown cols cur).length = cur.length := by simp [shown]

theorem shown_get {cols : List Col} {i : Nat} {c : Col} (h : (shown cols cur)[i]? = some (some c)) : cur[i]? = some (some c) ∧ c ∈ cols := by
  simp only [shown, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨s, h1, h2⟩ := h
  obtain ⟨rfl, h3⟩ := Option.filter_eq_some_iff.1 h2
  exact ⟨h1, by simpa using h3⟩

theorem Reads.shown {cols : List Col} {r : Asn} {ρ : Row} (h : Reads cur r ρ) : Reads (shown cols cur) (Asn.only (cols.map (·.id)) r) ρ :=
  ⟨by simp [h.1], fun i c hc => by
    obtain ⟨h1, h2⟩ := shown_get hc
    rw [Asn.only, ite_eq_left (List.mem_map.2 ⟨c, h2, rfl⟩)]; exact h.2 i c h1⟩

theorem rows_shown {h : Head} {l : List Asn} {t : Table} (hr : Rows cur l t) : Rows (shown h.cols cur) (l.map (Asn.only h.ids)) t :=
  Each.map_left.1 (Each.mono (fun _ _ h => h.shown) hr)

/-- The value of a key does not depend on columns behind those of the row. -/
theorem key_val {n : Nat} {e : Core.Expr} (h : (∃ i < n, e = .col i) ∨ ∃ i, e = .outer i) {ρ : Row} (hl : ρ.length = n) (ext : Row) :
    valOf w.env ρo (ρ ++ ext) e = valOf w.env ρo ρ e := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
  · have h := List.getElem?_eq_getElem (hl ▸ hi)
    have h2 := val_col (w := w) (ρo := ρo) h []
    rw [List.append_nil] at h2
    rw [val_col h ext, h2]
  · rfl

theorem keys_val {n : Nat} {os : List (Core.Expr × Core.Dir)} (h : ∀ y ∈ os, (∃ i < n, y.1 = .col i) ∨ ∃ i, y.1 = .outer i) {ρ : Row} (hl : ρ.length = n) (ext : Row) :
    Core.rowOf (Core.exprsOf w.env ρo.full (os.map (·.1))) (ρ ++ ext) = Core.rowOf (Core.exprsOf w.env ρo.full (os.map (·.1))) ρ := by
  simp only [Core.rowOf, Core.exprsOf, List.map_map]
  exact List.map_congr_left fun y hy => key_val (w := w) (ρo := ρo) (h y hy) hl ext

/-- The first columns and the computed ones behind them. -/
theorem row_more {n : Nat} {es : List Core.Expr} {ρ : Row} (hl : ρ.length = n) (ext : Row) :
    Core.rowOf (Core.exprsOf w.env ρo.full ((List.range n).map .col ++ es)) (ρ ++ ext) = ρ ++ es.map (valOf w.env ρo (ρ ++ ext)) := by
  subst hl
  have h : ((List.range ρ.length).map Core.Expr.col).map (valOf w.env ρo (ρ ++ ext)) = ρ := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact val_col (List.getElem?_eq_getElem h2) ext
  conv => rhs; arg 1; rw [← h]
  rw [← List.map_append]
  simp only [Core.rowOf, Core.exprsOf, List.map_map]
  rfl

theorem colExpr_key {c : Col} {k : Bool} {e : Core.Expr} (h : colExpr O cur c k = .ok e) : (∃ i < cur.length, e = .col i) ∨ ∃ i, e = .outer i := by
  unfold colExpr at h
  split at h
  · split at h
    · split at h
      · cases h; exact .inr ⟨_, rfl⟩
      · simp at h
    · simp at h
  · simp only [bind_ok, Except.ok.injEq] at h
    obtain ⟨i, h1, rfl⟩ := h
    exact .inl ⟨i, (List.getElem?_eq_some_iff.1 (place_ok h1)).1, rfl⟩

theorem orderExprs_key {is : List OrderItem} {os : List (Core.Expr × Core.Dir)} (h : orderExprs O cur is = .ok os) :
    ∀ y ∈ os, (∃ i < cur.length, y.1 = .col i) ∨ ∃ i, y.1 = .outer i := fun y hy => by
  obtain ⟨_, _, h, _⟩ := Each.of_mem (orderExprs_ok h) y hy
  exact colExpr_key h

/-! ## The scans -/

section
variable {h : Head} {i : Scan}

theorem sorted_order {q : Plan} {is : List OrderItem} {os : List (Core.Expr × Core.Dir)} (hi : SSim (meaning D w node) x w db node O i q)
    (ho : orderExprs O (slots q.cols) is = .ok os) (hh : h.ordered = true) :
    SortedSim (meaning D w node) x w db node O (.orderBy h i is) ⟨shown h.cols (slots q.cols), q.rel, os⟩ :=
  ⟨fun y hy => by simpa using orderExprs_key ho y hy, fun o ρo res hO hc hv => by
    cases hv with
    | orderBy h3 h4 h5 =>
      obtain ⟨l, e', t, h6, h7, _⟩ := hi.ok hO hc h3
      cases e'
      obtain ⟨p, h8, h9, h10⟩ := arranged (w := w) ho hO h7 h4
      rw [Delivered, ite_eq_left hh] at h5
      subst h5
      exact ⟨_, p, rfl, h6.perm _ _ _ h8.symm, rows_shown h9, h10⟩
    | input hm h3 =>
      obtain rfl := List.mem_singleton.1 hm
      exact not_ok (hi.ok hO hc h3)⟩

theorem sorted_limit {P : OrderedPlan} {c off : Option Expr} {n : Core.Span} (hi : SortedSim M x w db node O i P) (hn : limitSpan c off = .ok n) (hh : h.ordered = true) :
    SortedSim M x w db node O (.limit h i c off) ⟨shown h.cols P.cur, .limit P.order n P.rel, P.order⟩ :=
  ⟨fun y hy => by simpa using hi.1 y hy, fun o ρo res hO hc hv => by
    cases hv with
    | limit h3 h4 h5 h6 =>
      obtain ⟨l, t, e', h7, h8, h9⟩ := hi.2 _ _ _ hO hc.1 h3
      cases e'; obtain ⟨rfl, e2⟩ := limitSpan_ok hn h4 h5
      rw [e2, Delivered, ite_eq_left hh] at h6
      subst h6
      exact ⟨_, n.cut t, rfl, limit_doc h7 (.refl _) h9, rows_shown (h := h) (Each.cut n h8),
        List.Pairwise.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _)) h9⟩
    | input hm h3 =>
      obtain rfl := List.mem_singleton.1 hm
      obtain ⟨_, _, e, _⟩ := hi.2 _ _ _ hO hc.1 h3
      cases e⟩

/-- LIMIT over a scan with an order, whose own rows have none. -/
theorem ordered_limit_node {Q : OrderedPlan} {P P0 : Plan} {c off : Option Expr} {n : Core.Span} (hi : SortedSim (meaning D w node) x w db node O i Q) (hn : limitSpan c off = .ok n)
    (h1 : pick Q.cur h.cols (.limit Q.order n Q.rel) = .ok P0) (h2 : checked D O P0 = .ok P) : SSim (meaning D w node) x w db node O (.limit h i c off) P :=
  picked_node h1 h2 fun hO hc hv => by
    cases hv with
    | limit h3 h4 h5 h6 =>
      obtain ⟨l, t, e', h7, h8, h9⟩ := hi.2 _ _ _ hO hc.1 h3
      cases e'; obtain ⟨rfl, e2⟩ := limitSpan_ok hn h4 h5
      rw [e2] at h6
      exact ⟨_, rfl, _, h6, _, limit_doc h7 (.refl _) h9, Each.cut n h8⟩
    | input hm h3 =>
      obtain rfl := List.mem_singleton.1 hm
      obtain ⟨_, _, e, _⟩ := hi.2 _ _ _ hO hc.1 h3
      cases e

theorem with_computed {cs : List (Col × Expr)} (hn : distinctIds (cs.map (·.1)) = true) (hd : separateIds (cur.filterMap id) (cs.map (·.1)) = true)
    {a : Asn} {ρ : Row} (hr : Reads cur a ρ) {vs : List Value} (hl : vs.length = cs.length) :
    Reads (cur ++ slots (cs.map (·.1))) (a.with (.of (cs.map (·.1.id)) vs)) (ρ ++ vs) := by
  have h1 := reads_of (cols := cs.map (·.1)) (vs := vs) (distinct_nodup.1 hn) (by simp [hl])
  rw [List.map_map] at h1
  refine hr.with h1 fun c hc => of_none fun hm => ?_
  refine separate_ids.1 hd c.id (List.mem_map.2 ⟨c, List.mem_filterMap.2 ⟨_, hc, rfl⟩, rfl⟩) ?_
  rw [List.map_map]; exact hm

theorem sorted_project {P : OrderedPlan} {cs : List (Col × Expr)} {es : List Core.Expr} {hs : List Hoist} (hi : SortedSim M x w db node O i P)
    (L : ∀ {o ρo}, Sees O o ρo → LSim M x o w db node ρo P.cur (cs.map (·.2)) es hs)
    (hn : distinctIds (cs.map (·.1)) = true) (hd : separateIds (P.cur.filterMap id) (cs.map (·.1)) = true) (hh : h.ordered = true) :
    SortedSim M x w db node O (.project h cs i) ⟨shown h.cols (P.cur ++ slots (cs.map (·.1))),
      .project ((List.range P.cur.length).map .col ++ es) (hoist hs P.cur.length P.rel), P.order⟩ :=
  ⟨fun y hy => (hi.1 y hy).imp (fun ⟨i, h1, h2⟩ => ⟨i, by simp; omega, h2⟩) id, fun o ρo res hO hc hv => by
    have hq := (hoist_clean hs _ _ hc.1).1
    have fine : ∀ t', (hoist hs P.cur.length P.rel).Doc w db node ρo t' → ∀ ρ ∈ t', ∀ e ∈ es, Fine w.env ρo ρ e := fun t' h4 ρ h e he =>
      hc.2 t' h4 ρ h e (List.mem_append.2 (.inr he))
    cases hv with
    | project h3 h4 h5 =>
      obtain ⟨l, t, e', h6, h7, h8⟩ := hi.2 _ _ _ hO hq h3
      cases e'
      obtain ⟨zs, g1, g2, g3⟩ := computed_trace h4
      obtain ⟨t', g4, g5, g6⟩ := steps_kept (L hO) rfl h6 hc.1 (fun z hz => g2 z hz _) (g1 ▸ h7)
      rw [Delivered, ite_eq_left hh] at h5
      subst h5
      have h7' : Rows P.cur (zs.map (·.1)) t := g1 ▸ h7
      have hlen := Rows.length_mem h7
      refine ⟨_, _, rfl, ⟨t', g4, .refl _⟩, rows_shown (Each.map_right.1 ?_), ?_⟩
      · refine Each.mono ?_ (Each.comp (Each.flip g3) (Each.with_mem (Each.and g6 (Each.comp (Each.map_left.2 h7') g5))))
        rintro r' ρ' ⟨z, ⟨vs, hl, hz, rfl⟩, ⟨⟨_, hg⟩, ρ, hr, ext, rfl⟩, hm⟩
        have hg := by simpa using hg []
        rw [hz] at hg
        have hv := got_ok hg (fine t' g4 _ hm)
        rw [row_more hr.1, ← hv]
        exact with_computed hn hd hr hl
      · refine List.pairwise_map.2 (Each.pairwise (R := fun ρ ρ' => ρ.length = P.cur.length ∧ ∃ ext, ρ' = ρ ++ ext) ?_ (Each.mono_mem (fun a ha b h => ⟨hlen a ha, h⟩) g5) h8)
        rintro a _ b _ ⟨ha, ea, rfl⟩ ⟨hb, eb, rfl⟩ hab
        rw [row_more ha, row_more hb, keys_val hi.1 ha, keys_val hi.1 hb]; exact hab
    | projectErr h3 h4 =>
      obtain ⟨l, t, e', h6, h7, h8⟩ := hi.2 _ _ _ hO hq h3
      cases e'
      cases h4 with
      | err hm h4 =>
        obtain ⟨zs, h1, h2, z, hz, h3⟩ := trace_error (cur := P.cur) hm h4
        obtain ⟨t', g4, g5⟩ := steps (L hO) rfl h6 hc.1 h2 (h1 ▸ h7)
        exact (trace_absurd g5 ⟨z, hz, h3⟩ (fine t' g4)).elim
    | input hm h3 =>
      obtain rfl := List.mem_singleton.1 hm
      obtain ⟨_, _, e, _⟩ := hi.2 _ _ _ hO hq h3
      cases e⟩
end

/-! ## The array -/

/-- The values of one column. -/
theorem column_vals {c : Col} {j : Nat} (hp : place cur c = .ok j) : ∀ {l : List Asn} {t : Table}, Rows cur l t →
    l.mapM (Asn.vals · [c.id]) = some ((t.map fun ρ => valOf w.env ρo ρ (.col j)).map fun v => [v])
  | [], [], _ => rfl
  | a :: l, ρ :: t, h => by
    have ih := column_vals hp h.2
    obtain ⟨v, h1, h2⟩ := h.1.place hp
    have h3 := val_col (w := w) (ρo := ρo) h2 []
    rw [List.append_nil] at h3
    simp only [List.mapM_cons, ih, List.map_cons, h3]
    simp [Asn.vals, h1]

theorem ones_inj {vs vs' : List Value} (h : (vs.map fun v => [v]) = vs'.map fun v => [v]) : vs = vs' := by
  rw [← firstCol_ones vs, h, firstCol_ones]

/-- The argument rows of the array: the value, then the keys. -/
theorem byArgs {os : List (Core.Expr × Core.Dir)} {j : Nat} {f : Core.AggFn} {t : Table} : argRows w ρo ⟨f, .col j :: os.map (·.1)⟩ t =
    t.map fun ρ => valOf w.env ρo ρ (.col j) :: Core.rowOf (Core.exprsOf w.env ρo.full (os.map (·.1))) ρ := rfl

/-- Rows in the order of the keys are collected in this order. -/
theorem ordered_self {os : List (Core.Expr × Core.Dir)} {j : Nat} {f : Core.AggFn} {t : Table} (h : InOrder w ρo os t) :
    Core.orderedCol (os.map (·.2)) none (argRows w ρo ⟨f, .col j :: os.map (·.1)⟩ t) = t.map fun ρ => valOf w.env ρo ρ (.col j) := by
  unfold Core.orderedCol
  have h1 : (argRows w ρo ⟨f, .col j :: os.map (·.1)⟩ t).Pairwise fun a b => Core.keysLe (os.map (·.2)) a.tail b.tail = true := by
    rw [byArgs]; exact List.pairwise_map.2 h
  rw [sortBy_id h1, byArgs]
  simp [Core.firstCol, Function.comp_def]

theorem ordered_length {ds : List Core.Dir} {rows : List Row} : (Core.orderedCol ds none rows).length = rows.length := by
  simp [Core.orderedCol, Core.firstCol, (Core.sortBy_perm _ _).length_eq]

theorem arrayBy_val {ds : List Core.Dir} {rows : List Row} {s : Site} {sh : Shuffle Row} (h : ((Core.AggFn.arrayAggBy none ds).run w s sh rows).ok = true) :
    ((Core.AggFn.arrayAggBy none ds).run w s sh rows).val = if rows.isEmpty then none else some (.arr (Core.orderedCol ds none (sh.run rows))) := by
  simp only [Core.AggFn.run] at h ⊢
  split
  · rfl
  · rename_i hr
    simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hi; rw [ite_eq_left hi]; rfl
    · cases h

theorem esim_array_by {to : Asn} {t : Ty} {kind : String} (hk : kind = "ARRAY") {ty : Core.SqlType} {ps : List (Col × Bool)} {s : Scan} {cols : List (Col × Nat)} {types : List Core.SqlType}
    {P : OrderedPlan} {c : Col} {j : Nat} (hcols : s.head.cols = [c]) (hj : place P.cur c = .ok j)
    {outs : List Hoist} (hc : Handing to ρo cur cur.length ps cols outs) (h : SortedSim M x w db node ⟨cols, types⟩ s P) :
    ESim M x to w db node ρo cur (.subquery t kind ps none s) (.col (cur.length + outs.length)) (outs ++ [.sub .scalar (arrayBy ty P j)]) := by
  intro ρ hcl r res hr hv
  obtain ⟨ρ1, h0⟩ := HClean.exists hcl.left
  obtain ⟨⟨h1, -⟩, -⟩ := hcl.right h0
  have hands := hc.sim (ext := []) hr (by simpa using hr.1) (by simpa using h0)
  obtain ⟨h2, h3⟩ := over_clean h1
  cases hv with
  | array hp h5 h6 =>
    rename_i p l vs
    obtain ⟨l', t', e1, h9, h10, h11⟩ := h.2 _ _ _ (hands.sees hp) h2 h5
    cases e1
    rw [Head.ids, hcols, List.map_singleton, column_vals (w := w) (ρo := ρ1) hj h10] at h6
    obtain rfl := ones_inj (Option.some.inj h6)
    obtain ⟨-, h12, -⟩ := h3 _ h9
    have h12 := Core.AggFn.run_good w (.top node) default _ _ (h12 _ (.head _) (.top node) default rfl)
    have h13 := arrayBy_val h12
    have h15 := over_doc (e := .ifNull (.col 0) (.lit ty (some (.arr [])))) h9 (aggs := [⟨.arrayAggBy none (P.order.map (·.2)), .col j :: P.order.map (·.1)⟩])
      (vs := [_]) ⟨⟨(.top node), default, rfl, rfl⟩, trivial⟩
    rw [arrPick.2, h13, show ∀ l : List Row, (default : Shuffle Row).run l = l from fun _ => rfl, ordered_self h11] at h15
    have h16 : (arrayBy ty P j).Doc w db node ρ1 [[some (.arr (t'.map fun ρ => valOf w.env ρ1 ρ (.col j)))]] := by
      cases t' <;> exact h15
    exact ⟨_, h0.append ⟨_, ⟨_, h16, rfl⟩, rfl⟩, fun tail => has_val fun _ => val_last hr.1 h0 _ tail⟩
  | arrayMany hp h5 h6 =>
    obtain ⟨l', t', e1, h9, h10, -⟩ := h.2 _ _ _ (hands.sees hp) h2 h5
    cases e1
    obtain ⟨-, h11, -⟩ := h3 _ h9
    have h12 := Core.AggFn.run_good w (.top node) default _ _ (h11 _ (.head _) (.top node) default rfl)
    have h13 : ¬ Core.InInt64 (Core.orderedCol (P.order.map (·.2)) none (argRows w ρ1 ⟨.arrayAggBy none (P.order.map (·.2)), .col j :: P.order.map (·.1)⟩ t')).length := by
      rw [ordered_length]; simpa [argRows, ← Each.length h10] using h6
    simp only [Core.AggFn.run, show ∀ l : List Row, (default : Shuffle Row).run l = l from fun _ => rfl, h13, ↓reduceIte] at h12
    split at h12
    · rename_i h14
      exact absurd (by rw [ordered_length, List.isEmpty_iff.1 h14]; decide) h13
    · cases h12
  | subErr hp h5 =>
    obtain ⟨l, t', h6, _⟩ := h.2 _ _ _ (hands.sees hp) h2 h5
    cases h6
  | _ => simp at hk

end Flowtract.GoogleSql.Tree
