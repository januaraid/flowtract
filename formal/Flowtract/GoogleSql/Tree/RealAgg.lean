import Flowtract.GoogleSql.Tree.RealJoin

/-!
# Flowtract.GoogleSql.Tree.RealAgg — computed columns, first rows and GROUP BY on the way back
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Err Res Value Table Each Rel OkOn AggFn AggCall Shuffle)

variable {D : Decls} {w : World} {G : Core.Reading} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots} {O : Outer}

/-! ## Computed columns -/

/-- Every computed column is passed on, so that the plan evaluates it as well. -/
theorem out_rows {cs : List (Col × Expr)} {cols : List Col} {es out : List Core.Expr} (hl : es.length = cs.length)
    (hn : ((cs.map (·.1)).map (·.id)).Nodup) (hall : ∀ c ∈ cs.map (·.1), c ∈ cols) (ho : Each (fun c e => outExpr cur (cs.map (·.1)) es c = .ok e) cols out)
    {ρ : Row} (h : OkRow w ρo ρ out) : OkRow w ρo ρ es := fun e he => by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem he
  have hi' : i < (cs.map (·.1)).length := by rw [List.length_map, ← hl]; exact (List.getElem?_eq_some_iff.1 hi).1
  have hci := List.getElem?_eq_getElem hi'
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (hall _ (List.mem_of_getElem? hci))
  obtain ⟨e', he', h1⟩ := Each.get ho hj
  rcases outExpr_ok h1 with ⟨i', h2, h3⟩ | ⟨h2, _⟩
  · rw [findIdx_self hn hci] at h2; cases h2
    rw [hi] at h3; cases h3; exact h _ (List.mem_of_getElem? he')
  · rw [findIdx_self hn hci] at h2; cases h2

theorem out_reads {cs : List (Col × Expr)} {cols : List Col} {es out : List Core.Expr} {n : Nat} (hl : es.length = cs.length)
    (ho : Each (fun c e => outExpr cur (cs.map (·.1)) es c = .ok e) cols out) {r : Asn} {ρ : Row} (hr : Reads (cur ++ List.replicate n none) r ρ) :
    Reads (slots cols) (r.with (.of (cs.map (·.1.id)) (es.map (valOf w.env ρo ρ)))) (Core.rowOf (Core.exprsOf w.env ρo.full out) ρ) := by
  refine ⟨by simp [Core.rowOf, Core.exprsOf, slots, Each.length ho], fun i c hi => ?_⟩
  rw [slots_get] at hi
  obtain ⟨e, he, h6⟩ := Each.get ho hi
  simp only [Core.rowOf, Core.exprsOf, List.map_map, List.getElem?_map, he, Option.map_some, Function.comp]
  rcases outExpr_ok h6 with ⟨j, h7, h8⟩ | ⟨h7, j, h8, rfl⟩
  · have := of_first (vs := es.map (valOf w.env ρo ρ)) h7 (by simp [hl])
    rw [List.map_map] at this
    simp only [Asn.with, Function.comp_def] at this ⊢
    rw [this, List.getElem?_map, h8]; rfl
  · have hnone : Asn.of (cs.map (·.1.id)) (es.map (valOf w.env ρo ρ)) c.id = none := of_none fun hm => by
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
      have := List.findIdx?_eq_none_iff.1 h7 y.1 (List.mem_map.2 ⟨y, hy, rfl⟩)
      simp [e] at this
    have hp := (hr.2 j c (by
      have := place_ok h8
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1]; exact this))
    have hj : j < ρ.length := by
      rw [hr.1, List.length_append]; exact Nat.lt_add_right _ (List.getElem?_eq_some_iff.1 (place_ok h8)).1
    have hx := val_col (w := w) (ρo := ρo) (List.getElem?_eq_getElem hj) []
    simp only [List.append_nil, valOf] at hx
    simp only [Asn.with, hnone, Option.none_or, hp, hx, List.getElem?_eq_getElem hj]

theorem nones_replicate {hs : List Hoist} : (hs.map fun _ => (none : Option Col)) = List.replicate hs.length none := by
  induction hs with | nil => rfl | cons _ _ ih => rw [List.map_cons, ih]; rfl

theorem computed_real {cs : List (Col × Expr)} {es : List Core.Expr} {R S : Asn → Row → Prop} {f : Row → Row}
    (hv : ValsAt M x o w ρo R (cs.map (·.2)) es) (hS : ∀ r ρ, R r ρ → S (r.with (.of (cs.map (·.1.id)) (es.map (valOf w.env ρo ρ)))) (f ρ)) :
    ∀ {l : List Asn} {t : Table}, Each R l t → (∀ ρ ∈ t, OkRow w ρo ρ es) → ∃ k, Computed.Ev M x o cs l (.ok k) ∧ Each S k (t.map f)
  | [], [], _, _ => ⟨[], .nil, trivial⟩
  | _ :: _, ρ :: _, h, hok => by
    obtain ⟨k, h1, h2⟩ := computed_real hv hS h.2 fun ρ hρ => hok ρ (.tail _ hρ)
    exact ⟨_, .cons (hv h.1 (hok ρ (.head _))) h1, hS _ _ h.1, h2⟩

section
variable {h : Head} {i : Scan} {q P P0 : Plan} (hi : RSSim M x w G node O i q)
include hi

theorem project_real {cs : List (Col × Expr)} {es out : List Core.Expr} {hs : List Hoist}
    (L : ∀ {o ρo}, Sees O o ρo → RLSim M x o w G node ρo (slots q.cols) (cs.map (·.2)) es hs) (hl : ∀ {o ρo}, Sees O o ρo → es.length = cs.length)
    (hn : distinctIds (cs.map (·.1)) = true) (hall : ∀ c ∈ cs.map (·.1), c ∈ h.cols)
    (ho : h.cols.mapM (outExpr (slots q.cols) (cs.map (·.1)) es) = .ok out)
    (h2 : checked D O ⟨.project out (hoist hs q.cols.length q.rel), h.cols⟩ = .ok P) : RSSim M x w G node O (.project h cs i) P :=
  delivered_real rfl h2 fun {o ρo t} hO hr => by
    obtain ⟨u, h3, h4, h5⟩ := hr
    obtain ⟨l, h6, v, h7, h8⟩ := hi.input hO h3
    have hout : ∀ ρ ∈ v, OkRow w ρo ρ es := fun ρ hρ => out_rows (hl hO) (distinct_nodup.1 hn) hall (mapM_ok ho) (okOn_perm h4 h7 ρ hρ)
    obtain ⟨k, h9, h10⟩ := computed_real (S := Reads (slots h.cols)) (f := Core.rowOf (Core.exprsOf w.env ρo.full out))
      (fun _ _ h => (L hO).vals h.1) (fun r ρ h => out_reads (n := hs.length) (hl hO) (mapM_ok ho) (by rw [← nones_replicate]; exact h.2)) h8 hout
    exact ⟨k, _, (h7.map _).trans h5, h10, fun l' hd => .project h6 h9 hd⟩

/-- LIMIT directly over ORDER BY. -/
theorem top_real {h' : Head} {is : List OrderItem} {os : List (Core.Expr × Core.Dir)} {c : Expr} {n : Nat} {p : Plan} (hc : countOf c = .ok n)
    (ho : orderExprs O (slots q.cols) is = .ok os) (hh : h'.ordered = true) (hp : pick (slots q.cols) h'.cols (.limit os n q.rel) = .ok p)
    (h1 : pick (slots p.cols) h.cols p.rel = .ok P0) (h2 : checked D O P0 = .ok P) :
    RSSim M x w G node O (.limit h (.orderBy h' i is) (some c) none) P :=
  picked_real rfl h1 h2 fun {o ρo u} hO hr => by
    obtain ⟨u2, ⟨t, h3, -, p', h4, h5, h6⟩, h7⟩ := picked_runs hp hr
    obtain ⟨l, t', h8, h9, h10⟩ := hi.rows hO h3
    obtain ⟨l2, h11, h12⟩ := perm_back h10 ((perm_of_order h8).trans h4.symm)
    have harr : Arranged o is l l2 := ⟨h11, Each.pairwise (fun ρa a ρb b ha hb hk hbf => by
      rw [(before_keys (w := w) (orderExprs_ok ho) hO ha.1 hb.1).1 hbf] at hk; cases hk) (Each.flip h12) h5⟩
    obtain ⟨t2, h13, h14⟩ := h7 h6 (Each.take n (Each.mono (fun _ _ h => h.1) h12))
    have hm := countOf_run hc
    refine ⟨(l2.map (Asn.only h'.ids)).take n, t2, h13, ?_, fun l' hd => .limit (.orderBy h9 harr (by simp [Delivered, hh])) hm rfl (show Delivered h _ l' from hd)⟩
    rw [(pick_ok hp).1, ← List.map_take]
    exact Each.map_left.1 (Each.mono (fun _ _ h => reads_only h) h14)
end

/-! ## One aggregate function -/

theorem ite_row {ρ : Row} {c a b : Core.Expr} (h : ((Core.Expr.ite c a b).eval w.env ρo.full ρ.full).ok = true) :
    (c.eval w.env ρo.full ρ.full).ok = true ∧
    valOf w.env ρo ρ (.ite c a b) = if (valOf w.env ρo ρ c).isTrue then valOf w.env ρo ρ a else valOf w.env ρo ρ b := by
  unfold valOf at *
  simp only [Core.Expr.eval, Core.EDen.ite] at h ⊢
  cases hok : (c.eval w.env ρo.full ρ.full).ok
  · rw [hok] at h; simp at h
  · cases hB : (c.eval w.env ρo.full ρ.full).val.isBoolish
    · rw [hok, hB] at h; simp at h
    · cases ht : (c.eval w.env ρo.full ρ.full).val.isTrue <;> exact ⟨rfl, by simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]⟩

theorem aggArgs_row {f : Fn} {d : Bool} {es : List Core.Expr} {c : AggCall} (h : aggCall D f d es = .ok c) {ρ : Row}
    (hf : OkRow w ρo ρ c.args) : OkRow w ρo ρ es := by
  rcases aggCall_ok h with ⟨k, _, _, rfl⟩ | ⟨_, op, _, ⟨_, h, _⟩ | ⟨_, _, a, rfl, rfl⟩ | ⟨_, _, a, rfl, rfl⟩⟩
  · exact hf
  · rwa [h] at hf
  · exact hf
  · intro e he
    rw [List.mem_singleton.1 he]
    exact (ite_row (hf _ (.head _))).1

theorem countIf_row {a : Core.Expr} : ∀ {g : List Row}, (∀ ρ ∈ g, OkRow w ρo ρ [.ite a (.lit .int64 (Value.int 1)) (.lit .int64 none)]) →
    (Core.nonNull (Core.firstCol (argsOn w ρo [.ite a (.lit .int64 (Value.int 1)) (.lit .int64 none)] g))).length =
      ((argsOn w ρo [a] g).filter fun r => r.headD none = some (.bool true)).length
  | [], _ => rfl
  | ρ :: g, h => by
    have ih := countIf_row (g := g) fun ρ hρ => h ρ (.tail _ hρ)
    have h1 := (ite_row (h ρ (.head _) _ (.head _))).2
    rw [argsOn_eq, argsOn_eq] at ih ⊢
    simp only [Core.firstCol, Core.nonNull, List.map_cons, List.map_nil, List.filter_cons, List.headD_cons, h1] at ih ⊢
    by_cases ht : (valOf w.env ρo ρ a).isTrue = true
    · have := Core.Value.isTrue_iff.1 ht
      simp only [↓reduceIte, this, decide_true, List.length_cons, ← ih]
      rfl
    · have : valOf w.env ρo ρ a ≠ some (.bool true) := fun e => ht (Core.Value.isTrue_iff.2 e)
      simp only [ht, ↓reduceIte, this, decide_false, Bool.false_eq_true, ← ih]
      rfl

theorem readBy_all {n : String} (hn : defaultNulls n = true) {rows : List (List Value)} : ReadBy false n rows rows :=
  ⟨rows, rfl, (ite_eq_right (by rintro rfl; simp [defaultNulls] at hn)).symm⟩

theorem readBy_distinct {n : String} (hn : defaultNulls n = true) {rows : List (List Value)} : ReadBy true n rows rows.eraseDups :=
  ⟨_, ⟨Core.nodup_eraseDups _ _ (Nat.le_refl _), fun _ => List.mem_eraseDups⟩, (ite_eq_right (by rintro rfl; simp [defaultNulls] at hn)).symm⟩

/-- The value of a converted aggregate function is one the tree permits, on the same rows. -/
theorem aggValue_real {f : Fn} {d : Bool} {es : List Core.Expr} {c : AggCall} (h : aggCall D f d es = .ok c) {g : List Row}
    (hf : ∀ ρ ∈ g, OkRow w ρo ρ c.args) {n : String} (hn : defaultNulls n = true) {t : Ty} {v : Value} (hr : c.fn.Runs w node (argsOn w ρo c.args g) v) :
    ∃ used, ReadBy d n (argsOn w ρo es g) used ∧ (meaning D w node).agg f t used (.ok v) := by
  obtain ⟨s, sh, hs, h1, h2⟩ := hr
  rcases aggCall_ok h with ⟨k, hk, rfl, rfl⟩ | ⟨hk, op, hop, ⟨rfl, h3, h4⟩ | ⟨rfl, rfl, a, rfl, rfl⟩ | ⟨rfl, rfl, a, rfl, rfl⟩⟩
  · refine ⟨_, readBy_all hn, s, sh, hs, ?_⟩
    simp only [hk]; exact .inr ⟨h1, congrArg Except.ok h2.symm⟩
  · refine ⟨_, readBy_all hn, s, sh, hs, ?_⟩
    simp only [hk]; exact ⟨op, hop, .inr (by rw [h4, ← h3]; exact ⟨h1, congrArg Except.ok h2.symm⟩)⟩
  · refine ⟨(argsOn w ρo [a] g).eraseDups, readBy_distinct hn, s, sh, hs, ?_⟩
    simp only [hk]
    refine ⟨_, hop, .inr ?_⟩
    have : AggOp.den w s sh (argsOn w ρo [a] g).eraseDups .count = AggFn.run w s sh (argsOn w ρo [a] g) .countDistinct := by
      simp only [AggOp.den, AggFn.run]
      rw [count_distinct (Core.nodup_eraseDups _ _ (Nat.le_refl _)) (fun r => List.mem_eraseDups) fun r hr => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr; rfl]
    rw [this]; exact ⟨h1, congrArg Except.ok h2.symm⟩
  · refine ⟨_, readBy_all hn, s, sh, hs, ?_⟩
    simp only [hk]
    refine ⟨_, hop, .inr ?_⟩
    have : AggOp.den w s sh (argsOn w ρo [a] g) .countIf =
        AggFn.run w s sh (argsOn w ρo [.ite a (.lit .int64 (Value.int 1)) (.lit .int64 none)] g) .count := by
      simp only [AggOp.den, AggFn.run]; rw [countIf_row hf]
    rw [this]; exact ⟨h1, congrArg Except.ok h2.symm⟩

theorem argRows_real {R : Asn → Row → Prop} {as : List Expr} {es : List Core.Expr} (hv : ValsAt M x o w ρo R as es) :
    ∀ {l : List Asn} {t : Table}, Each R l t → (∀ ρ ∈ t, OkRow w ρo ρ es) → ArgRows.Ev M x o as l (.ok (argsOn w ρo es t))
  | [], [], _, _ => .nil
  | _ :: _, ρ :: _, h, hok => by
    have h1 := hv h.1 (hok ρ (.head _))
    have h2 := argRows_real hv h.2 fun ρ hρ => hok ρ (.tail _ hρ)
    rw [argsOn_eq] at h2 ⊢
    exact .cons h1 h2

/-! ## The functions of a group -/

theorem valsAt_split {R : Asn → Row → Prop} {as bs : List Expr} {es fs : List Core.Expr} (hl : es.length = as.length)
    (h : ValsAt M x o w ρo R (as ++ bs) (es ++ fs)) (P : Row → Prop) (hP : ∀ ρ, P ρ → OkRow w ρo ρ (es ++ fs)) :
    ValsAt M x o w ρo (fun r ρ => R r ρ ∧ P ρ) as es ∧ ValsAt M x o w ρo (fun r ρ => R r ρ ∧ P ρ) bs fs := by
  have key : ∀ {r ρ}, R r ρ → P ρ → _ := fun {r ρ} h1 h2 => Exprs.split (us := es.map (valOf w.env ρo ρ)) (by simpa using hl) (by
    have := h h1 (hP _ h2); rwa [List.map_append] at this)
  exact ⟨fun _ _ h _ => (key h.1 h.2).1, fun _ _ h _ => (key h.1 h.2).2⟩

theorem aggs_real {R : Asn → Row → Prop} : ∀ {aggs : List (Col × Agg)} {ys : List (List Core.Expr × AggCall)}, AggsAs D aggs ys → (∀ a ∈ aggs, PlainAgg a) →
    ValsAt (meaning D w node) x o w ρo (fun r ρ => R r ρ ∧ OkRow w ρo ρ (ys.flatMap (·.2.args))) (aggs.flatMap aggArgs) (ys.flatMap (·.1)) →
    ∀ {l l' : List Asn} {g : Table} {vs : List Value}, l'.Perm l → Each R l' g → (∀ ρ ∈ g, OkRow w ρo ρ (ys.flatMap (·.2.args))) →
      Each (fun (y : List Core.Expr × AggCall) v => y.2.fn.Runs w node (argsOn w ρo y.2.args g) v) ys vs → Aggs.Ev (meaning D w node) x o aggs l (.ok vs)
  | [], [], _, _, _, _, _, _, vs, _, _, _, h => by cases vs with | nil => exact .nil | cons => exact h.elim
  | (c, .mk f t as d n is lim) :: aggs, (es, call) :: ys, hy, hp, hv, l, l', g, v :: vs, h1, h2, h3, h4 => by
    obtain ⟨_, _, _, _, _, _, _, _, e, hn, hl, ha⟩ := hy.1
    cases e
    obtain ⟨rfl, rfl⟩ : is = [] ∧ lim = none := hp _ (.head _)
    have hes : ∀ ρ, OkRow w ρo ρ (ys.flatMap (·.2.args)) → OkRow w ρo ρ (ys.flatMap (·.1)) := fun ρ h e he => by
      obtain ⟨y, hyy, he⟩ := List.mem_flatMap.1 he
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ha⟩ := Each.of_mem hy.2 y hyy
      exact aggArgs_row ha (fun e he => h e (List.mem_flatMap.2 ⟨y, hyy, he⟩)) e he
    have hall : ∀ ρ, OkRow w ρo ρ (((es, call) :: ys).flatMap (·.2.args)) → OkRow w ρo ρ (es ++ ys.flatMap (·.1)) := fun ρ h e he => by
      rcases List.mem_append.1 he with he | he
      · exact aggArgs_row ha (fun e he => h e (List.mem_append.2 (.inl he))) e he
      · exact hes ρ (fun e he => h e (List.mem_append.2 (.inr he))) e he
    have hv' : ValsAt (meaning D w node) x o w ρo (fun r ρ => R r ρ ∧ OkRow w ρo ρ (((es, call) :: ys).flatMap (·.2.args))) (as ++ aggs.flatMap aggArgs) (es ++ ys.flatMap (·.1)) := hv
    obtain ⟨h5, h6⟩ := valsAt_split hl hv' (fun ρ => OkRow w ρo ρ (((es, call) :: ys).flatMap (·.2.args))) hall
    have h2' : Each (fun r ρ => R r ρ ∧ OkRow w ρo ρ (((es, call) :: ys).flatMap (·.2.args))) l' g := Each.mono (fun _ _ h => ⟨h.1, h3 _ h.2⟩) (Each.with_mem h2)
    obtain ⟨used, h7, h8⟩ := aggValue_real ha (fun ρ hρ e he => h3 ρ hρ e (List.mem_append.2 (.inl he))) hn (t := t) h4.1
    refine .cons (.mk (l := none) ⟨h1, List.pairwise_of_forall fun _ _ h => h⟩ (argRows_real (fun r ρ h => h5 ⟨h, h.2⟩) h2' fun ρ hρ e he =>
      hall ρ (h3 ρ hρ) e (List.mem_append.2 (.inl he))) h7 h8) ?_
    exact aggs_real (R := fun r ρ => R r ρ ∧ OkRow w ρo ρ (((es, call) :: ys).flatMap (·.2.args))) hy.2 (fun a ha => hp a (.tail _ ha)) (fun r ρ h => h6 ⟨h.1, h.1.2⟩) h1 h2'
      (fun ρ hρ e he => h3 ρ hρ e (List.mem_append.2 (.inr he))) h4.2

/-! ## All groups -/

theorem keptGroups_mem {ks : List Core.Expr} {u : Table} {g : Row × List Row} (h : g ∈ Core.Den.keptGroups (Core.exprsOf w.env ρo.full ks) u) :
    g.2 = u.filter fun ρ => Core.rowOf (Core.exprsOf w.env ρo.full ks) ρ = g.1 := by
  unfold Core.Den.keptGroups at h
  split at h
  · rename_i e
    obtain rfl : ks = [] := by simpa [Core.exprsOf] using e
    rw [List.mem_singleton.1 h]
    exact (List.filter_eq_self.2 fun _ _ => rfl).symm
  · exact (Core.Den.mem_groups h).2

theorem keptGroups_keys {ks : List Core.Expr} {u : Table} :
    if ks = [] then (Core.Den.keptGroups (Core.exprsOf w.env ρo.full ks) u).map (·.1) = [[]]
    else ((Core.Den.keptGroups (Core.exprsOf w.env ρo.full ks) u).map (·.1)).Nodup ∧
      ∀ k, k ∈ (Core.Den.keptGroups (Core.exprsOf w.env ρo.full ks) u).map (·.1) ↔ ∃ ρ ∈ u, Core.rowOf (Core.exprsOf w.env ρo.full ks) ρ = k := by
  unfold Core.Den.keptGroups
  split
  · rename_i e; subst e; rfl
  · rename_i e
    rw [ite_eq_right (by simpa [Core.exprsOf] using e)]
    have : (Core.Den.groups (Core.rowOf (Core.exprsOf w.env ρo.full ks)) u).map (·.1) = Core.Den.keysOf (Core.rowOf (Core.exprsOf w.env ρo.full ks)) u := by
      unfold Core.Den.groups; rw [List.map_map]; exact List.map_id _
    rw [this]; exact ⟨Core.Den.keysOf_nodup, fun k => Core.Den.mem_keysOf⟩

theorem groups_real {cs : List ColId} {aggs : List (Col × Agg)} {rows : List (Asn × List Value)} {S : Asn → Row → Prop} :
    ∀ {gs : List (Row × List Row)} {out : List Row}, Each (fun (g : Row × List Row) r => ∃ vs, Aggs.Ev M x o aggs ((rows.filter fun r => r.2 = g.1).map (·.1)) (.ok vs) ∧
      S ((Asn.of cs g.1).with (.of (aggs.map (·.1.id)) vs)) r) gs out → ∃ k, Groups.Ev M x o cs aggs rows (gs.map (·.1)) (.ok k) ∧ Each S k out
  | [], [], _ => ⟨[], .nil, trivial⟩
  | _ :: _, _ :: _, h => by
    obtain ⟨vs, h1, h2⟩ := h.1
    obtain ⟨k, h3, h4⟩ := groups_real h.2
    exact ⟨_, .cons h1 h3, h2, h4⟩

theorem group_reads {keys : List (Col × Expr)} {aggs : List (Col × Agg)} (hd : distinctIds (keys.map (·.1) ++ aggs.map (·.1)) = true) {k vs : Row}
    (hk : k.length = keys.length) (hv : vs.length = aggs.length) :
    Reads (slots (keys.map (·.1) ++ aggs.map (·.1))) ((Asn.of (keys.map (·.1.id)) k).with (.of (aggs.map (·.1.id)) vs)) (k ++ vs) := by
  have hd := distinct_nodup.1 hd
  simp only [List.map_append, List.map_map] at hd
  obtain ⟨hd1, hd2, hd3⟩ := List.nodup_append.1 hd
  have e1 := reads_of (cols := keys.map (·.1)) (vs := k) (by simpa using hd1) (by simp [hk])
  have e2 := reads_of (cols := aggs.map (·.1)) (vs := vs) (by simpa using hd2) (by simp [hv])
  simp only [List.map_map] at e1 e2
  have := Reads.with e1 e2 fun c hc => ?_
  · simpa [slots, Function.comp_def] using this
  · simp only [slots, List.mem_map, List.map_map, Function.comp, Option.some.injEq] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    exact of_none fun h => hd3 _ (List.mem_map.2 ⟨a, ha, rfl⟩) _ h rfl

theorem aggregate_real {h : Head} {i : Scan} {q P P0 : Plan} (hi : RSSim (meaning D w node) x w G node O i q) {keys : List (Col × Expr)} {aggs : List (Col × Agg)}
    {ks : List Core.Expr} {gs : List AggCall} {hs : List Hoist} (hd : distinctIds (keys.map (·.1) ++ aggs.map (·.1)) = true)
    (L : ∀ {o ρo}, Sees O o ρo → ks.length = keys.length ∧ ∃ ys : List (List Core.Expr × AggCall), gs = ys.map (·.2) ∧ AggsAs D aggs ys ∧ (∀ a ∈ aggs, PlainAgg a) ∧
      RLSim (meaning D w node) x o w G node ρo (slots q.cols) (keys.map (·.2) ++ aggs.flatMap aggArgs) (ks ++ ys.flatMap (·.1)) hs)
    (h1 : pick (slots (keys.map (·.1) ++ aggs.map (·.1))) h.cols (.agg ks gs (hoist hs q.cols.length q.rel)) = .ok P0)
    (h2 : checked D O P0 = .ok P) : RSSim (meaning D w node) x w G node O (.aggregate h i keys aggs) P :=
  picked_real rfl h1 h2 fun {o ρo t} hO hr => by
    obtain ⟨hlk, ys, rfl, hy, hp, L⟩ := L hO
    obtain ⟨u, h3, h4, out, h5, h6⟩ := hr
    obtain ⟨l, h7, v, h8, h9⟩ := hi.input hO h3
    rw [List.flatMap_map] at h4
    have h4v := okOn_perm h4 h8
    -- the arguments on every row
    have hall : ∀ ρ, OkRow w ρo ρ (ks ++ ys.flatMap (·.2.args)) → OkRow w ρo ρ (ks ++ ys.flatMap (·.1)) := fun ρ h e he => by
      rcases List.mem_append.1 he with he | he
      · exact h e (List.mem_append.2 (.inl he))
      · obtain ⟨y, hyy, he⟩ := List.mem_flatMap.1 he
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ha⟩ := Each.of_mem hy y hyy
        exact aggArgs_row ha (fun e he => h e (List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨y, hyy, he⟩)))) e he
    obtain ⟨V1, V2⟩ := valsAt_split (by simpa using hlk) (fun _ _ h => L.vals h) (fun ρ => OkRow w ρo ρ (ks ++ ys.flatMap (·.2.args))) hall
    replace h9 : Each (fun r ρ => Beside w G node ρo (slots q.cols) hs r ρ ∧ OkRow w ρo ρ (ks ++ ys.flatMap (·.2.args))) l v :=
      Each.mono (fun _ _ h => ⟨h.1.1, h4v _ h.2⟩) (Each.with_mem h9)
    have hkv := argRows_real V1 h9 fun ρ hρ e he => h4v ρ hρ e (List.mem_append.2 (.inl he))
    let key (ρ : Row) : Row := Core.rowOf (Core.exprsOf w.env ρo.full ks) ρ
    have hkl : ∀ ρ, (key ρ).length = keys.length := fun ρ => by simp [key, Core.rowOf, Core.exprsOf, hlk]
    have hz : Each (fun (y : Asn × List Value) ρ => (Beside w G node ρo (slots q.cols) hs y.1 ρ ∧ OkRow w ρo ρ (ks ++ ys.flatMap (·.2.args))) ∧ y.2 = key ρ)
        (l.zip (v.map key)) v := by
      clear hkv h7 h8 h4v
      induction l generalizing v with
      | nil => cases v with | nil => exact trivial | cons => exact h9.elim
      | cons r l ih => match v, h9 with | ρ :: v, h9 => exact ⟨⟨h9.1, rfl⟩, ih v h9.2⟩
    have hkey := keptGroups_keys (w := w) (ρo := ρo) (ks := ks) (u := u)
    obtain ⟨k, h10, h11⟩ := groups_real (M := meaning D w node) (x := x) (o := o) (cs := keys.map (·.1.id)) (aggs := aggs) (rows := l.zip (v.map key))
      (S := Reads (slots (keys.map (·.1) ++ aggs.map (·.1)))) (gs := Core.Den.keptGroups (Core.exprsOf w.env ρo.full ks) u) (out := out) (by
        refine Each.mono ?_ (Each.with_mem_left h5)
        rintro g r ⟨⟨vs, rfl, h10⟩, hg⟩
        have hg2 := keptGroups_mem hg
        have h11 := Each.filter (p := fun y : Asn × List Value => decide (y.2 = g.1)) (q := fun ρ => decide (key ρ = g.1)) (fun y ρ h => by rw [h.2]) hz
        have h12 := Each.map_left (R := fun r ρ => Beside w G node ρo (slots q.cols) hs r ρ ∧ OkRow w ρo ρ (ks ++ ys.flatMap (·.2.args))) (f := (·.1 : Asn × List Value → Asn)) |>.1
          (Each.mono (fun _ _ h => h.1) h11)
        have h13 : (v.filter fun ρ => decide (key ρ = g.1)).Perm g.2 := by rw [hg2]; exact h8.filter _
        obtain ⟨l', h14, h15⟩ := perm_back h12 h13
        have hgu : ∀ ρ ∈ g.2, ρ ∈ u := fun ρ hρ => by rw [hg2] at hρ; exact (List.mem_filter.1 hρ).1
        have h16 := Each.map_left (f := (·.2 : List Core.Expr × AggCall → AggCall)) (R := fun (a : AggCall) v => a.fn.Runs w node (argsOn w ρo a.args g.2) v) |>.2 h10
        refine ⟨vs, aggs_real hy hp (fun r ρ h => V2 h.1) h14 h15 (fun ρ hρ e he => h4 ρ (hgu ρ hρ) e (List.mem_append.2 (.inr he))) h16, ?_⟩
        refine group_reads hd ?_ (by rw [← Each.length h16, Each.length hy])
        split at hkey
        · have : g.1 ∈ [[]] := hkey ▸ List.mem_map.2 ⟨g, hg, rfl⟩
          rename_i e; subst e
          rw [List.mem_singleton.1 this]; exact hlk
        · obtain ⟨ρ, _, e⟩ := (hkey.2 g.1).1 (List.mem_map.2 ⟨g, hg, rfl⟩)
          rw [← e]; exact hkl ρ)
    refine ⟨k, out, h6, h11, fun l' hdel => .aggregate h7 hkv ?_ h10 hdel⟩
    by_cases e : keys = []
    · have e' : ks = [] := List.eq_nil_of_length_eq_zero (by rw [hlk, e]; rfl)
      rw [ite_eq_left e]; rwa [ite_eq_left e'] at hkey
    · have e' : ks ≠ [] := fun h => e (List.eq_nil_of_length_eq_zero (by rw [← hlk, h]; rfl))
      rw [ite_eq_right e]; rw [ite_eq_right e'] at hkey
      refine ⟨hkey.1, fun k => (hkey.2 k).trans ?_⟩
      rw [List.mem_map]
      exact ⟨fun ⟨ρ, h, e⟩ => ⟨ρ, h8.mem_iff.2 h, e⟩, fun ⟨ρ, h, e⟩ => ⟨ρ, h8.mem_iff.1 h, e⟩⟩

end Flowtract.GoogleSql.Tree
