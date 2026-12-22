import Flowtract.GoogleSql.Tree.FailScan

/-!
# Flowtract.GoogleSql.Tree.FailAgg — an aggregation whose plan fails
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Err Res Value Table EDen Each Rel OkOn Breaks AggFn AggCall WinFn)

variable {D : Decls} {w : World} {G : Core.Reading} {F : String → Row → Prop} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots} {O : Outer}

theorem Reads.filled {r : Asn} {ρ : Row} (h : Reads cur r ρ) : Filled cur r := fun c hc => by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
  have hl : i < ρ.length := by rw [h.1]; exact (List.getElem?_eq_some_iff.1 hi).1
  exact ⟨ρ[i], by rw [h.2 i c hi, List.getElem?_eq_getElem hl]⟩

/-- **An input that stops, or an operator below that stops on one of its rows.** -/
theorem broken_hoist {i : Scan} {q : Plan} {hs : List Hoist} (hi : RSSim M x w G node O i q) (hf : RSFail M x w G F node O i q) (hO : Sees O o ρo)
    (h : (hoist hs q.cols.length q.rel).Fails w G F node ρo) :
    (∃ e, Scan.Ev M x o i (.error e)) ∨ ∃ l, Scan.Ev M x o i (.ok l) ∧ (∀ r ∈ l, Filled (slots q.cols) r) ∧
      ∃ r ∈ l, ∃ ρ, Reads (slots q.cols) r ρ ∧ HFails w G F node ρo hs ρ := by
  rcases hoist_fails hs _ _ (fun _ hu ρ hρ => hi.length hO hu ρ hρ) h with h | ⟨u, h1, ρ, hρ, h2⟩
  · exact .inl (hf o ρo hO h)
  · obtain ⟨l, t', h3, h4, h5, -⟩ := hi o ρo u hO h1
    obtain ⟨r, hr, h6⟩ := Each.of_mem h5 ρ ((perm_of_order h3).mem_iff.2 hρ)
    exact .inr ⟨l, h4, fun r hr => by obtain ⟨ρ, _, h⟩ := Each.of_mem (Each.flip h5) r hr; exact h.filled, r, hr, ρ, h6, h2⟩

/-! ## A function without a value -/

theorem bad_errs {d : EDen} (h : d.Good) (h' : d.ok = false) : ∃ e, e ∈ d.errs := by
  cases he : d.errs with
  | nil => rw [h he] at h'; cases h'
  | cons e _ => exact ⟨e, .head _⟩

/-- An argument of the converted function without a value: one of the written arguments has none. -/
theorem aggArgs_breaks {f : Fn} {d : Bool} {es : List Core.Expr} {c : AggCall} (h : aggCall D f d es = .ok c) {u : Table} {e : Core.Expr} (he : e ∈ c.args)
    (hb : Breaks w ρo [e] u) : ∃ ρ ∈ u, ∃ e ∈ es, (evalAt w.env ρo ρ e).ok = false := by
  have same : e ∈ es → ∃ ρ ∈ u, ∃ e ∈ es, (evalAt w.env ρo ρ e).ok = false := fun h => by
    obtain ⟨_, ρ, hρ, e', he', hb⟩ := hb
    cases List.mem_singleton.1 he'; exact ⟨ρ, hρ, e, h, hb⟩
  rcases aggCall_ok h with ⟨k, _, _, rfl⟩ | ⟨_, op, _, ⟨_, h, _⟩ | ⟨_, _, a, rfl, rfl⟩ | ⟨_, _, a, rfl, rfl⟩⟩
  · exact same he
  · exact same (h ▸ he)
  · exact same he
  · cases List.mem_singleton.1 he
    obtain ⟨⟨os, ts, us, ho, hu, ht⟩, ρ, hρ, e', he', hb⟩ := hb
    cases List.mem_singleton.1 he'
    refine ⟨ρ, hρ, a, .head _, ?_⟩
    have ha : a.type? os ts = some .bool := by
      simp only [Core.Expr.types?, Core.Expr.type?] at ht
      split at ht
      · rename_i h _; split at h
        · assumption
        · cases h
      · cases ht
    have h1 := (a.eval_typed w.env (Core.cellsTyped_full.2 ho) (Core.cellsTyped_full.2 (hu ρ hρ)) ha).boolish
    simp only [Core.Expr.eval, EDen.ite, h1] at hb
    cases hk : (a.eval w.env ρo.full ρ.full).ok with
    | false => rfl
    | true => cases ht : (a.eval w.env ρo.full ρ.full).val.isTrue <;> simp [hk, ht, EDen.pure] at hb

/-- A converted function without a value on some rows: the tree permits an error on the same rows. -/
theorem aggValue_fail {f : Fn} {d : Bool} {es : List Core.Expr} {c : AggCall} (h : aggCall D f d es = .ok c) {g : List Row}
    (hf : ∀ ρ ∈ g, OkRow w ρo ρ c.args) {n : String} (hn : defaultNulls n = true) (t : Ty) (hr : c.fn.Breaks w node (argsOn w ρo c.args g)) :
    ∃ used e, ReadBy d n (argsOn w ρo es g) used ∧ (meaning D w node).agg f t used (.error e) := by
  obtain ⟨s, sh, hs, h1⟩ := hr
  obtain ⟨e, he⟩ := bad_errs (agg_good _ _ _ _ _) h1
  rcases aggCall_ok h with ⟨k, hk, rfl, rfl⟩ | ⟨hk, op, hop, ⟨rfl, h3, h4⟩ | ⟨rfl, rfl, a, rfl, rfl⟩ | ⟨rfl, rfl, a, rfl, rfl⟩⟩
  · refine ⟨_, e, readBy_all hn, s, sh, hs, ?_⟩
    simp only [hk]; exact .inl ⟨e, he, rfl⟩
  · refine ⟨_, e, readBy_all hn, s, sh, hs, ?_⟩
    simp only [hk]; exact ⟨op, hop, .inl ⟨e, by rw [h4, ← h3]; exact he, rfl⟩⟩
  · refine ⟨(argsOn w ρo [a] g).eraseDups, e, readBy_distinct hn, s, sh, hs, ?_⟩
    simp only [hk]
    refine ⟨_, hop, .inl ⟨e, ?_, rfl⟩⟩
    have : AggOp.den w s sh (argsOn w ρo [a] g).eraseDups .count = AggFn.run w s sh (argsOn w ρo [a] g) .countDistinct := by
      simp only [AggOp.den, AggFn.run]
      rw [count_distinct (Core.nodup_eraseDups _ _ (Nat.le_refl _)) (fun r => List.mem_eraseDups) fun r hr => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr; rfl]
    rw [this]; exact he
  · refine ⟨_, e, readBy_all hn, s, sh, hs, ?_⟩
    simp only [hk]
    refine ⟨_, hop, .inl ⟨e, ?_, rfl⟩⟩
    have : AggOp.den w s sh (argsOn w ρo [a] g) .countIf =
        AggFn.run w s sh (argsOn w ρo [.ite a (.lit .int64 (Value.int 1)) (.lit .int64 none)] g) .count := by
      simp only [AggOp.den, AggFn.run]; rw [countIf_row hf]
    rw [this]; exact he

/-- One function of a group without a value. -/
theorem aggs_fail {R : Asn → Row → Prop} : ∀ {aggs : List (Col × Agg)} {ys : List (List Core.Expr × AggCall)}, AggsAs D aggs ys → (∀ a ∈ aggs, PlainAgg a) →
    ValsAt (meaning D w node) x o w ρo (fun r ρ => R r ρ ∧ OkRow w ρo ρ (ys.flatMap (·.2.args))) (aggs.flatMap aggArgs) (ys.flatMap (·.1)) →
    ∀ {l l' : List Asn} {g : Table}, l'.Perm l → Each R l' g → (∀ ρ ∈ g, OkRow w ρo ρ (ys.flatMap (·.2.args))) →
      (∃ y ∈ ys, y.2.fn.Breaks w node (argsOn w ρo y.2.args g)) → ∃ e, Aggs.Ev (meaning D w node) x o aggs l (.error e)
  | [], [], _, _, _, _, _, _, _, _, _, ⟨_, h, _⟩ => nomatch h
  | (c, .mk f t as d n is lim) :: aggs, (es, call) :: ys, hy, hp, hv, l, l', g, h1, h2, h3, ⟨y, hm, h4⟩ => by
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
    rcases List.mem_cons.1 hm with rfl | hm
    · obtain ⟨used, e, h7, h8⟩ := aggValue_fail ha (fun ρ hρ e he => h3 ρ hρ e (List.mem_append.2 (.inl he))) hn t h4
      exact ⟨e, .err (.head _) (.mk (l := none) ⟨h1, List.pairwise_of_forall fun _ _ h => h⟩ (argRows_real (fun r ρ h => h5 ⟨h, h.2⟩) h2' fun ρ hρ e he =>
        hall ρ (h3 ρ hρ) e (List.mem_append.2 (.inl he))) h7 h8)⟩
    · obtain ⟨e, h7⟩ := aggs_fail (R := fun r ρ => R r ρ ∧ OkRow w ρo ρ (((es, call) :: ys).flatMap (·.2.args))) hy.2 (fun a ha => hp a (.tail _ ha))
        (fun r ρ h => h6 ⟨h.1, h.1.2⟩) h1 h2' (fun ρ hρ e he => h3 ρ hρ e (List.mem_append.2 (.inr he))) ⟨y, hm, h4⟩
      cases h7 with
      | err hm h => exact ⟨e, .err (.tail _ hm) h⟩

/-! ## The aggregation -/

/-- The keys of the groups, for the values of the keys on the rows. -/
theorem keys_run (keys : List (Col × Expr)) (kv : List (List Value)) :
    ∃ ks : List (List Value), (if keys = [] then ks = [[]] else ks.Nodup ∧ ∀ k, k ∈ ks ↔ k ∈ kv) ∧ (keys = [] ∨ ∀ k ∈ kv, k ∈ ks) := by
  by_cases hk : keys = []
  · exact ⟨[[]], by rw [ite_eq_left hk], .inl hk⟩
  · exact ⟨kv.eraseDups, by rw [ite_eq_right hk]; exact ⟨Core.nodup_eraseDups _ _ (Nat.le_refl _), fun _ => List.mem_eraseDups⟩,
      .inr fun k h => List.mem_eraseDups.2 h⟩

/-- **A key or an argument without a value on one of the rows.** -/
theorem aggregate_late {h : Head} {i : Scan} {keys : List (Col × Expr)} {aggs : List (Col × Agg)} {l : List Asn} (hp : ∀ a ∈ aggs, PlainAgg a) (hl : Scan.Ev M x o i (.ok l))
    (hk : ∀ r ∈ l, ∀ a ∈ keys.map (·.2), ∃ res, Expr.Ev M x o r a res) (he : RowErr M x o (keys.map (·.2) ++ aggs.flatMap aggArgs) l) :
    ∃ e, Scan.Ev M x o (.aggregate h i keys aggs) (.error e) := by
  obtain ⟨r, hr, e, he⟩ := he
  obtain ⟨p, ha, he⟩ : ∃ p ∈ keys.map (·.2) ++ aggs.flatMap aggArgs, Expr.Ev M x o r p (.error e) := by
    generalize keys.map (·.2) ++ aggs.flatMap aggArgs = as at he
    cases he with | err ha he => exact ⟨_, ha, he⟩
  rcases List.mem_append.1 ha with ha | ha
  · exact ⟨e, .keyErr hl (.err hr (.err ha he))⟩
  · obtain ⟨res, h8, h9⟩ := argRows_run hk
    cases res with
    | error e => exact ⟨e, .keyErr hl h8⟩
    | ok kv =>
      obtain ⟨hlen, h9⟩ := h9 kv rfl
      obtain ⟨ks, h10, h11⟩ := keys_run keys kv
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
      have hj' : j < kv.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hj).1
      have hkj : kv[j] ∈ ks := by
        rcases h11 with h | h
        · subst h
          have := h9 _ (List.getElem_mem hj')
          rw [ite_eq_left rfl] at h10
          rw [h10, List.eq_nil_of_length_eq_zero this]; exact .head _
        · exact h _ (List.getElem_mem hj')
      have hz : (r, kv[j]) ∈ l.zip kv := List.mem_of_getElem? (i := j) (by simp [List.getElem?_zip_eq_some, hj])
      obtain ⟨⟨c, ⟨f, t, as, d, n, is, lim⟩⟩, hm, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨rfl, rfl⟩ : is = [] ∧ lim = none := hp _ hm
      exact ⟨e, .aggErr hl h8 h10 (.err hkj (.err hm (.err (.err (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hz, by simp⟩, rfl⟩) (.err ha he)))))⟩

theorem aggregate_fail {h : Head} {i : Scan} {q P P0 : Plan} (hi : RSSim (meaning D w node) x w G node O i q) (hf : RSFail (meaning D w node) x w G F node O i q)
    {keys : List (Col × Expr)} {aggs : List (Col × Agg)} {ks : List Core.Expr} {gs : List AggCall} {hs : List Hoist}
    (hk : ∀ {o}, FilledOuter O o → ∀ a ∈ keys.map (·.2), ERun (meaning D w node) x o (slots q.cols) a)
    (L : ∀ {o ρo}, Sees O o ρo → ks.length = keys.length ∧ ∃ ys : List (List Core.Expr × AggCall), gs = ys.map (·.2) ∧ AggsAs D aggs ys ∧ (∀ a ∈ aggs, PlainAgg a) ∧
      RLSim (meaning D w node) x o w G node ρo (slots q.cols) (keys.map (·.2) ++ aggs.flatMap aggArgs) (ks ++ ys.flatMap (·.1)) hs)
    (L' : ∀ {o ρo}, Sees O o ρo → RLFail (meaning D w node) x o w G F node ρo (slots q.cols) (keys.map (·.2) ++ aggs.flatMap aggArgs) hs)
    (h1 : pick (slots (keys.map (·.1) ++ aggs.map (·.1))) h.cols (.agg ks gs (hoist hs q.cols.length q.rel)) = .ok P0)
    (h2 : checked D O P0 = .ok P) : RSFail (meaning D w node) x w G F node O (.aggregate h i keys aggs) P := fun o ρo hO hr => by
  cases checked_ok h2
  obtain ⟨hlk, ys, rfl, hy, hp, L⟩ := L hO
  have hk := hk ⟨ρo, hO⟩
  rcases picked_fails h1 hr with hr | ⟨u, h3, hr⟩
  · rcases broken_hoist hi hf hO hr with h | ⟨l, h4, h5, r, hr, ρ, h6, h7⟩
    · exact input_fails (.head _) h
    · obtain ⟨a, ha, H⟩ := L' hO ρ h7
      obtain ⟨p, e, h8, h9⟩ := H r h6
      exact aggregate_late hp h4 (fun r hr a ha => hk a ha r (h5 r hr)) ⟨r, hr, e, .err ha (apart_error h8 h9)⟩
  obtain ⟨l, h7, v, h8, h9⟩ := hi.input hO h3
  rw [List.flatMap_map] at hr
  rcases hr with hb | ⟨h4, g, hg, y, hyy, hb⟩
  · have : ∃ ρ ∈ u, ∃ e ∈ ks ++ ys.flatMap (·.1), (evalAt w.env ρo ρ e).ok = false := by
      obtain ⟨e, he, hb⟩ := breaks_one hb
      rcases List.mem_append.1 he with he | he
      · obtain ⟨_, ρ, hρ, e', he', hb⟩ := hb
        cases List.mem_singleton.1 he'; exact ⟨ρ, hρ, e, List.mem_append_left _ he, hb⟩
      · obtain ⟨y, hyy, he⟩ := List.mem_flatMap.1 he
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ha⟩ := Each.of_mem hy y hyy
        obtain ⟨ρ, hρ, e, he, hb⟩ := aggArgs_breaks ha he hb
        exact ⟨ρ, hρ, e, List.mem_append_right _ (List.mem_flatMap.2 ⟨y, hyy, he⟩), hb⟩
    obtain ⟨ρ, hρ, hb⟩ := this
    obtain ⟨r, hr, h10, -⟩ := Each.of_mem h9 ρ (h8.mem_iff.2 hρ)
    refine aggregate_late hp h7 (fun r hr a ha => hk a ha r ?_) ⟨r, hr, L.errs h10 hb⟩
    obtain ⟨ρ, _, h⟩ := Each.of_mem (Each.flip h9) r hr
    exact fun c hc => h.2.filled c (List.mem_append_left _ hc)
  · obtain ⟨y, hym, rfl⟩ := List.mem_map.1 hyy
    have h4v := okOn_perm h4 h8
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
    have hz : Each (fun (y : Asn × List Value) ρ => (Beside w G node ρo (slots q.cols) hs y.1 ρ ∧ OkRow w ρo ρ (ks ++ ys.flatMap (·.2.args))) ∧ y.2 = key ρ)
        (l.zip (v.map key)) v := by
      clear hkv h7 h8 h4v
      induction l generalizing v with
      | nil => cases v with | nil => exact trivial | cons => exact h9.elim
      | cons r l ih => match v, h9 with | ρ :: v, h9 => exact ⟨⟨h9.1, rfl⟩, ih v h9.2⟩
    obtain ⟨kk, h10, h11⟩ := keys_run keys (v.map key)
    have hg2 := keptGroups_mem hg
    have hkg : g.1 ∈ kk := by
      by_cases e : keys = []
      · have e' : ks = [] := List.eq_nil_of_length_eq_zero (by rw [hlk, e]; rfl)
        rw [ite_eq_left e] at h10
        have := keptGroups_keys (w := w) (ρo := ρo) (ks := ks) (u := u)
        rw [ite_eq_left e'] at this
        rw [h10, ← this]; exact List.mem_map.2 ⟨g, hg, rfl⟩
      · have e' : ks ≠ [] := fun h => e (List.eq_nil_of_length_eq_zero (by rw [← hlk, h]; rfl))
        have := keptGroups_keys (w := w) (ρo := ρo) (ks := ks) (u := u)
        rw [ite_eq_right e'] at this
        obtain ⟨ρ, h, e2⟩ := (this.2 g.1).1 (List.mem_map.2 ⟨g, hg, rfl⟩)
        exact (h11.resolve_left e) _ (List.mem_map.2 ⟨ρ, h8.mem_iff.2 h, e2⟩)
    have h11 := Each.filter (p := fun y : Asn × List Value => decide (y.2 = g.1)) (q := fun ρ => decide (key ρ = g.1)) (fun y ρ h => by rw [h.2]) hz
    have h12 := Each.map_left (R := fun r ρ => Beside w G node ρo (slots q.cols) hs r ρ ∧ OkRow w ρo ρ (ks ++ ys.flatMap (·.2.args))) (f := (·.1 : Asn × List Value → Asn)) |>.1
      (Each.mono (fun _ _ h => h.1) h11)
    have h13 : (v.filter fun ρ => decide (key ρ = g.1)).Perm g.2 := by rw [hg2]; exact h8.filter _
    obtain ⟨l', h14, h15⟩ := perm_back h12 h13
    have hgu : ∀ ρ ∈ g.2, ρ ∈ u := fun ρ hρ => by rw [hg2] at hρ; exact (List.mem_filter.1 hρ).1
    obtain ⟨e, he⟩ := aggs_fail hy hp (fun r ρ h => V2 h.1) h14 h15 (fun ρ hρ e he => h4 ρ (hgu ρ hρ) e (List.mem_append.2 (.inr he))) ⟨y, hym, hb⟩
    exact ⟨e, .aggErr h7 hkv h10 (.err hkg he)⟩

end Flowtract.GoogleSql.Tree
