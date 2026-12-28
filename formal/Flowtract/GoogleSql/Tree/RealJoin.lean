import Flowtract.GoogleSql.Tree.RealScan
import Flowtract.GoogleSql.Tree.TablesRun

/-!
# Flowtract.GoogleSql.Tree.RealJoin — joins, unions, arrays, WITH, tables and table functions on the way back
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Err Res Value Table Each Rel OkOn Contract)

variable {D : Decls} {w : World} {G : Core.Reading} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots} {O : Outer}

/-! ## Joins -/

/-- The condition of a join on the rows of the plan. -/
def OnReal (M : Meaning) (x : Ctx) (o : Asn) (w : World) (ρo : Row) (cur : Slots) (on : Option Expr) (e : Core.Expr) : Prop :=
  (on = none ∧ e = .lit .bool (Value.bool true)) ∨ ∃ p, on = some p ∧ ValsAt M x o w ρo (Reads cur) [p] [e]

section
variable {on : Option Expr} {e : Core.Expr} {J : Row → Row → Row} {A B : Asn → Row → Prop}
  (hon : OnReal M x o w ρo cur on e) (hJ : ∀ ⦃a ρa b ρb⦄, A a ρa → B b ρb → Reads cur (a.with b) (J ρa ρb))
include hon hJ

theorem oneach_real {a : Asn} {ρa : Row} (ha : A a ρa) {rs : List Asn} {tb : Table} (hb : Each B rs tb) (hf : ∀ ρb ∈ tb, OkRow w ρo (J ρa ρb) [e]) :
    OnEach.Ev M x o on a rs (.ok (tb.map fun ρb => (valOf w.env ρo (J ρa ρb) e).isTrue)) := by
  rcases hon with ⟨rfl, rfl⟩ | ⟨p, rfl, hs⟩
  · have : (tb.map fun ρb => (valOf w.env ρo (J ρa ρb) (.lit .bool (Value.bool true))).isTrue) = rs.map fun _ => true := by
      clear hf
      induction rs generalizing tb with
      | nil => cases tb with | nil => rfl | cons => exact hb.elim
      | cons r rs ih => match tb, hb with | ρ :: tb, hb => rw [List.map_cons, List.map_cons, ih hb.2]; rfl
    rw [this]; exact .cross
  · induction rs generalizing tb with
    | nil => cases tb with | nil => exact .nil | cons => exact hb.elim
    | cons r rs ih =>
      match tb, hb with
      | ρ :: tb, hb =>
        have h1 := OnEach.Ev.cons (Exprs.one (hs (hJ ha hb.1) (hf ρ (.head _)))) (ih hb.2 fun ρ h => hf ρ (.tail _ h))
        have h2 : decide (valOf w.env ρo (J ρa ρ) e = some (.bool true)) = (valOf w.env ρo (J ρa ρ) e).isTrue := by
          rw [Bool.eq_iff_iff, decide_eq_true_iff, Core.Value.isTrue_iff]
        rw [h2] at h1; exact h1

theorem pairs_real {k : Bool} {n : Asn} {N : Row → Row} (hN : ∀ ⦃a ρa⦄, A a ρa → k = true → Reads cur (a.with n) (N ρa)) {rs : List Asn} {tb : Table}
    (hb : Each B rs tb) : ∀ {ls : List Asn} {ta : Table}, Each A ls ta → (∀ ρa ∈ ta, ∀ ρb ∈ tb, OkRow w ρo (J ρa ρb) [e]) →
    ∃ l, Pairs.Ev M x o on k n ls rs (.ok (l, ta.map fun ρa => tb.map fun ρb => (valOf w.env ρo (J ρa ρb) e).isTrue)) ∧
      Rows cur l (ta.flatMap fun ρa => let m := tb.filter fun ρb => (valOf w.env ρo (J ρa ρb) e).isTrue
        if m.isEmpty && k then [N ρa] else m.map (J ρa))
  | [], [], _, _ => ⟨[], .nil, trivial⟩
  | a :: ls, ρa :: ta, ha, hf => by
    obtain ⟨l, h2, h3⟩ := pairs_real hN hb ha.2 fun ρ h => hf ρ (.tail _ h)
    refine ⟨_, .cons (oneach_real hon hJ ha.1 hb (hf ρa (.head _))) h2, ?_⟩
    rw [List.flatMap_cons]
    refine Each.append ?_ h3
    have key : Rows cur (((rs.zip (tb.map fun ρb => (valOf w.env ρo (J ρa ρb) e).isTrue)).filter (·.2)).map fun b => a.with b.1)
        ((tb.filter fun ρb => (valOf w.env ρo (J ρa ρb) e).isTrue).map (J ρa)) := by
      clear h2 h3 hf
      induction rs generalizing tb with
      | nil => cases tb with | nil => exact trivial | cons => exact hb.elim
      | cons r rs ih =>
        match tb, hb with
        | ρ :: tb, hb =>
          simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
          split
          · exact ⟨hJ ha.1 hb.1, ih hb.2⟩
          · exact ih hb.2
    have hany : (tb.map fun ρb => (valOf w.env ρo (J ρa ρb) e).isTrue).any id = !(tb.filter fun ρb => (valOf w.env ρo (J ρa ρb) e).isTrue).isEmpty := by
      rw [Bool.eq_iff_iff]; simp [List.filter_eq_nil_iff]
    simp only [hany]
    cases he : (tb.filter fun ρb => (valOf w.env ρo (J ρa ρb) e).isTrue).isEmpty
    · simpa [he] using key
    · cases k with
      | true => simpa [he] using ⟨hN ha.1 rfl, trivial⟩
      | false => rw [List.isEmpty_iff.1 he]; exact trivial
end

section
variable {h : Head} {l r : Scan} {p q P P0 : Plan} {on : Option Expr} {u : Bool} {c : Core.Expr}
  (hl : RSSim M x w G node O l p) (hr : RSSim M x w G node O r q) (cl : p.cols = l.head.cols) (cr : q.cols = r.head.cols)
include hl hr cl cr

theorem join_real {k : String} {jk : Core.JoinKind} (hk : (k = "INNER" ∧ jk = .inner) ∨ (k = "LEFT" ∧ jk = .left) ∨ (k = "FULL" ∧ jk = .full))
    (hd : separateIds p.cols q.cols = true) (hon : ∀ {o ρo}, Sees O o ρo → OnReal M x o w ρo (slots (p.cols ++ q.cols)) on c)
    (h1 : pick (slots (p.cols ++ q.cols)) h.cols (.join jk p.cols.length q.cols.length c p.rel q.rel) = .ok P0) (h2 : checked D O P0 = .ok P) :
    RSSim M x w G node O (.join h k l r on u) P := by
  obtain ⟨pr, pc⟩ := p; obtain ⟨qr, qc⟩ := q
  cases cl; cases cr
  refine picked_real rfl h1 h2 fun {o ρo t} hO hv => ?_
  obtain ⟨a, b, h3, h4, h5, h6⟩ := hv
  obtain ⟨ls, ta, h7, h8, h9⟩ := hl.rows hO h3
  obtain ⟨rs, tb, h10, h11, h12⟩ := hr.rows hO h4
  have h7 := perm_of_order h7
  have h10 := perm_of_order h10
  have hn := separate_ids.1 hd
  have hw : jk.outerLeft = decide (k = "LEFT" ∨ k = "FULL") ∧ (jk.outerRight = true ↔ k = "RIGHT" ∨ k = "FULL") := by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨m, h13, h14⟩ := pairs_real (A := RowIs l.head.cols) (B := RowIs r.head.cols) (hon hO) (J := (· ++ ·)) (fun _ _ _ _ ha hb => reads_both hn ha hb)
    (k := decide (k = "LEFT" ∨ k = "FULL")) (N := (· ++ Core.nulls r.head.cols.length)) (fun _ _ ha _ => reads_both hn ha null_row) h12 h9
    (fun a ha b hb e he => by cases List.mem_singleton.1 he; exact h5 a (h7.mem_iff.1 ha) b (h10.mem_iff.1 hb))
  refine ⟨_, _, (joinRows_perm h7 h10).trans h6, ?_, fun l' hd => .join (by rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp) h8 h11 h13 hd⟩
  unfold Core.joinRows
  refine Each.append ?_ ?_
  · rw [hw.1]; exact h14
  · simp only [hw.2]
    split
    · refine unmatched_sim (B := RowIs r.head.cols) (F := fun b => (nullRow l.head).with b) (G := (Core.nulls l.head.cols.length ++ ·))
        (fun _ _ hb => reads_both hn null_row hb) 0 h12 (g := fun i => (ta.map fun ρa => tb.map fun ρb => (valOf w.env ρo (ρa ++ ρb) c).isTrue).all fun bs => bs[i]? != some true) ?_
      intro i ρ hi
      rw [Nat.zero_add]
      exact all_hits (f := fun ρa ρb => (valOf w.env ρo (ρa ++ ρb) c).isTrue) hi
    · exact trivial

theorem join_right_real (hd : separateIds q.cols p.cols = true) (hon : ∀ {o ρo}, Sees O o ρo → OnReal M x o w ρo (slots (q.cols ++ p.cols)) on c)
    (h1 : pick (slots (q.cols ++ p.cols)) h.cols (.join .left q.cols.length p.cols.length c q.rel p.rel) = .ok P0) (h2 : checked D O P0 = .ok P) :
    RSSim M x w G node O (.join h "RIGHT" l r on u) P := by
  obtain ⟨pr, pc⟩ := p; obtain ⟨qr, qc⟩ := q
  cases cl; cases cr
  refine picked_real rfl h1 h2 fun {o ρo t} hO hv => ?_
  obtain ⟨b, a, h4, h3, h5, h6⟩ := hv
  obtain ⟨ls, ta, h7, h8, h9⟩ := hl.rows hO h3
  obtain ⟨rs, tb, h10, h11, h12⟩ := hr.rows hO h4
  have h7 := perm_of_order h7
  have h10 := perm_of_order h10
  have hn := separate_ids.1 hd
  obtain ⟨m, h13, h14⟩ := pairs_real (A := RowIs l.head.cols) (B := RowIs r.head.cols) (hon hO) (J := fun a b => b ++ a) (fun _ _ _ _ ha hb => reads_swapped hn ha hb)
    (k := false) (n := nullRow r.head) (N := id) (fun _ _ _ h => nomatch h) h12 h9
    (fun a ha b hb e he => by cases List.mem_singleton.1 he; exact h5 b (h10.mem_iff.1 hb) a (h7.mem_iff.1 ha))
  have h15 := Each.append h14 (unmatched_sim (B := RowIs r.head.cols) (F := fun b => (nullRow l.head).with b) (G := (· ++ Core.nulls l.head.cols.length))
    (h := fun ρb => ta.all fun ρa => !(valOf w.env ρo (ρb ++ ρa) c).isTrue)
    (fun _ _ hb => reads_swapped hn null_row hb) 0 h12 (g := fun i => (ta.map fun ρa => tb.map fun ρb => (valOf w.env ρo (ρb ++ ρa) c).isTrue).all fun bs => bs[i]? != some true) (by
      intro i ρ hi
      rw [Nat.zero_add]
      exact all_hits (f := fun ρa ρb => (valOf w.env ρo (ρb ++ ρa) c).isTrue) hi))
  refine ⟨_, _, ?_, h15, fun l' hd => .join (by simp) h8 h11 (by simpa using h13) (by have hd : Delivered h _ l' := hd; simpa using hd)⟩
  refine .trans ?_ ((joinRows_perm h10 h7).trans h6)
  unfold Core.joinRows
  simp only [Core.JoinKind.outerRight, Bool.false_eq_true, ↓reduceIte, List.append_nil, Bool.and_false]
  exact right_join (fun ρa ρb => (valOf w.env ρo (ρb ++ ρa) c).isTrue) (fun ρa ρb => ρb ++ ρa) (· ++ Core.nulls l.head.cols.length) ta tb
end

/-! ## Unions -/

/-- The inputs of a union, for every table their plans may give. -/
def IReal (M : Meaning) (x : Ctx) (w : World) (G : Core.Reading) (node : String) (O : Outer) (is : List (Scan × List Col)) (qs : List Rel) : Prop :=
  ∀ {o ρo ts}, Sees O o ρo → Each (fun (q : Rel) t => q.Runs w G node ρo t) qs ts →
    ∃ vs : Table, vs.Perm ts.flatten ∧ Inputs.Ev M x o is (.ok vs) ∧ ∀ v ∈ vs, ∃ i ∈ is, v.length = (kept i.2).length

theorem ireal_nil : IReal M x w G node O [] [] := fun {_ _ ts} _ h => by
  cases ts with | nil => exact ⟨[], .refl _, .nil, nofun⟩ | cons => exact h.elim

/-- The values of the columns at `is`, for the rows of a scan. -/
theorem vals_real {l : List Asn} {t : Table} {cs : List Col} {ps : List Nat} (hr : Rows cur l t) (hp : cs.mapM (place cur) = .ok ps) :
    l.mapM (Asn.vals · (cs.map (·.id))) = some (t.map (at_ w ρo ps)) :=
  mapM_some.2 (Each.map_right.1 (Each.mono (fun _ _ h => vals_place h (mapM_ok hp)) hr))

theorem ireal_cons {s : Scan} {cs : List Col} {is : List (Scan × List Col)} {q : Plan} {qs : List Rel} {ps : List Nat} (hq : RSSim M x w G node O s q)
    (hp : (kept cs).mapM (place (slots q.cols)) = .ok ps) (h : IReal M x w G node O is qs) :
    IReal M x w G node O ((s, cs) :: is) ((if ps = List.range q.cols.length then q.rel else Rel.project (ps.map .col) q.rel) :: qs) := fun {o ρo ts} hO hr => by
  match ts, hr with
  | t :: ts, hr =>
    obtain ⟨u, h1, h2⟩ := select_runs rfl hr.1
    obtain ⟨l, t', h3, h4, h5, -⟩ := hq o ρo u hO h1
    obtain ⟨vs, h6, h7, h8⟩ := h hO hr.2
    have h3 := perm_of_order h3
    have hl : ∀ ρ ∈ t', ρ.length = q.cols.length := fun ρ hρ => by simpa [slots] using Rows.length_mem h5 ρ hρ
    refine ⟨t'.map (at_ w ρo ps) ++ vs, ?_, .cons h4 (vals_real h5 hp) h7, fun v hv => ?_⟩
    · rw [List.flatten_cons]
      exact ((h3.map _).trans (h2 fun ρ hρ => hl ρ (h3.mem_iff.2 hρ))).append h6
    · rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨ρ, _, rfl⟩ := List.mem_map.1 hv
        exact ⟨_, .head _, by rw [at_length, Each.length (mapM_ok hp)]⟩
      · obtain ⟨i, hi, e⟩ := h8 v hv; exact ⟨i, .tail _ hi, e⟩

theorem unionAll_runs : ∀ {qs : List Rel} {q : Rel}, unionAll qs = .ok q → ∀ {t}, q.Runs w G node ρo t →
    ∃ ts, Each (fun (r : Rel) t => r.Runs w G node ρo t) qs ts ∧ ts.flatten.Perm t
  | [], _, h, _, _ => by simp [unionAll] at h
  | [q], _, h, t, hr => by cases h; exact ⟨[t], ⟨hr, trivial⟩, by simp⟩
  | q :: q' :: qs, _, h, t, hr => by
    simp only [unionAll, bind_ok, Except.ok.injEq] at h
    obtain ⟨q2, h1, rfl⟩ := h
    obtain ⟨a, b, h2, h3, h4⟩ := hr
    obtain ⟨ts, h5, h6⟩ := unionAll_runs h1 h3
    exact ⟨a :: ts, ⟨h2, h5⟩, (h6.append_left a).trans h4⟩

theorem union_real {h : Head} {kind : String} {is : List (Scan × List Col)} {qs : List Rel} {q r : Rel} {P : Plan} (hi : IReal M x w G node O is qs)
    (hq : unionAll qs = .ok q) (hk : (kind = "UNION_ALL" ∧ r = q) ∨ (kind = "UNION_DISTINCT" ∧ r = .distinct q)) (hd : distinctIds h.cols = true)
    (hl : ∀ i ∈ is, (kept i.2).length = h.cols.length) (h2 : checked D O ⟨r, h.cols⟩ = .ok P) : RSSim M x w G node O (.setOp h kind is) P :=
  plain_real h2 hd fun {o ρo t} hO hr => by
    have key : ∀ {t}, q.Runs w G node ρo t → ∃ vs : Table, vs.Perm t ∧ Inputs.Ev M x o is (.ok vs) ∧ ∀ v ∈ t, v.length = h.cols.length := fun hr => by
      obtain ⟨ts, h3, h4⟩ := unionAll_runs hq hr
      obtain ⟨vs, h5, h6, h7⟩ := hi hO h3
      refine ⟨vs, h5.trans h4, h6, fun v hv => ?_⟩
      obtain ⟨i, hi, e⟩ := h7 v ((h5.trans h4).mem_iff.2 hv); rw [e, hl i hi]
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨vs, h3, h4, h5⟩ := key hr
      exact ⟨h5, .unionAll h4 (h3.symm.map _)⟩
    · obtain ⟨u, hr, hp⟩ := hr
      obtain ⟨vs, h3, h4, h5⟩ := key hr
      have hm : ∀ v, v ∈ t ↔ v ∈ u := fun v => by rw [← hp.mem_iff, List.mem_eraseDups]
      exact ⟨fun v hv => h5 v ((hm v).1 hv), .unionDistinct h4 (hp.nodup_iff.1 (Core.nodup_eraseDups _ _ (Nat.le_refl _))) fun v => (hm v).trans h3.mem_iff.symm⟩

/-! ## UNNEST -/

/-- The input of UNNEST, or one row without columns. -/
def InputReal (M : Meaning) (x : Ctx) (w : World) (G : Core.Reading) (node : String) (O : Outer) : Option Scan → Plan → Prop
  | none, q => q = ⟨.values [] [[]], []⟩
  | some i, q => RSSim M x w G node O i q

theorem unnest_real {a : Expr} {e : Core.Expr} {R : Asn → Row → Prop} {c : Col} {off : Option Col} {on : Option Expr} {p : Option Core.Expr} {outer : Bool}
    (hv : ValsAt M x o w ρo R [a] [e]) (hR : ∀ r ρ, R r ρ → Reads cur r ρ)
    (hd : ∀ d, some d ∈ cur → d.id ∉ c.id :: (off.map (·.id)).toList) (hn : ∀ d, off = some d → d.id ≠ c.id)
    (hon : (on = none ∧ p = none) ∨ ∃ on' p', on = some on' ∧ p = some p' ∧ outer = false ∧ ValsAt M x o w ρo (Reads (cur ++ [some c, off])) [on'] [p']) :
    ∀ {l : List Asn} {t : Table}, Each R l t → (∀ ρ ∈ t, OkRow w ρo ρ [e]) →
    (∀ p', p = some p' → ∀ ρ ∈ t.flatMap (Core.Den.unnestRow (e.eval w.env ρo.full) outer), OkRow w ρo ρ [p']) →
    ∃ k, Unnest.Ev M x o a (c.id :: (off.map (·.id)).toList) on outer l (.ok k) ∧ Rows (cur ++ [some c, off]) k (t.flatMap (rowOut w ρo e outer p))
  | [], [], _, _, _ => ⟨[], .nil, trivial⟩
  | r :: l, ρ :: t, h, h1, h2 => by
    obtain ⟨k, h3, h4⟩ := unnest_real hv hR hd hn hon h.2 (fun ρ hρ => h1 ρ (.tail _ hρ))
      fun p' e' ρ' hρ => h2 p' e' ρ' (List.mem_flatMap.2 (by obtain ⟨y, hy, h⟩ := List.mem_flatMap.1 hρ; exact ⟨y, .tail _ hy, h⟩))
    have h5 := Exprs.one (hv h.1 (h1 ρ (.head _)))
    have hrd := hR _ _ h.1
    have hrows := elements_rows hrd hd hn (valOf w.env ρo ρ e)
    have hu : Core.Den.unnestRow (e.eval w.env ρo.full) outer ρ = Core.Den.leftRows outer 2 ρ (Core.Den.elems (valOf w.env ρo ρ e)) := rfl
    suffices H : ∃ kept, Keep.Ev M x o on ((elements (valOf w.env ρo ρ e)).zipIdx.map fun e => r.with (.of (c.id :: (off.map (·.id)).toList) [e.1, Value.int e.2])) (.ok kept) ∧
        Rows (cur ++ [some c, off]) (if kept.isEmpty && outer then [r.with (.of (c.id :: (off.map (·.id)).toList) [none, none])] else kept) (rowOut w ρo e outer p ρ) by
      obtain ⟨kept, h6, h7⟩ := H
      exact ⟨_, .cons h5 h6 h3, by rw [List.flatMap_cons]; exact Each.append h7 h4⟩
    unfold rowOut
    rcases hon with ⟨rfl, rfl⟩ | ⟨on', p', rfl, rfl, rfl, hs'⟩
    · refine ⟨_, .all, ?_⟩
      simp only [hu]
      have hl := Each.length hrows
      simp only [List.length_map] at hl
      unfold Core.Den.leftRows
      have hb : ((elements (valOf w.env ρo ρ e)).zipIdx.map fun e => r.with (.of (c.id :: (off.map (·.id)).toList) [e.1, Value.int e.2])).isEmpty =
          (Core.Den.elems (valOf w.env ρo ρ e)).isEmpty := by
        rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, List.length_map, hl]
      simp only [hb]
      split
      · exact ⟨element_reads hrd hd hn _ _, trivial⟩
      · exact hrows
    · have hu' : Core.Den.unnestRow (e.eval w.env ρo.full) false ρ = (Core.Den.elems (valOf w.env ρo ρ e)).map (ρ ++ ·) := by
        rw [hu]; simp [Core.Den.leftRows]
      obtain ⟨kept, h6, h7⟩ := keep_real hs' (fun _ _ h => h) hrows fun ρ' hρ => h2 p' rfl ρ' (List.mem_flatMap.2 ⟨ρ, .head _, by rw [hu']; exact hρ⟩)
      exact ⟨kept, h6, by simpa [hu'] using h7⟩

theorem array_real {h : Head} {i : Option Scan} {a : Expr} {c : Col} {off : Option Col} {on : Option Expr} {outer : Bool} {q P P0 : Plan} {e : Core.Expr}
    {hs : List Hoist} {p : Option Core.Expr} (hi : InputReal M x w G node O i q)
    (ha : ∀ {o ρo}, Sees O o ρo → RSim M x o w G node ρo (slots q.cols) a e hs) (hd1 : distinctIds (c :: off.toList) = true) (hd2 : separateIds q.cols (c :: off.toList) = true)
    (hon : ∀ {o ρo}, Sees O o ρo → (on = none ∧ p = none) ∨ ∃ on' p', on = some on' ∧ p = some p' ∧ outer = false ∧
      ValsAt M x o w ρo (Reads ((slots q.cols ++ hs.map fun _ => none) ++ [some c, off])) [on'] [p'])
    (h1 : pick ((slots q.cols ++ hs.map fun _ => none) ++ [some c, off]) h.cols (arrayRel e outer (hoist hs q.cols.length q.rel) p) = .ok P0)
    (h2 : checked D O P0 = .ok P) : RSSim M x w G node O (.array h i [a] [c] off on outer) P :=
  picked_real rfl h1 h2 fun {o ρo t} hO hr => by
    have hd1 := distinct_nodup.1 hd1
    have hd2 := separate_ids.1 hd2
    have hd3 : ∀ d, some d ∈ slots q.cols ++ hs.map (fun _ => (none : Option Col)) → d.id ∉ c.id :: (off.map (·.id)).toList := fun d hm he => by
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨d', h3, h4⟩ := List.mem_map.1 hm
        cases h4
        exact hd2 _ (List.mem_map.2 ⟨_, h3, rfl⟩) (by cases off <;> simpa using he)
      · simp at hm
    have hd4 : ∀ d, off = some d → d.id ≠ c.id := fun d e he => by subst e; simp [he] at hd1
    obtain ⟨u, h3, h4, h5, h6⟩ : ∃ u, (hoist hs q.cols.length q.rel).Runs w G node ρo u ∧ OkOn w ρo [e] u ∧
        (∀ p', p = some p' → ∀ ρ ∈ u.flatMap (Core.Den.unnestRow (e.eval w.env ρo.full) outer), OkRow w ρo ρ [p']) ∧ (u.flatMap (rowOut w ρo e outer p)).Perm t := by
      cases p with
      | none => obtain ⟨u, h3, h4, h5⟩ := hr; exact ⟨u, h3, h4, nofun, h5⟩
      | some p' =>
        obtain ⟨v, ⟨u, h3, h4, h5⟩, h6, h7⟩ := hr
        exact ⟨u, h3, h4, fun p2 e2 => by cases e2; exact okOn_perm h6 h5, .trans (.of_eq (by rw [List.filter_flatMap]; rfl)) ((h5.filter _).trans h7)⟩
    obtain ⟨l, h7, v, h8, h9⟩ : ∃ l, InputOf.Ev M x o i (.ok l) ∧ ∃ v, v.Perm u ∧
        Each (fun r ρ => Beside w G node ρo (slots q.cols) hs r ρ ∧ Reads (slots q.cols ++ hs.map fun _ => none) r ρ) l v := by
      cases i with
      | some i => obtain ⟨l, h7, h8⟩ := RSSim.input hi hO h3; exact ⟨l, .some h7, h8⟩
      | none =>
        cases hi
        obtain ⟨u0, v, h7, h8, h9⟩ := hoist_runs hs _ _ (fun u hu ρ hρ => by cases List.singleton_perm.1 (show ([[]] : Table).Perm u from hu); simp at hρ; simp [hρ]) h3
        have h7 : ([[]] : Table).Perm u0 := h7
        cases List.singleton_perm.1 h7
        match v, h8 with
        | [ρ'], h8 =>
          have h10 : Reads (slots []) Asn.empty [] := ⟨rfl, fun i c h => by simp [slots] at h⟩
          obtain ⟨ext, e', hx⟩ := h8.1.ext
          exact ⟨[.empty], .none, [ρ'], h9, ⟨⟨[], ρ', [], by simp, h8.1, h10⟩, by subst e'; exact h10.nones hx⟩, trivial⟩
    obtain ⟨k, h10, h11⟩ := unnest_real (fun _ _ h => (ha hO).one.vals h.1) (fun _ _ h => h.2) hd3 hd4 (hon hO) h9 (okOn_perm h4 h8)
      fun p' e' ρ hρ => h5 p' e' ρ ((h8.flatMap_right _).mem_iff.1 hρ)
    exact ⟨k, _, (h8.flatMap_right _).trans h6, h11, fun l' hd => .array h7 h10 hd⟩

/-! ## Tables and WITH -/

/-- 意味: 計画が読むどのテーブルも、行の順を除いて、木の側の表に許される内容であること。型に値の意味が無い列は、比べない。 -/
def TablesReal (D : Decls) (T : Tables) (G : Core.Reading) : Prop := ∀ n l, D.tables n = some l → ∀ ρo u, G.gives n ρo u →
  ∃ t u', u'.Perm u ∧ T n (.ok t) ∧ Each (fun (r : Stored) (ρ : Row) => ρ.length = l.types.length ∧ ∀ i p, l.pos[i]? = some (some p) → ∃ v, r i = some v ∧ ρ[p]? = some v) t u'

def CtxReal (D : Decls) (w : World) (G : Core.Reading) (node : String) (W : Withs) (x : Ctx) : Prop :=
  TablesReal D x.tables G ∧
    Each (fun (e : String × Plan) (c : String × Scan × Asn × Ctx) => e.1 = c.1 ∧ e.2.cols = c.2.1.head.cols ∧ RSSim (meaning D w node) c.2.2.2 w G node {} c.2.1 e.2) W x.withs

theorem table_real {h : Head} {n a : String} {is ps : List Nat} {lay : Layout} {q : Rel} {P : Plan}
    (hT : TablesReal D x.tables G) (hl : D.tables n = some lay) (hlen : h.cols.length = (h.at is).length) (hn : distinctIds h.cols = true)
    (hp : Each (fun i p => lay.pos[i]? = some (some p)) (h.at is) ps)
    (hq : q = if ps = List.range lay.types.length then .scan n else .project (ps.map .col) (.scan n)) (h2 : checked D O ⟨q, h.cols⟩ = .ok P) :
    RSSim M x w G node O (.table h n a is) P :=
  plain_real h2 hn fun {o ρo t} hO hr => by
    obtain ⟨u, ⟨u1, h3, h4⟩, h5⟩ := select_runs hq hr
    obtain ⟨s, u0, h0, h6, h7⟩ := hT n lay hl ρo u1 h3
    have h4 := h0.trans h4
    have hu : ∀ ρ ∈ u0, ρ.length = lay.types.length := fun ρ hρ => by
      obtain ⟨_, _, h⟩ := Each.of_mem h7 ρ hρ; exact h.1
    have hp' := (h4.map _).trans (h5 fun ρ hρ => hu ρ (h4.mem_iff.2 hρ))
    refine ⟨fun v hv => ?_, .table h6 (rows := u0.map (at_ w ρo ps)) (mapM_some.2 (Each.map_right.1 (Each.mono ?_ h7))) (hp'.symm.map _)⟩
    · obtain ⟨ρ, _, rfl⟩ := List.mem_map.1 (hp'.mem_iff.2 hv); rw [at_length, hlen, Each.length hp]
    · intro r ρ h8
      have : ∃ vs, Each (fun i v => r i = some v) (h.at is) vs ∧ Each (fun p v => ρ[p]? = some v) ps vs := by
        clear hq hlen h5 hp'
        generalize h.at is = js at hp
        induction js generalizing ps with
        | nil => cases ps with | nil => exact ⟨[], trivial, trivial⟩ | cons => exact hp.elim
        | cons j js ih =>
          match ps, hp with
          | p :: ps, hp =>
            obtain ⟨vs, h9, h10⟩ := ih hp.2
            obtain ⟨v, h11, h12⟩ := h8.2 j p hp.1
            exact ⟨v :: vs, ⟨h11, h9⟩, h12, h10⟩
      obtain ⟨vs, h9, h10⟩ := this
      rw [at_eq h10]; exact mapM_some.2 h9

theorem with_real {W : Withs} {h : Head} {n : String} {p P : Plan} (hx : CtxReal D w G node W x) (hp : W.lookup n = some p) (hd : distinctIds h.cols = true)
    (hl : h.cols.length = p.cols.length) (h2 : checked D O ⟨p.rel, h.cols⟩ = .ok P) : RSSim (meaning D w node) x w G node O (.withRef h n) P :=
  plain_real h2 hd fun {o ρo t} hO hr => by
    obtain ⟨c, hc⟩ : ∃ c, x.withs.lookup n = some c := by
      have := hx.2
      clear hx
      generalize x.withs = ws at this
      induction W generalizing ws with
      | nil => cases hp
      | cons e W ih =>
        obtain ⟨m, e⟩ := e
        match ws, this with
        | (m', c) :: ws, this =>
          simp only [List.lookup_cons] at hp ⊢
          rw [← show m = m' from this.1.1]
          split
          · exact ⟨_, rfl⟩
          · rename_i hne; rw [hne] at hp; exact ih hp ws this.2
    obtain ⟨h7, h8⟩ := lookup_each (R := fun (e : Plan) (c : Scan × Asn × Ctx) => e.cols = c.1.head.cols ∧ RSSim (meaning D w node) c.2.2 w G node {} c.1 e) hx.2 hp hc
    obtain ⟨l, t', h3, h4, h5, -⟩ := h8 c.2.1 ρo t (Sees.empty _ _) hr
    have h3 := perm_of_order h3
    refine ⟨fun v hv => by rw [hl]; simpa [slots] using Rows.length_mem h5 v (h3.mem_iff.2 hv),
      .withRef hc h4 (mapM_some.2 (Each.mono (fun _ _ h => ?_) h5)) (h3.symm.map _)⟩
    rw [Head.ids, ← h7]; exact vals_all h

/-! ## Table functions -/

def TReal (D : Decls) (x : Ctx) (w : World) (G : Core.Reading) (node : String) (O : Outer) (as : List TvfArg) (vs : Row) (m : Option String) (q : List (Rel × Nat)) : Prop :=
  ∀ {o ρo} (u : List Table), Sees O o ρo → Each (fun (r : Rel × Nat) t => r.1.Runs w G node ρo t) q u →
    ∃ ags, TvfArgs.Ev (meaning D w node) x o as (.ok ags) ∧ meaning.Given D ags = some (vs, m, u)

theorem treal_nil : TReal D x w G node O [] [] none [] := fun u _ h => ⟨[], .nil, by cases u with | nil => rfl | cons => exact h.elim⟩

theorem treal_scalar {e : Expr} {v : Value} {as : List TvfArg} {vs : Row} {m : Option String} {q : List (Rel × Nat)} (hv : constOf e = some v)
    (h : TReal D x w G node O as vs m q) : TReal D x w G node O (.scalar e :: as) (v :: vs) m q := fun u hO h1 => by
  obtain ⟨ags, h3, h4⟩ := h u hO h1
  exact ⟨_, .scalar (const_run hv _) h3, by simp [meaning.Given, h4]⟩

theorem treal_model {n m : String} {k : Int} (hm' : D.model? n k = some m) {as : List TvfArg} {vs : Row} {q : List (Rel × Nat)}
    (h : TReal D x w G node O as vs none q) : TReal D x w G node O (.model n k :: as) vs (some m) q := fun u hO h1 => by
  obtain ⟨ags, h3, h4⟩ := h u hO h1
  exact ⟨_, .model h3, by simp [meaning.Given, h4, hm']⟩

theorem treal_relation {s : Scan} {cs : List Col} {p : Plan} {ps : List Nat} {as : List TvfArg} {vs : Row} {m : Option String} {q : List (Rel × Nat)}
    (hp : RSSim (meaning D w node) x w G node O s p) (hc' : cs.mapM (place (slots p.cols)) = .ok ps) (h : TReal D x w G node O as vs m q) :
    TReal D x w G node O (.relation s cs :: as) vs m ((if ps = List.range p.cols.length then p.rel else .project (ps.map .col) p.rel, ps.length) :: q) := fun {o ρo} u hO h2 => by
  obtain ⟨t, us, rfl⟩ : ∃ t us, u = t :: us := by cases u with | nil => exact h2.elim | cons t us => exact ⟨t, us, rfl⟩
  obtain ⟨hr, h2⟩ := h2
  obtain ⟨u, h3, h4⟩ := select_runs rfl hr
  obtain ⟨l, t', h5, h6, h7, -⟩ := hp o ρo u hO h3
  have h5 := perm_of_order h5
  obtain ⟨ags, h8, h9⟩ := h us hO h2
  refine ⟨_, .relation h6 (vals_real h7 hc') (((h5.map _).trans (h4 fun ρ hρ => ?_)).symm) h8, by simp [meaning.Given, h9]⟩
  simpa [slots] using Rows.length_mem h7 ρ (h5.mem_iff.2 hρ)

theorem tvf_answers {n : String} {k : Sig} {c : Contract} {vs : Row} {rs : List Kept} {nout m : Nat} {q r : Rel} {t : Table} (hG : G.width c.callee = c.form.output.length)
    (hq : ∀ {u}, q.Runs w G node ρo u → ∀ ρ ∈ u, ρ.length = m)
    (he : D.tvf? n k c.callee.model rs vs = some c) (hr : tvfRel c (givenOf vs) rs nout q m = some r) (h : r.Runs w G node ρo t) :
    ∃ u t', t'.Perm t ∧ q.Runs w G node ρo u ∧ (∀ ags us rows, meaning.Given D ags = some (vs, c.callee.model, us) → c.form.handed us = some rows → u.Perm rows → (meaning D w node).tvf n k rs ags (.ok t')) ∧
      ∀ v ∈ t', v.length = nout := by
  unfold tvfRel at hr
  split at hr
  · rename_i ti to hform
    split at hr
    · rename_i p is hp his
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hr
      obtain ⟨hn, hr⟩ := hr
      obtain ⟨t0, ⟨u, h1, out, h2, h3⟩, h0⟩ := select_runs hr.symm h
      have : ∃ ts : List Table, Each (fun r a => ∃ s' : Site, s'.node = node ∧ a = w.ext s' c.callee ⟨givenOf vs, [Core.Den.argRow is r]⟩) u (ts.map .ok) ∧
          out = List.zipWith (fun r t => t.map (r ++ ·)) u ts ∧ ∀ v ∈ out.flatten, ∃ ρ ∈ u, v.length = ρ.length + to.length := by
        clear h0 h1 h3 hq
        induction u generalizing out with
        | nil => cases out with | nil => exact ⟨[], trivial, rfl, nofun⟩ | cons => exact h2.elim
        | cons ρ u ih =>
          match out, h2 with
          | _ :: out, h2 =>
            obtain ⟨ts, h4, rfl, h5⟩ := ih out h2.2
            obtain ⟨a, ⟨s', h6, h7⟩, h8, rfl⟩ := h2.1
            refine ⟨a :: ts, ⟨⟨s', h6, h7.symm⟩, h4⟩, rfl, fun v hv => ?_⟩
            rw [List.flatten_cons] at hv
            rcases List.mem_append.1 hv with hv | hv
            · obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hv
              exact ⟨ρ, .head _, by rw [List.length_append, h8 v' hv', hG, hform]; simp [Core.Form.output]⟩
            · obtain ⟨ρ', h9, h10⟩ := h5 v hv; exact ⟨ρ', .tail _ h9, h10⟩
      obtain ⟨ts, h4, rfl, h5⟩ := this
      have h5 : ∀ v ∈ (List.zipWith (fun r t => t.map (r ++ ·)) u ts).flatten, v.length = m + to.length := fun v hv => by
        obtain ⟨ρ, h6, h7⟩ := h5 v hv; rw [h7, hq h1 ρ h6]
      have e := rows_placing (w := w) (ρo := ρo) (p := p) (hq h1) h5
      refine ⟨u, _, ?_, h1, fun ags us rows hg h6 h7 => (tvf_answered he hg).2 ⟨(.top node), c, vs, us, u, rfl, he, hg, ⟨_, h6, h7⟩, by simp only [hform]; exact ⟨p, is, hp, his, _, h4, .inr ⟨ts, rfl, rfl⟩⟩⟩, fun v hv => ?_⟩
      · rw [e]; exact (h3.map _).trans (h0 fun ρ hρ => h5 ρ (h3.mem_iff.2 hρ))
      · rw [e] at hv; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hv; rw [at_length, placing_length, hn]
    · cases hr
  · split at hr
    · rename_i ti to hform
      split at hr
      · rename_i hn
        cases hr
        obtain ⟨u, h1, a, ⟨s, h2, h3⟩, h4, h5⟩ := h
        refine ⟨u, a, h5, h1, fun ags us rows hg h6 h7 => (tvf_answered he hg).2 ⟨s, c, vs, us, u, h2, he, hg, ⟨_, h6, h7⟩, ?_⟩, fun v hv => by
          rw [h4 v hv, hG, (Core.Form.whole_spec hform).2.1, hn]; simp⟩
        split
        · rename_i e; rw [e] at hform; cases hform
        · exact ⟨by simp [hform], by rw [h3]; rfl⟩
      · cases hr
    · cases hr

theorem tvf_real {h : Head} {n a : String} {rs : List Kept} {out : List (String × Ty)} {as : List TvfArg} {is : List Nat} {sig : Sig} {c : Contract} {vs : Row}
    {qs : List (Rel × Nat)} {q r : Rel} {m : Nat} {P : Plan} (hG : G.width c.callee = c.form.output.length)
    (hq : ∀ {o ρo}, Sees O o ρo → ∀ r ∈ qs, ∀ {u}, r.1.Runs w G node ρo u → ∀ ρ ∈ u, ρ.length = r.2) (hu : handedRel c.form qs = some (q, m))
    (hc' : D.tvf? n sig c.callee.model rs vs = some c) (ha : TReal D x w G node O as vs c.callee.model qs) (hd : distinctIds h.cols = true)
    (hl : h.cols.length = is.length) (hi : ∀ i ∈ is, i < out.length) (hr : tvfRel c (givenOf vs) rs out.length q m = some r)
    (h2 : checked D O ⟨if is = List.range out.length then r else .project (is.map .col) r, h.cols⟩ = .ok P) :
    RSSim (meaning D w node) x w G node O (.tvf h n a rs out as is sig) P :=
  plain_real h2 hd fun {o ρo t} hO hv => by
    obtain ⟨u, h3, h4⟩ := select_runs rfl hv
    obtain ⟨u0, t', h5, h6, h7, h8⟩ := tvf_answers hG (fun hr => by obtain ⟨_, _, _, h⟩ := handed_runs hu (hq hO) hr; exact h) hc' hr h3
    obtain ⟨us, h11, ⟨rows, h12, h13⟩, -⟩ := handed_runs hu (hq hO) h6
    obtain ⟨ags, h9, h10⟩ := ha us hO h11
    have hp := (h5.map _).trans (h4 fun ρ hρ => h8 ρ (h5.mem_iff.2 hρ))
    refine ⟨fun v hv => ?_, .tvf h9 (h7 ags _ _ h10 h12 h13) h8 (rows := t'.map (at_ w ρo is)) (mapM_some.2 (Each.map_right.1 ?_)) (hp.symm.map _)⟩
    · obtain ⟨ρ, _, rfl⟩ := List.mem_map.1 (hp.mem_iff.2 hv); rw [at_length, hl]
    · suffices ∀ l : Table, (∀ v ∈ l, v.length = out.length) → Each (fun a b => is.mapM (a[·]?) = some (at_ w ρo is b)) l l from this t' h8
      intro l hl'
      induction l with
      | nil => exact trivial
      | cons ρ l ih =>
        refine ⟨?_, ih fun v hv => hl' v (.tail _ hv)⟩
        have : ∃ vs, Each (fun i v => ρ[i]? = some v) is vs := Each.exists fun i him => ⟨_, List.getElem?_eq_getElem (by rw [hl' ρ (.head _)]; exact hi i him)⟩
        obtain ⟨vs, h⟩ := this
        show is.mapM _ = some (at_ w ρo is ρ)
        rw [at_eq h]; exact mapM_some.2 h

end Flowtract.GoogleSql.Tree
