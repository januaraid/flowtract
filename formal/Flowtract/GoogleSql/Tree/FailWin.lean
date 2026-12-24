import Flowtract.GoogleSql.Tree.FailAgg

/-!
# Flowtract.GoogleSql.Tree.FailWin — window functions whose plan fails
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Err Res Value Table EDen Each Rel OkOn Breaks AggFn AggCall WinFn)

variable {D : Decls} {w : World} {G : Core.Reading} {F : String → Row → Prop} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots} {O : Outer}

/-! ## The partitions of the plan in the tree -/

/-- An order of the rows of a partition the plan may choose. -/
def Sorted (w : World) (ρo : Row) (order : List (Core.Expr × Core.Dir)) (p : List Row) : Prop :=
  p.Pairwise fun a b => Core.keysLe (order.map (·.2)) (Core.rowOf (Core.exprsOf w.env ρo.full (order.map (·.1))) a)
    (Core.rowOf (Core.exprsOf w.env ρo.full (order.map (·.1))) b) = true

/-- **The partitions of the plan, each in its order, are a partition of the rows of the tree.** -/
theorem partitions_real {R : Asn → Row → Prop} (hR : ∀ r ρ, R r ρ → Reads cur r ρ) (hO : Sees O o ρo) {p : List (Col × Bool)} {is : List OrderItem}
    {part : List Core.Expr} {order : List (Core.Expr × Core.Dir)} (h1 : p.mapM (fun x => colExpr O cur x.1 x.2) = .ok part) (h2 : orderExprs O cur is = .ok order)
    {u v : Table} {l : List Asn} {ps : List (List Row)}
    (hps : Each (fun (g : Row × List Row) p => p.Perm g.2 ∧ Sorted w ρo order p) (Core.Den.groups (Core.rowOf (Core.exprsOf w.env ρo.full part)) u) ps)
    (hp : v.Perm u) (he : Each R l v) : ∃ lps, Partitioned o p is l lps ∧ Each (Each R) lps ps := by
  let key (ρ : Row) := Core.rowOf (Core.exprsOf w.env ρo.full part) ρ
  have hflat : ps.flatten.Perm u := by
    refine .trans ?_ (Core.Den.groups_perm (key := key) (rows := u))
    change Each _ (Core.Den.groups key u) ps at hps
    generalize Core.Den.groups key u = gs at hps
    induction gs generalizing ps with
    | nil => cases ps with | nil => exact .refl _ | cons => exact hps.elim
    | cons g gs ih => match ps, hps with | p :: ps, hps => exact hps.1.1.append (ih hps.2)
  obtain ⟨l', h10, h11⟩ := perm_back he (hp.trans hflat.symm)
  obtain ⟨lps, rfl, h12⟩ := Each.unflatten (Each.flip h11)
  replace h12 : Each (Each R) lps ps := Each.mono (fun _ _ h => Each.flip h) (Each.flip h12)
  refine ⟨lps, ?_, h12⟩
  have hkey : ∀ {a b : Asn} {ρa ρb : Row}, R a ρa → R b ρb →
      (((p.map fun c => if c.2 then o c.1.id else a c.1.id) = p.map fun c => if c.2 then o c.1.id else b c.1.id) ↔ key ρa = key ρb) := fun ha hb => by
    rw [partKey (w := w) (mapM_ok h1) hO (hR _ _ ha), partKey (w := w) (mapM_ok h1) hO (hR _ _ hb)]
    exact List.map_inj_right fun _ _ h => Option.some.inj h
  have hgk : ∀ {g : Row × List Row} {p : List Row}, g ∈ Core.Den.groups key u → p.Perm g.2 → (∃ ρ, ρ ∈ p) ∧ ∀ ρ ∈ p, key ρ = g.1 := fun {g p} hg hp => by
    obtain ⟨⟨ρ, h13, h14⟩, h15⟩ := Core.Den.mem_groups hg
    exact ⟨⟨ρ, hp.mem_iff.2 (by rw [h15]; exact Core.Den.mem_groupOf.2 ⟨h13, h14⟩)⟩, fun ρ hρ => by
      have := hp.mem_iff.1 hρ; rw [h15] at this; exact (Core.Den.mem_groupOf.1 this).2⟩
  refine ⟨h10, fun pt hpt => ?_, ?_⟩
  · obtain ⟨pp, hpp, h13⟩ := Each.of_mem (Each.flip h12) pt hpt
    obtain ⟨g, hg, h14, h15⟩ := Each.of_mem hps pp hpp
    obtain ⟨⟨ρ, h16⟩, h17⟩ := hgk hg h14
    refine ⟨fun e => ?_, fun a ha b hb => ?_, .refl _, ?_⟩
    · subst e; cases pp with | nil => cases h16 | cons => exact h13.elim
    · obtain ⟨ρa, h18, h19⟩ := Each.of_mem (Each.flip h13) a ha
      obtain ⟨ρb, h20, h21⟩ := Each.of_mem (Each.flip h13) b hb
      exact (hkey h19 h21).2 ((h17 _ h18).trans (h17 _ h20).symm)
    · exact Each.pairwise (fun ρa a ρb b ha hb hk hbf => by
        rw [(before_keys (w := w) (orderExprs_ok h2) hO (hR _ _ ha) (hR _ _ hb)).1 hbf] at hk; cases hk) (Each.flip h13) h15
  · have hd : (Core.Den.groups key u).Pairwise fun g g' => g.1 ≠ g'.1 := by
      unfold Core.Den.groups; exact List.pairwise_map.2 (Core.Den.keysOf_nodup (key := key) (rows := u))
    have h13 : Each (fun (g : Row × List Row) (pt : List Asn) => ∀ a ∈ pt, ∃ ρ, R a ρ ∧ key ρ = g.1) (Core.Den.groups key u) lps := by
      refine Each.mono ?_ (Each.comp (Each.with_mem_left hps) (Each.flip h12))
      rintro g pt ⟨pp, ⟨⟨h14, _⟩, hg⟩, h15⟩ a ha
      obtain ⟨ρ, h16, h17⟩ := Each.of_mem (Each.flip h15) a ha
      exact ⟨ρ, h17, (hgk hg h14).2 ρ h16⟩
    refine Each.pairwise (fun g pt g' pt' h h' hne a ha b hb e => ?_) h13 hd
    obtain ⟨ρa, h14, h15⟩ := h a ha
    obtain ⟨ρb, h16, h17⟩ := h' b hb
    exact hne (h15.symm.trans (((hkey h14 h16).1 e).trans h17))

/-- One window function over the rows of a plan. -/
theorem window_step {cur₀ : Slots} {hs : List Hoist} (hO : Sees O o ρo) {p : List (Col × Bool)} {is : List OrderItem} {c : Col} {f : Fn} {ty : Ty} {as : List Expr}
    {d : Bool} {n : String} {fr : Option (String × Bound × Bound)} {es args part : List Core.Expr} {fn : WinFn} {order : List (Core.Expr × Core.Dir)} {q : Rel} {u1 : Table}
    (h1 : p.mapM (fun x => colExpr O cur x.1 x.2) = .ok part) (h2 : orderExprs O cur is = .ok order) (hn : defaultNulls n = true) (h3 : winCall D f ty d fr es = .ok (fn, args))
    (fresh : ∀ c', some c' ∈ cur → c'.id ≠ c.id) (hsub : ∀ c, some c ∈ cur₀ → some c ∈ cur)
    (hv : ValsAt (meaning D w node) x o w ρo (Beside w G node ρo cur₀ hs) as es) (hr : (Rel.window part order fn args q).Runs w G node ρo u1) :
    ∃ u, q.Runs w G node ρo u ∧ ∀ {l v}, v.Perm u → Each (WinRow w G node ρo cur₀ hs cur) l v →
      ∃ lps l1 v1, Partitioned o p is l lps ∧ Parts.Ev (meaning D w node) x o is (c, .mk f ty as d n fr) lps (.ok l1) ∧ v1.Perm u1 ∧
        Each (WinRow w G node ρo cur₀ hs (cur ++ [some c])) l1 v1 := by
  obtain ⟨u, h5, h6, out, h7, h8⟩ := hr
  refine ⟨u, h5, fun {l v} hp he => ?_⟩
  let key (ρ : Row) := Core.rowOf (Core.exprsOf w.env ρo.full part) ρ
  obtain ⟨ps, vss, rfl, h9, hlen⟩ : ∃ (ps : List (List Row)) (vss : List (List Value)), out = List.zipWith (fun p vs => List.zipWith (fun r v => r ++ [v]) p vs) ps vss ∧
      Each (fun (g : Row × List Row) (y : List Row × List Value) => (y.1.Perm g.2 ∧ Sorted w ρo order y.1) ∧ fn.Runs w node (argsOn w ρo args y.1) y.2)
        (Core.Den.groups key u) (ps.zip vss) ∧ ps.length = vss.length := by
    clear h8
    generalize Core.Den.groups key u = gs at h7
    induction gs generalizing out with
    | nil => cases out with | nil => exact ⟨[], [], rfl, trivial, rfl⟩ | cons => exact h7.elim
    | cons g gs ih =>
      match out, h7 with
      | rs :: out, h7 =>
        obtain ⟨p, vs, h9, h10, h11, rfl⟩ := h7.1
        obtain ⟨ps, vss, rfl, h12, h13⟩ := ih out h7.2
        exact ⟨p :: ps, vs :: vss, rfl, ⟨⟨⟨h9, h10⟩, h11⟩, h12⟩, by simp [h13]⟩
  have hps : Each (fun (g : Row × List Row) p => p.Perm g.2 ∧ Sorted w ρo order p) (Core.Den.groups key u) ps := by
    rw [← List.map_fst_zip (l₁ := ps) (l₂ := vss) (Nat.le_of_eq hlen)]
    exact Each.map_right.1 (Each.mono (fun _ _ h => h.1) h9)
  have hvs : Each (fun p vs => fn.Runs w node (argsOn w ρo args p) vs) ps vss := by
    clear hps h8 h7
    generalize Core.Den.groups key u = gs at h9
    induction ps generalizing vss gs with
    | nil => cases vss with | nil => exact trivial | cons => simp at hlen
    | cons p ps ih =>
      match vss, gs, h9, hlen with
      | vs :: vss, g :: gs, h9, hlen => exact ⟨h9.1.2, ih vss (by simpa using hlen) gs h9.2⟩
  obtain ⟨lps, hpart, h12⟩ := partitions_real (fun _ _ h => h.2) hO h1 h2 hps hp he
  have hwin : Each (fun pt vs => Win.Ev (meaning D w node) x o is (.mk f ty as d n fr) pt (.ok vs)) lps vss := by
    refine Each.mono ?_ (Each.comp (Each.with_mem h12) hvs)
    rintro pt vs ⟨pp, ⟨h13, hpp⟩, h14⟩
    refine winFn_real h3 hn (fun r ρ (h : WinRow w G node ρo cur₀ hs cur r ρ) => hv h.1) h13 (fun ρ hρ e he => ?_) h14
    obtain ⟨g, hg, h15, -⟩ := Each.of_mem hps pp hpp
    have hu : ρ ∈ u := by
      have := h15.mem_iff.1 hρ; rw [(Core.Den.mem_groups hg).2] at this; exact (Core.Den.mem_groupOf.1 this).1
    exact h6 ρ hu e (List.mem_append.2 (.inr he))
  obtain ⟨l1, h13, h14⟩ := parts_real (c := c) (fun r ρ v h => WinRow.next hsub fresh v h) h12 hwin
  exact ⟨lps, l1, _, hpart, h13, h8, h14⟩

/-! ## A function without a value -/

/-- 意味: 値が無ければエラーになり、あればその値になる、引数の並びの評価。 -/
def TellsAt (M : Meaning) (x : Ctx) (o : Asn) (w : World) (ρo : Row) (R : Asn → Row → Prop) (as : List Expr) (es : List Core.Expr) : Prop :=
  ∀ r ρ, R r ρ → ∃ rs, Each (fun e r' => Tells (evalAt w.env ρo ρ e) r') es rs ∧ Operands.Ev M x o r as rs

theorem TellsAt.vals {R : Asn → Row → Prop} {as : List Expr} {es : List Core.Expr} (h : TellsAt M x o w ρo R as es) : ValsAt M x o w ρo R as es := fun r ρ hr hok => by
  obtain ⟨rs, h1, h2⟩ := h r ρ hr
  rw [tells_vals h1 hok] at h2; exact operands_vals h2

theorem TellsAt.errs {R : Asn → Row → Prop} {as : List Expr} {es : List Core.Expr} (h : TellsAt M x o w ρo R as es) {r : Asn} {ρ : Row} (hr : R r ρ)
    (he : ∃ e ∈ es, (evalAt w.env ρo ρ e).ok = false) : ∃ e, Exprs.Ev M x o r as (.error e) := by
  obtain ⟨rs, h3, h4⟩ := h r ρ hr
  rcases tells_all (Each.map_left.1 h3) with ⟨h5, -⟩ | ⟨-, e, h5⟩
  · obtain ⟨e, he, h6⟩ := he
    have := h5 _ (List.mem_map_of_mem he); rw [h6] at this; cases this
  · exact ⟨e, operands_error h4 h5⟩

theorem tells_parts {R : Asn → Row → Prop} : ∀ {ws : List WinSpec} {ass : List (List Core.Expr)}, Each (fun (f : WinSpec) es => es.length = f.args.length) ws ass →
    TellsAt M x o w ρo R (ws.flatMap WinSpec.args) ass.flatten → Each (fun (f : WinSpec) es => TellsAt M x o w ρo R f.args es) ws ass
  | [], [], _, _ => trivial
  | f :: ws, es :: ass, hl, h => by
    have key : ∀ r ρ, R r ρ → ∃ us vs, (Each (fun e r' => Tells (evalAt w.env ρo ρ e) r') es us ∧ Operands.Ev M x o r f.args us) ∧
        Each (fun e r' => Tells (evalAt w.env ρo ρ e) r') ass.flatten vs ∧ Operands.Ev M x o r (ws.flatMap WinSpec.args) vs := fun r ρ hr => by
      obtain ⟨rs, h1, h2⟩ := h r ρ hr
      obtain ⟨us, vs, rfl, h3, h4⟩ := Each.split (l := es) h1
      obtain ⟨h5, h6⟩ := operands_split (by rw [← Each.length h3]; exact hl.1) h2
      exact ⟨us, vs, ⟨h3, h5⟩, h4, h6⟩
    refine ⟨fun r ρ hr => ?_, tells_parts hl.2 fun r ρ hr => ?_⟩
    · obtain ⟨us, _, h1, _⟩ := key r ρ hr; exact ⟨us, h1⟩
    · obtain ⟨_, vs, _, h1⟩ := key r ρ hr; exact ⟨vs, h1⟩

theorem winArgs_breaks {f : Fn} {t : Ty} {d : Bool} {fr : Option (String × Bound × Bound)} {es args : List Core.Expr} {fn : WinFn}
    (h : winCall D f t d fr es = .ok (fn, args)) {u : Table} {e : Core.Expr} (he : e ∈ args) (hb : Breaks w ρo [e] u) :
    ∃ ρ ∈ u, ∃ e ∈ es, (evalAt w.env ρo ρ e).ok = false := by
  have same : e ∈ es → ∃ ρ ∈ u, ∃ e ∈ es, (evalAt w.env ρo ρ e).ok = false := fun h => by
    obtain ⟨_, ρ, hρ, e', he', hb⟩ := hb
    cases List.mem_singleton.1 he'; exact ⟨ρ, hρ, e, h, hb⟩
  rcases winCall_ok h with ⟨_, rfl, _⟩ | ⟨_, _, a, h1, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
  · exact same he
  · exact aggArgs_breaks h1 he hb
  · exact same he

theorem winFn_fail {f : Fn} {t : Ty} {as : List Expr} {d : Bool} {n : String} {fr : Option (String × Bound × Bound)} {es args : List Core.Expr} {fn : WinFn}
    (h : winCall D f t d fr es = .ok (fn, args)) (hn : defaultNulls n = true) {R : Asn → Row → Prop} (hv : ValsAt (meaning D w node) x o w ρo R as es)
    {is : List OrderItem} {part : List Asn} {p : List Row} (hr : Each R part p) (hok : ∀ ρ ∈ p, OkRow w ρo ρ args)
    (hf : fn.Breaks w node (argsOn w ρo args p)) : ∃ e, Win.Ev (meaning D w node) x o is (.mk f t as d n fr) part (.error e) := by
  have hl := Each.length hr
  have ha := argRows_real hv hr fun ρ hρ => winArgs_row h (hok ρ hρ)
  obtain ⟨s, sh, hs, i, hi, h1⟩ := hf
  have hal : ∀ es, (argsOn w ρo es p).length = p.length := fun _ => List.length_map _
  rcases winCall_ok h with ⟨rfl, rfl, hfn⟩ | ⟨u, rfl, a, hc, rfl, rfl⟩ | ⟨rfl, ho, rfl, hk, rfl, rfl⟩
  · obtain rfl := winCall_none h
    obtain ⟨e, he⟩ := bad_errs (win_good _ _ _ _ _ _) h1
    refine ⟨e, .whole ha ⟨s, sh, fn, hs, ?_, .inl ⟨i, hi, e, he, rfl⟩⟩⟩
    rcases hfn with ⟨k, hk, rfl⟩ | ⟨hk, op, ho, rfl⟩
    · simp only [hk]
    · simp only [hk]; exact ⟨op, ho, rfl⟩
  · obtain ⟨used, e, h2, h3⟩ := aggValue_fail_by hn hc hok ⟨s, sh, hs, h1⟩
    refine ⟨e, .frameErr (so := ("UNBOUNDED_PRECEDING", none)) (eo := ("UNBOUNDED_FOLLOWING", none)) (i := i) (idx := List.range p.length) ha rfl rfl
      (by rw [hl, ← hal]; exact hi) List.pairwise_lt_range (fun j => ?_) ?_ h3⟩
    · rw [List.mem_range, ← hl]; simp [frameRows, frameRows.low, frameRows.high]
    · rw [read_first (by simp), List.take_of_length_le (by simp)]; exact h2
  · obtain ⟨e, he⟩ := bad_errs (win_good _ _ _ _ _ _) h1
    have hi' : i < p.length := by rw [← hal]; exact hi
    refine ⟨e, .frameErr (so := ("UNBOUNDED_PRECEDING", none)) (eo := ("CURRENT_ROW", none)) (i := i) (idx := List.range (i + 1)) ha rfl rfl
      (by rw [hl]; exact hi') List.pairwise_lt_range (fun j => ?_) (by rw [read_first (by rw [hal]; omega)]; exact ⟨_, .refl _, rfl⟩) ⟨s, sh, hs, ?_⟩⟩
    · rw [List.mem_range, hl]; simp [frameRows, frameRows.low, frameRows.high]; omega
    · simp only [hk]
      refine ⟨.sum, ho, .inl ⟨e, ?_, rfl⟩⟩
      rw [readBy_same hn]; exact he

/-! ## The window functions one after the other -/

/-- An argument without a value on a row: the function has an error on the partition of the row. -/
theorem window_args {M : Meaning} {p : List (Col × Bool)} {is : List OrderItem} {c : Col} {f : Fn} {t : Ty} {as : List Expr} {d : Bool} {n : String}
    {fr : Option (String × Bound × Bound)} {order : List (Core.Expr × Core.Dir)} (h2 : orderExprs O cur is = .ok order) (hO : FilledOuter O o) {l : List Asn}
    (hl : ∀ r ∈ l, Filled cur r) {r : Asn} (hr : r ∈ l) {e : Err} (he : Exprs.Ev M x o r as (.error e)) (ws : List WinSpec) :
    Wins.Ev M x o ((p, is, c, .mk f t as d n fr) :: ws) l (.error e) := by
  obtain ⟨parts, hp⟩ := partitioned_run h2 hO p hl
  obtain ⟨q, hq, hrq⟩ := List.mem_flatten.1 (hp.1.mem_iff.2 hr)
  exact .err hp (.err hq (.err (.err hrq he)))

theorem wins_fail {cur₀ : Slots} {hs : List Hoist} (hO : Sees O o ρo) : ∀ {ws : List WinSpec} {ass : List (List Core.Expr)} {cur cur' : Slots} {q q' : Rel},
    winsConv D O ws ass cur q = .ok (cur', q') → (∀ c, some c ∈ cur₀ → some c ∈ cur) →
    Each (fun (f : WinSpec) es => TellsAt (meaning D w node) x o w ρo (Beside w G node ρo cur₀ hs) f.args es) ws ass → q'.Fails w G F node ρo →
    q.Fails w G F node ρo ∨ ∃ u, q.Runs w G node ρo u ∧ ∀ l v, v.Perm u → Each (WinRow w G node ρo cur₀ hs cur) l v →
      ∃ e, Wins.Ev (meaning D w node) x o ws l (.error e)
  | [], [], _, _, _, _, h, _, _, hr => by cases h; exact .inl hr
  | [], _ :: _, _, _, _, _, h, _, _, _ => by simp [winsConv, bad] at h
  | (_, _, _, .mk ..) :: _, [], _, _, _, _, h, _, _, _ => by simp [winsConv, bad] at h
  | (p, is, c, .mk f ty as d n fr) :: ws, es :: ass, cur, cur', q, q', h, hsub, hv, hr => by
    simp only [winsConv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨part, h1, order, h2, hn, ⟨fn, args⟩, h3, h4, h⟩ := h
    have hn : defaultNulls n = true := by simpa using hn
    have fresh : ∀ c', some c' ∈ cur → c'.id ≠ c.id := fun c' hm e => h4 (by rw [List.any_eq_true]; exact ⟨_, hm, by simpa using e⟩)
    rcases wins_fail hO h (fun c h => List.mem_append.2 (.inl (hsub c h))) hv.2 hr with (hr | ⟨u, h5, hb⟩) | ⟨u1, h5, H⟩
    · exact .inl hr
    · refine .inr ⟨u, h5, fun l v hp he => ?_⟩
      have hfl : ∀ r ∈ l, Filled cur r := fun r hr => by obtain ⟨ρ, _, h⟩ := Each.of_mem (Each.flip he) r hr; exact h.2.filled
      rcases hb with hb | ⟨h6, g, hg, pp, h7, h8, hb⟩
      · obtain ⟨e, hm, hb⟩ := breaks_one hb
        simp only [List.mem_append, or_assoc] at hm
        rcases hm with hm | hm | hm
        · obtain ⟨_, _, h9⟩ := Each.of_mem (mapM_ok h1) e hm
          exact (hb.columns fun _ h => List.mem_singleton.1 h ▸ colExpr_col h9).elim
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
          exact (hb.columns fun _ h => List.mem_singleton.1 h ▸ order_cols h2 y hy).elim
        · obtain ⟨ρ, hρ, hb⟩ := winArgs_breaks h3 hm hb
          obtain ⟨r, hr, h9⟩ := Each.of_mem he ρ (hp.mem_iff.2 hρ)
          obtain ⟨e, h10⟩ := hv.1.errs h9.1 hb
          exact ⟨e, window_args h2 ⟨ρo, hO⟩ hfl hr h10 ws⟩
      · let le (a b : Row) : Bool := Core.keysLe (order.map (·.2)) (Core.rowOf (Core.exprsOf w.env ρo.full (order.map (·.1))) a)
          (Core.rowOf (Core.exprsOf w.env ρo.full (order.map (·.1))) b)
        have hlen : ∀ ρ : Row, (Core.rowOf (Core.exprsOf w.env ρo.full (order.map (·.1))) ρ).length = (order.map (·.2)).length := fun ρ => by simp [Core.rowOf, Core.exprsOf]
        have hps : Each (fun (g : Row × List Row) p => p.Perm g.2 ∧ Sorted w ρo order p) (Core.Den.groups (Core.rowOf (Core.exprsOf w.env ρo.full part)) u)
            ((Core.Den.groups (Core.rowOf (Core.exprsOf w.env ρo.full part)) u).map fun g' => if g' = g then pp else Core.sortBy le g'.2) := by
          refine Each.map_right.1 (Each.same fun g' _ => ?_)
          by_cases e : g' = g
          · subst e; rw [ite_eq_left rfl]; exact ⟨h7, h8⟩
          · rw [ite_eq_right e]
            exact ⟨Core.sortBy_perm le g'.2, Core.sortBy_sorted (le := le) (fun _ => True) (fun a b => Core.keysLe_total _ _ _)
              (fun a b c _ _ _ => Core.keysLe_trans (hlen a) (hlen b) (hlen c)) (l := g'.2) fun _ _ => trivial⟩
        obtain ⟨lps, hpart, h12⟩ := partitions_real (fun _ _ h => h.2) hO h1 h2 hps hp he
        obtain ⟨pt, hpt, h13⟩ := Each.of_mem h12 pp (List.mem_map.2 ⟨g, hg, ite_eq_left rfl⟩)
        obtain ⟨e, h14⟩ := winFn_fail (t := ty) (is := is) h3 hn (fun r ρ (h : WinRow w G node ρo cur₀ hs cur r ρ) => hv.1.vals h.1) h13 (fun ρ hρ e he => by
          have hu : ρ ∈ u := by
            have := h7.mem_iff.1 hρ; rw [(Core.Den.mem_groups hg).2] at this; exact (Core.Den.mem_groupOf.1 this).1
          exact h6 ρ hu e (List.mem_append.2 (.inr he))) hb
        exact ⟨e, .err hpart (.err hpt h14)⟩
    · obtain ⟨u, h6, S⟩ := window_step (ty := ty) (is := is) hO h1 h2 hn h3 fresh hsub hv.1.vals h5
      refine .inr ⟨u, h6, fun l v hp he => ?_⟩
      obtain ⟨lps, l1, v1, h7, h8, h9, h10⟩ := S hp he
      obtain ⟨e, h11⟩ := H l1 v1 h9 h10
      exact ⟨e, .cons h7 h8 h11⟩

/-! ## An operator below that stops -/

theorem win_length {is : List OrderItem} {f : Win} {part : List Asn} {vs : List Value} (h : Win.Ev (meaning D w node) x o is f part (.ok vs)) : vs.length = part.length := by
  cases h with
  | whole ha hw =>
    obtain ⟨_, _, _, _, _, ⟨_, _, _, _, h⟩ | ⟨_, h⟩⟩ := hw
    · cases h
    · cases h; rw [List.length_map, List.length_range, Each.length (argRows_each ha)]
  | frame _ _ _ h => exact h

theorem parts_mem {is : List OrderItem} {c : Col} {f : Win} : ∀ {parts : List (List Asn)} {l1 : List Asn}, Parts.Ev (meaning D w node) x o is (c, f) parts (.ok l1) →
    ∀ p ∈ parts, ∀ r ∈ p, ∃ v, r.with (.of [c.id] [v]) ∈ l1
  | _, _, .nil, _, h, _, _ => nomatch h
  | _, _, .cons (vs := vs) h h', p, hp, r, hr => by
    rcases List.mem_cons.1 hp with rfl | hp
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
      have hl : i < vs.length := by rw [win_length h]; exact (List.getElem?_eq_some_iff.1 hi).1
      exact ⟨vs[i], List.mem_append_left _ (List.mem_of_getElem? (i := i) (by simp [List.getElem?_zipWith, hi, List.getElem?_eq_getElem hl]))⟩
    · obtain ⟨v, h1⟩ := parts_mem h' p hp r hr; exact ⟨v, List.mem_append_right _ h1⟩

/-- **An argument that has an error on every row beside `ρ`**: the functions before it have a result or an error, and one of the rows it meets
is still beside `ρ`. -/
theorem wins_late {cur₀ : Slots} (hO : FilledOuter O o) {ρ : Row} : ∀ {ws : List WinSpec} {ass : List (List Core.Expr)} {cur cur' : Slots} {q q' : Rel} {l : List Asn},
    winsConv D O ws ass cur q = .ok (cur', q') → (∀ c, some c ∈ cur₀ → some c ∈ cur) → (∀ r ∈ l, Filled cur r) →
    (∀ f ∈ ws, ∀ a ∈ f.args, ∀ r, Filled cur r → ∃ res, Expr.Ev (meaning D w node) x o r a res) →
    (∃ r ∈ l, Reads cur₀ r ρ) → (∃ f ∈ ws, ∃ a ∈ f.args, ∀ r, Reads cur₀ r ρ → ∃ e, Expr.Ev (meaning D w node) x o r a (.error e)) →
    ∃ e, Wins.Ev (meaning D w node) x o ws l (.error e)
  | [], _, _, _, _, _, _, _, _, _, _, _, ⟨_, h, _⟩ => nomatch h
  | (_, _, _, .mk ..) :: _, [], _, _, _, _, _, h, _, _, _, _, _ => by simp [winsConv, bad] at h
  | (p, is, c, .mk f t as d n fr) :: ws, es :: ass, cur, _, _, _, l, h, hsub, hl, ha, ⟨r, hr, hρ⟩, ⟨g, hg, a, hag, H⟩ => by
    simp only [winsConv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨_, _, os, h2, h3, ⟨fn, args⟩, h4, h5, h⟩ := h
    have fresh : ∀ c', some c' ∈ cur → c'.id ≠ c.id := fun c' hm e => h5 (by rw [List.any_eq_true]; exact ⟨_, hm, by simpa using e⟩)
    rcases List.mem_cons.1 hg with rfl | hg
    · obtain ⟨e, he⟩ := H r hρ
      exact ⟨e, window_args h2 hO hl hr (.err hag he) ws⟩
    obtain ⟨parts, hp⟩ := partitioned_run h2 hO p hl
    have hm : ∀ q ∈ parts, ∀ r ∈ q, r ∈ l := fun q hq r hr => hp.1.mem_iff.1 (List.mem_flatten.2 ⟨q, hq, hr⟩)
    obtain ⟨res, h5, h6⟩ := parts_run (M := meaning D w node) (x := x) (o := o) (is := is) (c := c) (f := .mk f t as d n fr) (parts := parts) fun q hq =>
      win_run h4 (hp.2.1 q hq).1 fun r hr a hm' => ha _ (.head _) a hm' r (hl r (hm q hq r hr))
    cases res with
    | error e => exact ⟨_, .err hp h5⟩
    | ok l' =>
      obtain ⟨q, hq, hrq⟩ := List.mem_flatten.1 (hp.1.mem_iff.2 hr)
      obtain ⟨v, hv⟩ := parts_mem h5 q hq r hrq
      obtain ⟨e, h7⟩ := wins_late hO (l := l') h (fun c h => List.mem_append_left _ (hsub c h)) (fun r hr => by
        obtain ⟨q, hq, a, ha', v, rfl⟩ := h6 l' rfl r hr
        intro c' hc'
        rcases List.mem_append.1 hc' with hc' | hc'
        · exact with_left (hl a (hm q hq a ha') c' hc')
        · obtain rfl : c' = c := by simpa using hc'
          exact with_right ⟨v, by simp [Asn.of]⟩) (fun f hf a ha' r hr => ha f (.tail _ hf) a ha' r fun c hc => hr c (List.mem_append_left _ hc))
        ⟨_, hv, hρ.extended fun c' h => fresh c' (hsub c' h)⟩ ⟨g, hg, a, hag, H⟩
      exact ⟨e, .cons hp h5 h7⟩

theorem analytic_fail {h : Head} {i : Scan} {q P P0 : Plan} (hi : RSSim (meaning D w node) x w G node O i q) (hf : RSFail (meaning D w node) x w G F node O i q)
    {gs : List WinGroup} {ass : List (List Core.Expr)} {hs : List Hoist} {r : Rel}
    (hrun : ∀ {o}, FilledOuter O o → ∀ a ∈ (gs.flatMap WinGroup.flat).flatMap WinSpec.args, ERun (meaning D w node) x o (slots q.cols) a)
    (L : ∀ {o ρo}, Sees O o ρo → RLSim (meaning D w node) x o w G node ρo (slots q.cols) ((gs.flatMap WinGroup.flat).flatMap WinSpec.args) ass.flatten hs)
    (L' : ∀ {o ρo}, Sees O o ρo → RLFail (meaning D w node) x o w G F node ρo (slots q.cols) ((gs.flatMap WinGroup.flat).flatMap WinSpec.args) hs)
    (hl : ∀ {o ρo}, Sees O o ρo → Each (fun (f : WinSpec) es => es.length = f.args.length) (gs.flatMap WinGroup.flat) ass)
    (hw : winsConv D O (gs.flatMap WinGroup.flat) ass (slots q.cols ++ hs.map fun _ => none) (hoist hs q.cols.length q.rel) = .ok (cur, r))
    (h1 : pick cur h.cols r = .ok P0) (h2 : checked D O P0 = .ok P) : RSFail (meaning D w node) x w G F node O (.analytic h i gs) P := fun o ρo hO hr => by
  cases checked_ok h2
  have hv : Each (fun (f : WinSpec) es => TellsAt (meaning D w node) x o w ρo (Beside w G node ρo (slots q.cols) hs) f.args es) (gs.flatMap WinGroup.flat) ass :=
    tells_parts (hl hO) fun r ρ ⟨ρ0, ρ1, tail, e, h3, h4⟩ => by subst e; exact L hO ρ0 ρ1 r h3 h4 tail
  rcases wins_fail hO hw (fun c h => List.mem_append.2 (.inl h)) hv (picked_fails h1 hr) with hr | ⟨u, h3, H⟩
  · rcases broken_hoist hi hf hO hr with h | ⟨l, h4, h5, r, hr, ρ, h6, h7⟩
    · exact input_fails (.head _) h
    · obtain ⟨a, ha, h8⟩ := L' hO ρ h7
      obtain ⟨g, hg, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨e, h9⟩ := wins_late (cur₀ := slots q.cols) ⟨ρo, hO⟩ hw (fun c h => List.mem_append_left _ h) (fun r hr => (h5 r hr).nones)
        (fun f hf a ha r hr => hrun ⟨ρo, hO⟩ a (List.mem_flatMap.2 ⟨f, hf, ha⟩) r fun c hc => hr c (List.mem_append_left _ hc)) ⟨r, hr, h6⟩
        ⟨g, hg, a, ha, fun r hr => by obtain ⟨p, e, h9, h10⟩ := h8 r hr; exact ⟨e, apart_error h9 h10⟩⟩
      exact ⟨e, .analyticErr h4 h9⟩
  · obtain ⟨l, h4, v, h5, h6⟩ := hi.input hO h3
    obtain ⟨e, h7⟩ := H l v h5 h6
    exact ⟨e, .analyticErr h4 h7⟩

end Flowtract.GoogleSql.Tree
