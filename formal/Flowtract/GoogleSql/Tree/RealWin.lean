import Flowtract.GoogleSql.Tree.RealAgg

/-!
# Flowtract.GoogleSql.Tree.RealWin — window functions on the way back

The plan computes the functions of a scan one above the other. A success of the last one contains a
success of every one below, with the order each of them has used. The tree follows from below.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Err Res Value Table Each Rel OkOn AggFn AggCall WinFn Shuffle)

variable {D : Decls} {w : World} {G : Core.Reading} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots} {O : Outer}

/-! ## The arguments, function by function -/

theorem operands_split {r : Asn} : ∀ {as bs : List Expr} {us vs : List Res}, us.length = as.length → Operands.Ev M x o r (as ++ bs) (us ++ vs) →
    Operands.Ev M x o r as us ∧ Operands.Ev M x o r bs vs
  | [], _, [], _, _, h => ⟨.nil, h⟩
  | _ :: _, _, _ :: _, _, hl, .cons h h' => by
    obtain ⟨h1, h2⟩ := operands_split (by simpa using hl) h'
    exact ⟨.cons h h1, h2⟩

theorem vals_parts {R : Asn → Row → Prop} : ∀ {ws : List WinSpec} {ass : List (List Core.Expr)}, Each (fun (f : WinSpec) es => es.length = f.args.length) ws ass →
    (∀ r ρ, R r ρ → ∃ rs, Each (fun e r' => Tells (evalAt w.env ρo ρ e) r') ass.flatten rs ∧ Operands.Ev M x o r (ws.flatMap WinSpec.args) rs) →
    Each (fun (f : WinSpec) es => ValsAt M x o w ρo R f.args es) ws ass
  | [], [], _, _ => trivial
  | f :: ws, es :: ass, hl, h => by
    have key : ∀ r ρ, R r ρ → ∃ us vs, (Each (fun e r' => Tells (evalAt w.env ρo ρ e) r') es us ∧ Operands.Ev M x o r f.args us) ∧
        Each (fun e r' => Tells (evalAt w.env ρo ρ e) r') ass.flatten vs ∧ Operands.Ev M x o r (ws.flatMap WinSpec.args) vs := fun r ρ hr => by
      obtain ⟨rs, h1, h2⟩ := h r ρ hr
      obtain ⟨us, vs, rfl, h3, h4⟩ := Each.split (l := es) h1
      obtain ⟨h5, h6⟩ := operands_split (by rw [← Each.length h3]; exact hl.1) h2
      exact ⟨us, vs, ⟨h3, h5⟩, h4, h6⟩
    refine ⟨fun r ρ hr hok => ?_, vals_parts hl.2 fun r ρ hr => ?_⟩
    · obtain ⟨us, _, ⟨h1, h2⟩, _⟩ := key r ρ hr
      rw [tells_vals h1 hok] at h2; exact operands_vals h2
    · obtain ⟨_, vs, _, h1⟩ := key r ρ hr; exact ⟨vs, h1⟩

/-! ## One function on one partition -/

theorem winCall_none {f : Fn} {t : Ty} {d : Bool} {es : List Core.Expr} {c : WinFn × List Core.Expr} (h : winCall D f t d none es = .ok c) : d = false := by
  unfold winCall at h
  simp only at h
  split at h
  · simp at h
  · rename_i h'; simpa using fun e => h' (.inl e)

theorem winArgs_row {f : Fn} {t : Ty} {d : Bool} {fr : Option (String × Bound × Bound)} {es args : List Core.Expr} {fn : WinFn}
    (h : winCall D f t d fr es = .ok (fn, args)) {ρ : Row} (hf : OkRow w ρo ρ args) : OkRow w ρo ρ es := by
  rcases winCall_ok h with ⟨_, rfl, _⟩ | ⟨_, _, a, h1, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
  · exact hf
  · exact aggArgs_row h1 hf
  · exact hf

theorem winFn_real {f : Fn} {t : Ty} {as : List Expr} {d : Bool} {n : String} {fr : Option (String × Bound × Bound)} {es args : List Core.Expr} {fn : WinFn}
    (h : winCall D f t d fr es = .ok (fn, args)) (hn : defaultNulls n = true) {R : Asn → Row → Prop} (hv : ValsAt (meaning D w node) x o w ρo R as es)
    {is : List OrderItem} {part : List Asn} {p : List Row} (hr : Each R part p) (hok : ∀ ρ ∈ p, OkRow w ρo ρ args) {vs : List Value}
    (hf : fn.Runs w node (argsOn w ρo args p) vs) : Win.Ev (meaning D w node) x o is (.mk f t as d n fr) part (.ok vs) := by
  have hl := Each.length hr
  have ha := argRows_real hv hr fun ρ hρ => winArgs_row h (hok ρ hρ)
  obtain ⟨s, sh, hs, h1, rfl⟩ := hf
  have hal : ∀ es, (argsOn w ρo es p).length = p.length := fun _ => List.length_map _
  rcases winCall_ok h with ⟨rfl, rfl, hfn⟩ | ⟨u, rfl, a, hc, rfl, rfl⟩ | ⟨rfl, ho, rfl, hk, rfl, rfl⟩
  · obtain rfl := winCall_none h
    refine .whole ha ⟨s, sh, fn, hs, ?_, .inr ⟨h1, rfl⟩⟩
    rcases hfn with ⟨k, hk, rfl⟩ | ⟨hk, op, ho, rfl⟩
    · simp only [hk]
    · simp only [hk]; exact ⟨op, ho, rfl⟩
  · refine .frame (so := ("UNBOUNDED_PRECEDING", none)) (eo := ("UNBOUNDED_FOLLOWING", none)) ha rfl rfl (by simp [hal, hl]) (fun _ v hv v' hv' => ?_) fun i v hi => ?_
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hv
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hv'
      rfl
    · obtain ⟨i', hi', rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hi)
      have hrun : a.fn.Runs w node (argsOn w ρo a.args p) (AggFn.run w s sh (argsOn w ρo a.args p) a.fn).val := ⟨s, sh, hs, h1 i' (List.mem_range.1 hi'), rfl⟩
      obtain ⟨used, h2, h3⟩ := aggValue_real_by hn hc hok hrun
      refine ⟨List.range p.length, used, List.pairwise_lt_range, fun j => ?_, ?_, h3⟩
      · rw [List.mem_range, ← hl]; simp [frameRows, frameRows.low, frameRows.high]
      · rw [read_first (by simp), List.take_of_length_le (by simp)]; exact h2
  · refine .frame (so := ("UNBOUNDED_PRECEDING", none)) (eo := ("CURRENT_ROW", none)) ha rfl rfl (by simp [hal, hl]) (fun hw => ?_) fun i v hi => ?_
    · have := congrArg Prod.fst hw.2; simp at this
    · have hi' : i < p.length := by have := (List.getElem?_eq_some_iff.1 hi).1; simpa using this
      have hv' : v = (Core.sumDen (Core.firstCol ((argsOn w ρo args p).take (i + 1)))).val := by
        have : (Core.sumDen (Core.firstCol ((argsOn w ρo args p).take (i + 1)))).val = v := by simpa [hi', WinFn.run] using hi
        exact this.symm
      refine ⟨List.range (i + 1), _, List.pairwise_lt_range, fun j => ?_, by rw [read_first (by rw [hal]; omega)]; exact ⟨_, .refl _, rfl⟩, s, sh, hs, ?_⟩
      · rw [List.mem_range, hl]; simp [frameRows, frameRows.low, frameRows.high]; omega
      · simp only [hk]
        refine ⟨.sum, ho, .inr ?_⟩
        rw [readBy_same hn]; exact ⟨h1 i (by rw [hal]; exact hi'), congrArg Except.ok hv'⟩

/-! ## The partitions -/

theorem parts_real {S S' : Asn → Row → Prop} {is : List OrderItem} {c : Col} {f : Win} (hS : ∀ r ρ v, S r ρ → S' (r.with (.of [c.id] [v])) (ρ ++ [v])) :
    ∀ {lps : List (List Asn)} {ps : List (List Row)} {vss : List (List Value)}, Each (Each S) lps ps →
      Each (fun pt vs => Win.Ev M x o is f pt (.ok vs)) lps vss →
      ∃ l, Parts.Ev M x o is (c, f) lps (.ok l) ∧ Each S' l (List.zipWith (fun p vs => List.zipWith (fun r v => r ++ [v]) p vs) ps vss).flatten
  | [], [], [], _, _ => ⟨[], .nil, trivial⟩
  | pt :: _, p :: _, vs :: _, h, h' => by
    obtain ⟨l, h1, h2⟩ := parts_real hS h.2 h'.2
    refine ⟨_, .cons h'.1 h1, ?_⟩
    rw [List.zipWith_cons_cons, List.flatten_cons]
    refine Each.append ?_ h2
    have := h.1
    clear h h' h1 h2
    induction pt generalizing p vs with
    | nil => cases p with | nil => exact trivial | cons => exact this.elim
    | cons r pt ih =>
      match p, this, vs with
      | _ :: _, _, [] => exact trivial
      | ρ :: p, h, v :: vs => exact ⟨hS _ _ _ h.1, ih _ _ h.2⟩

/-- 意味: 木の行と計画の行の対応。初めの列 `cur₀` と演算 `hs` の値の後ろに、窓関数の列が加わっていく。 -/
def WinRow (w : World) (G : Core.Reading) (node : String) (ρo : Row) (cur₀ : Slots) (hs : List Hoist) (cur : Slots) (r : Asn) (ρ : Row) : Prop :=
  Beside w G node ρo cur₀ hs r ρ ∧ Reads cur r ρ

theorem WinRow.next {cur₀ : Slots} {hs : List Hoist} {c : Col} (hsub : ∀ c, some c ∈ cur₀ → some c ∈ cur) (hc : ∀ c', some c' ∈ cur → c'.id ≠ c.id)
    {r : Asn} {ρ : Row} (v : Value) (h : WinRow w G node ρo cur₀ hs cur r ρ) :
    WinRow w G node ρo cur₀ hs (cur ++ [some c]) (r.with (.of [c.id] [v])) (ρ ++ [v]) := by
  obtain ⟨⟨ρ0, ρ1, tail, rfl, h1, h2⟩, h3⟩ := h
  refine ⟨⟨ρ0, ρ1, tail ++ [v], by simp, h1, Reads.extended h2 fun c' h => hc c' (hsub c' h)⟩, ?_⟩
  exact Reads.with h3 (reads_of (cols := [c]) (vs := [v]) (by simp) rfl) fun c' hm => of_none fun e => hc c' hm (List.mem_singleton.1 e)

theorem wins_real {cur₀ : Slots} {hs : List Hoist} (hO : Sees O o ρo) : ∀ {ws : List WinSpec} {ass : List (List Core.Expr)} {cur cur' : Slots} {q q' : Rel} {t : Table},
    winsConv D O ws ass cur q = .ok (cur', q') → (∀ c, some c ∈ cur₀ → some c ∈ cur) →
    Each (fun (f : WinSpec) es => ValsAt (meaning D w node) x o w ρo (Beside w G node ρo cur₀ hs) f.args es) ws ass → q'.Runs w G node ρo t →
    ∃ u, q.Runs w G node ρo u ∧ ∀ {l v}, v.Perm u → Each (WinRow w G node ρo cur₀ hs cur) l v →
      ∃ k t', t'.Perm t ∧ Wins.Ev (meaning D w node) x o ws l (.ok k) ∧ Rows cur' k t'
  | [], [], _, _, _, _, t, h, _, _, hr => by
    cases h; exact ⟨t, hr, fun hp he => ⟨_, _, hp, .nil, Each.mono (fun _ _ h => h.2) he⟩⟩
  | [], _ :: _, _, _, _, _, _, h, _, _, _ => by simp [winsConv, bad] at h
  | (_, _, _, .mk ..) :: _, [], _, _, _, _, _, h, _, _, _ => by simp [winsConv, bad] at h
  | (p, is, c, .mk f ty as d n fr) :: ws, es :: ass, cur, cur', q, q', t, h, hsub, hv, hr => by
    simp only [winsConv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨part, h1, order, h2, hn, ⟨fn, args⟩, h3, h4, h⟩ := h
    have fresh : ∀ c', some c' ∈ cur → c'.id ≠ c.id := fun c' hm e => h4 (by rw [List.any_eq_true]; exact ⟨_, hm, by simpa using e⟩)
    obtain ⟨u1, ⟨u, h5, h6, out, h7, h8⟩, H⟩ := wins_real hO h (fun c h => List.mem_append.2 (.inl (hsub c h))) hv.2 hr
    refine ⟨u, h5, fun {l v} hp he => ?_⟩
    let key (ρ : Row) := Core.rowOf (Core.exprsOf w.env ρo.full part) ρ
    -- the partitions of the plan, each in its order, and the answers on them
    obtain ⟨ps, vss, rfl, h9⟩ : ∃ (ps : List (List Row)) (vss : List (List Value)), out = List.zipWith (fun p vs => List.zipWith (fun r v => r ++ [v]) p vs) ps vss ∧
        Each (fun (g : Row × List Row) (y : List Row × List Value) => y.1.Perm g.2 ∧
          y.1.Pairwise (fun a b => Core.keysLe (order.map (·.2)) (Core.rowOf (Core.exprsOf w.env ρo.full (order.map (·.1))) a)
            (Core.rowOf (Core.exprsOf w.env ρo.full (order.map (·.1))) b) = true) ∧ fn.Runs w node (argsOn w ρo args y.1) y.2)
          (Core.Den.groups key u) (ps.zip vss) ∧ ps.length = vss.length := by
      clear H h8
      generalize Core.Den.groups key u = gs at h7
      induction gs generalizing out with
      | nil => cases out with | nil => exact ⟨[], [], rfl, trivial, rfl⟩ | cons => exact h7.elim
      | cons g gs ih =>
        match out, h7 with
        | rs :: out, h7 =>
          obtain ⟨p, vs, h9, h10, h11, rfl⟩ := h7.1
          obtain ⟨ps, vss, rfl, h12, h13⟩ := ih out h7.2
          exact ⟨p :: ps, vs :: vss, rfl, ⟨⟨h9, h10, h11⟩, h12⟩, by simp [h13]⟩
    obtain ⟨h9, hlen⟩ := h9
    have hps : Each (fun (g : Row × List Row) p => p.Perm g.2 ∧ p.Pairwise (fun a b => Core.keysLe (order.map (·.2)) (Core.rowOf (Core.exprsOf w.env ρo.full (order.map (·.1))) a)
            (Core.rowOf (Core.exprsOf w.env ρo.full (order.map (·.1))) b) = true)) (Core.Den.groups key u) ps := by
      rw [← List.map_fst_zip (l₁ := ps) (l₂ := vss) (Nat.le_of_eq hlen)]
      exact Each.map_right.1 (Each.mono (fun _ _ h => ⟨h.1, h.2.1⟩) h9)
    have hvs : Each (fun p vs => fn.Runs w node (argsOn w ρo args p) vs) ps vss := by
      clear hps h8 h7
      generalize Core.Den.groups key u = gs at h9
      induction ps generalizing vss gs with
      | nil => cases vss with | nil => exact trivial | cons => simp at hlen
      | cons p ps ih =>
        match vss, gs, h9, hlen with
        | vs :: vss, g :: gs, h9, hlen => exact ⟨h9.1.2.2, ih vss (by simpa using hlen) gs h9.2⟩
    have hflat : ps.flatten.Perm u := by
      refine .trans ?_ (Core.Den.groups_perm (key := key) (rows := u))
      clear hvs h9 hlen h8 h7
      generalize Core.Den.groups key u = gs at hps
      induction gs generalizing ps with
      | nil => cases ps with | nil => exact .refl _ | cons => exact hps.elim
      | cons g gs ih => match ps, hps with | p :: ps, hps => exact hps.1.1.append (ih ps hps.2)
    -- the same partitions in the tree
    obtain ⟨l', h10, h11⟩ := perm_back he (hp.trans hflat.symm)
    obtain ⟨lps, rfl, h12⟩ := Each.unflatten (Each.flip h11)
    replace h12 : Each (Each (WinRow w G node ρo cur₀ hs cur)) lps ps := Each.mono (fun _ _ h => Each.flip h) (Each.flip h12)
    have hkey : ∀ {a b : Asn} {ρa ρb : Row}, WinRow w G node ρo cur₀ hs cur a ρa → WinRow w G node ρo cur₀ hs cur b ρb →
        (((p.map fun c => if c.2 then o c.1.id else a c.1.id) = p.map fun c => if c.2 then o c.1.id else b c.1.id) ↔ key ρa = key ρb) := fun ha hb => by
      rw [partKey (w := w) (mapM_ok h1) hO ha.2, partKey (w := w) (mapM_ok h1) hO hb.2]
      exact List.map_inj_right fun _ _ h => Option.some.inj h
    have hgk : ∀ {g : Row × List Row} {p : List Row}, g ∈ Core.Den.groups key u → p.Perm g.2 → (∃ ρ, ρ ∈ p) ∧ ∀ ρ ∈ p, key ρ = g.1 ∧ ρ ∈ u := fun {g p} hg hp => by
      obtain ⟨⟨ρ, h13, h14⟩, h15⟩ := Core.Den.mem_groups hg
      exact ⟨⟨ρ, hp.mem_iff.2 (by rw [h15]; exact Core.Den.mem_groupOf.2 ⟨h13, h14⟩)⟩, fun ρ hρ => by
        have := hp.mem_iff.1 hρ; rw [h15] at this; exact (Core.Den.mem_groupOf.1 this).symm⟩
    have hpart : Partitioned o p is l lps := by
      refine ⟨h10, fun pt hpt => ?_, ?_⟩
      · obtain ⟨pp, hpp, h13⟩ := Each.of_mem (Each.flip h12) pt hpt
        obtain ⟨g, hg, h14, h15⟩ := Each.of_mem hps pp hpp
        obtain ⟨⟨ρ, h16⟩, h17⟩ := hgk hg h14
        refine ⟨fun e => ?_, fun a ha b hb => ?_, .refl _, ?_⟩
        · subst e; cases pp with | nil => cases h16 | cons => exact h13.elim
        · obtain ⟨ρa, h18, h19⟩ := Each.of_mem (Each.flip h13) a ha
          obtain ⟨ρb, h20, h21⟩ := Each.of_mem (Each.flip h13) b hb
          exact (hkey h19 h21).2 ((h17 _ h18).1.trans (h17 _ h20).1.symm)
        · exact Each.pairwise (fun ρa a ρb b ha hb hk hbf => by
            rw [(before_keys (w := w) (orderExprs_ok h2) hO ha.2 hb.2).1 hbf] at hk; cases hk) (Each.flip h13) h15
      · have hd : (Core.Den.groups key u).Pairwise fun g g' => g.1 ≠ g'.1 := by
          unfold Core.Den.groups; exact List.pairwise_map.2 (Core.Den.keysOf_nodup (key := key) (rows := u))
        have h13 : Each (fun (g : Row × List Row) (pt : List Asn) => ∀ a ∈ pt, ∃ ρ, WinRow w G node ρo cur₀ hs cur a ρ ∧ key ρ = g.1) (Core.Den.groups key u) lps := by
          refine Each.mono ?_ (Each.comp (Each.with_mem_left hps) (Each.flip h12))
          rintro g pt ⟨pp, ⟨⟨h14, _⟩, hg⟩, h15⟩ a ha
          obtain ⟨ρ, h16, h17⟩ := Each.of_mem (Each.flip h15) a ha
          exact ⟨ρ, h17, ((hgk hg h14).2 ρ h16).1⟩
        refine Each.pairwise (fun g pt g' pt' h h' hne a ha b hb e => ?_) h13 hd
        obtain ⟨ρa, h14, h15⟩ := h a ha
        obtain ⟨ρb, h16, h17⟩ := h' b hb
        exact hne (h15.symm.trans (((hkey h14 h16).1 e).trans h17))
    have hwin : Each (fun pt vs => Win.Ev (meaning D w node) x o is (.mk f ty as d n fr) pt (.ok vs)) lps vss := by
      refine Each.mono ?_ (Each.comp (Each.with_mem h12) hvs)
      rintro pt vs ⟨pp, ⟨h13, hpp⟩, h14⟩
      refine winFn_real h3 (by simpa using hn) (fun r ρ (h : WinRow w G node ρo cur₀ hs cur r ρ) => hv.1 h.1) h13 (fun ρ hρ e he => ?_) h14
      exact h6 ρ (hflat.mem_iff.1 (List.mem_flatten.2 ⟨pp, hpp, hρ⟩)) e (List.mem_append.2 (.inr he))
    obtain ⟨l1, h13, h14⟩ := parts_real (c := c) (fun r ρ v h => WinRow.next hsub fresh v h) h12 hwin
    obtain ⟨k, t', h15, h16, h17⟩ := H h8 h14
    exact ⟨k, t', h15, .cons hpart h13 h16, h17⟩

theorem analytic_real {h : Head} {i : Scan} {q P P0 : Plan} (hi : RSSim (meaning D w node) x w G node O i q) {gs : List WinGroup} {ass : List (List Core.Expr)}
    {hs : List Hoist} {r : Rel}
    (L : ∀ {o ρo}, Sees O o ρo → RLSim (meaning D w node) x o w G node ρo (slots q.cols) ((gs.flatMap WinGroup.flat).flatMap WinSpec.args) ass.flatten hs)
    (hl : ∀ {o ρo}, Sees O o ρo → Each (fun (f : WinSpec) es => es.length = f.args.length) (gs.flatMap WinGroup.flat) ass)
    (hw : winsConv D O (gs.flatMap WinGroup.flat) ass (slots q.cols ++ hs.map fun _ => none) (hoist hs q.cols.length q.rel) = .ok (cur, r))
    (h1 : pick cur h.cols r = .ok P0) (h2 : checked D O P0 = .ok P) : RSSim (meaning D w node) x w G node O (.analytic h i gs) P :=
  picked_real rfl h1 h2 fun {o ρo t} hO hr => by
    have hv : Each (fun (f : WinSpec) es => ValsAt (meaning D w node) x o w ρo (Beside w G node ρo (slots q.cols) hs) f.args es) (gs.flatMap WinGroup.flat) ass :=
      vals_parts (hl hO) fun r ρ ⟨ρ0, ρ1, tail, e, h3, h4⟩ => by subst e; exact L hO ρ0 ρ1 r h3 h4 tail
    obtain ⟨u, h3, H⟩ := wins_real hO hw (fun c h => List.mem_append.2 (.inl h)) hv hr
    obtain ⟨l, h4, v, h5, h6⟩ := hi.input hO h3
    obtain ⟨k, t', h7, h8, h9⟩ := H h5 h6
    exact ⟨k, t', h7, h9, fun l' hd => .analytic h4 h8 hd⟩

end Flowtract.GoogleSql.Tree
