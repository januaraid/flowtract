import Flowtract.GoogleSql.Tree.FailExpr

/-!
# Flowtract.GoogleSql.Tree.FailScan — an error of the tree for a scan whose plan fails

The way back of `Tree.RealScan` and `Tree.RealJoin` for a plan that stops without a result: if the tree permits an error whenever the
plan of an input stops, then so it does for the scan.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Err Res Value Table Each Rel OkOn Breaks Contract)

variable {D : Decls} {w : World} {G : Core.Reading} {F : String → Row → Prop} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots} {O : Outer}

/-! ## Expressions without a value -/

theorem breaks_one {es : List Core.Expr} {u : Table} (h : Breaks w ρo es u) : ∃ e ∈ es, Breaks w ρo [e] u := by
  obtain ⟨⟨os, ts, us, ho, hu, ht⟩, ρ, hρ, e, he, h⟩ := h
  suffices ∃ t, e.type? os ts = some t by
    obtain ⟨t, ht⟩ := this
    exact ⟨e, he, ⟨os, ts, _, ho, hu, Core.types_one ht⟩, ρ, hρ, e, .head _, h⟩
  clear h hu
  induction es generalizing us with
  | nil => cases he
  | cons a es ih =>
    simp only [Core.Expr.types?] at ht
    split at ht; rotate_left; · cases ht
    cases he with
    | head => exact ⟨_, ‹_›⟩
    | tail _ he => exact ih _ ‹_› he

theorem breaks_col {i : Nat} {u : Table} (h : Breaks w ρo [.col i] u) : False := h.columns fun _ he => .inl ⟨i, List.mem_singleton.1 he⟩

theorem breaks_cols {is : List Nat} {u : Table} (h : Breaks w ρo (is.map Core.Expr.col) u) : False :=
  h.columns fun _ he => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 he; exact .inl ⟨i, rfl⟩

/-- 意味: 木の行のどれかで、式のどれかにエラーが許されること。 -/
def RowErr (M : Meaning) (x : Ctx) (o : Asn) (as : List Expr) (l : List Asn) : Prop := ∃ r ∈ l, ∃ e, Exprs.Ev M x o r as (.error e)

theorem RowErr.one {a : Expr} {l : List Asn} : RowErr M x o [a] l → ∃ r ∈ l, ∃ e, Expr.Ev M x o r a (.error e)
  | ⟨r, hr, e, .err ha h⟩ => ⟨r, hr, e, by cases List.mem_singleton.1 ha; exact h⟩

/-- **An input that stops, or an expression without a value on one of its rows.** -/
theorem broken_input [M.Whole] {i : Scan} {q : Plan} {hs : List Hoist} {as : List Expr} {es : List Core.Expr} (hi : RSSim M x w G node O i q)
    (hf : RSFail M x w G F node O i q) (hO : Sees O o ρo) (L : RLSim M x o w G node ρo (slots q.cols) as es hs)
    (L' : RLFail M x o w G F node ρo (slots q.cols) as hs)
    (h : (hoist hs q.cols.length q.rel).Fails w G F node ρo ∨ ∃ u, (hoist hs q.cols.length q.rel).Runs w G node ρo u ∧
      ∃ ρ ∈ u, ∃ e ∈ es, (evalAt w.env ρo ρ e).ok = false) :
    (∃ e, Scan.Ev M x o i (.error e)) ∨ ∃ l, Scan.Ev M x o i (.ok l) ∧ RowErr M x o as l := by
  rcases h with h | ⟨u, h1, ρ, hρ, h2⟩
  · rcases hoist_fails hs _ _ (fun _ hu ρ hρ => hi.length hO hu ρ hρ) h with h | ⟨u, h1, ρ, hρ, h2⟩
    · exact .inl (hf o ρo hO h)
    · obtain ⟨l, t', h3, h4, h5, -⟩ := hi o ρo u hO h1
      obtain ⟨r, hr, h6⟩ := Each.of_mem h5 ρ ((perm_of_order h3).mem_iff.2 hρ)
      obtain ⟨a, ha, H⟩ := L' ρ h2
      obtain ⟨p, e, h7, h8⟩ := H r h6
      exact .inr ⟨l, h4, r, hr, e, .err ha (apart_error h7 h8)⟩
  · obtain ⟨l, h3, v, h4, h5⟩ := hi.input hO h1
    obtain ⟨r, hr, h6, -⟩ := Each.of_mem h5 ρ (h4.mem_iff.2 hρ)
    exact .inr ⟨l, h3, r, hr, L.errs h6 h2⟩

/-- An expression without operators below it, on the rows themselves. -/
def BadAt (M : Meaning) (x : Ctx) (o : Asn) (w : World) (ρo : Row) (cur : Slots) (a : Expr) (e : Core.Expr) : Prop :=
  ∀ ⦃r ρ⦄, Reads cur r ρ → (evalAt w.env ρo ρ e).ok = false → ∃ e, Expr.Ev M x o r a (.error e)

theorem RSim.bad {a : Expr} {e : Core.Expr} (h : RSim M x o w G node ρo cur a e []) : BadAt M x o w ρo cur a e := fun r ρ hr he => by
  obtain ⟨_, h0⟩ := h.one.errs ⟨ρ, ρ, [], by simp, rfl, hr⟩ ⟨e, .head _, he⟩
  cases h0 with
  | err ha h => cases List.mem_singleton.1 ha; exact ⟨_, h⟩

/-- What a converted column reference is. -/
theorem colExpr_col {c : Col} {k : Bool} {e : Core.Expr} (h : colExpr O cur c k = .ok e) : (∃ i, e = .col i) ∨ ∃ i, e = .outer i := by
  unfold colExpr at h
  split at h
  · split at h
    · split at h
      · cases h; exact .inr ⟨_, rfl⟩
      · cases h
    · cases h
  · simp only [bind_ok, Except.ok.injEq] at h
    obtain ⟨i, _, rfl⟩ := h; exact .inl ⟨i, rfl⟩

theorem order_cols {is : List OrderItem} {os : List (Core.Expr × Core.Dir)} (h : orderExprs O cur is = .ok os) :
    ∀ y ∈ os, (∃ i, y.1 = .col i) ∨ ∃ i, y.1 = .outer i := fun y hy => by
  obtain ⟨_, _, h, _⟩ := Each.of_mem (orderExprs_ok h) y hy
  exact colExpr_col h

/-! ## What a scan passes on -/

theorem select_fails {q q' : Rel} {is : List Nat} {n : Nat} (he : q' = if is = List.range n then q else .project (is.map .col) q)
    (h : q'.Fails w G F node ρo) : q.Fails w G F node ρo := by
  subst he
  split at h
  · exact h
  · rcases h with h | ⟨_, _, h⟩
    · exact h
    · exact (breaks_cols h).elim

theorem picked_fails {cols : List Col} {q : Rel} {P : Plan} (hp : pick cur cols q = .ok P) (h : P.rel.Fails w G F node ρo) : q.Fails w G F node ρo := by
  obtain ⟨-, is, _, h2⟩ := pick_ok hp
  exact select_fails h2 h

/-- An error of an input. -/
theorem input_fails {s i : Scan} (h : i ∈ s.inputs) : (∃ e, Scan.Ev M x o i (.error e)) → ∃ e, Scan.Ev M x o s (.error e)
  | ⟨e, he⟩ => ⟨e, .input h he⟩

section
variable {h : Head} {i : Scan} {q P P0 : Plan} (hi : RSSim M x w G node O i q) (hf : RSFail M x w G F node O i q)
include hf

theorem same_fail (h1 : pick (slots q.cols) h.cols q.rel = .ok P0) (h2 : checked D O P0 = .ok P) :
    RSFail M x w G F node O (.project h [] i) P := fun o ρo hO hr => by
  cases checked_ok h2; exact input_fails (.head _) (hf o ρo hO (picked_fails h1 hr))

theorem order_fail {is : List OrderItem} (h1 : pick (slots q.cols) h.cols q.rel = .ok P0) (h2 : checked D O P0 = .ok P) :
    RSFail M x w G F node O (.orderBy h i is) P := fun o ρo hO hr => by
  cases checked_ok h2; exact input_fails (.head _) (hf o ρo hO (picked_fails h1 hr))

theorem limit_fail {c off : Option Expr} {n : Core.Span} (h1 : pick (slots q.cols) h.cols (.limit [] n q.rel) = .ok P0)
    (h2 : checked D O P0 = .ok P) : RSFail M x w G F node O (.limit h i c off) P := fun o ρo hO hr => by
  cases checked_ok h2
  rcases picked_fails h1 hr with hr | ⟨_, _, _, _, _, _, he, _⟩
  · exact input_fails (.head _) (hf o ρo hO hr)
  · cases he

/-- LIMIT over ORDER BY: the items of the order are columns. -/
theorem top_fail {h' : Head} {is : List OrderItem} {os : List (Core.Expr × Core.Dir)} {c off : Option Expr} {n : Core.Span} {p : Plan}
    (ho : orderExprs O (slots q.cols) is = .ok os) (h0 : pick (slots q.cols) h'.cols (.limit os n q.rel) = .ok p)
    (h1 : pick (slots p.cols) h.cols p.rel = .ok P0) (h2 : checked D O P0 = .ok P) :
    RSFail M x w G F node O (.limit h (.orderBy h' i is) c off) P := fun o ρo hO hr => by
  cases checked_ok h2
  rcases picked_fails h0 (picked_fails h1 hr) with hr | ⟨_, _, hb⟩
  · exact input_fails (.head _) (input_fails (.head _) (hf o ρo hO hr))
  · refine (hb.columns fun e he => ?_).elim
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    exact (order_cols ho y hy).imp_right .inl

include hi

theorem filter_fail [M.Whole] {p : Expr} {e : Core.Expr} {hs : List Hoist} (hp : ∀ {o ρo}, Sees O o ρo → RSim M x o w G node ρo (slots q.cols) p e hs)
    (hp' : ∀ {o ρo}, Sees O o ρo → RFail M x o w G F node ρo (slots q.cols) p hs)
    (h1 : pick (slots q.cols ++ hs.map fun _ => none) h.cols (.filter e (hoist hs q.cols.length q.rel)) = .ok P0) (h2 : checked D O P0 = .ok P) :
    RSFail M x w G F node O (.filter h i p) P := fun o ρo hO hr => by
  cases checked_ok h2
  rcases broken_input hi hf hO (hp hO).one (hp' hO).one ((picked_fails h1 hr).imp id fun ⟨u, h3, _, h4⟩ => ⟨u, h3, h4⟩) with h | ⟨l, h3, h4⟩
  · exact input_fails (.head _) h
  · obtain ⟨r, hr, e, h5⟩ := h4.one
    exact ⟨e, .filterErr h3 (.err hr h5)⟩

theorem project_fail [M.Whole] {cs : List (Col × Expr)} {es out : List Core.Expr} {hs : List Hoist}
    (L : ∀ {o ρo}, Sees O o ρo → RLSim M x o w G node ρo (slots q.cols) (cs.map (·.2)) es hs)
    (L' : ∀ {o ρo}, Sees O o ρo → RLFail M x o w G F node ρo (slots q.cols) (cs.map (·.2)) hs)
    (ho : h.cols.mapM (outExpr (slots q.cols) (cs.map (·.1)) es) = .ok out)
    (h2 : checked D O ⟨.project out (hoist hs q.cols.length q.rel), h.cols⟩ = .ok P) :
    RSFail M x w G F node O (.project h cs i) P := fun o ρo hO hr => by
  cases checked_ok h2
  rcases broken_input hi hf hO (L hO) (L' hO) (hr.imp id fun ⟨u, h3, hb⟩ => ⟨u, h3, by
      obtain ⟨e, he, hb⟩ := breaks_one hb
      obtain ⟨c, _, h4⟩ := Each.of_mem (mapM_ok ho) e he
      rcases outExpr_ok h4 with ⟨j, _, h5⟩ | ⟨_, h5⟩
      · obtain ⟨_, ρ, hρ, e', he', h6⟩ := hb
        cases List.mem_singleton.1 he'
        exact ⟨ρ, hρ, e, List.mem_of_getElem? h5, h6⟩
      · obtain ⟨j, _, rfl⟩ := h5
        exact (breaks_col hb).elim⟩) with h | ⟨l, h3, r, hr, e, h4⟩
  · exact input_fails (.head _) h
  · exact ⟨e, .projectErr h3 (.err hr h4)⟩
end

end Flowtract.GoogleSql.Tree
