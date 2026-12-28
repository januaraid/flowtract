import Flowtract.GoogleSql.Tree.FailScan

/-!
# Flowtract.GoogleSql.Tree.FailJoin — joins, unions, arrays, WITH, tables and table functions whose plan fails
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Err Res Value Table Each Rel OkOn Breaks Contract)

variable {D : Decls} {w : World} {G : Core.Reading} {F : String → Row → Prop} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots} {O : Outer}

/-! ## Joins -/

theorem mem_pairs {a b : Table} {ρ : Row} : ρ ∈ Core.Den.pairs a b → ∃ ρa ∈ a, ∃ ρb ∈ b, ρa ++ ρb = ρ := fun h => by
  obtain ⟨ρa, ha, h⟩ := List.mem_flatMap.1 h
  exact ⟨ρa, ha, List.mem_map.1 h⟩

/-- A condition without operators below it, on the rows themselves. -/
def OnBad (M : Meaning) (x : Ctx) (o : Asn) (w : World) (ρo : Row) (cur : Slots) (on : Option Expr) (e : Core.Expr) : Prop :=
  on = none ∧ e = .lit .bool (Value.bool true) ∨ ∃ p, on = some p ∧ BadAt M x o w ρo cur p e

theorem OnBad.err {on : Option Expr} {e : Core.Expr} (h : OnBad M x o w ρo cur on e) {r : Asn} {ρ : Row} (hr : Reads cur r ρ)
    (he : (evalAt w.env ρo ρ e).ok = false) : ∃ p, on = some p ∧ ∃ e, Expr.Ev M x o r p (.error e) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨p, rfl, h⟩
  · simp [evalAt, Core.Expr.eval, Core.EDen.pure] at he
  · exact ⟨p, rfl, h hr he⟩

theorem pairs_fail {on : Option Expr} {c : Core.Expr} (hon : OnBad M x o w ρo cur on c) {a b : Asn} {ρ : Row} (hr : Reads cur (a.with b) ρ)
    (he : (evalAt w.env ρo ρ c).ok = false) {ls rs : List Asn} (ha : a ∈ ls) (hb : b ∈ rs) (k : Bool) (n : Asn) :
    ∃ e, Pairs.Ev M x o on k n ls rs (.error e) := by
  obtain ⟨p, rfl, e, h⟩ := hon.err hr he
  exact ⟨e, .err ha (.err hb h)⟩

section
variable {h : Head} {l r : Scan} {p q P P0 : Plan} {on : Option Expr} {u : Bool} {c : Core.Expr}
  (hl : RSSim M x w G node O l p) (hr : RSSim M x w G node O r q) (hl' : RSFail M x w G F node O l p) (hr' : RSFail M x w G F node O r q)
  (cl : p.cols = l.head.cols) (cr : q.cols = r.head.cols)
include hl hr hl' hr' cl cr

theorem join_fail {k : String} {jk : Core.JoinKind} (hd : separateIds p.cols q.cols = true)
    (hon : ∀ {o ρo}, Sees O o ρo → OnBad M x o w ρo (slots (p.cols ++ q.cols)) on c)
    (h1 : pick (slots (p.cols ++ q.cols)) h.cols (.join jk p.cols.length q.cols.length c p.rel q.rel) = .ok P0) (h2 : checked D O P0 = .ok P) :
    RSFail M x w G F node O (.join h k l r on u) P := fun o ρo hO hv => by
  cases checked_ok h2
  rcases picked_fails h1 hv with hv | hv | ⟨a, b, h3, h4, _, ρ, hρ, e, he, h5⟩
  · exact input_fails (.head _) (hl' o ρo hO hv)
  · exact input_fails (.tail _ (.head _)) (hr' o ρo hO hv)
  · cases List.mem_singleton.1 he
    obtain ⟨ρa, ha, ρb, hb, rfl⟩ := mem_pairs hρ
    obtain ⟨ls, ta, h7, h8, h9⟩ := hl.rows hO h3
    obtain ⟨rs, tb, h10, h11, h12⟩ := hr.rows hO h4
    obtain ⟨a', ha', h13⟩ := Each.of_mem h9 ρa ((perm_of_order h7).mem_iff.2 ha)
    obtain ⟨b', hb', h14⟩ := Each.of_mem h12 ρb ((perm_of_order h10).mem_iff.2 hb)
    obtain ⟨e, h15⟩ := pairs_fail (hon hO) (reads_both (separate_ids.1 hd) (cl ▸ h13) (cr ▸ h14)) h5 ha' hb' (decide (k = "LEFT" ∨ k = "FULL")) (nullRow r.head)
    exact ⟨e, .joinErr h8 h11 h15⟩

theorem join_right_fail (hd : separateIds q.cols p.cols = true) (hon : ∀ {o ρo}, Sees O o ρo → OnBad M x o w ρo (slots (q.cols ++ p.cols)) on c)
    (h1 : pick (slots (q.cols ++ p.cols)) h.cols (.join .left q.cols.length p.cols.length c q.rel p.rel) = .ok P0) (h2 : checked D O P0 = .ok P) :
    RSFail M x w G F node O (.join h "RIGHT" l r on u) P := fun o ρo hO hv => by
  cases checked_ok h2
  rcases picked_fails h1 hv with hv | hv | ⟨b, a, h4, h3, _, ρ, hρ, e, he, h5⟩
  · exact input_fails (.tail _ (.head _)) (hr' o ρo hO hv)
  · exact input_fails (.head _) (hl' o ρo hO hv)
  · cases List.mem_singleton.1 he
    obtain ⟨ρb, hb, ρa, ha, rfl⟩ := mem_pairs hρ
    obtain ⟨ls, ta, h7, h8, h9⟩ := hl.rows hO h3
    obtain ⟨rs, tb, h10, h11, h12⟩ := hr.rows hO h4
    obtain ⟨a', ha', h13⟩ := Each.of_mem h9 ρa ((perm_of_order h7).mem_iff.2 ha)
    obtain ⟨b', hb', h14⟩ := Each.of_mem h12 ρb ((perm_of_order h10).mem_iff.2 hb)
    obtain ⟨e, h15⟩ := pairs_fail (hon hO) (reads_swapped (separate_ids.1 hd) (cl ▸ h13) (cr ▸ h14)) h5 ha' hb' (decide ("RIGHT" = "LEFT" ∨ "RIGHT" = "FULL")) (nullRow r.head)
    exact ⟨e, .joinErr h8 h11 h15⟩
end

/-! ## Unions -/

/-- 意味: 集合演算の入力のどれかの計画が止まれば、入力の並びにエラーが許されること。 -/
def IFail (M : Meaning) (x : Ctx) (w : World) (G : Core.Reading) (F : String → Row → Prop) (node : String) (O : Outer) (is : List (Scan × List Col)) (qs : List Rel) : Prop :=
  ∀ o ρo, Sees O o ρo → (∃ q ∈ qs, q.Fails w G F node ρo) → ∃ i ∈ is, ∃ e, Scan.Ev M x o i.1 (.error e)

theorem ifail_nil : IFail M x w G F node O [] [] := fun _ _ _ ⟨_, h, _⟩ => by cases h

theorem ifail_cons {s : Scan} {cs : List Col} {is : List (Scan × List Col)} {q : Plan} {qs : List Rel} {ps : List Nat} (hq : RSFail M x w G F node O s q)
    (h : IFail M x w G F node O is qs) :
    IFail M x w G F node O ((s, cs) :: is) ((if ps = List.range q.cols.length then q.rel else Rel.project (ps.map .col) q.rel) :: qs) := fun o ρo hO ⟨r, hr, hf⟩ => by
  rcases List.mem_cons.1 hr with rfl | hr
  · exact ⟨_, .head _, hq o ρo hO (select_fails rfl hf)⟩
  · obtain ⟨i, hi, h⟩ := h o ρo hO ⟨r, hr, hf⟩; exact ⟨i, .tail _ hi, h⟩

theorem unionAll_fails : ∀ {qs : List Rel} {q : Rel}, unionAll qs = .ok q → q.Fails w G F node ρo → ∃ r ∈ qs, r.Fails w G F node ρo
  | [], _, h, _ => by simp [unionAll] at h
  | [q], _, h, hr => by cases h; exact ⟨q, .head _, hr⟩
  | q :: q' :: qs, _, h, hr => by
    simp only [unionAll, bind_ok, Except.ok.injEq] at h
    obtain ⟨q2, h1, rfl⟩ := h
    rcases hr with hr | hr
    · exact ⟨q, .head _, hr⟩
    · obtain ⟨r, h2, h3⟩ := unionAll_fails h1 hr; exact ⟨r, .tail _ h2, h3⟩

theorem union_fail {h : Head} {kind : String} {is : List (Scan × List Col)} {qs : List Rel} {q r : Rel} {P : Plan} (hi : IFail M x w G F node O is qs)
    (hq : unionAll qs = .ok q) (hk : r = q ∨ r = .distinct q) (h2 : checked D O ⟨r, h.cols⟩ = .ok P) : RSFail M x w G F node O (.setOp h kind is) P := fun o ρo hO hr => by
  cases checked_ok h2
  have hr : q.Fails w G F node ρo := by rcases hk with rfl | rfl <;> exact hr
  obtain ⟨⟨s, cs⟩, h3, e, h4⟩ := hi o ρo hO (unionAll_fails hq hr)
  exact ⟨e, .unionErr (.err h3 h4)⟩

/-! ## UNNEST -/

def InputFail (M : Meaning) (x : Ctx) (w : World) (G : Core.Reading) (F : String → Row → Prop) (node : String) (O : Outer) : Option Scan → Plan → Prop
  | none, q => q = ⟨.values [] [[]], []⟩
  | some i, q => RSFail M x w G F node O i q

/-- UNNEST without an input reads one row without columns, like the scan of a single row. -/
theorem input_or {i : Option Scan} {q : Plan} (hi : InputReal M x w G node O i q) (hf : InputFail M x w G F node O i q) :
    ∃ s, RSSim M x w G node O s q ∧ RSFail M x w G F node O s q ∧ (∀ o e, Scan.Ev M x o s (.error e) → ∃ i', i = some i' ∧ s = i') ∧
      ∀ o l, Scan.Ev M x o s (.ok l) → InputOf.Ev M x o i (.ok l) := by
  cases i with
  | some i => exact ⟨i, hi, hf, fun _ _ _ => ⟨i, rfl, rfl⟩, fun _ _ h => .some h⟩
  | none =>
    cases hi
    refine ⟨.singleRow { all := [], ordered := false }, fun o ρo t hO hr => ?_, fun _ _ _ h => h.elim, fun _ _ h => ?_, fun _ _ h => ?_⟩
    · have hr : ([[]] : Table).Perm t := hr
      cases List.singleton_perm.1 hr
      exact ⟨[.empty], [[]], by split <;> first | rfl | exact .refl _, .singleRow, ⟨⟨rfl, fun i c h => by simp [slots] at h⟩, trivial⟩,
        fun r hr i _ => by obtain rfl := List.mem_singleton.1 hr; rfl⟩
    · cases h with | input h _ => cases h
    · cases h; exact .none

theorem array_fail [M.Whole] {h : Head} {i : Option Scan} {a : Expr} {c : Col} {off : Option Col} {on : Option Expr} {outer : Bool} {q P P0 : Plan} {e : Core.Expr}
    {hs : List Hoist} {p : Option Core.Expr} (hi : InputReal M x w G node O i q) (hf : InputFail M x w G F node O i q)
    (ha : ∀ {o ρo}, Sees O o ρo → RSim M x o w G node ρo (slots q.cols) a e hs) (ha' : ∀ {o ρo}, Sees O o ρo → RFail M x o w G F node ρo (slots q.cols) a hs)
    (hd1 : distinctIds (c :: off.toList) = true) (hd2 : separateIds q.cols (c :: off.toList) = true)
    (hon : ∀ {o ρo}, Sees O o ρo → p = none ∨ ∃ on' p', on = some on' ∧ p = some p' ∧ outer = false ∧
      BadAt M x o w ρo ((slots q.cols ++ hs.map fun _ => none) ++ [some c, off]) on' p')
    (h1 : pick ((slots q.cols ++ hs.map fun _ => none) ++ [some c, off]) h.cols (arrayRel e outer (hoist hs q.cols.length q.rel) p) = .ok P0)
    (h2 : checked D O P0 = .ok P) : RSFail M x w G F node O (.array h i [a] [c] off on outer) P := fun o ρo hO hr => by
  cases checked_ok h2
  obtain ⟨s, is, fs, hs1, hs2⟩ := input_or hi hf
  have hd1 := distinct_nodup.1 hd1
  have hd2 := separate_ids.1 hd2
  have hd3 : ∀ d, some d ∈ slots q.cols ++ hs.map (fun _ => (none : Option Col)) → d.id ∉ c.id :: (off.map (·.id)).toList := fun d hm he => by
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨d', h3, h4⟩ := List.mem_map.1 hm
      cases h4
      exact hd2 _ (List.mem_map.2 ⟨_, h3, rfl⟩) (by cases off <;> simpa using he)
    · simp at hm
  have hd4 : ∀ d, off = some d → d.id ≠ c.id := fun d e he => by subst e; simp [he] at hd1
  have hr := picked_fails h1 hr
  have key : (Rel.unnest e outer (hoist hs q.cols.length q.rel)).Fails w G F node ρo ∨ ∃ p', p = some p' ∧ ∃ v, (Rel.unnest e outer (hoist hs q.cols.length q.rel)).Runs w G node ρo v ∧
      Breaks w ρo [p'] v := by
    cases p with
    | none => exact .inl hr
    | some p' => exact hr.imp id fun h => ⟨p', rfl, h⟩
  rcases key with hr | ⟨p', rfl, v, ⟨u, h3, h4, h5⟩, _, ρ', hρ', _, he, hb⟩
  · rcases broken_input is fs hO (ha hO).one (ha' hO).one (hr.imp id fun ⟨u, h3, _, h4⟩ => ⟨u, h3, h4⟩) with ⟨e, h3⟩ | ⟨l, h3, h4⟩
    · obtain ⟨i', rfl, rfl⟩ := hs1 _ _ h3; exact ⟨e, .input (.head _) h3⟩
    · obtain ⟨r, hr, e, h5⟩ := h4.one
      exact ⟨e, .arrayErr (hs2 _ _ h3) (.err hr h5)⟩
  · cases List.mem_singleton.1 he
    rcases hon hO with h6 | ⟨on', _, rfl, h6, rfl, hbad⟩
    · cases h6
    cases h6
    obtain ⟨ρ, hρ, hm⟩ := List.mem_flatMap.1 (h5.mem_iff.2 hρ')
    obtain ⟨l, h7, v', h8, h9⟩ := is.input hO h3
    obtain ⟨r, hr, h10, h11⟩ := Each.of_mem h9 ρ (h8.mem_iff.2 hρ)
    have h12 := Exprs.one ((ha hO).one.vals h10 (h4 ρ hρ))
    have hu : Core.Den.unnestRow (e.eval w.env ρo.full) false ρ = (Core.Den.elems (valOf w.env ρo ρ e)).map (ρ ++ ·) := by
      rw [show Core.Den.unnestRow (e.eval w.env ρo.full) false ρ = Core.Den.leftRows false 2 ρ (Core.Den.elems (valOf w.env ρo ρ e)) from rfl]
      simp [Core.Den.leftRows]
    rw [hu] at hm
    obtain ⟨r', hr', h13⟩ := Each.of_mem (elements_rows h11 hd3 hd4 (valOf w.env ρo ρ e)) ρ' hm
    obtain ⟨e, h14⟩ := hbad h13 hb
    exact ⟨e, .arrayErr (hs2 _ _ h7) (.onErr hr h12 (.err hr' h14))⟩

/-! ## Tables and WITH -/

/-- 意味: 名前を読んで失敗するなら、木の側でも、その名前にエラーが許されること。 -/
def TablesFail (D : Decls) (T : Tables) (F : String → Row → Prop) : Prop := ∀ n l, D.tables n = some l → ∀ ρo, F n ρo → ∃ e, T n (.error e)

def CtxFail (D : Decls) (w : World) (G : Core.Reading) (F : String → Row → Prop) (node : String) (W : Withs) (x : Ctx) : Prop :=
  TablesFail D x.tables F ∧
    Each (fun (e : String × Plan) (c : String × Scan × Asn × Ctx) => e.1 = c.1 ∧ RSFail (meaning D w node) c.2.2.2 w G F node {} c.2.1 e.2) W x.withs

theorem table_fail {h : Head} {n a : String} {is ps : List Nat} {lay : Layout} {q : Rel} {P : Plan} (hT : TablesFail D x.tables F) (hl : D.tables n = some lay)
    (hq : q = if ps = List.range lay.types.length then .scan n else .project (ps.map .col) (.scan n)) (h2 : checked D O ⟨q, h.cols⟩ = .ok P) :
    RSFail M x w G F node O (.table h n a is) P := fun o ρo hO hr => by
  cases checked_ok h2
  obtain ⟨e, h3⟩ := hT n lay hl ρo (select_fails hq hr)
  exact ⟨e, .tableErr h3⟩

theorem lookup_some {α β : Type} {R : α → β → Prop} {n : String} {p : α} : ∀ {l : List (String × α)} {m : List (String × β)},
    Each (fun a b => a.1 = b.1 ∧ R a.2 b.2) l m → l.lookup n = some p → ∃ c, m.lookup n = some c
  | [], _, _, h => by cases h
  | (m, e) :: _, (m', c) :: _, h, hp => by
    simp only [List.lookup_cons] at hp ⊢
    rw [← show m = m' from h.1.1]
    split
    · exact ⟨_, rfl⟩
    · rename_i hne; rw [hne] at hp; exact lookup_some h.2 hp

theorem with_fail {W : Withs} {h : Head} {n : String} {p P : Plan} (hx : CtxFail D w G F node W x) (hp : W.lookup n = some p)
    (h2 : checked D O ⟨p.rel, h.cols⟩ = .ok P) : RSFail (meaning D w node) x w G F node O (.withRef h n) P := fun o ρo hO hr => by
  cases checked_ok h2
  have h3 : Each (fun (e : String × Plan) (c : String × Scan × Asn × Ctx) => e.1 = c.1 ∧
    (fun (e : Plan) (c : Scan × Asn × Ctx) => RSFail (meaning D w node) c.2.2 w G F node {} c.1 e) e.2 c.2) W x.withs := hx.2
  obtain ⟨c, hc⟩ := lookup_some (R := fun (e : Plan) (c : Scan × Asn × Ctx) => RSFail (meaning D w node) c.2.2 w G F node {} c.1 e) h3 hp
  obtain ⟨e, h4⟩ := lookup_each (R := fun (e : Plan) (c : Scan × Asn × Ctx) => RSFail (meaning D w node) c.2.2 w G F node {} c.1 e) h3 hp hc c.2.1 ρo (Sees.empty _ _) hr
  exact ⟨e, .withErr hc h4⟩

/-! ## Table functions -/

def TFail (M : Meaning) (x : Ctx) (w : World) (G : Core.Reading) (F : String → Row → Prop) (node : String) (O : Outer) (as : List TvfArg) (q : List (Rel × Nat)) : Prop :=
  ∀ o ρo, Sees O o ρo → (∃ r ∈ q, r.1.Fails w G F node ρo) → ∃ s cs, .relation s cs ∈ as ∧ ∃ e, Scan.Ev M x o s (.error e)

theorem tfail_none {as : List TvfArg} : TFail M x w G F node O as [] := fun _ _ _ ⟨_, h, _⟩ => by cases h

theorem tfail_cons {a : TvfArg} {as : List TvfArg} {q : List (Rel × Nat)} (h : TFail M x w G F node O as q) : TFail M x w G F node O (a :: as) q :=
  fun o ρo hO hr => by obtain ⟨s, cs, h1, h2⟩ := h o ρo hO hr; exact ⟨s, cs, .tail _ h1, h2⟩

theorem tfail_relation {s : Scan} {cs : List Col} {p : Plan} {ps : List Nat} {as : List TvfArg} {q : List (Rel × Nat)} (hp : RSFail M x w G F node O s p) (h : TFail M x w G F node O as q) :
    TFail M x w G F node O (.relation s cs :: as) ((if ps = List.range p.cols.length then p.rel else .project (ps.map .col) p.rel, ps.length) :: q) :=
  fun o ρo hO ⟨r, e, hr⟩ => by
    rcases List.mem_cons.1 e with rfl | e
    · exact ⟨s, cs, .head _, hp o ρo hO (select_fails rfl hr)⟩
    · obtain ⟨s, cs, h1, h2⟩ := h o ρo hO ⟨r, e, hr⟩; exact ⟨s, cs, .tail _ h1, h2⟩

/-- An answer that is an error is one the function has in the tree. -/
theorem tvf_errs {n : String} {k : Sig} {c : Contract} {vs : Row} {rs : List Kept} {nout m : Nat} {q r : Rel}
    (he : D.tvf? n k c.callee.model rs vs = some c) (hr : tvfRel c (givenOf vs) rs nout q m = some r) (h : r.Fails w G F node ρo) :
    q.Fails w G F node ρo ∨ ∃ u, q.Runs w G node ρo u ∧ ∀ ags us rows, meaning.Given D ags = some (vs, c.callee.model, us) → c.form.handed us = some rows → u.Perm rows →
      (meaning D w node).tvf n k rs ags (.error .external) := by
  unfold tvfRel at hr
  split at hr
  · rename_i ti to hform
    split at hr
    · rename_i p is hp his
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hr
      obtain ⟨hn, hr⟩ := hr
      rcases select_fails hr.symm h with h | ⟨u, h1, ρ, hρ, e, ⟨s, h2, h3⟩⟩
      · exact .inl h
      · refine .inr ⟨u, h1, fun ags us rows hg h6 h7 => (tvf_answered he hg).2 ⟨(.top node), c, vs, us, u, rfl, he, hg, ⟨_, h6, h7⟩, ?_⟩⟩
        simp only [hform]
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hρ
        refine ⟨p, is, hp, his, u.map fun r => if r = ρ then .error e else w.ext (.top node) c.callee ⟨givenOf vs, [Core.Den.argRow is r]⟩,
          Each.map_right.1 (Each.same fun r _ => ?_), .inl ⟨e, List.mem_map.2 ⟨ρ, hρ, ite_eq_left rfl⟩, trivial⟩⟩
        by_cases e' : r = ρ
        · subst e'; exact ⟨s, h2, by simp [h3]⟩
        · exact ⟨(.top node), rfl, by simp [e']⟩
    · cases hr
  · split at hr
    · rename_i ti to hform
      split at hr
      · cases hr
        rcases h with h | ⟨u, h1, e, ⟨s, h2, h3⟩⟩
        · exact .inl h
        · refine .inr ⟨u, h1, fun ags us rows hg h6 h7 => (tvf_answered he hg).2 ⟨s, c, vs, us, u, h2, he, hg, ⟨_, h6, h7⟩, ?_⟩⟩
          split
          · rename_i e; rw [e] at hform; cases hform
          · exact ⟨by simp [hform], by rw [h3]; rfl⟩
      · cases hr
    · cases hr

theorem tvf_fail {h : Head} {n a : String} {rs : List Kept} {out : List (String × Ty)} {as : List TvfArg} {is : List Nat} {sig : Sig} {c : Contract} {vs : Row}
    {qs : List (Rel × Nat)} {q r : Rel} {m : Nat} {P : Plan} (hc' : D.tvf? n sig c.callee.model rs vs = some c) (ha : TReal D x w G node O as vs c.callee.model qs)
    (hq : ∀ {o ρo}, Sees O o ρo → ∀ r ∈ qs, ∀ {u}, r.1.Runs w G node ρo u → ∀ ρ ∈ u, ρ.length = r.2) (hu : handedRel c.form qs = some (q, m))
    (ha' : TFail (meaning D w node) x w G F node O as qs) (hr : tvfRel c (givenOf vs) rs out.length q m = some r)
    (h2 : checked D O ⟨if is = List.range out.length then r else .project (is.map .col) r, h.cols⟩ = .ok P) :
    RSFail (meaning D w node) x w G F node O (.tvf h n a rs out as is sig) P := fun o ρo hO hv => by
  cases checked_ok h2
  rcases tvf_errs hc' hr (select_fails rfl hv) with h | ⟨u, h1, h3⟩
  · obtain ⟨s, cs, h4, e, h5⟩ := ha' o ρo hO (handed_fails hu h)
    exact ⟨e, .tvfArgErr (.relationErr h4 h5)⟩
  · obtain ⟨us, h6, ⟨rows, h7, h8⟩, -⟩ := handed_runs hu (hq hO) h1
    obtain ⟨ags, h4, h5⟩ := ha us hO h6
    exact ⟨_, .tvfErr h4 (h3 ags _ _ h5 h7 h8)⟩

end Flowtract.GoogleSql.Tree
