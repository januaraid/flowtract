import Flowtract.GoogleSql.Tree.SimScan

/-!
# Flowtract.GoogleSql.Tree.SimAgg — GROUP BY

A derivation evaluates the arguments of every aggregate function on the rows of every group, in an
order of its own. `merge` puts what was chosen group by group back to the rows of the input, so that
`steps` applies; the groups of the plan are then the groups of the tree.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Source Err Res Value Table Each Rel AggFn AggCall EDen Shuffle)

variable {D : Decls} {w : World} {db : Source} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots}

/-! ## Lists of expressions -/

theorem Each.split {α β : Type} {R : α → β → Prop} : ∀ {l l' : List α} {m : List β}, Each R (l ++ l') m →
    ∃ m1 m2, m = m1 ++ m2 ∧ Each R l m1 ∧ Each R l' m2
  | [], _, m, h => ⟨[], m, rfl, trivial, h⟩
  | _ :: _, _, b :: _, h => by
    obtain ⟨m1, m2, rfl, h1, h2⟩ := Each.split h.2
    exact ⟨b :: m1, m2, rfl, ⟨h.1, h1⟩, h2⟩

theorem LSim.append {as as' : List Expr} {es es' : List Core.Expr} {hs hs' : List Hoist} (h : LSim M x o w db node ρo cur as es hs)
    (h' : LSim M x o w db node ρo (cur ++ hs.map fun _ => none) as' es' hs') :
    LSim M x o w db node ρo cur (as ++ as') (es ++ es') (hs ++ hs') := by
  intro ρ hc hl ps hp
  obtain ⟨ps1, ps2, rfl, hp1, hp2⟩ := Each.split hp
  obtain ⟨ρ', h1, h2⟩ := h ρ hc.left hl ps1 hp1
  obtain ⟨ext, rfl, hx⟩ := h1.ext
  obtain ⟨ρ'', h3, h4⟩ := h' (ρ ++ ext) (hc.right h1) (by simp [hl, hx]) ps2
    (Each.mono (fun a p hp r res e => ⟨(hp r res e).1.nones hx, (hp r res e).2⟩) hp2)
  obtain ⟨ext', rfl, _⟩ := h3.ext
  exact ⟨_, h1.append h3, fun tail => Each.append (by rw [List.append_assoc]; exact h2 _) (h4 tail)⟩

/-! ## One aggregate function -/

/-- How the conversion writes an aggregate function. -/
theorem aggCall_ok {f : Fn} {d : Bool} {es : List Core.Expr} {c : AggCall} (h : aggCall D f d es = .ok c) :
    (∃ k, D.extern? f.name f.sig.context = some k ∧ d = false ∧ c = ⟨.ext k.callee [], es⟩) ∨
    (D.extern? f.name f.sig.context = none ∧ ∃ op, aggOf f.name = some op ∧
      ((d = false ∧ c.args = es ∧ ∀ w s sh rows, op.den w s sh rows = c.fn.run w s sh rows) ∨
        (op = .count ∧ d = true ∧ ∃ a, es = [a] ∧ c = ⟨.countDistinct, [a]⟩) ∨
        (op = .countIf ∧ d = false ∧ ∃ a, es = [a] ∧ c = ⟨.count, [.ite a (.lit .int64 (Value.int 1)) (.lit .int64 none)]⟩))) := by
  unfold aggCall at h
  split at h
  · simp at h
  · split at h
    · rename_i k hk
      split at h
      · split at h
        · cases h; exact .inl ⟨k, hk, rfl, rfl⟩
        · simp at h
      · simp at h
    · rename_i hk
      refine .inr ⟨hk, ?_⟩
      split at h <;> first
        | (rename_i ho; cases h; exact ⟨_, ho, .inl ⟨rfl, rfl, fun _ _ _ _ => rfl⟩⟩)
        | (rename_i ho; cases h; exact ⟨_, ho, .inr (.inl ⟨rfl, rfl, _, rfl, rfl⟩)⟩)
        | (rename_i ho; cases h; exact ⟨_, ho, .inr (.inr ⟨rfl, rfl, _, rfl, rfl⟩)⟩)
        | simp at h

theorem out_ok {d : EDen} {res : Res} (h : d.Out res) (he : d.errs = []) : res = .ok d.val := by
  rcases h with ⟨e, h, _⟩ | ⟨_, h⟩
  · rw [he] at h; cases h
  · exact h

/-- The argument values of an aggregate function on the rows `g`. -/
abbrev argsOn (w : World) (ρo : Row) (es : List Core.Expr) (g : List Row) : List Row := g.map (Core.rowOf (Core.exprsOf w.env ρo.full es))

theorem argsOn_eq {es : List Core.Expr} {g : List Row} : argsOn w ρo es g = g.map fun ρ => es.map (valOf w.env ρo ρ) := by
  refine List.map_congr_left fun ρ _ => ?_
  simp [Core.rowOf, Core.exprsOf]

theorem aggArgs_fine {f : Fn} {d : Bool} {es : List Core.Expr} {c : AggCall} (h : aggCall D f d es = .ok c) {ρ : Row}
    (hf : ∀ e ∈ c.args, Fine w.env ρo ρ e) : ∀ e ∈ es, Fine w.env ρo ρ e := by
  rcases aggCall_ok h with ⟨k, _, _, rfl⟩ | ⟨_, op, _, ⟨_, h, _⟩ | ⟨_, _, a, rfl, rfl⟩ | ⟨_, _, a, rfl, rfl⟩⟩
  · exact hf
  · rwa [h] at hf
  · exact hf
  · intro e he
    rw [List.mem_singleton.1 he]
    exact (fine_ite (hf _ (.head _))).1

theorem count_distinct {vs used : List Row} (h1 : used.Nodup) (h2 : ∀ r, r ∈ used ↔ r ∈ vs) (hl : ∀ r ∈ vs, r.length = 1) :
    (Core.nonNull (Core.firstCol used)).length = (Core.nonNull (Core.firstCol vs)).eraseDups.length := by
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup ?_ (Core.nodup_eraseDups _ _ (Nat.le_refl _))).2 fun v => ?_)
  · refine List.Pairwise.filter _ ?_
    unfold Core.firstCol
    refine (List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {a b} ha hb hab e => hab ?_) h1))
    have ha := hl a ((h2 a).1 ha)
    have hb := hl b ((h2 b).1 hb)
    match a, b, ha, hb, e with
    | [_], [_], _, _, e => simpa using e
  · simp only [Core.nonNull, Core.firstCol, List.mem_eraseDups, List.mem_filter, List.mem_map, h2]

theorem count_if {a : Core.Expr} : ∀ {g : List Row}, (∀ ρ ∈ g, Fine w.env ρo ρ (.ite a (.lit .int64 (Value.int 1)) (.lit .int64 none))) →
    (Core.nonNull (Core.firstCol (argsOn w ρo [.ite a (.lit .int64 (Value.int 1)) (.lit .int64 none)] g))).length =
      ((argsOn w ρo [a] g).filter fun r => r.headD none = some (.bool true)).length
  | [], _ => rfl
  | ρ :: g, h => by
    have ih := count_if (g := g) fun ρ hρ => h ρ (.tail _ hρ)
    have h1 := (fine_ite (h ρ (.head _))).2.2
    rw [argsOn_eq, argsOn_eq] at ih ⊢
    simp only [Core.firstCol, Core.nonNull, List.map_cons, List.map_nil, List.filter_cons, List.headD_cons, h1] at ih ⊢
    by_cases ht : (valOf w.env ρo ρ a).isTrue = true
    · have := Core.Value.isTrue_iff.1 ht
      simp only [↓reduceIte, this, decide_true, List.length_cons, ← ih]
      rfl
    · have : valOf w.env ρo ρ a ≠ some (.bool true) := fun e => ht (Core.Value.isTrue_iff.2 e)
      simp only [ht, ↓reduceIte, this, decide_false, Bool.false_eq_true, ← ih]
      rfl

theorem gives_perm {g g' : List Row} (hp : g'.Perm g) {a : AggFn} {v : Value} (h : a.Gives w node g' v) : a.Gives w node g v := by
  obtain ⟨s, sh, h1, h2⟩ := h
  exact ⟨s, fixed (sh.run g'), h1, by rw [Flowtract.GoogleSql.Tree.AggFn.run_fixed hp.symm]; exact h2⟩

/-- The outcome of an aggregate function in the tree is the value of the converted one. -/
theorem agg_value {f : Fn} {d : Bool} {es : List Core.Expr} {c : AggCall} (h : aggCall D f d es = .ok c) {g g' : List Row} (hp : g'.Perm g)
    (hf : ∀ ρ ∈ g, ∀ e ∈ c.args, Fine w.env ρo ρ e) {n : String} (hn : defaultNulls n = true) {used : List (List Value)} {t : Ty} {res : Res}
    (hu : ReadBy d n (g'.map fun ρ => es.map (valOf w.env ρo ρ)) used) (hm : (meaning D w node).agg f t used res)
    (hc : ∀ (s : Site) (sh : Shuffle Row), s.node = node → (c.fn.run w s sh (argsOn w ρo c.args g)).errs = []) :
    ∃ v, res = .ok v ∧ c.fn.Gives w node (argsOn w ρo c.args g) v := by
  have hn' : n ≠ "IGNORE_NULLS" := by rintro rfl; simp [defaultNulls] at hn
  obtain ⟨u, hu, rfl⟩ := hu
  rw [ite_eq_right hn'] at hm
  have clean : ∀ (s : Site) (sh : Shuffle Row), s.node = node → (c.fn.run w s sh (argsOn w ρo c.args g')).errs = [] := fun s sh hs => by
    rw [← Flowtract.GoogleSql.Tree.AggFn.run_fixed (hp.map _).symm c.fn sh]; exact hc s _ hs
  suffices ∃ v, res = .ok v ∧ c.fn.Gives w node (argsOn w ρo c.args g') v by
    obtain ⟨v, h1, h2⟩ := this; exact ⟨v, h1, gives_perm (hp.map _) h2⟩
  obtain ⟨s, sh, hs, hm⟩ := hm
  have key : ∀ {dn : EDen}, dn = c.fn.run w s sh (argsOn w ρo c.args g') → dn.Out res → ∃ v, res = .ok v ∧ c.fn.Gives w node (argsOn w ρo c.args g') v :=
    fun {dn} e ho => ⟨_, out_ok ho (e ▸ clean s sh hs), s, sh, hs, by rw [e]⟩
  rcases aggCall_ok h with ⟨k, hk, rfl, rfl⟩ | ⟨hk, op, hop, ⟨rfl, h1, h2⟩ | ⟨rfl, rfl, a, rfl, rfl⟩ | ⟨rfl, rfl, a, rfl, rfl⟩⟩
  · simp only [Bool.false_eq_true, ↓reduceIte] at hu; subst hu
    simp only [hk] at hm
    exact key (by rw [argsOn_eq]) hm
  all_goals
    simp only [hk] at hm
    obtain ⟨op', h3, hm⟩ := hm
    rw [hop] at h3; cases h3
  · simp only [Bool.false_eq_true, ↓reduceIte] at hu; subst hu
    exact key (by rw [h2, argsOn_eq, h1]) hm
  · simp only [↓reduceIte] at hu
    refine key ?_ hm
    simp only [AggOp.den, AggFn.run, argsOn_eq]
    rw [count_distinct hu.1 hu.2 fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr; rfl]
  · simp only [Bool.false_eq_true, ↓reduceIte] at hu; subst hu
    refine key ?_ hm
    simp only [AggOp.den, AggFn.run]
    rw [count_if fun ρ hρ => hf ρ (hp.mem_iff.1 hρ) _ (.head _), argsOn_eq]

/-! ## The aggregate functions of one group -/

def aggArgs : Col × Agg → List Expr
  | (_, .mk _ _ as _ _ _ _) => as

/-- 意味: 1 つのグループで木が選んだこと。行ごとの引数の結果 `PP` と、関数ごとの結果 `outs`（評価していなければ「なし」）。 -/
def Chosen (M : Meaning) : List (Col × Agg) → List (List Pick) → List (Option Res) → Prop
  | [], _, outs => outs = []
  | (_, .mk f t as d n _ _) :: aggs, PP, outs => ∃ out outs', outs = out :: outs' ∧
      (∀ res, out = some res → ∃ vals vals' used, Each (fun (pp : List Pick) (v : List Value) => ∃ r, pp.take as.length = v.map fun v => some (r, .ok v)) PP vals ∧
        vals'.Perm vals ∧ ReadBy d n vals' used ∧ M.agg f t used res) ∧
      Chosen M aggs (PP.map (·.drop as.length)) outs'

/-- Aggregates the conversion accepts have no ORDER BY and no LIMIT. -/
def PlainAgg : Col × Agg → Prop
  | (_, .mk _ _ _ _ _ is l) => is = [] ∧ l = none

theorem chosen_none : ∀ (aggs : List (Col × Agg)) (PP : List (List Pick)), Chosen M aggs PP (aggs.map fun _ => none)
  | [], _ => rfl
  | (_, .mk ..) :: aggs, _ => ⟨none, _, rfl, nofun, chosen_none aggs _⟩

theorem argRows_each {as : List Expr} : ∀ {R : List Asn} {vs : List (List Value)}, ArgRows.Ev M x o as R (.ok vs) →
    Each (fun r v => Exprs.Ev M x o r as (.ok v)) R vs
  | _, _, .nil => trivial
  | _, _, .cons h h' => ⟨h, argRows_each h'⟩

theorem exprs_length {r : Asn} : ∀ {as : List Expr} {vs : List Value}, Exprs.Ev M x o r as (.ok vs) → vs.length = as.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) (exprs_length h)

/-- The rows of a group with the picks for the arguments of all functions. -/
abbrev PickedRows (M : Meaning) (x : Ctx) (o : Asn) (as : List Expr) (R : List Asn) (PP : List (List Pick)) : Prop :=
  Each (fun r pp => ∀ cur, Permitted M x o cur as (r, pp)) R PP

theorem picked_none (as : List Expr) : ∀ R : List Asn, PickedRows M x o as R (R.map fun _ => as.map fun _ => none)
  | [] => trivial
  | r :: R => ⟨fun _ => permitted_none as r, picked_none as R⟩

theorem permitted_length {as : List Expr} {z : Traced} (h : ∀ cur, Permitted M x o cur as z) : z.2.length = as.length :=
  (Each.length (h [] [] ⟨rfl, fun i c h => by simp at h⟩)).symm

theorem PickedRows.zip {as as' : List Expr} : ∀ {R : List Asn} {PP PP' : List (List Pick)}, PickedRows M x o as R PP → PickedRows M x o as' R PP' →
    PickedRows M x o (as ++ as') R (List.zipWith (· ++ ·) PP PP') ∧
      (List.zipWith (· ++ ·) PP PP').map (·.take as.length) = PP ∧ (List.zipWith (· ++ ·) PP PP').map (·.drop as.length) = PP'
  | [], [], [], _, _ => ⟨trivial, rfl, rfl⟩
  | r :: R, p :: PP, p' :: PP', h, h' => by
    obtain ⟨h1, h2, h3⟩ := PickedRows.zip h.2 h'.2
    have hl : p.length = as.length := permitted_length h.1
    refine ⟨⟨fun cur ρ hr => Each.append (h.1 cur ρ hr) (h'.1 cur ρ hr), h1⟩, ?_, ?_⟩
    · rw [List.zipWith_cons_cons, List.map_cons, h2, ← hl, List.take_left]
    · rw [List.zipWith_cons_cons, List.map_cons, h3, ← hl, List.drop_left]

theorem Each.of_mapped {α β γ : Type} {R : β → γ → Prop} {f : α → β} : ∀ {l : List α} {m : List γ}, Each R (l.map f) m → Each (fun a c => R (f a) c) l m
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨h.1, Each.of_mapped h.2⟩

/-- What one function has chosen on the rows of its group, in the order of the group. -/
theorem agg_picks {f : Fn} {t : Ty} {as : List Expr} {d : Bool} {n : String} {R : List Asn} {res : Res}
    (h : Agg.Ev M x o (.mk f t as d n [] none) R res) (hr : ∀ e, res = .error e → ¬ ∃ r ∈ R, Exprs.Ev M x o r as (.error e)) :
    ∃ PP, PickedRows M x o as R PP ∧ ∃ vals vals' used, Each (fun (pp : List Pick) (v : List Value) => ∃ r, pp = v.map fun v => some (r, .ok v)) PP vals ∧
      vals'.Perm vals ∧ ReadBy d n vals' used ∧ M.agg f t used res := by
  cases h with
  | mk ha hv hu hm =>
    obtain ⟨vals, h1, h2⟩ := Each.perm ha.1 (argRows_each hv)
    refine ⟨List.zipWith (fun r v => v.map fun v => some (r, .ok v)) R vals, ?_, vals, _, _, ?_, h1, hu, hm⟩
    · clear h1 hu hm ha hv hr
      induction R generalizing vals with
      | nil => cases vals with | nil => exact trivial | cons => exact h2.elim
      | cons r R ih => match vals, h2 with | v :: vals, h2 => exact ⟨fun cur => permitted_ok h2.1, ih _ h2.2⟩
    · clear h1 hu hm ha hv hr
      induction R generalizing vals with
      | nil => cases vals with | nil => exact trivial | cons => exact h2.elim
      | cons r R ih => match vals, h2 with | v :: vals, h2 => exact ⟨⟨r, rfl⟩, ih _ h2.2⟩
  | err h =>
    cases h with
    | err hm hv => exact absurd ⟨_, hm, hv⟩ (hr _ rfl)

theorem Each.map_same {α β : Type} {R : α → β → Prop} {l : List α} {m m' : List β} (h : Each R l m) (e : m' = m) : Each R l m' := e ▸ h

/-- One function more. -/
theorem chosen_cons {c : Col} {f : Fn} {t : Ty} {as : List Expr} {d : Bool} {n : String} {aggs : List (Col × Agg)} {R : List Asn}
    {PP PP' : List (List Pick)} {out : Option Res} {outs : List (Option Res)}
    (h1 : PickedRows M x o as R PP) (h2 : PickedRows M x o (aggs.flatMap aggArgs) R PP') (h3 : Chosen M aggs PP' outs)
    (h4 : ∀ res, out = some res → ∃ vals vals' used, Each (fun (pp : List Pick) (v : List Value) => ∃ r, pp = v.map fun v => some (r, .ok v)) PP vals ∧
      vals'.Perm vals ∧ ReadBy d n vals' used ∧ M.agg f t used res) :
    ∃ PP'', PickedRows M x o (((c, Agg.mk f t as d n [] none) :: aggs).flatMap aggArgs) R PP'' ∧
      Chosen M ((c, .mk f t as d n [] none) :: aggs) PP'' (out :: outs) := by
  obtain ⟨h5, h6, h7⟩ := h1.zip h2
  refine ⟨_, by rw [List.flatMap_cons]; exact h5, out, outs, rfl, fun res hr => ?_, by rw [h7]; exact h3⟩
  obtain ⟨vals, vals', used, h8, h9⟩ := h4 res hr
  exact ⟨vals, vals', used, Each.of_mapped (R := fun pp (v : List Value) => ∃ r, pp = v.map fun v => some (r, Except.ok v)) (by rw [h6]; exact h8), h9⟩

theorem group_ok : ∀ {aggs : List (Col × Agg)} {R : List Asn} {vs : List Value}, (∀ a ∈ aggs, PlainAgg a) → Aggs.Ev M x o aggs R (.ok vs) →
    ∃ PP, PickedRows M x o (aggs.flatMap aggArgs) R PP ∧ Chosen M aggs PP (vs.map fun v => some (.ok v))
  | [], R, _, _, .nil => ⟨_, picked_none [] R, rfl⟩
  | (c, .mk f t as d n is l) :: aggs, R, _, hp, .cons h h' => by
    obtain ⟨rfl, rfl⟩ : is = [] ∧ l = none := hp _ (.head _)
    obtain ⟨PP', h1, h2⟩ := group_ok (fun a ha => hp a (.tail _ ha)) h'
    obtain ⟨PP, h3, h4⟩ := agg_picks h nofun
    exact chosen_cons h3 h1 h2 fun res e => by cases e; exact h4

/-- A function that fails, although its arguments have values. -/
theorem group_error {c : Col} {a : Agg} {e : Err} {R : List Asn} : ∀ {aggs : List (Col × Agg)}, (∀ a ∈ aggs, PlainAgg a) → (c, a) ∈ aggs →
    Agg.Ev M x o a R (.error e) → (¬ ∃ r ∈ R, Exprs.Ev M x o r (aggArgs (c, a)) (.error e)) →
    ∃ PP outs, PickedRows M x o (aggs.flatMap aggArgs) R PP ∧ Chosen M aggs PP outs ∧ some (.error e) ∈ outs
  | (c', .mk f t as d n is l) :: aggs, hp, hm, h, hn => by
    obtain ⟨rfl, rfl⟩ : is = [] ∧ l = none := hp _ (.head _)
    by_cases he : (c, a) = (c', Agg.mk f t as d n [] none)
    · cases he
      obtain ⟨PP, h3, h4⟩ := agg_picks h fun e' he' => by cases he'; exact hn
      obtain ⟨PP'', h5, h6⟩ := chosen_cons (c := c) h3 (picked_none (aggs.flatMap aggArgs) R) (chosen_none aggs _) (out := some (.error e)) fun res e' => by
        cases e'; exact h4
      exact ⟨PP'', _, h5, h6, .head _⟩
    · obtain ⟨PP', outs, h1, h2, h3⟩ := group_error (fun a ha => hp a (.tail _ ha)) ((List.mem_cons.1 hm).resolve_left he) h hn
      obtain ⟨PP'', h5, h6⟩ := chosen_cons (c := c') (d := d) (n := n) (f := f) (t := t) (picked_none as R) h1 h2 (out := none) nofun
      exact ⟨PP'', _, h5, h6, .tail _ h3⟩

theorem perm_map {α β : Type} {f : α → β} {l : List α} {l' : List β} (h : l'.Perm (l.map f)) : ∃ g : List α, g.Perm l ∧ l' = g.map f := by
  have : Each (fun b a => b = f a) (l.map f) l := by
    induction l generalizing l' with
    | nil => exact trivial
    | cons a l ih => exact ⟨rfl, ih (.refl _)⟩
  obtain ⟨g, h1, h2⟩ := Each.perm h.symm this
  exact ⟨g, h1.symm, Each.eq_map (Each.mono (fun _ _ h => h.symm) (Each.flip h2))⟩

/-- What the tree has chosen on a group is what the converted functions give on the group of the plan. -/
theorem chosen_values {aggs : List (Col × Agg)} {ys : List (List Core.Expr × AggCall)}
    (hy : Each (fun (a : Col × Agg) (y : List Core.Expr × AggCall) => ∃ c f t as d n is l, a = (c, .mk f t as d n is l) ∧ defaultNulls n = true ∧
      y.1.length = as.length ∧ aggCall D f d y.1 = .ok y.2) aggs ys)
    {g : List Row} (hf : ∀ ρ ∈ g, ∀ e ∈ ys.flatMap (·.2.args), Fine w.env ρo ρ e)
    (hc : ∀ y ∈ ys, ∀ (s : Site) (sh : Shuffle Row), s.node = node → (y.2.fn.run w s sh (argsOn w ρo y.2.args g)).errs = [])
    {PP : List (List Pick)} {outs : List (Option Res)} (h : Chosen (meaning D w node) aggs PP outs)
    (hg : Each (fun pp ρ => Each (Got w ρo ρ) (ys.flatMap (·.1)) pp) PP g) :
    ∃ vs, Each (fun (y : List Core.Expr × AggCall) v => y.2.fn.Gives w node (argsOn w ρo y.2.args g) v) ys vs ∧
      Each (fun (out : Option Res) v => ∀ res, out = some res → res = .ok v) outs vs := by
  induction aggs generalizing ys PP outs with
  | nil => match ys, hy with | [], _ => cases h; exact ⟨[], trivial, trivial⟩
  | cons a aggs ih =>
    match ys, hy with
    | (es, call) :: ys, hy =>
      obtain ⟨c, f, t, as, d, n, is, l, rfl, hn, hl, ha⟩ := hy.1
      obtain ⟨out, outs, rfl, h1, h2⟩ := h
      simp only [List.flatMap_cons, List.mem_append] at hf
      have hsplit : Each (fun pp ρ => Each (Got w ρo ρ) es (pp.take as.length) ∧ Each (Got w ρo ρ) (ys.flatMap (·.1)) (pp.drop as.length)) PP g := by
        refine Each.mono (fun pp ρ h => ?_) hg
        rw [List.flatMap_cons] at h
        obtain ⟨m1, m2, rfl, h3, h4⟩ := Each.split h
        have : as.length = m1.length := by rw [← hl]; exact Each.length h3
        rw [this, List.take_left, List.drop_left]; exact ⟨h3, h4⟩
      obtain ⟨vs, h3, h4⟩ := ih (ys := ys) hy.2 (fun ρ hρ e he => hf ρ hρ e (.inr he)) (fun y hy => hc y (.tail _ hy)) h2
        (Each.map_left.1 (Each.mono (fun _ _ h => h.2) hsplit))
      cases out with
      | none =>
        exact ⟨_ :: vs, ⟨⟨⟨node, []⟩, default, rfl, rfl⟩, h3⟩, nofun, h4⟩
      | some res =>
        obtain ⟨vals, vals', used, h5, h6, h7, h8⟩ := h1 res rfl
        have hv : vals = g.map fun ρ => es.map (valOf w.env ρo ρ) := by
          refine Each.eq_map (Each.flip (Each.mono ?_ (Each.comp (Each.flip h5) (Each.with_mem hsplit))))
          rintro v ρ ⟨pp, ⟨r, hpp⟩, ⟨hg1, _⟩, hρ⟩
          rw [hpp] at hg1
          exact (got_ok hg1 (aggArgs_fine ha fun e he => hf ρ hρ e (.inl he))).symm
        subst hv
        obtain ⟨g', hg', rfl⟩ := perm_map h6
        obtain ⟨v, h9, h10⟩ := agg_value ha hg' (fun ρ hρ e he => hf ρ hρ e (.inl he)) hn h7 h8 (hc _ (.head _))
        exact ⟨v :: vs, ⟨h10, h3⟩, fun res' e => by cases e; exact h9, h4⟩

/-! ## All groups -/

/-- 意味: 行 `l` とそのキー `kv` があり、キーごとに、その組の行の選択 `F k` があるとき、それらを元の行の並びに戻せる。 -/
theorem merge {Q : Asn → List Pick → Prop} : ∀ {l : List Asn} {kv ks : List (List Value)} {F : List Value → List (List Pick)}, l.length = kv.length →
    ks.Nodup → (∀ k ∈ kv, k ∈ ks) → (∀ k ∈ ks, Each Q (((l.zip kv).filter fun r => r.2 = k).map (·.1)) (F k)) →
    ∃ PP, Each Q l PP ∧ ∀ k ∈ ks, (((kv.zip PP).filter fun r => r.1 = k).map (·.2)) = F k
  | [], [], ks, F, _, _, _, h => ⟨[], trivial, fun k hk => by
      have := h k hk
      cases hF : F k with
      | nil => rfl
      | cons => rw [hF] at this; exact this.elim⟩
  | r :: l, k₀ :: kv, ks, F, hl, hn, hm, h => by
    have h0 := h k₀ (hm _ (.head _))
    simp only [List.zip_cons_cons, List.filter_cons, decide_true, ↓reduceIte, List.map_cons] at h0
    match hF : F k₀, h0 with
    | p :: rest, h0 =>
      obtain ⟨PP, h1, h2⟩ := merge (F := fun k => if k = k₀ then rest else F k) (l := l) (kv := kv) (ks := ks) (by simpa using hl) hn
        (fun k hk => hm k (.tail _ hk)) fun k hk => by
          by_cases e : k = k₀
          · subst e; simpa using h0.2
          · have := h k hk
            have e' : ¬ k₀ = k := fun h => e h.symm
            simpa [List.filter_cons, e, e'] using this
      refine ⟨p :: PP, ⟨h0.1, h1⟩, fun k hk => ?_⟩
      have := h2 k hk
      by_cases e : k = k₀
      · subst e; simp only [↓reduceIte] at this; simp [this, hF]
      · have e' : ¬ k₀ = k := fun h => e h.symm
        simpa [List.filter_cons, e, e'] using this

theorem Each.filter {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool} (H : ∀ a b, R a b → p a = q b) :
    ∀ {l : List α} {m : List β}, Each R l m → Each R (l.filter p) (m.filter q)
  | [], [], _ => trivial
  | a :: _, b :: _, h => by
    have := H a b h.1
    simp only [List.filter_cons, this]
    split
    · exact ⟨h.1, Each.filter H h.2⟩
    · exact Each.filter H h.2

theorem Each.zip_left {α β γ : Type} {R : α → β → Prop} {S : α → γ → Prop} : ∀ {l : List α} {m : List β} {n : List γ}, Each R l m → Each S l n →
    Each (fun a (p : β × γ) => R a p.1 ∧ S a p.2) l (m.zip n)
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h, h' => ⟨⟨h.1, h'.1⟩, Each.zip_left h.2 h'.2⟩

theorem groups_each {cs : List ColId} {aggs : List (Col × Agg)} {rows : List (Asn × List Value)} : ∀ {ks : List (List Value)} {g : List Asn},
    Groups.Ev M x o cs aggs rows ks (.ok g) → Each (fun k r => ∃ vs, Aggs.Ev M x o aggs ((rows.filter fun r => r.2 = k).map (·.1)) (.ok vs) ∧
      r = (Asn.of cs k).with (.of (aggs.map (·.1.id)) vs)) ks g
  | _, _, .nil => trivial
  | _, _, .cons h h' => ⟨⟨_, h, rfl⟩, groups_each h'⟩

theorem aggs_length {aggs : List (Col × Agg)} {R : List Asn} : ∀ {vs : List Value}, Aggs.Ev M x o aggs R (.ok vs) → vs.length = aggs.length
  | _, .nil => rfl
  | _, .cons _ h => congrArg (· + 1) (aggs_length h)

/-- The converted aggregate functions. -/
abbrev AggsAs (D : Decls) (aggs : List (Col × Agg)) (ys : List (List Core.Expr × AggCall)) : Prop :=
  Each (fun (a : Col × Agg) (y : List Core.Expr × AggCall) => ∃ c f t as d n is l, a = (c, .mk f t as d n is l) ∧ defaultNulls n = true ∧
      y.1.length = as.length ∧ aggCall D f d y.1 = .ok y.2) aggs ys

theorem keptGroups_perm {ks : List Core.Expr} {t : Table} {kk : List (List Value)}
    (h : if ks = [] then kk = [[]] else kk.Nodup ∧ ∀ k, k ∈ kk ↔ ∃ ρ ∈ t, Core.rowOf (Core.exprsOf w.env ρo.full ks) ρ = k) :
    (kk.map fun k => (k, t.filter fun ρ => Core.rowOf (Core.exprsOf w.env ρo.full ks) ρ = k)).Perm (Core.Den.keptGroups (Core.exprsOf w.env ρo.full ks) t) := by
  unfold Core.Den.keptGroups
  split at h
  · rename_i e; subst e h
    refine .of_eq ?_
    simp only [Core.exprsOf, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.map_cons, Core.rowOf, decide_true]
    rw [List.filter_eq_self.2 fun _ _ => rfl]
  · rename_i e
    rw [ite_eq_right (by simpa [Core.exprsOf] using e)]
    unfold Core.Den.groups
    refine List.Perm.map _ ((List.perm_ext_iff_of_nodup h.1 Core.Den.keysOf_nodup).2 fun k => ?_)
    rw [Core.Den.mem_keysOf, h.2]

/-- What the plan needs to know of the choices of the tree: the rows with keys and picks, and per key the outcomes of the functions. -/
theorem agg_core {keys : List (Col × Expr)} {aggs : List (Col × Agg)} {ks : List Core.Expr} {ys : List (List Core.Expr × AggCall)} {hs : List Hoist}
    {q : Rel} {n : Nat} (hcn : n = cur.length) {l : List Asn} {t : Table} {kv kk : List (List Value)} (hy : AggsAs D aggs ys)
    (hlk : ks.length = keys.length)
    (L : LSim (meaning D w node) x o w db node ρo cur (keys.map (·.2) ++ aggs.flatMap aggArgs) (ks ++ ys.flatMap (·.1)) hs)
    (hc : (Rel.agg ks (ys.map (·.2)) (hoist hs n q)).DocClean w db node ρo) (hq : q.Doc w db node ρo t) (hr : Rows cur l t)
    (hk : ArgRows.Ev (meaning D w node) x o (keys.map (·.2)) l (.ok kv))
    (hkk : if keys = [] then kk = [[]] else kk.Nodup ∧ ∀ k, k ∈ kk ↔ k ∈ kv)
    {F : List Value → List (List Pick)} {outs : List Value → List (Option Res)}
    (hF : ∀ k ∈ kk, PickedRows (meaning D w node) x o (aggs.flatMap aggArgs) (((l.zip kv).filter fun r => r.2 = k).map (·.1)) (F k) ∧
      Chosen (meaning D w node) aggs (F k) (outs k)) :
    ∃ vss : List (List Value), Each (fun k vs => Each (fun (out : Option Res) v => ∀ res, out = some res → res = .ok v) (outs k) vs ∧
        vs.length = aggs.length) kk vss ∧
      (Rel.agg ks (ys.map (·.2)) (hoist hs n q)).Doc w db node ρo (List.zipWith (· ++ ·) kk vss) := by
  have hev := argRows_each hk
  have hkv : ∀ k ∈ kv, k.length = keys.length := fun k h => by
    obtain ⟨r, _, h⟩ := Each.of_mem hev k h; simpa using exprs_length h
  have hin : ∀ k ∈ kv, k ∈ kk := fun k h => by
    split at hkk
    · rename_i e; subst e hkk; simpa using hkv k h
    · exact (hkk.2 k).2 h
  have hnd : kk.Nodup := by
    split at hkk
    · subst hkk; simp
    · exact hkk.1
  obtain ⟨PP, h1, h2⟩ := merge (Each.length hev) hnd hin fun k hk => (hF k hk).1
  -- the rows with everything evaluated on them
  let mk (r : Asn) (y : List Value × List Pick) : Traced := (r, (y.1.map fun v => some (r, .ok v)) ++ y.2)
  have hz : Each (fun r (y : List Value × List Pick) => ∀ cur, Permitted (meaning D w node) x o cur (keys.map (·.2) ++ aggs.flatMap aggArgs) (mk r y)) l (kv.zip PP) :=
    Each.mono (fun r y ⟨h3, h4⟩ cur ρ hr => Each.append (permitted_ok h3 ρ hr) (h4 cur ρ hr)) (Each.zip_left hev h1)
  obtain ⟨zs, h3, h4, h5⟩ : ∃ zs : List Traced, zs.map (·.1) = l ∧
      (∀ z ∈ zs, ∀ cur, Permitted (meaning D w node) x o cur (keys.map (·.2) ++ aggs.flatMap aggArgs) z) ∧
      Each (fun z (y : List Value × List Pick) => ∃ r, z = mk r y) zs (kv.zip PP) := by
    clear hr hev hF h1 h2 hk
    generalize kv.zip PP = yy at hz
    induction l generalizing yy with
    | nil => cases yy with | nil => exact ⟨[], rfl, nofun, trivial⟩ | cons => exact hz.elim
    | cons r l ih =>
      match yy, hz with
      | y :: yy, hz =>
        obtain ⟨zs, h3, h4, h5⟩ := ih yy hz.2
        refine ⟨mk r y :: zs, by simp [h3, mk], fun z h => ?_, ⟨r, rfl⟩, h5⟩
        rcases List.mem_cons.1 h with rfl | h
        · exact hz.1
        · exact h4 z h
  obtain ⟨t', h6, h7⟩ := steps L hcn hq hc.1 (fun z h => h4 z h cur) (h3 ▸ hr)
  obtain ⟨hfine, hrun⟩ := hc.2 t' h6
  have hfa : ∀ ρ ∈ t', ∀ e ∈ ys.flatMap (·.2.args), Fine w.env ρo ρ e := fun ρ hρ e he =>
    hfine ρ hρ e (List.mem_append.2 (.inr (by rwa [List.flatMap_map])))
  have hfk : ∀ ρ ∈ t', ∀ e ∈ ks, Fine w.env ρo ρ e := fun ρ hρ e he => hfine ρ hρ e (List.mem_append.2 (.inl he))
  -- keys of the plan are keys of the tree
  let key (ρ : Row) : Row := Core.rowOf (Core.exprsOf w.env ρo.full ks) ρ
  have hrows : Each (fun (y : List Value × List Pick) ρ => y.1 = key ρ ∧ Each (Got w ρo ρ) (ys.flatMap (·.1)) y.2) (kv.zip PP) t' := by
    refine Each.mono ?_ (Each.comp (Each.flip (Each.with_mem h5)) (Each.with_mem h7))
    rintro y ρ ⟨z, ⟨⟨r, rfl⟩, hym⟩, ⟨_, hg⟩, hρ⟩
    obtain ⟨m1, m2, e, h8, h9⟩ := Each.split hg
    have hyl := hkv y.1 (List.of_mem_zip (a := y.1) (b := y.2) hym).1
    obtain ⟨rfl, rfl⟩ := List.append_inj e (by rw [List.length_map, hyl, ← hlk]; exact Each.length h8)
    refine ⟨?_, h9⟩
    rw [got_ok h8 (hfk ρ hρ)]
    simp [key, Core.rowOf, Core.exprsOf]
  have hkeys : ∀ k, k ∈ kv ↔ ∃ ρ ∈ t', key ρ = k := fun k => by
    have hz' : Each (fun (k : List Value) ρ => k = key ρ) kv t' := by
      have : Each (fun (k : List Value) ρ => k = key ρ) ((kv.zip PP).map (·.1)) t' := (Each.map_left (R := fun (k : List Value) ρ => k = key ρ)).1 (Each.mono (fun _ _ h => h.1) hrows)
      rwa [List.map_fst_zip (by rw [← Each.length h1, Each.length hev]; exact Nat.le_refl _)] at this
    constructor
    · intro hk
      obtain ⟨ρ, h8, h9⟩ := Each.of_mem (Each.flip hz') k hk
      exact ⟨ρ, h8, h9.symm⟩
    · rintro ⟨ρ, h8, rfl⟩
      obtain ⟨k, h9, rfl⟩ := Each.of_mem hz' ρ h8; exact h9
  have hperm := keptGroups_perm (w := w) (ρo := ρo) (ks := ks) (t := t') (kk := kk) (by
    by_cases e : keys = []
    · subst e; rw [ite_eq_left (List.eq_nil_of_length_eq_zero hlk)]; simpa using hkk
    · rw [ite_eq_right e] at hkk
      rw [ite_eq_right fun h => e (List.eq_nil_of_length_eq_zero (by rw [← hlk, h]; rfl))]
      exact ⟨hkk.1, fun k => (hkk.2 k).trans (hkeys k)⟩)
  obtain ⟨vss, h8⟩ := Each.exists (l := kk) (R := fun k vs => k ∈ kk → (Each (fun (y : List Core.Expr × AggCall) v =>
      y.2.fn.Gives w node (argsOn w ρo y.2.args (t'.filter fun ρ => key ρ = k)) v) ys vs ∧
      Each (fun (out : Option Res) v => ∀ res, out = some res → res = .ok v) (outs k) vs)) fun k hk => by
    have h9 : Each (fun pp ρ => Each (Got w ρo ρ) (ys.flatMap (·.1)) pp) (F k) (t'.filter fun ρ => key ρ = k) := by
      rw [← h2 k hk]
      exact Each.map_left.1 (Each.mono (fun _ _ h => h.2) (Each.filter (fun y ρ h => by rw [h.1]) hrows))
    obtain ⟨vs, h10, h11⟩ := chosen_values hy (fun ρ hρ => hfa ρ (List.mem_filter.1 hρ).1)
      (fun y hyy s sh hs => hrun _ (hperm.mem_iff.1 (List.mem_map.2 ⟨k, hk, rfl⟩)) _ (List.mem_map.2 ⟨y, hyy, rfl⟩) s sh hs) (hF k hk).2 h9
    exact ⟨vs, fun _ => ⟨h10, h11⟩⟩
  replace h8 := Each.flip (Each.mono (fun vs k h => h.1 h.2) (Each.with_mem (Each.flip h8)))
  refine ⟨vss, Each.mono (fun k vs h => ⟨h.2, by rw [← Each.length h.1, Each.length hy]⟩) h8, t', h6, ?_⟩
  have h9 : Each (fun (g : Row × List Row) (r : Row) => ∃ vs, r = g.1 ++ vs ∧
        Each (fun (a : AggCall) v => a.fn.Gives w node (argsOn w ρo a.args g.2) v) (ys.map (·.2)) vs)
      (kk.map fun k => (k, t'.filter fun ρ => key ρ = k)) (List.zipWith (· ++ ·) kk vss) := by
    clear hperm hkeys hrows hF h2 hnd hin hkk hrun
    induction kk generalizing vss with
    | nil => cases vss with | nil => exact trivial | cons => exact h8.elim
    | cons k kk ih => match vss, h8 with | vs :: vss, h8 => exact ⟨⟨vs, rfl, Each.map_left.1 h8.1.1⟩, ih _ h8.2⟩
  obtain ⟨out, h10, h11⟩ := Each.perm hperm h9
  exact ⟨out, h11, h10.symm⟩

theorem zip_self {f : List Value → List Value} : ∀ l : List (List Value), List.zipWith (· ++ ·) l (l.map f) = l.map fun k => k ++ f k
  | [] => rfl
  | _ :: l => congrArg (_ :: ·) (zip_self l)

theorem Each.function {α β : Type} [Inhabited β] {R : α → β → Prop} : ∀ {l : List α} {m : List β}, l.Nodup → Each R l m →
    ∃ f : α → β, m = l.map f ∧ ∀ a ∈ l, R a (f a)
  | [], [], _, _ => ⟨fun _ => default, rfl, nofun⟩
  | a :: l, b :: m, hn, h => by
    classical
    obtain ⟨f, rfl, h2⟩ := Each.function (List.nodup_cons.1 hn).2 h.2
    have hne : ∀ x ∈ l, x ≠ a := fun x hx e => (List.nodup_cons.1 hn).1 (e ▸ hx)
    refine ⟨fun x => if x = a then b else f x, ?_, fun x hx => ?_⟩
    · rw [List.map_cons, ite_eq_left rfl]
      exact congrArg _ (List.map_congr_left fun x hx => (ite_eq_right (hne x hx)).symm)
    · rcases List.mem_cons.1 hx with rfl | hx
      · simp only [↓reduceIte]; exact h.1
      · simp only [hne x hx, ↓reduceIte]; exact h2 x hx

theorem agg_sim {keys : List (Col × Expr)} {aggs : List (Col × Agg)} {ks : List Core.Expr} {ys : List (List Core.Expr × AggCall)} {hs : List Hoist}
    {q : Rel} {n : Nat} (hcn : n = cur.length) {l : List Asn} {t : Table} {res : Except Err (List Asn)} (hy : AggsAs D aggs ys)
    (hlk : ks.length = keys.length) (hp : ∀ a ∈ aggs, PlainAgg a) (hd : distinctIds (keys.map (·.1) ++ aggs.map (·.1)) = true)
    (L : LSim (meaning D w node) x o w db node ρo cur (keys.map (·.2) ++ aggs.flatMap aggArgs) (ks ++ ys.flatMap (·.1)) hs)
    (hc : (Rel.agg ks (ys.map (·.2)) (hoist hs n q)).DocClean w db node ρo) (hq : q.Doc w db node ρo t) (hr : Rows cur l t)
    (hk : (∃ e, ArgRows.Ev (meaning D w node) x o (keys.map (·.2)) l (.error e) ∧ res = .error e) ∨
      ∃ kv kk, ArgRows.Ev (meaning D w node) x o (keys.map (·.2)) l (.ok kv) ∧ (if keys = [] then kk = [[]] else kk.Nodup ∧ ∀ k, k ∈ kk ↔ k ∈ kv) ∧
        Groups.Ev (meaning D w node) x o (keys.map (·.1.id)) aggs (l.zip kv) kk res) :
    ∃ g t', res = .ok g ∧ (Rel.agg ks (ys.map (·.2)) (hoist hs n q)).Doc w db node ρo t' ∧ Rows (slots (keys.map (·.1) ++ aggs.map (·.1))) g t' := by
  -- an argument or a key that fails on a row fails in the plan
  have fail : ∀ {r : Asn} {e : Err} {as' : List Expr}, r ∈ l → (∃ a ∈ keys.map (·.2) ++ aggs.flatMap aggArgs, a ∈ as' ∧ Expr.Ev (meaning D w node) x o r a (.error e)) → False := by
    rintro r e as' hm ⟨a, ha, _, hv⟩
    obtain ⟨zs, h1, h2, h3⟩ := trace_error (cur := cur) hm (Exprs.Ev.err ha hv)
    obtain ⟨t', h4, h5⟩ := steps L hcn hq hc.1 h2 (h1 ▸ hr)
    refine trace_absurd h5 ⟨_, h3.choose_spec.1, h3.choose_spec.2⟩ fun ρ hρ e he => ?_
    rcases List.mem_append.1 he with he | he
    · exact (hc.2 t' h4).1 ρ hρ e (List.mem_append.2 (.inl he))
    · obtain ⟨y, hyy, he⟩ := List.mem_flatMap.1 he
      obtain ⟨_, _, c, f, t, as, d, n, is, l, _, _, _, ha⟩ := Each.of_mem hy y hyy
      exact aggArgs_fine ha (fun e he => (hc.2 t' h4).1 ρ hρ e (List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨y, hyy, rfl⟩, he⟩)))) e he
  rcases hk with ⟨e, h, rfl⟩ | ⟨kv, kk, hk, hkk, hg⟩
  · cases h with
    | err hm h =>
      obtain ⟨a, ha, hv⟩ := exprs_error h
      exact (fail (as' := [a]) hm ⟨a, List.mem_append.2 (.inl ha), .head _, hv⟩).elim
  · have hsub : ∀ {k r}, r ∈ (((l.zip kv).filter fun r => r.2 = k).map (·.1)) → r ∈ l := fun h => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact (List.of_mem_zip (List.mem_filter.1 hy).1).1
    have noarg : ∀ {k c a e}, (c, a) ∈ aggs → ¬ ∃ r ∈ (((l.zip kv).filter fun r => r.2 = k).map (·.1)), Exprs.Ev (meaning D w node) x o r (aggArgs (c, a)) (.error e) := by
      rintro k c a e hm ⟨r, hr', h⟩
      obtain ⟨b, hb, hv⟩ := exprs_error h
      exact fail (as' := [b]) (hsub hr') ⟨b, List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨_, hm, hb⟩)), .head _, hv⟩
    cases res with
    | error e =>
      cases hg with
      | err hkm h =>
        rename_i k
        cases h with
        | err hm h =>
          obtain ⟨PP, outs, h1, h2, h3⟩ := group_error hp hm h (noarg hm)
          obtain ⟨vss, h4, _⟩ := agg_core hcn hy hlk L hc hq hr hk hkk (F := fun k' => if k' = k then PP else (((l.zip kv).filter fun r => r.2 = k').map (·.1)).map fun _ => (aggs.flatMap aggArgs).map fun _ => none)
            (outs := fun k' => if k' = k then outs else aggs.map fun _ => none) fun k' _ => by
              by_cases e : k' = k
              · subst e; simp only [↓reduceIte]; exact ⟨h1, h2⟩
              · simp only [e, ↓reduceIte]; exact ⟨picked_none _ _, chosen_none _ _⟩
          obtain ⟨vs, _, h5, _⟩ := Each.of_mem (Each.flip h4) k hkm
          simp only [↓reduceIte] at h5
          obtain ⟨v, _, h6⟩ := Each.of_mem (Each.flip h5) _ h3
          cases h6 _ rfl
    | ok g =>
      have hg := groups_each hg
      have hnd : kk.Nodup := by
        split at hkk
        · subst hkk; simp
        · exact hkk.1
      have hkl : ∀ k ∈ kk, k.length = keys.length := fun k h => by
        split at hkk
        · rename_i e; subst e hkk; rw [List.mem_singleton.1 h]; rfl
        · obtain ⟨r, _, h⟩ := Each.of_mem (argRows_each hk) k ((hkk.2 k).1 h); simpa using exprs_length h
      obtain ⟨f, rfl, hf⟩ := Each.function hnd hg
      have : ∀ k, ∃ y : List (List Pick) × List Value, k ∈ kk →
          (PickedRows (meaning D w node) x o (aggs.flatMap aggArgs) (((l.zip kv).filter fun r => r.2 = k).map (·.1)) y.1 ∧
          Chosen (meaning D w node) aggs y.1 (y.2.map fun v => some (.ok v))) ∧ y.2.length = aggs.length ∧
          f k = (Asn.of (keys.map (·.1.id)) k).with (.of (aggs.map (·.1.id)) y.2) := fun k => by
        by_cases hm : k ∈ kk
        · obtain ⟨vs, h1, h2⟩ := hf k hm
          obtain ⟨PP, h3⟩ := group_ok hp h1
          exact ⟨(PP, vs), fun _ => ⟨h3, aggs_length h1, h2⟩⟩
        · exact ⟨default, fun h => absurd h hm⟩
      obtain ⟨y, hy'⟩ := Classical.axiomOfChoice this
      obtain ⟨vss, h1, h2⟩ := agg_core hcn hy hlk L hc hq hr hk hkk (F := fun k => (y k).1) (outs := fun k => (y k).2.map fun v => some (.ok v))
        fun k hk => (hy' k hk).1
      have h3 : vss = kk.map fun k => (y k).2 := by
        refine Each.eq_map (Each.mono (fun k vs h => ?_) h1)
        have := Each.eq_map (f := id) (Each.mono (fun a b h => Except.ok.inj (h _ rfl) ▸ rfl) (Each.map_left.2 h.1))
        simpa using this.symm
      subst h3
      refine ⟨_, _, rfl, h2, ?_⟩
      have hd := distinct_nodup.1 hd
      simp only [List.map_append, List.map_map] at hd
      obtain ⟨hd1, hd2, hd3⟩ := List.nodup_append.1 hd
      rw [zip_self]
      refine Each.of_map _ _ fun k hk => ?_
      obtain ⟨_, h4, h5⟩ := hy' k hk
      rw [h5]
      have e1 := reads_of (cols := keys.map (·.1)) (vs := k) (by simpa using hd1) (by simp [hkl k hk])
      have e2 := reads_of (cols := aggs.map (·.1)) (vs := (y k).2) (by simpa using hd2) (by simp [h4])
      simp only [List.map_map] at e1 e2
      have := Reads.with e1 e2 fun c hc => ?_
      · simpa [slots, Function.comp_def] using this
      · simp only [slots, List.mem_map, List.map_map, Function.comp, Option.some.injEq] at hc
        obtain ⟨a, ha, rfl⟩ := hc
        exact of_none fun h => hd3 _ (List.mem_map.2 ⟨a, ha, rfl⟩) _ h rfl

end Flowtract.GoogleSql.Tree
