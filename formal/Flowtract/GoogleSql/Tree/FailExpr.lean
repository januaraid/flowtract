import Flowtract.GoogleSql.Tree.RealTree
import Flowtract.GoogleSql.Tree.Fails

/-!
# Flowtract.GoogleSql.Tree.FailExpr — an error of the tree for what fails below an expression

A subquery or an external call inside an expression has become an operator below it (`Hoist`). `Hoist.Fails` says where such an operator
stops without a result. `RFail`: then a part of the expression that is computed apart from it (`Apart`) has an error in the tree, and so
has the expression (`apart_error`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Source Err Res Value Table Each EDen Rel OkOn Breaks AggCall)

/-- 意味: 式とは別に計算される部分がエラーになれば、式にもエラーが許される。その部分の値を必要としない行でも同じ。 -/
theorem apart_error {M : Meaning} {x : Ctx} {o r : Asn} {a p : Expr} [hM : M.Whole] (h : Apart M a p) {e : Err} (hp : Expr.Ev M x o r p (.error e)) :
    Expr.Ev M x o r a (.error e) := by
  induction h with
  | sub | extern _ => exact hp
  | inside h => exact (hM.inside _ _ h).elim
  | operand hk _ ih => exact .inErr hk (ih hp)
  | call ha h ih =>
    rename_i f _ _ _ _
    by_cases hf : f.name ∈ lazyNames
    · exact .early hf ha h hp
    · exact .callErr hf (.err ha (ih hp))
  | cast _ ih => exact .castErr (ih hp)
  | makeStruct ha _ ih => exact .makeErr (.err ha (ih hp))
  | getField _ ih => exact .getErr (ih hp)
  | withExpr _ ih => exact .withExpr (ih hp)

section
variable (w : World) (G : Core.Reading) (F : String → Row → Prop) (node : String) (ρo : Row)

/-- 意味: 行 `ρ` の上で、下に置いた演算が、値を足さずに止まること。 -/
def Hoist.Fails (h : Hoist) (ρ : Row) : Prop :=
  match h with
  | .sub k q => q.Fails w G F node ρ ∨ ∃ t, q.Runs w G node ρ t ∧ (Core.Den.subVal k ⟨t, true, [], [], []⟩).ok = false
  | .call f as => (∃ e ∈ as, (evalAt w.env ρo ρ e).ok = false) ∨ Core.OkOn w ρo as [ρ] ∧
      ∃ a, w.Answers node f [] [Core.rowOf (Core.exprsOf w.env ρo.full as) ρ] a ∧ (Core.oneValue a).ok = false
  | .value e => (evalAt w.env ρo ρ e).ok = false
  | .fresh _ => False

/-- 意味: 演算の並びのどれかが、それより前の演算が値を足した行の上で止まること。 -/
def HFails : List Hoist → Row → Prop
  | [], _ => False
  | h :: hs, ρ => h.Fails w G F node ρo ρ ∨ ∃ v, h.Ran w G node ρo ρ v ∧ HFails hs (ρ ++ [v])
end

variable {D : Decls} {w : World} {G : Core.Reading} {F : String → Row → Prop} {node : String} {ρo : Row}

theorem HFails.split : ∀ {hs hs' : List Hoist} {ρ : Row}, HFails w G F node ρo (hs ++ hs') ρ →
    HFails w G F node ρo hs ρ ∨ ∃ ρ', HRuns w G node ρo hs ρ ρ' ∧ HFails w G F node ρo hs' ρ'
  | [], _, ρ, h => .inr ⟨ρ, rfl, h⟩
  | _ :: _, _, _, .inl h => .inl (.inl h)
  | _ :: _, _, _, .inr ⟨v, h1, h⟩ => by
    rcases HFails.split h with h | ⟨ρ', h2, h3⟩
    · exact .inl (.inr ⟨v, h1, h⟩)
    · exact .inr ⟨ρ', ⟨v, h1, h2⟩, h3⟩

/-- A failure of one hoisted operator is one of its input, or on a row of it. -/
theorem over_fails {h : Hoist} {n : Nat} {q : Rel} (hf : (h.over n q).Fails w G F node ρo) :
    q.Fails w G F node ρo ∨ ∃ u, q.Runs w G node ρo u ∧ ∃ ρ ∈ u, h.Fails w G F node ρo ρ := by
  match h, hf with
  | .sub k s, .inl h | .call f as, .inl h | .value e, .inl h | .fresh _, .inl h => exact .inl h
  | .fresh f, .inr ⟨u, _, .inl ⟨_, _, _, _, he, _⟩⟩ => cases he
  | .fresh f, .inr ⟨u, _, .inr ⟨_, _, _, _, _, _, s, sh, _, i, _, h⟩⟩ => rw [fresh_run] at h; cases h
  | .sub k s, .inr ⟨u, h1, r, hr, h2⟩ => exact .inr ⟨u, h1, r, hr, h2⟩
  | .call f as, .inr ⟨u, h1, .inl ⟨_, r, hr, h2⟩⟩ => exact .inr ⟨u, h1, r, hr, .inl h2⟩
  | .call f as, .inr ⟨u, h1, .inr ⟨r, hr, h2⟩⟩ => exact .inr ⟨u, h1, r, hr, .inr h2⟩
  | .value e, .inr ⟨u, h1, h2⟩ =>
    rcases h2.append with h2 | ⟨_, r, hr, e', he, h2⟩
    · exact (h2.columns fun e he => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 he; exact .inl ⟨i, rfl⟩).elim
    · cases List.mem_singleton.1 he; exact .inr ⟨u, h1, r, hr, h2⟩

/-- **Where a list of hoisted operators stops**: in the input, or on a row of it. -/
theorem hoist_fails : ∀ (hs : List Hoist) (n : Nat) (q : Rel), (∀ u, q.Runs w G node ρo u → ∀ ρ ∈ u, ρ.length = n) → (hoist hs n q).Fails w G F node ρo →
    q.Fails w G F node ρo ∨ ∃ u, q.Runs w G node ρo u ∧ ∃ ρ ∈ u, HFails w G F node ρo hs ρ
  | [], _, _, _, h => .inl h
  | h :: hs, n, q, hn, hf => by
    have back : ∀ m, (h.over n q).Runs w G node ρo m → ∃ u v, q.Runs w G node ρo u ∧ Each (HRuns w G node ρo [h]) u v ∧ v.Perm m :=
      fun m hm => hoist_runs [h] n q hn hm
    rcases hoist_fails hs (n + 1) (h.over n q) (fun m hm ρ hρ => by
      obtain ⟨u, v, h1, h2, h3⟩ := back m hm
      obtain ⟨a, ha, _, _, e⟩ := Each.of_mem h2 _ (h3.mem_iff.2 hρ)
      rw [show ρ = _ from e]; simp [hn u h1 a ha]) hf with h1 | ⟨m, h1, ρ, hρ, h2⟩
    · rcases over_fails h1 with h1 | ⟨u, h1, ρ, hρ, h2⟩
      · exact .inl h1
      · exact .inr ⟨u, h1, ρ, hρ, .inl h2⟩
    · obtain ⟨u, v, h3, h4, h5⟩ := back m h1
      obtain ⟨a, ha, y, hy, e⟩ := Each.of_mem h4 _ (h5.mem_iff.2 hρ)
      cases (show ρ = _ from e)
      exact .inr ⟨u, h3, a, ha, .inr ⟨y, hy, h2⟩⟩

/-! ## Expressions -/

section
variable (M : Meaning) (x : Ctx) (o : Asn) (w : World) (G : Core.Reading) (F : String → Row → Prop) (node : String) (ρo : Row)

/-- 意味: 式 `a` のために下に置いた演算 `hs` が止まれば、木では、`a` の中の別に計算される部分にエラーが許されること。 -/
def RFail (cur : Slots) (a : Expr) (hs : List Hoist) : Prop :=
  ∀ ρ r, HFails w G F node ρo hs ρ → Reads cur r ρ → ∃ p e, Apart M a p ∧ Expr.Ev M x o r p (.error e)

def RLFail (cur : Slots) (as : List Expr) (hs : List Hoist) : Prop :=
  ∀ ρ, HFails w G F node ρo hs ρ → ∃ a ∈ as, ∀ r, Reads cur r ρ → ∃ p e, Apart M a p ∧ Expr.Ev M x o r p (.error e)

/-- 意味: 計画が結果を返さずに止まれば、木の走査に、何かのエラーが許されること。 -/
def RSFail (O : Outer) (s : Scan) (P : Plan) : Prop :=
  ∀ o ρo, Sees O o ρo → P.rel.Fails w G F node ρo → ∃ e, Scan.Ev M x o s (.error e)
end

variable {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots}

theorem RLFail.nil : RLFail M x o w G F node ρo cur [] [] := fun _ h => h.elim

theorem RFail.nil {a : Expr} : RFail M x o w G F node ρo cur a [] := fun _ _ h => h.elim

theorem RLFail.append {as as' : List Expr} {hs hs' : List Hoist}
    (h : RLFail M x o w G F node ρo cur as hs) (h' : RLFail M x o w G F node ρo (cur ++ hs.map fun _ => none) as' hs') :
    RLFail M x o w G F node ρo cur (as ++ as') (hs ++ hs') := by
  intro ρ hh
  rcases hh.split with hh | ⟨ρ', h1, hh⟩
  · obtain ⟨a, ha, h⟩ := h ρ hh; exact ⟨a, List.mem_append_left _ ha, h⟩
  · obtain ⟨ext, rfl, hx⟩ := h1.ext
    obtain ⟨a, ha, h⟩ := h' _ hh; exact ⟨a, List.mem_append_right _ ha, fun r hr => h r (hr.nones hx)⟩

theorem RFail.one {a : Expr} {hs : List Hoist} (h : RFail M x o w G F node ρo cur a hs) : RLFail M x o w G F node ρo cur [a] hs :=
  fun ρ hh => ⟨a, .head _, fun r => h ρ r hh⟩

theorem RLFail.cons {a : Expr} {as : List Expr} {hs hs' : List Hoist}
    (h : RFail M x o w G F node ρo cur a hs) (h' : RLFail M x o w G F node ρo (cur ++ hs.map fun _ => none) as hs') :
    RLFail M x o w G F node ρo cur (a :: as) (hs ++ hs') := h.one.append h'

/-- An operand without a value on the row the operators below have made: the tree permits an error. -/
theorem RLSim.errs {as : List Expr} {es : List Core.Expr} {hs : List Hoist} (h : RLSim M x o w G node ρo cur as es hs) {r : Asn} {ρ : Row}
    (hb : Beside w G node ρo cur hs r ρ) (he : ∃ e ∈ es, (evalAt w.env ρo ρ e).ok = false) : ∃ e, Exprs.Ev M x o r as (.error e) := by
  obtain ⟨ρ0, ρ1, tail, rfl, h1, h2⟩ := hb
  obtain ⟨rs, h3, h4⟩ := h ρ0 ρ1 r h1 h2 tail
  rcases tells_all (Each.map_left.1 h3) with ⟨h5, -⟩ | ⟨-, e, h5⟩
  · obtain ⟨e, he, h6⟩ := he
    have := h5 _ (List.mem_map_of_mem he); rw [h6] at this; cases this
  · exact ⟨e, operands_error h4 h5⟩

theorem rfail_extern {f : Fn} {t : Ty} {as : List Expr} {es : List Core.Expr} {hs : List Hoist} {c : Callee}
    (hn : f.name ∉ lazyNames) (hc : scalarCallee D f = some c)
    (L : RLSim (meaning D w node) x o w G node ρo cur (valueArgs as) es hs) (L' : RLFail (meaning D w node) x o w G F node ρo cur (valueArgs as) hs) :
    RFail (meaning D w node) x o w G F node ρo cur (.call f t as) (hs ++ [.call c es]) := by
  intro ρ r hh hr
  rcases hh.split with hh | ⟨ρ', h1, hh⟩
  · obtain ⟨a, ha, H⟩ := L' ρ hh
    obtain ⟨p, e, h2, h3⟩ := H r hr
    exact ⟨p, e, .call ha h2, h3⟩
  · have hap : Apart (meaning D w node) (.call f t as) (.call f t as) := .extern ⟨hn, by rw [hc]; rfl⟩
    rcases hh with hh | ⟨_, _, hh⟩
    · rcases hh with he | ⟨h2, a, ⟨s, hs', rfl⟩, h3⟩
      · obtain ⟨e, h2⟩ := L.errs ⟨ρ, ρ', [], by simp, h1, hr⟩ he
        exact ⟨_, e, hap, .callErr hn h2⟩
      · have h4 := L.vals ⟨ρ, ρ', [], by simp, h1, hr⟩ (h2 ρ' (List.mem_singleton.2 rfl))
        have h5 : ∃ e, oneRes (w.ext s c ⟨[], [Core.rowOf (Core.exprsOf w.env ρo.full es) ρ']⟩) = .error e := by
          unfold oneRes; unfold Core.oneValue at h3
          split at h3 <;> first | (simp [EDen.pure] at h3; done) | exact ⟨_, by simp_all; rfl⟩ | skip
          all_goals (split <;> first | exact ⟨_, rfl⟩ | simp_all)
        obtain ⟨e, h5⟩ := h5
        refine ⟨_, e, hap, .call hn h4 ?_⟩
        simp only [meaning, hc]
        exact ⟨s, hs', by rw [← h5]; simp only [Core.rowOf, Core.exprsOf, List.map_map]; rfl⟩
    · exact hh.elim

/-- A new value never fails. -/
theorem rfail_fresh {a : Expr} {g : Core.FreshFn} : RFail M x o w G F node ρo cur a [.fresh g] := fun _ _ h => by
  rcases h with h | ⟨_, _, h⟩ <;> exact h.elim

/-! ## Subqueries -/

theorem const_fails : ∀ {outs : List Hoist} {vs : List Value} {ρ : Row}, Each (Const ρo) outs vs → HFails w G F node ρo outs ρ → False
  | [], _, _, _, h => h
  | _ :: _, _ :: _, _, ⟨⟨j, rfl, hj⟩, _⟩, .inl h => by
    have h : (evalAt w.env ρo _ (.outer j)).ok = false := h
    rw [evalAt, outer_pure hj] at h; cases h
  | _ :: _, _ :: _, _, ⟨_, hc⟩, .inr ⟨_, _, h⟩ => const_fails hc h

/-- The columns from two levels out never fail: a failure is one of what comes after them. -/
theorem Handing.fails {n : Nat} {ps : List (Col × Bool)} {cols : List (Col × Nat)} {outs hs : List Hoist} (h : Handing o ρo cur n ps cols outs)
    {r : Asn} {ρ ext : Row} (hr : Reads cur r ρ) (hn : (ρ ++ ext).length = n) (hh : HFails w G F node ρo (outs ++ hs) (ρ ++ ext)) :
    ∃ ρ1, Hands o r ρ1 ps cols ∧ HFails w G F node ρo hs ρ1 := by
  rcases hh.split with hh | ⟨ρ1, h1, hh⟩
  · obtain ⟨_, h1, _⟩ := h; exact (const_fails h1 hh).elim
  · exact ⟨ρ1, h.real hr hn h1, hh⟩

theorem rfail_subquery {t : Ty} {k : Core.SubKind} {kind : String} {ps : List (Col × Bool)} {s : Scan} {cols : List (Col × Nat)}
    {types : List Core.SqlType} {P : Plan} (hk : (kind = "SCALAR" ∧ k = .scalar) ∨ (kind = "EXISTS" ∧ k = .exists))
    {outs : List Hoist} (hc : Handing o ρo cur cur.length ps cols outs)
    (h : RSSim M x w G node ⟨cols, types⟩ s P) (h' : RSFail M x w G F node ⟨cols, types⟩ s P) :
    RFail M x o w G F node ρo cur (.subquery t kind ps none s) (outs ++ [.sub k P.rel]) := by
  intro ρ r hh hr
  obtain ⟨ρ1, hands, hh | ⟨_, _, hh⟩⟩ := hc.fails (ext := []) hr (by simpa using hr.1) (by simpa using hh)
  · obtain ⟨p, hp⟩ := hands.exists
    rcases hh with hh | ⟨t1, h1, h2⟩
    · obtain ⟨e, he⟩ := h' p ρ1 (hands.sees hp) hh
      exact ⟨_, e, .sub, .subErr hp he⟩
    · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨l, t', h4, h5, h6, -⟩ := h p ρ1 t1 (hands.sees hp) h1
        have h7 : l.length = t1.length := (Each.length h6).trans (perm_of_order h4).length_eq
        match t1, l, h2, h7 with
        | [], _, h2, _ | [_], _, h2, _ => simp [Core.Den.subVal] at h2
        | _ :: _ :: _, a :: b :: l, _, _ => exact ⟨_, _, .sub, .scalarMany hp h5⟩
      · simp [Core.Den.subVal] at h2
  · exact hh.elim

/-- An expression of a type that measures nothing and has no other error always has a value. -/
theorem breaks_static {es : List Core.Expr} {u : Table} (h : Breaks w ρo es u) (hs : ∀ e ∈ es, e.static = true ∧ e.sizes = []) : False := by
  obtain ⟨⟨os, ts, us, ho, hu, ht⟩, ρ, hρ, e, he, h⟩ := h
  have : ∃ t, e.type? os ts = some t := by
    clear h hs hu
    induction es generalizing us with
    | nil => cases he
    | cons a es ih =>
      simp only [Core.Expr.types?] at ht
      split at ht; rotate_left; · cases ht
      cases he with
      | head => exact ⟨_, ‹_›⟩
      | tail _ he => exact ih _ ‹_› he
  obtain ⟨t, ht⟩ := this
  have h1 := Core.Expr.static_errs w.env (Core.cellsTyped_full.2 ho) (Core.cellsTyped_full.2 (hu ρ hρ)) e ht (hs e he).1
  have h2 := e.size_errs w.env ρo.full ρ.full
  rw [(hs e he).2] at h2
  have h3 : (e.eval w.env ρo.full ρ.full).errs = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by
    obtain ⟨k, rfl⟩ := h1 a ha; cases h2 k ha
  rw [e.eval_good _ _ _ h3] at h; cases h

/-- A failure of an aggregation over all rows of a subquery. -/
theorem over_breaks {e : Core.Expr} {aggs : List AggCall} {q : Rel} (hs : e.static = true ∧ e.sizes = [])
    (ha : ∀ a ∈ aggs, ∀ e ∈ a.args, e.static = true ∧ e.sizes = []) (h : (over e aggs q).Fails w G F node ρo) :
    q.Fails w G F node ρo ∨ ∃ u, q.Runs w G node ρo u ∧ ∃ a ∈ aggs, a.fn.Breaks w node (argRows w ρo a u) := by
  rcases h with (h | ⟨u, h1, h2 | ⟨_, g, hg, h2⟩⟩) | ⟨u, _, h2⟩
  · exact .inl h
  · exact (breaks_static h2 fun e he => by
      obtain ⟨a, h3, h4⟩ := List.mem_flatMap.1 (by simpa using he); exact ha a h3 e h4).elim
  · obtain rfl : g = ([], u) := by simpa [Core.Den.keptGroups, Core.exprsOf] using hg
    exact .inr ⟨u, h1, h2⟩
  · exact (breaks_static h2 fun e' he => by cases List.mem_singleton.1 he; exact hs).elim

theorem over_one {e : Core.Expr} {aggs : List AggCall} {q : Rel} {t : Table} (h : (over e aggs q).Runs w G node ρo t) :
    (Core.Den.subVal .scalar ⟨t, true, [], [], []⟩).ok = true := by
  obtain ⟨_, _, _, _, _, rfl⟩ := over_runs h; rfl

theorem rfail_in {t : Ty} {kind : String} (hk : Compares kind) {ps : List (Col × Bool)} {a : Expr} {e : Core.Expr} {s : Scan} {cols : List (Col × Nat)} {types : List Core.SqlType} {P : Plan}
    {hs outs : List Hoist} (ha : RSim M x o w G node ρo cur a e hs) (hf : RFail M x o w G F node ρo cur a hs)
    (hc : Handing o ρo cur (cur.length + hs.length + 1) ps cols outs)
    (h' : RSFail M x w G F node ⟨cols, types⟩ s P) :
    RFail M x o w G F node ρo cur (.subquery t kind ps (some a) s) (hs ++ .value e :: outs ++ [.sub .scalar (inSub (cur.length + hs.length) P.rel)]) := by
  intro ρ r hh hr
  rw [List.append_assoc] at hh
  rcases hh.split with hh | ⟨ρ1, h01, hh | ⟨v, ⟨_, rfl⟩, hh⟩⟩
  · obtain ⟨p, e, h1, h2⟩ := hf ρ r hh hr
    exact ⟨p, e, .operand hk h1, h2⟩
  · obtain ⟨res, h1, h2⟩ := ha ρ ρ1 r h01 hr []
    rw [List.append_nil] at h1
    match res, h1, h2 with
    | .error e, _, h2 => exact ⟨_, e, .sub, .inErr hk h2⟩
    | .ok _, h1, _ => exact absurd h1.ok.1 (by rw [show (evalAt w.env ρo ρ1 e).ok = false from hh]; exact Bool.false_ne_true)
  obtain ⟨ext, rfl, hx⟩ := h01.ext
  obtain ⟨ρ2, hands, (hh | ⟨t1, h1, h2⟩) | ⟨_, _, hh⟩⟩ := hc.fails (ext := ext ++ [valOf w.env ρo (ρ ++ ext) e]) hr (by simp [hr.1, hx]; omega)
    (by rw [← List.append_assoc (as := ρ)]; exact hh)
  · obtain ⟨p, hp⟩ := hands.exists
    rcases over_breaks ⟨rfl, rfl⟩ (by simp [inEq]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩) hh with hh | ⟨u, _, a, ha, s, sh, _, h2⟩
    · obtain ⟨e, he⟩ := h' p _ (hands.sees hp) hh
      exact ⟨_, e, .sub, .subErr hp he⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> cases h2
  · rw [over_one h1] at h2; cases h2
  · exact hh.elim

end Flowtract.GoogleSql.Tree
