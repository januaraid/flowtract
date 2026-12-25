import Flowtract.GoogleSql.Tree.Sim

/-!
# Flowtract.GoogleSql.Tree.SimExpr — every form of expression

For every form the conversion accepts: if its parts have the values the tree permits, so has the whole.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Source Err Res Value Table Each)

variable {D : Decls} {w : World} {db : Source} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots}

/-- The row has values in these columns only. -/
def Asn.Within (cols : List Col) (r : Asn) : Prop := ∀ i, i ∉ cols.map (·.id) → r i = none

/-- **What is computed apart does not fail where the plan is clean**, whether the expression around it needs it or not.

意味: 下に置いた演算 `hs` のどれもエラーに出会わない行では、式 `a` の中の、別に計算される部分は、どれも失敗しない。IF や CASE が、その部分を
必要としない行でも同じである。 -/
def Quiet (M : Meaning) (x : Ctx) (o : Asn) (w : World) (db : Source) (node : String) (ρo : Row) (cur : Slots) (a : Expr) (hs : List Hoist) : Prop :=
  ∀ ρ, HClean w db node ρo hs ρ → ∀ r, Reads cur r ρ → ∀ p e, Apart M a p → ¬ Expr.Ev M x o r p (.error e)
def LQuiet (M : Meaning) (x : Ctx) (o : Asn) (w : World) (db : Source) (node : String) (ρo : Row) (cur : Slots) (as : List Expr) (hs : List Hoist) : Prop :=
  ∀ ρ, HClean w db node ρo hs ρ → ∀ r, Reads cur r ρ → ∀ a ∈ as, ∀ p e, Apart M a p → ¬ Expr.Ev M x o r p (.error e)

theorem LQuiet.nil : LQuiet M x o w db node ρo cur [] [] := fun _ _ _ _ _ h => by cases h
theorem LQuiet.cons {a : Expr} {as : List Expr} {hs hs' : List Hoist} (h : Quiet M x o w db node ρo cur a hs)
    (h' : LQuiet M x o w db node ρo (cur ++ hs.map fun _ => none) as hs') : LQuiet M x o w db node ρo cur (a :: as) (hs ++ hs') := by
  intro ρ hc r hr b hb
  rcases List.mem_cons.1 hb with rfl | hb
  · exact h ρ hc.left r hr
  · obtain ⟨ρ', h1⟩ := HClean.exists hc.left
    obtain ⟨ext, rfl, hx⟩ := h1.ext
    exact h' _ (hc.right h1) r (hr.nones hx) b hb

/-- A part that is computed apart is a column of the plan, and a column does not fail. -/
theorem ESim.column {a : Expr} {i : Nat} {hs : List Hoist} (h : ESim M x o w db node ρo cur a (.col i) hs) (hi : i < cur.length + hs.length)
    {ρ : Row} (hc : HClean w db node ρo hs ρ) {r : Asn} (hr : Reads cur r ρ) {e : Err} : ¬ Expr.Ev M x o r a (.error e) := fun hv => by
  obtain ⟨ρ', h1, h2⟩ := h ρ hc r _ hr hv
  obtain ⟨ext, rfl, hx⟩ := h1.ext
  have hl : i < (ρ ++ ext).length := by rw [List.length_append, hr.1, hx]; exact hi
  have := h2 [] (by
    rw [List.append_nil]; unfold Fine
    simp only [Core.Expr.eval, Core.cellAt_full (List.getElem?_eq_getElem hl)]; rfl)
  cases this

/-- What a subquery, or any scan, has to satisfy: every outcome is a table of the plan.

意味: 走査に許されるどの結果も成功で、計画の、書かれたとおりの評価が許すテーブルと、行ごとに一致すること（計画がエラーに出会わないとき）。 -/
def SSim (M : Meaning) (x : Ctx) (w : World) (db : Source) (node : String) (O : Outer) (s : Scan) (P : Plan) : Prop :=
  ∀ o ρo res, Sees O o ρo → P.rel.DocClean w db node ρo → Scan.Ev M x o s res →
    ∃ l t, res = .ok l ∧ P.rel.Doc w db node ρo t ∧ Each (Reads (slots P.cols)) l t ∧ ∀ r ∈ l, r.Within P.cols

theorem has_val {ρ : Row} {e : Core.Expr} {v : Value} (h : Fine w.env ρo ρ e → valOf w.env ρo ρ e = v) : Has w ρo ρ e (.ok v) :=
  fun hf => by rw [h hf]

theorem esim_lit {t : Ty} {l : Lit} {e : _} {f : _} {v : Value} {s : Core.SqlType} (h : l.value? = some v) :
    ESim M x o w db node ρo cur (.lit t l e f) (.lit s v) [] := by
  intro ρ _ r res _ hv
  cases hv with | lit h' => rw [h] at h'; cases h'; exact ⟨ρ, rfl, fun _ => has_val fun _ => rfl⟩

theorem val_col {ρ : Row} {i : Nat} {v : Value} (h : ρ[i]? = some v) (tail : Row) : valOf w.env ρo (ρ ++ tail) (.col i) = v := by
  have : (ρ ++ tail)[i]? = some v := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
  simp only [valOf, Core.Expr.eval, Core.cellAt_full this]; rfl

theorem esim_col {c : Col} {i : Nat} (h : place cur c = .ok i) : ESim M x o w db node ρo cur (.col c false) (.col i) [] := by
  intro ρ _ r res hr hv
  obtain ⟨v, h1, h2⟩ := hr.place h
  cases hv with | col h' => rw [h1] at h'; cases h'; exact ⟨ρ, rfl, fun tail => has_val fun _ => val_col h2 tail⟩

theorem esim_outer {O : Outer} {c : Col} {i : Nat} (hO : Sees O o ρo) (h : (c, i) ∈ O.cols) :
    ESim M x o w db node ρo cur (.col c true) (.outer i) [] := by
  intro ρ _ r res _ hv
  obtain ⟨v, h1, h2⟩ := hO c i h
  cases hv with | outer h' =>
    rw [h1] at h'; cases h'
    exact ⟨ρ, rfl, fun tail => has_val fun _ => by simp only [valOf, Core.Expr.eval, Core.cellAt_full h2]; rfl⟩

theorem esim_colExpr {O : Outer} {c : Col} {k : Bool} {e : Core.Expr} (hO : Sees O o ρo) (h : colExpr O cur c k = .ok e) :
    ESim M x o w db node ρo cur (.col c k) e [] := by
  unfold colExpr at h
  cases k with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Except.ok.injEq] at h
    obtain ⟨i, h1, rfl⟩ := h; exact esim_col h1
  | true =>
    simp only [↓reduceIte] at h
    split at h
    · rename_i c' i hf
      split at h
      · rename_i e'; cases h; subst e'; exact esim_outer hO (List.mem_of_find?_eq_some hf)
      · simp at h
    · simp at h

/-! ## Calls -/

theorem picked {ρ : Row} {r : Asn} {a : Expr} {res : Res} (hr : Reads cur r ρ) (h : Expr.Ev M x o r a res) :
    Picked M x o cur ρ a (some (r, res)) := fun _ _ e => by cases e; exact ⟨hr, h⟩
theorem operands_picks {ρ : Row} {r : Asn} (hr : Reads cur r ρ) : ∀ {as : List Expr} {rs : List Res}, Operands.Ev M x o r as rs →
    Each (Picked M x o cur ρ) as (rs.map fun v => some (r, v))
  | _, _, .nil => trivial
  | _, _, .cons h h' => ⟨picked hr h, operands_picks hr h'⟩

theorem got_all {ρ : Row} {r : Asn} : ∀ {es : List Core.Expr} {rs : List Res}, Each (Got w ρo ρ) es (rs.map fun v => some (r, v)) →
    (∀ e ∈ es, Fine w.env ρo ρ e) → rs = es.map fun e => .ok (valOf w.env ρo ρ e)
  | [], [], _, _ => rfl
  | e :: es, v :: vs, h, hf => by
    rw [List.map_cons, ← got_all h.2 fun e he => hf e (.tail _ he), ← h.1 r _ rfl (hf e (.head _))]

/-- Where the expression meets no error, what the function permits beside its value is this value. -/
theorem Op.early_fine {t : Core.SqlType} {ρ : Row} {op : Op} {es : List Core.Expr} {e : Core.Expr} {res : Res} (he : op.expr t es = some e)
    (hf : Fine w.env ρo ρ e) (h : op.Early w.env (es.map fun e => .ok (valOf w.env ρo ρ e)) res) : res = .ok (valOf w.env ρo ρ e) := by
  have two : ∀ {g : Core.Fn} {f a b c}, g.app w.env = Core.cmp f → Fine w.env ρo ρ (.call g [a, b]) →
      Compared f (.ok (valOf w.env ρo ρ a)) (.ok (valOf w.env ρo ρ b)) c → c = .ok (valOf w.env ρo ρ (.call g [a, b])) := by
    rintro g f a b c hg hf (⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h1, h2, rfl⟩)
    · cases h
    · cases h
    · cases h1; cases h2; rw [← (fine_call hf).2, hg]; rfl
  have conn : ∀ {abs : Bool} {ds : List Core.Expr}, Fine w.env ρo ρ (.conn abs ds) → Core.OutN abs (ds.map fun d => .ok (valOf w.env ρo ρ d)) res →
      res = .ok (valOf w.env ρo ρ (.conn abs ds)) := by
    intro abs ds hf h
    unfold Fine valOf at *
    simp only [Core.Expr.eval, Core.Expr.evalList_eq] at hf ⊢
    refine (Core.EDen.conn_outN (ds := ds.map (·.eval w.env ρo.full ρ.full)) ?_ hf res).1 ?_
    · intro d hd; obtain ⟨e, _, rfl⟩ := List.mem_map.1 hd; exact e.eval_good _ _ _
    · rw [List.map_map]; exact h
  match op, es, he, h with
  | .between, [x, a, b], he, ⟨c, d, h1, h2, h3⟩ =>
    cases he
    have hc := (fine_conn hf).1
    cases two rfl (hc _ (.head _)) h1; cases two rfl (hc _ (.tail _ (.head _))) h2
    exact conn hf h3
  | .inList, x :: a :: as, he, ⟨cs, h1, h2⟩ =>
    cases he
    have hc := (fine_conn hf).1
    refine conn hf ?_
    rw [List.map_map]
    rwa [Each.eq_map (f := fun b => .ok (valOf w.env ρo ρ (.call .eq [x, b])))
      (Each.mono_mem (fun b hb c h => (two rfl (hc _ (List.mem_map_of_mem hb)) h).symm) (Each.map_left.2 h1))] at h2
  | .dateSub, [d, n], he, ⟨e, h, _⟩ =>
    cases he
    have h1 := (fine_call ((fine_call hf).1 _ (.tail _ (.head _)))).2
    exact absurd (h.symm.trans h1) (by simp)

theorem esim_call {f : Fn} {t : Ty} {as : List Expr} {es : List Core.Expr} {hs : List Hoist} {op : Op} {s : Core.SqlType} {e : Core.Expr}
    (hn : f.name ∉ lazyNames) (hc : scalarCallee D f = none) (hg : freshOf f.name = none)
    (ht : t.sql? = some s) (ho : calledOp f.name (as.filterMap partOf) f.safe (some s) es.length = some op) (he : op.expr s es = some e)
    (L : LSim (meaning D w node) x o w db node ρo cur (valueArgs as) es hs) :
    ESim (meaning D w node) x o w db node ρo cur (.call f t as) e hs := by
  intro ρ hcl r res hr hv
  have lazy : ∀ {P : Prop} {n : String}, f.name = n → n ∈ lazyNames → P := fun h h' => absurd (h ▸ h') hn
  cases hv with
  | call _ ha hm =>
    obtain ⟨ρ', h1, h2⟩ := L ρ hcl hr.1 _ (picks_ok hr ha)
    refine ⟨ρ', h1, fun tail hf => ?_⟩
    obtain ⟨h3, h4⟩ := Op.expr_value he hf
    simp only [meaning, hc, hg, ht] at hm
    obtain ⟨op', h5, rfl⟩ := hm
    have hl := Each.length (h2 tail)
    rw [List.length_map] at hl
    rw [← hl, ho] at h5; cases h5
    rw [got_ok (h2 tail) h3, h4]
  | callErr _ ha =>
    obtain ⟨a, hm, hv⟩ := exprs_error ha
    obtain ⟨ps, h3, h4⟩ := picks_one hr hm hv
    obtain ⟨ρ', h1, h2⟩ := L ρ hcl hr.1 _ h3
    exact ⟨ρ', h1, fun tail hf => (got_error (h2 tail) h4 (Op.expr_value he hf).1).elim⟩
  | callForm _ ha hm =>
    obtain ⟨-, -, op', h5, hE⟩ := hm
    cases called_early ho h5 hE
    obtain ⟨ρ', h1, h2⟩ := L ρ hcl hr.1 _ (operands_picks hr ha)
    refine ⟨ρ', h1, fun tail hf => ?_⟩
    rw [got_all (h2 tail) (Op.expr_value he hf).1] at hE
    exact Op.early_fine he hf hE
  | conn h => rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lazy h (by simp [lazyNames])
  | ifTrue h | ifElse h | ifErr h | ifBad h | caseNo h | caseWith h | caseErr h => exact lazy h (by simp [lazyNames])
  | first h | connBad h => rcases h with h | h <;> exact lazy h (by simp [lazyNames])
  | early h => exact absurd h hn

theorem hoist_last {hs : List Hoist} {h : Hoist} {ρ ρ' : Row} {v : Value} (h1 : Hoists w db node ρo hs ρ ρ') (h2 : h.One w db node ρo ρ' v) :
    Hoists w db node ρo (hs ++ [h]) ρ (ρ' ++ [v]) := h1.append ⟨v, h2, rfl⟩

theorem val_last {hs : List Hoist} {ρ ρ' : Row} (hl : ρ.length = cur.length) (h : Hoists w db node ρo hs ρ ρ') (v : Value) (tail : Row) :
    valOf w.env ρo (ρ' ++ [v] ++ tail) (.col (cur.length + hs.length)) = v := by
  obtain ⟨e, rfl, he⟩ := h.ext
  refine val_col ?_ tail
  rw [List.getElem?_append_right (by simp [hl, he]), List.length_append, hl, he, Nat.sub_self]; rfl

theorem esim_extern {f : Fn} {t : Ty} {as : List Expr} {es : List Core.Expr} {hs : List Hoist} {c : Callee}
    (hn : f.name ∉ lazyNames) (hc : scalarCallee D f = some c)
    (L : LSim (meaning D w node) x o w db node ρo cur (valueArgs as) es hs) :
    ESim (meaning D w node) x o w db node ρo cur (.call f t as) (.col (cur.length + hs.length)) (hs ++ [.call c es]) := by
  intro ρ hcl r res hr hv
  have lazy : ∀ {P : Prop} {n : String}, f.name = n → n ∈ lazyNames → P := fun h h' => absurd (h ▸ h') hn
  cases hv with
  | call _ ha hm =>
    obtain ⟨ρ', h1, h2⟩ := L ρ hcl.left hr.1 _ (picks_ok hr ha)
    have h3 := (hcl.right h1).1
    simp only [meaning, hc] at hm
    obtain ⟨s, hs', rfl⟩ := hm
    have h4 := got_ok (by simpa using h2 []) h3.1
    obtain ⟨v, hv⟩ := oneValue_ok (h3.2 s hs')
    have h5 : [Core.rowOf (Core.exprsOf w.env ρo.full es) ρ'] = [es.map (valOf w.env ρo ρ')] := by
      simp [Core.rowOf, Core.exprsOf]
    rw [h5] at hv
    refine ⟨ρ' ++ [v], hoist_last h1 ⟨s, hs', by rw [h5]; exact hv⟩, fun tail _ => ?_⟩
    rw [h4, hv, val_last hr.1 h1]; rfl
  | callErr _ ha =>
    obtain ⟨a, hm, hv⟩ := exprs_error ha
    obtain ⟨ps, h3, h4⟩ := picks_one hr hm hv
    obtain ⟨ρ', h1, h2⟩ := L ρ hcl.left hr.1 _ h3
    exact (got_error (by simpa using h2 []) h4 (hcl.right h1).1.1).elim
  | callForm _ _ hm => exact absurd (hc.symm.trans hm.1) (by simp)
  | conn h => rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lazy h (by simp [lazyNames])
  | ifTrue h | ifElse h | ifErr h | ifBad h | caseNo h | caseWith h | caseErr h => exact lazy h (by simp [lazyNames])
  | first h | connBad h => rcases h with h | h <;> exact lazy h (by simp [lazyNames])
  | early h => exact absurd h hn

/-- A call that gives a new value on every row. -/
theorem esim_fresh {f : Fn} {t : Ty} {g : Core.FreshFn} (hn : f.name ∉ lazyNames) (hc : scalarCallee D f = none) (hg : freshOf f.name = some g) :
    ESim (meaning D w node) x o w db node ρo cur (.call f t []) (.col cur.length) [.fresh g] := by
  intro ρ _ r res hr hv
  have lazy : ∀ {P : Prop} {n : String}, f.name = n → n ∈ lazyNames → P := fun h h' => absurd (h ▸ h') hn
  cases hv with
  | call _ _ hm =>
    simp only [meaning, hc, hg] at hm
    obtain ⟨v, h1, rfl⟩ := hm
    exact ⟨ρ ++ [v], ⟨v, h1, rfl⟩, fun tail _ => by rw [show cur.length = cur.length + ([] : List Hoist).length from rfl, val_last (hs := []) (ρ' := ρ) hr.1 (show Hoists w db node ρo [] ρ ρ from rfl)]⟩
  | callErr _ ha => cases ha with | err h => cases h
  | callForm _ _ hm => exact absurd (hg.symm.trans hm.2.1) (by simp)
  | conn h => rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lazy h (by simp [lazyNames])
  | caseNo h => exact lazy h (by simp [lazyNames])
  | first h | connBad h => rcases h with h | h <;> exact lazy h (by simp [lazyNames])
  | early h => exact absurd h hn

/-! ## Forms that do not evaluate all operands -/

/-- The operands a derivation has evaluated decide the value of `e`, whatever the others are. -/
def Decides (M : Meaning) (x : Ctx) (o r : Asn) (cur : Slots) (as : List Expr) (mk : List Core.Expr → Option Core.Expr) (res : Res) : Prop :=
  ∀ ρ, Reads cur r ρ → ∃ ps, Each (Picked M x o cur ρ) as ps ∧
    ∀ {w : World} {ρo ρ' : Row} {es e}, mk es = some e → Each (Got w ρo ρ') es ps → Has w ρo ρ' e res

theorem unpicked {ρ : Row} {a : Expr} : Picked M x o cur ρ a none := fun _ _ e => by cases e
theorem unpicked_all {ρ : Row} (as : List Expr) : Each (Picked M x o cur ρ) as (as.map fun _ => none) := by
  have := Each.of_map (R := Picked M x o cur ρ) id (fun _ => none) (l := as) fun _ _ => unpicked
  rwa [List.map_id] at this

theorem decides_first {r : Asn} : ∀ {as : List Expr} {res : Res}, FirstNonNull.Ev M x o r as res → as ≠ [] →
    Decides M x o r cur as firstExpr res
  | a :: as, _, .found h, _ => fun ρ hr => by
    refine ⟨_ :: _, ⟨picked hr h, unpicked_all as⟩, fun {w ρo ρ' es e} he hg => ?_⟩
    match es, hg with
    | [e1], hg => cases he; exact hg.1 _ _ rfl
    | e1 :: e2 :: es, hg =>
      simp only [firstExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
      obtain ⟨e3, _, rfl⟩ := he
      intro hf
      have := fine_ifNull hf
      have h1 := hg.1 _ _ rfl this.1
      rw [this.2.2 fun h => by rw [h] at h1; cases h1]; exact h1
  | a :: as, res, .next h h', _ => fun ρ hr => by
    by_cases hn : as = []
    · subst hn; cases h'
      refine ⟨[_], ⟨picked hr h, trivial⟩, fun {w ρo ρ' es e} he hg => ?_⟩
      match es, hg with
      | [e1], hg => cases he; exact hg.1 _ _ rfl
    · obtain ⟨ps, h1, h2⟩ := decides_first h' hn ρ hr
      refine ⟨_ :: ps, ⟨picked hr h, h1⟩, fun {w ρo ρ' es e} he hg => ?_⟩
      match es, hg with
      | [e1], hg =>
        match as, ps, hg.2, h1, hn with
        | _ :: _, _ :: _, h, _, _ => exact h.elim
      | e1 :: e2 :: es, hg =>
        simp only [firstExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
        obtain ⟨e3, he3, rfl⟩ := he
        intro hf
        have := fine_ifNull hf
        have h1 := hg.1 _ _ rfl this.1
        have h3 := this.2.1 (Except.ok.inj h1).symm
        rw [h3.2]; exact h2 he3 hg.2 h3.1
  | a :: as, _, .err h, _ => fun ρ hr => by
    refine ⟨_ :: _, ⟨picked hr h, unpicked_all as⟩, fun {w ρo ρ' es e} he hg => ?_⟩
    match es, hg with
    | [e1], hg => cases he; exact hg.1 _ _ rfl
    | e1 :: e2 :: es, hg =>
      simp only [firstExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
      obtain ⟨e3, _, rfl⟩ := he
      intro hf
      cases hg.1 _ _ rfl (fine_ifNull hf).1

theorem fine_boolish {ρ : Row} {c a b : Core.Expr} (h : Fine w.env ρo ρ (.ite c a b)) : (valOf w.env ρo ρ c).isBoolish = true := by
  have hc := (fine_ite h).1
  have ho := c.eval_good w.env ρo ρ hc
  unfold Fine valOf at *
  simp only [Core.Expr.eval, Core.EDen.ite, ho] at h
  cases hb : (c.eval w.env ρo.full ρ.full).val.isBoolish
  · simp [hb] at h
  · rfl

/-- The condition of a WHEN: true where the tree sees a match. -/
def Tests (w : World) (ρo ρ : Row) (v : Value) (test : Core.Expr → Core.Expr) : Prop :=
  ∀ e, Fine w.env ρo ρ (test e) → (valOf w.env ρo ρ (test e)).isBoolish = true → Fine w.env ρo ρ e ∧ (valOf w.env ρo ρ (test e)).isTrue = sameValue v (valOf w.env ρo ρ e) ∧
    ∃ z, Core.cmp Core.eqD [v, valOf w.env ρo ρ e] = .ok z

theorem case_sim {r : Asn} {v : Value} : ∀ {as : List Expr} {res : Res}, Case.Ev M x o r v as res → ∀ ρ, Reads cur r ρ →
    ∃ ps, Each (Picked M x o cur ρ) as ps ∧ ∀ {w : World} {ρo ρ' : Row} {test : Core.Expr → Core.Expr} {es e}, Tests w ρo ρ' v test →
      caseExpr test es = some e → Each (Got w ρo ρ') es ps → Has w ρo ρ' e res
  | _, _, .else h, ρ, hr => ⟨[_], ⟨picked hr h, trivial⟩, fun {w ρo ρ' test es e} _ he hg => by
    match es, hg with | [e1], hg => cases he; exact hg.1 _ _ rfl⟩
  | _ :: _ :: rest, _, .hit h hs h', ρ, hr => ⟨_ :: _ :: _, ⟨picked hr h, picked hr h', unpicked_all rest⟩,
    fun {w ρo ρ' test es e} ht he hg => by
      match es, hg with
      | e1 :: e2 :: es, hg =>
        simp only [caseExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
        obtain ⟨e3, _, rfl⟩ := he
        intro hf
        have := fine_ite hf
        have h1 := ht e1 this.1 (fine_boolish hf)
        have h2 : valOf w.env ρo ρ' e1 = _ := (Except.ok.inj (hg.1 _ _ rfl h1.1)).symm
        rw [h2, hs] at h1
        rw [this.2.2, ite_eq_left h1.2.1]
        exact hg.2.1 _ _ rfl (by have := this.2.1; rwa [ite_eq_left h1.2.1] at this)⟩
  | _ :: _ :: rest, _, .miss h hs h', ρ, hr => by
    obtain ⟨ps, h1, h2⟩ := case_sim h' ρ hr
    refine ⟨_ :: none :: ps, ⟨picked hr h, unpicked, h1⟩, fun {w ρo ρ' test es e} ht he hg => ?_⟩
    match es, hg with
    | e1 :: e2 :: es, hg =>
      simp only [caseExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
      obtain ⟨e3, he3, rfl⟩ := he
      intro hf
      have := fine_ite hf
      have h1 := ht e1 this.1 (fine_boolish hf)
      have h3 : valOf w.env ρo ρ' e1 = _ := (Except.ok.inj (hg.1 _ _ rfl h1.1)).symm
      rw [h3, hs] at h1
      have hn : ¬ (valOf w.env ρo ρ' (test e1)).isTrue = true := by rw [h1.2.1]; simp
      rw [this.2.2, ite_eq_right hn]
      exact h2 ht he3 hg.2.2 (by have := this.2.1; rwa [ite_eq_right hn] at this)
  | _ :: _ :: rest, _, .err h, ρ, hr => ⟨_ :: none :: _, ⟨picked hr h, unpicked, unpicked_all rest⟩,
    fun {w ρo ρ' test es e} ht he hg => by
      match es, hg with
      | e1 :: e2 :: es, hg =>
        simp only [caseExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
        obtain ⟨e3, _, rfl⟩ := he
        intro hf
        cases hg.1 _ _ rfl (ht e1 (fine_ite hf).1 (fine_boolish hf)).1⟩
  | _ :: _ :: rest, _, .bad h hb, ρ, hr => ⟨_ :: none :: _, ⟨picked hr h, unpicked, unpicked_all rest⟩,
    fun {w ρo ρ' test es e} ht he hg => by
      match es, hg with
      | e1 :: e2 :: es, hg =>
        simp only [caseExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
        obtain ⟨e3, _, rfl⟩ := he
        intro hf
        obtain ⟨h1, -, z, h2⟩ := ht e1 (fine_ite hf).1 (fine_boolish hf)
        rw [← Except.ok.inj (hg.1 _ _ rfl h1), hb] at h2; cases h2⟩

theorem tests_eq {ρ : Row} {e : Core.Expr} : Tests w ρo ρ (valOf w.env ρo ρ e) fun a => .call .eq [e, a] := by
  intro a hf _
  obtain ⟨h1, h2⟩ := fine_call hf
  refine ⟨h1 a (by simp), ?_, _, h2⟩
  simp only [List.map_cons, List.map_nil, Core.Fn.app, Core.cmp] at h2
  unfold sameValue
  generalize valOf w.env ρo ρ e = v at *
  generalize valOf w.env ρo ρ a = u at *
  generalize valOf w.env ρo ρ _ = z at *
  cases v <;> cases u <;> simp only [Core.strict2, Except.ok.injEq] at h2
  · subst h2; rfl
  · subst h2; rfl
  · subst h2; rfl
  · rename_i a b
    simp only [Option.bind_eq_bind, Option.bind_some]
    split at h2
    · rename_i c hc; cases h2; rw [hc]; cases c <;> rfl
    · cases h2

theorem lazy_parts {as : List Expr} (h : ¬ as.any (fun a => (partOf a).isSome) = true) : valueArgs as = as := by
  unfold valueArgs
  refine List.filter_eq_self.2 fun a ha => ?_
  cases hp : partOf a with
  | none => rfl
  | some _ => exact absurd (List.any_eq_true.2 ⟨a, ha, by rw [hp]; rfl⟩) h

theorem decides_conn {r : Asn} {as : List Expr} {rs : List Res} {abs : Bool} {res : Res} (h : Operands.Ev M x o r as rs)
    (h' : Core.OutN abs rs res) : Decides M x o r cur as (fun es => some (.conn abs es)) res := fun ρ hr => by
  refine ⟨_, operands_picks hr h, fun {w ρo ρ' es e} he hg => ?_⟩
  cases he
  intro hf
  have h1 := got_all hg (fine_conn hf).1
  subst h1
  unfold Fine valOf at *
  simp only [Core.Expr.eval, Core.Expr.evalList_eq] at hf ⊢
  refine (Core.EDen.conn_outN (ds := es.map (·.eval w.env ρo.full ρ'.full)) ?_ hf res).1 ?_
  · intro d hd; obtain ⟨e, _, rfl⟩ := List.mem_map.1 hd; exact e.eval_good _ _ _
  · rw [List.map_map]; exact h'

theorem decides_connBad {r : Asn} {as : List Expr} {rs : List Res} {abs : Bool} {v : Value} (h : Operands.Ev M x o r as rs)
    (hm : .ok v ∈ rs) (hv : v.isBoolish = false) : Decides M x o r cur as (fun es => some (.conn abs es)) (.error .typeMismatch) := fun ρ hr => by
  refine ⟨_, operands_picks hr h, fun {w ρo ρ' es e} he hg => ?_⟩
  cases he
  intro hf
  rw [got_all hg (fine_conn hf).1] at hm
  obtain ⟨e, he, h1⟩ := List.mem_map.1 hm
  unfold Fine at hf
  simp only [Core.Expr.eval, Core.Expr.evalList_eq] at hf
  have := (Core.EDen.conn_errs_nil.1 hf _ (List.mem_map.2 ⟨e, he, rfl⟩)).2
  cases h1
  simp only [valOf] at hv
  rw [hv] at this; cases this

/-- The forms whose operands are not all evaluated. -/
theorem esim_lazy {f : Fn} {t : Ty} {as : List Expr} {es : List Core.Expr} {hs : List Hoist} {e : Core.Expr}
    (hn : f.name ∈ lazyNames) (he : lazyExpr f.name es = some e) (L : LSim M x o w db node ρo cur as es hs)
    (ha : valueArgs as = as) (Q : LQuiet M x o w db node ρo cur as hs) : ESim M x o w db node ρo cur (.call f t as) e hs := by
  intro ρ hcl r res hr hv
  suffices D : Decides M x o r cur as (lazyExpr f.name) res by
    obtain ⟨ps, h1, h2⟩ := D ρ hr
    obtain ⟨ρ', h3, h4⟩ := L ρ hcl hr.1 _ h1
    exact ⟨ρ', h3, fun tail => h2 he (h4 tail)⟩
  cases hv with
  | early _ h1 h2 h3 => exact (Q ρ hcl r hr _ (ha ▸ h1) _ _ h2 h3).elim
  | call h | callErr h | callForm h => exact absurd hn h
  | conn h h1 h2 =>
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> (simp only [isAnd, isOr] at h; rw [h]; exact decides_conn h1 h2)
  | connBad h h1 h2 h3 =>
    rcases h with h | h <;> (simp only [isAnd, isOr] at h; rw [h]; exact decides_connBad h1 h2 h3)
  | first h h1 =>
    have hm : lazyExpr f.name = firstExpr := by
      rcases h with h | h <;> (rw [h]; funext es; simp [lazyExpr])
    rw [hm]
    by_cases ha : as = []
    · subst ha
      intro ρ hr
      refine ⟨[], trivial, fun {w ρo ρ' es e} he hg => ?_⟩
      match es, hg with | [], _ => cases he
    · exact decides_first h1 ha
  | ifTrue h h1 h2 =>
    intro ρ hr
    refine ⟨[_, _, none], ⟨picked hr h1, picked hr h2, unpicked, trivial⟩, fun {w ρo ρ' es e} he hg => ?_⟩
    match es, hg with
    | [e1, e2, e3], hg =>
      rw [h] at he; simp [lazyExpr] at he; subst he
      intro hf
      have := fine_ite hf
      have h3 : valOf w.env ρo ρ' e1 = _ := (Except.ok.inj (hg.1 _ _ rfl this.1)).symm
      have ht : (valOf w.env ρo ρ' e1).isTrue = true := by rw [h3]; rfl
      rw [this.2.2, ite_eq_left ht]
      exact hg.2.1 _ _ rfl (by have := this.2.1; rwa [ite_eq_left ht] at this)
  | ifElse h h1 hv h2 =>
    intro ρ hr
    refine ⟨[_, none, _], ⟨picked hr h1, unpicked, picked hr h2, trivial⟩, fun {w ρo ρ' es e} he hg => ?_⟩
    match es, hg with
    | [e1, e2, e3], hg =>
      rw [h] at he; simp [lazyExpr] at he; subst he
      intro hf
      have := fine_ite hf
      have h3 : valOf w.env ρo ρ' e1 = _ := (Except.ok.inj (hg.1 _ _ rfl this.1)).symm
      have ht : ¬ (valOf w.env ρo ρ' e1).isTrue = true := by rw [h3]; exact fun h => hv (Core.Value.isTrue_iff.1 h)
      rw [this.2.2, ite_eq_right ht]
      exact hg.2.2.1 _ _ rfl (by have := this.2.1; rwa [ite_eq_right ht] at this)
  | ifBad h h1 hv =>
    intro ρ hr
    refine ⟨[_, none, none], ⟨picked hr h1, unpicked, unpicked, trivial⟩, fun {w ρo ρ' es e} he hg => ?_⟩
    match es, hg with
    | [e1, e2, e3], hg =>
      rw [h] at he; simp [lazyExpr] at he; subst he
      intro hf
      have h3 := Except.ok.inj (hg.1 _ _ rfl (fine_ite hf).1)
      rw [h3, fine_boolish hf] at hv; cases hv
  | ifErr h h1 =>
    intro ρ hr
    refine ⟨[_, none, none], ⟨picked hr h1, unpicked, unpicked, trivial⟩, fun {w ρo ρ' es e} he hg => ?_⟩
    match es, hg with
    | [e1, e2, e3], hg =>
      rw [h] at he; simp [lazyExpr] at he; subst he
      intro hf
      cases hg.1 _ _ rfl (fine_ite hf).1
  | caseNo h h1 =>
    intro ρ hr
    obtain ⟨ps, h2, h3⟩ := case_sim h1 ρ hr
    refine ⟨ps, h2, fun {w ρo ρ' es e} he hg => ?_⟩
    rw [h] at he; simp [lazyExpr] at he
    intro hf
    refine h3 (test := id) (fun e hf hb => ⟨hf, ?_, ?_⟩) he hg hf <;>
    simp only [id] at hb ⊢ <;> rcases Core.boolish_cases hb true with h | h | h <;> simp only [h] <;>
      first | rfl | exact ⟨_, rfl⟩
  | caseWith h h1 h2 =>
    intro ρ hr
    obtain ⟨ps, h3, h4⟩ := case_sim h2 ρ hr
    refine ⟨_ :: ps, ⟨picked hr h1, h3⟩, fun {w ρo ρ' es e} he hg => ?_⟩
    rw [h] at he; simp [lazyExpr] at he
    match es, he, hg with
    | e1 :: e2 :: e3 :: es, he, hg =>
      intro hf
      have hx : Fine w.env ρo ρ' e1 := by
        simp only [caseExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
        obtain ⟨e4, _, rfl⟩ := he
        exact (fine_call (fine_ite hf).1).1 e1 (by simp)
      have hv := Except.ok.inj (hg.1 _ _ rfl hx)
      exact h4 (hv ▸ tests_eq) he hg.2 hf
  | caseErr h h1 =>
    intro ρ hr
    refine ⟨_ :: _, ⟨picked hr h1, unpicked_all _⟩, fun {w ρo ρ' es e} he hg => ?_⟩
    rw [h] at he; simp [lazyExpr] at he
    match es, he, hg with
    | e1 :: e2 :: e3 :: es, he, hg =>
      intro hf
      simp only [caseExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
      obtain ⟨e4, _, rfl⟩ := he
      cases hg.1 _ _ rfl ((fine_call (fine_ite hf).1).1 e1 (by simp))

/-! ## One operand -/

theorem esim_cast {t : Ty} {a : Expr} {s : Bool} {e : Core.Expr} {f : Core.Fn} {hs : List Hoist}
    (h1 : ¬ a.type = t) (hc : castOf a.type t = some f)
    (h : ESim (meaning D w node) x o w db node ρo cur a e hs) :
    ESim (meaning D w node) x o w db node ρo cur (.cast t a s) (if s then .safe f [e] else .call f [e]) hs := by
  intro ρ hcl r res hr hv
  have key : ∀ {ρ}, Fine w.env ρo ρ (if s then .safe f [e] else .call f [e]) → Fine w.env ρo ρ e ∧
      (castOp s f).value w.env [valOf w.env ρo ρ e] = .ok (valOf w.env ρo ρ (if s then .safe f [e] else .call f [e])) := by
    intro ρ hf
    cases s
    · exact ⟨(fine_call hf).1 e (.head _), (fine_call hf).2⟩
    · exact ⟨(fine_safe hf).1 e (.head _), (fine_safe hf).2⟩
  cases hv with
  | cast ha hm =>
    obtain ⟨ρ', h2, h3⟩ := h ρ hcl r _ hr ha
    refine ⟨ρ', h2, fun tail hf => ?_⟩
    obtain ⟨k1, k2⟩ := key hf
    simp only [meaning, h1, ↓reduceIte] at hm
    obtain ⟨g, hg, rfl⟩ := hm
    cases hc.symm.trans hg
    rw [← k2, Except.ok.inj (h3 tail k1)]
  | castErr ha =>
    obtain ⟨ρ', h2, h3⟩ := h ρ hcl r _ hr ha
    exact ⟨ρ', h2, fun tail hf => by cases h3 tail (key hf).1⟩

theorem esim_cast_same {t : Ty} {a : Expr} {s : Bool} {e : Core.Expr} {hs : List Hoist} (h1 : a.type = t)
    (h : ESim (meaning D w node) x o w db node ρo cur a e hs) : ESim (meaning D w node) x o w db node ρo cur (.cast t a s) e hs := by
  intro ρ hcl r res hr hv
  cases hv with
  | cast ha hm =>
    simp only [meaning, h1, ↓reduceIte] at hm
    rw [hm]; exact h ρ hcl r _ hr ha
  | castErr ha => exact h ρ hcl r _ hr ha

theorem esim_field {t : Ty} {a : Expr} {i : Nat} {e : Core.Expr} {hs : List Hoist}
    (h : ESim M x o w db node ρo cur a e hs) : ESim M x o w db node ρo cur (.getField t a i) (.call (.field i) [e]) hs := by
  intro ρ hcl r res hr hv
  cases hv with
  | getField ha hi =>
    obtain ⟨ρ', h2, h3⟩ := h ρ hcl r _ hr ha
    refine ⟨ρ', h2, fun tail hf => ?_⟩
    have := fine_call hf
    have h4 := (Except.ok.inj (h3 tail (this.1 e (.head _)))).symm
    rw [← this.2]; simp only [List.map_cons, List.map_nil, h4, Core.Fn.app, Core.strict1, hi]
  | getNull ha =>
    obtain ⟨ρ', h2, h3⟩ := h ρ hcl r _ hr ha
    refine ⟨ρ', h2, fun tail hf => ?_⟩
    have := fine_call hf
    have h4 := (Except.ok.inj (h3 tail (this.1 e (.head _)))).symm
    rw [← this.2]; simp only [List.map_cons, List.map_nil, h4, Core.Fn.app, Core.strict1]
  | getBad ha hx =>
    obtain ⟨ρ', h2, h3⟩ := h ρ hcl r _ hr ha
    refine ⟨ρ', h2, fun tail hf => ?_⟩
    have := fine_call hf
    have h4 := (Except.ok.inj (h3 tail (this.1 e (.head _)))).symm
    have h5 := this.2
    simp only [List.map_cons, List.map_nil, h4, Core.Fn.app, Core.strict1] at h5
    split at h5
    · rename_i xs; simp [hx xs rfl] at h5
    · cases h5
  | getErr ha =>
    obtain ⟨ρ', h2, h3⟩ := h ρ hcl r _ hr ha
    exact ⟨ρ', h2, fun tail hf => by cases h3 tail ((fine_call hf).1 e (.head _))⟩

/-- `STRUCT(a, b)`: every field is computed, and NULL is a value of a field. -/
theorem esim_struct {t : Ty} {as : List Expr} {names : List String} {es : List Core.Expr} {hs : List Hoist}
    (L : LSim M x o w db node ρo cur as es hs) : ESim M x o w db node ρo cur (.makeStruct t as) (.call (.struct names) es) hs := by
  intro ρ hcl r res hr hv
  cases hv with
  | makeStruct ha =>
    obtain ⟨ρ', h1, h2⟩ := L ρ hcl hr.1 _ (picks_ok hr ha)
    refine ⟨ρ', h1, fun tail hf => ?_⟩
    obtain ⟨h3, h4⟩ := fine_call hf
    rw [got_ok (h2 tail) h3, ← h4]
    simp only [Core.Fn.app] at h4 ⊢
    split at h4
    · rename_i hl; rw [ite_eq_left hl]
    · cases h4
  | makeErr ha =>
    obtain ⟨a, hm, hv⟩ := exprs_error ha
    obtain ⟨ps, h3, h4⟩ := picks_one hr hm hv
    obtain ⟨ρ', h1, h2⟩ := L ρ hcl hr.1 _ h3
    exact ⟨ρ', h1, fun tail hf => (got_error (h2 tail) h4 (fine_call hf).1).elim⟩

/-! ## Subqueries -/

theorem of_lookup {r : Asn} : ∀ {ids : List ColId} {vs : List Value} {c : ColId}, Each (fun i v => r i = some v) ids vs → c ∈ ids →
    Asn.of ids vs c = r c
  | i :: ids, v :: vs, c, h, hc => by
    unfold Asn.of
    by_cases e : c = i
    · subst e; rw [ite_eq_left rfl]; exact h.1.symm
    · rw [ite_eq_right e]; exact of_lookup h.2 ((List.mem_cons.1 hc).resolve_left e)

/-- 意味: サブクエリに渡る列 `ps` が、木の行（外側の `o`、いまの `r`）と、計画の行 `ρ` の位置 `cols` とで、同じ値を持つこと。 -/
def Hands (o r : Asn) (ρ : Row) (ps : List (Col × Bool)) (cols : List (Col × Nat)) : Prop :=
  (ps.map (·.1.id)).Nodup ∧
    Each (fun (p : Col × Bool) (q : Col × Nat) => q.1 = p.1 ∧ ∃ v, (if p.2 then o p.1.id else r p.1.id) = some v ∧ ρ[q.2]? = some v) ps cols

theorem Hands.exists {r : Asn} {ρ : Row} {ps : List (Col × Bool)} {cols : List (Col × Nat)} (h : Hands o r ρ ps cols) : ∃ p, Params o r ps p := by
  have : ∃ vs, Each (fun (c : Col × Bool) v => (if c.2 then o c.1.id else r c.1.id) = some v) ps vs := by
    refine Each.exists fun p hp => ?_
    obtain ⟨q, _, _, v, h4, _⟩ := Each.of_mem (Each.flip h.2) p hp
    exact ⟨v, h4⟩
  obtain ⟨vs, h⟩ := this
  exact ⟨_, vs, mapM_some.2 h, rfl⟩

theorem Hands.sees {r p : Asn} {ρ : Row} {ps : List (Col × Bool)} {cols : List (Col × Nat)} {types : List Core.SqlType} (h : Hands o r ρ ps cols)
    (hp : Params o r ps p) : Sees ⟨cols, types⟩ p ρ := by
  intro c i hm
  obtain ⟨vs, h6, rfl⟩ := hp
  obtain ⟨hn, hc⟩ := h
  replace h6 := mapM_some.1 h6
  simp only at hm
  induction ps generalizing cols vs with
  | nil => match cols, hc with | [], _ => cases hm
  | cons a ps ih =>
    match cols, vs, hc, h6 with
    | b :: cols, v :: vs, hc, h6 =>
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.1 hm with e | hm
      · subst e
        obtain ⟨⟨h1, v', h2, h3⟩, -⟩ := hc
        simp only at h1; subst h1
        have h4 : (if a.2 then o a.1.id else r a.1.id) = some v := h6.1
        rw [h2] at h4; cases h4
        exact ⟨v, by rw [List.map_cons]; unfold Asn.of; rw [ite_eq_left rfl], h3⟩
      · obtain ⟨v', h1, h2⟩ := ih hm vs hn.2 hc.2 h6.2
        refine ⟨v', ?_, h2⟩
        obtain ⟨x, hx, h3, _⟩ := Each.of_mem hc.2 _ hm
        simp only at h3; subst h3
        have : x.1.id ≠ a.1.id := fun e => hn.1 (e ▸ List.mem_map.2 ⟨x, hx, rfl⟩)
        rw [List.map_cons]; unfold Asn.of; rw [ite_eq_right this]; exact h1

/-- A column of the row outside, computed as a column of its own. -/
def Const (ρo : Row) (h : Hoist) (v : Value) : Prop := ∃ j, h = .value (.outer j) ∧ ρo[j]? = some v

theorem outer_pure {ρ : Row} {j : Nat} {v : Value} (h : ρo[j]? = some v) : (Core.Expr.outer j).eval w.env ρo.full ρ.full = .pure v := by
  simp only [Core.Expr.eval, Core.cellAt_full h]

theorem const_hoists : ∀ {outs : List Hoist} {vs : List Value} {ρ ρ' : Row}, Each (Const ρo) outs vs → Hoists w db node ρo outs ρ ρ' → ρ' = ρ ++ vs
  | [], [], _, _, _, h => by rw [List.append_nil]; exact h
  | _ :: _, _ :: _, _, _, ⟨⟨j, rfl, hj⟩, hc⟩, ⟨v, h1, h⟩ => by
    obtain rfl : v = _ := h1
    rw [const_hoists hc h, valOf, outer_pure hj, List.append_assoc]; rfl

/-- 意味: 行 `cur` のサブクエリに渡る列が、位置 `cols` にあること。`outs` は、2 つ外側の列を、位置 `n` から順に足す演算。 -/
def Handing (o : Asn) (ρo : Row) (cur : Slots) (n : Nat) (ps : List (Col × Bool)) (cols : List (Col × Nat)) (outs : List Hoist) : Prop :=
  ∃ vs, Each (Const ρo) outs vs ∧ ∀ (r : Asn) (ρ ext : Row), Reads cur r ρ → (ρ ++ ext).length = n → Hands o r (ρ ++ ext ++ vs) ps cols

theorem Handing.sim {n : Nat} {ps : List (Col × Bool)} {cols : List (Col × Nat)} {outs : List Hoist} (h : Handing o ρo cur n ps cols outs)
    {r : Asn} {ρ ext ρ' : Row} (hr : Reads cur r ρ) (hn : (ρ ++ ext).length = n) (hh : Hoists w db node ρo outs (ρ ++ ext) ρ') : Hands o r ρ' ps cols := by
  obtain ⟨vs, h1, h2⟩ := h
  rw [const_hoists h1 hh]; exact h2 r ρ ext hr hn

theorem handedFrom_ok {O : Outer} (hO : Sees O o ρo) : ∀ {ps : List (Col × Bool)} {n : Nat} {x : List (Col × Nat) × List Hoist}, handedFrom O cur n ps = .ok x →
    ∃ vs, Each (Const ρo) x.2 vs ∧ ∀ (r : Asn) (ρ ext : Row), Reads cur r ρ → (ρ ++ ext).length = n →
      Each (fun (p : Col × Bool) (q : Col × Nat) => q.1 = p.1 ∧ ∃ v, (if p.2 then o p.1.id else r p.1.id) = some v ∧ (ρ ++ ext ++ vs)[q.2]? = some v) ps x.1
  | [], _, _, h => by cases h; exact ⟨[], trivial, fun _ _ _ _ _ => trivial⟩
  | (c, false) :: ps, n, _, h => by
    simp only [handedFrom, bind_ok] at h
    obtain ⟨i, h1, x, h2, h⟩ := h
    cases h
    obtain ⟨vs, h3, h4⟩ := handedFrom_ok hO h2
    refine ⟨vs, h3, fun r ρ ext hr hn => ⟨⟨rfl, ?_⟩, h4 r ρ ext hr hn⟩⟩
    obtain ⟨v, h5, h6⟩ := hr.place h1
    refine ⟨v, h5, ?_⟩
    have := (List.getElem?_eq_some_iff.1 h6).1
    rw [List.append_assoc, List.getElem?_append_left this]; exact h6
  | (c, true) :: ps, n, _, h => by
    simp only [handedFrom, bind_ok] at h
    obtain ⟨e, h1, x, h2, h⟩ := h
    cases h
    obtain ⟨vs, h3, h4⟩ := handedFrom_ok hO h2
    have : ∃ j v, e = .outer j ∧ o c.id = some v ∧ ρo[j]? = some v := by
      unfold colExpr at h1
      simp only [↓reduceIte] at h1
      split at h1
      · rename_i c' i hf
        split at h1
        · rename_i e'; cases h1; subst e'
          obtain ⟨v, h5, h6⟩ := hO _ _ (List.mem_of_find?_eq_some hf)
          exact ⟨i, v, rfl, h5, h6⟩
        · simp at h1
      · simp at h1
    obtain ⟨j, v, rfl, h5, h6⟩ := this
    refine ⟨v :: vs, ⟨⟨j, rfl, h6⟩, h3⟩, fun r ρ ext hr hn => ?_⟩
    have h7 := h4 r ρ (ext ++ [v]) hr (by rw [← List.append_assoc, List.length_append, hn]; rfl)
    have e : ρ ++ (ext ++ [v]) ++ vs = ρ ++ ext ++ v :: vs := by simp
    rw [e] at h7
    exact ⟨⟨rfl, v, h5, by rw [List.getElem?_append_right (by rw [hn]; exact Nat.le_refl _), hn, Nat.sub_self]; rfl⟩, h7⟩

theorem esim_subquery {t : Ty} {k : Core.SubKind} {kind : String} {ps : List (Col × Bool)} {s : Scan} {cols : List (Col × Nat)}
    {types : List Core.SqlType} {P : Plan} (hk : (kind = "SCALAR" ∧ k = .scalar ∧ P.cols.length = 1) ∨ (kind = "EXISTS" ∧ k = .exists))
    (hcols : P.cols = s.head.cols)
    {outs : List Hoist} (hc : Handing o ρo cur cur.length ps cols outs)
    (h : SSim M x w db node ⟨cols, types⟩ s P) :
    ESim M x o w db node ρo cur (.subquery t kind ps none s) (.col (cur.length + outs.length)) (outs ++ [.sub k P.rel]) := by
  intro ρ hcl r res hr hv
  obtain ⟨ρ1, h0⟩ := HClean.exists hcl.left
  obtain ⟨⟨hd, one⟩, -⟩ := hcl.right h0
  have hands := hc.sim (ext := []) hr (by simpa using hr.1) (by simpa using h0)
  have key : ∀ {t' : Table} {v : Value}, P.rel.Doc w db node ρ1 t' → v = (Core.Den.subVal k ⟨t', true, [], [], []⟩).val → res = .ok v →
      ∃ ρ', Hoists w db node ρo (outs ++ [.sub k P.rel]) ρ ρ' ∧ ∀ tail, Has w ρo (ρ' ++ tail) (.col (cur.length + outs.length)) res := by
    intro t' v h1 h2 h3
    refine ⟨ρ1 ++ [v], h0.append ⟨v, ⟨t', h1, h2⟩, rfl⟩, fun tail => ?_⟩
    rw [h3]; exact has_val fun _ => val_last hr.1 h0 v tail
  cases hv with
  | «exists» hp hs =>
    obtain rfl : k = .exists := by simpa using hk
    obtain ⟨l, t', h1, h2, h3, -⟩ := h _ ρ1 _ (hands.sees hp) hd hs
    have e := Except.ok.inj h1
    refine key h2 ?_ rfl
    rw [e]
    cases l <;> cases t' <;> first | exact h3.elim | rfl
  | scalarNone hp hs =>
    obtain ⟨rfl, -⟩ : k = .scalar ∧ P.cols.length = 1 := by simpa using hk
    obtain ⟨l, t', h1, h2, h3, -⟩ := h _ ρ1 _ (hands.sees hp) hd hs
    cases h1
    refine key h2 ?_ rfl
    cases t' <;> first | exact h3.elim | rfl
  | scalarOne hp hs ha =>
    obtain ⟨rfl, hl⟩ : k = .scalar ∧ P.cols.length = 1 := by simpa using hk
    obtain ⟨l, t', h1, h2, h3, -⟩ := h _ ρ1 _ (hands.sees hp) hd hs
    cases h1
    refine key h2 ?_ rfl
    match t', h3 with
    | [ρ'], h3 =>
      obtain ⟨c, hc'⟩ := List.length_eq_one_iff.1 hl
      have h4 := h3.1
      rw [hc'] at h4
      have h5 := h4.2 0 c rfl
      have h6 := mapM_some.1 ha
      simp only [Head.ids, ← hcols, hc', List.map_cons, List.map_nil, Each, and_true] at h6
      rw [h6] at h5
      match ρ', h4.1, h5 with
      | [v'], _, h5 => cases h5; rfl
  | scalarMany hp hs =>
    obtain ⟨rfl, -⟩ : k = .scalar ∧ P.cols.length = 1 := by simpa using hk
    obtain ⟨l, t', h1, h2, h3, -⟩ := h _ ρ1 _ (hands.sees hp) hd hs
    cases h1
    have := one _ h2
    match t', h3 with
    | _ :: _ :: _, _ => simp [Core.Den.subVal] at this
  | array | arrayMany => simp at hk
  | subErr hp hs =>
    obtain ⟨l, t', h1, _⟩ := h _ ρ1 _ (hands.sees hp) hd hs
    cases h1

end Flowtract.GoogleSql.Tree
