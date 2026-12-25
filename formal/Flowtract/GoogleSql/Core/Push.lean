import Flowtract.GoogleSql.Core.Check

/-!
# Flowtract.GoogleSql.Core.Push — placing the conditions keeps the documented result

The meaning of a query is that of its plan with every condition at its place (`Rel.push`). This
file proves that the plan as written — every condition where the query has it — gives the same
rows:

* `Rel.push_typed` — the placed plan has the types of the written one;
* `Rel.push_documented` — if no error is possible, then for all choices of the engine the
  written plan succeeds, and its rows are those of the placed plan for some choices;
* `Holds.documented` — so an established verification speaks about the query as written.
-/

namespace Flowtract.GoogleSql.Core

/-! ## Conditions over the columns of one side -/

mutual
theorem Expr.eval_left (env : Env) (o a b : Cells) : ∀ e : Expr, e.colsAll (· < a.length) = true →
    e.eval env o (a ++ b) = e.eval env o a
  | .col i, h => by
    simp only [Expr.colsAll, decide_eq_true_eq] at h
    simp only [Expr.eval, cellAt, List.getElem?_append_left h]
  | .outer _, _ | .lit _ _, _ => rfl
  | .call f as, h => by simp only [Expr.eval, Expr.evalList_left env o a b as h]
  | .safe f as, h => by simp only [Expr.eval, Expr.evalList_left env o a b as h]
  | .conn _ as, h => by simp only [Expr.eval, Expr.evalList_left env o a b as h]
  | .ite c x y, h => by
    simp only [Expr.colsAll, Bool.and_eq_true] at h
    simp only [Expr.eval, c.eval_left env o a b h.1.1, x.eval_left env o a b h.1.2, y.eval_left env o a b h.2]
  | .ifNull x y, h => by
    simp only [Expr.colsAll, Bool.and_eq_true] at h
    simp only [Expr.eval, x.eval_left env o a b h.1, y.eval_left env o a b h.2]
theorem Expr.evalList_left (env : Env) (o a b : Cells) : ∀ es : List Expr, Expr.colsAllList (· < a.length) es = true →
    Expr.evalList env o (a ++ b) es = Expr.evalList env o a es
  | [], _ => rfl
  | e :: es, h => by
    simp only [Expr.colsAllList, Bool.and_eq_true] at h
    simp only [Expr.evalList, e.eval_left env o a b h.1, Expr.evalList_left env o a b es h.2]
end

mutual
theorem Expr.eval_right (env : Env) (o a b : Cells) : ∀ e : Expr, e.colsAll (a.length ≤ ·) = true →
    (e.drop a.length).eval env o b = e.eval env o (a ++ b)
  | .col i, h => by
    simp only [Expr.colsAll, decide_eq_true_eq] at h
    simp only [Expr.drop, Expr.eval, cellAt, List.getElem?_append_right h]
  | .outer _, _ | .lit _ _, _ => rfl
  | .call f as, h => by simp only [Expr.drop, Expr.eval, Expr.evalList_right env o a b as h]
  | .safe f as, h => by simp only [Expr.drop, Expr.eval, Expr.evalList_right env o a b as h]
  | .conn _ as, h => by simp only [Expr.drop, Expr.eval, Expr.evalList_right env o a b as h]
  | .ite c x y, h => by
    simp only [Expr.colsAll, Bool.and_eq_true] at h
    simp only [Expr.drop, Expr.eval, c.eval_right env o a b h.1.1, x.eval_right env o a b h.1.2,
      y.eval_right env o a b h.2]
  | .ifNull x y, h => by
    simp only [Expr.colsAll, Bool.and_eq_true] at h
    simp only [Expr.drop, Expr.eval, x.eval_right env o a b h.1, y.eval_right env o a b h.2]
theorem Expr.evalList_right (env : Env) (o a b : Cells) : ∀ es : List Expr, Expr.colsAllList (a.length ≤ ·) es = true →
    Expr.evalList env o b (Expr.dropList a.length es) = Expr.evalList env o (a ++ b) es
  | [], _ => rfl
  | e :: es, h => by
    simp only [Expr.colsAllList, Bool.and_eq_true] at h
    simp only [Expr.dropList, Expr.evalList, e.eval_right env o a b h.1, Expr.evalList_right env o a b es h.2]
end

mutual
theorem Expr.type_left (os ts us : List SqlType) : ∀ e : Expr, e.colsAll (· < ts.length) = true →
    e.type? os (ts ++ us) = e.type? os ts
  | .col i, h => by
    simp only [Expr.colsAll, decide_eq_true_eq] at h
    simp only [Expr.type?, List.getElem?_append_left h]
  | .outer _, _ | .lit _ _, _ => rfl
  | .call f as, h => by simp only [Expr.type?, Expr.types_left os ts us as h]
  | .safe f as, h => by simp only [Expr.type?, Expr.types_left os ts us as h]
  | .conn _ as, h => by simp only [Expr.type?, Expr.types_left os ts us as h]
  | .ite c x y, h => by
    simp only [Expr.colsAll, Bool.and_eq_true] at h
    simp only [Expr.type?, c.type_left os ts us h.1.1, x.type_left os ts us h.1.2, y.type_left os ts us h.2]
  | .ifNull x y, h => by
    simp only [Expr.colsAll, Bool.and_eq_true] at h
    simp only [Expr.type?, x.type_left os ts us h.1, y.type_left os ts us h.2]
theorem Expr.types_left (os ts us : List SqlType) : ∀ es : List Expr, Expr.colsAllList (· < ts.length) es = true →
    Expr.types? os (ts ++ us) es = Expr.types? os ts es
  | [], _ => rfl
  | e :: es, h => by
    simp only [Expr.colsAllList, Bool.and_eq_true] at h
    simp only [Expr.types?, e.type_left os ts us h.1, Expr.types_left os ts us es h.2]
end

mutual
theorem Expr.type_right (os ts us : List SqlType) : ∀ e : Expr, e.colsAll (ts.length ≤ ·) = true →
    (e.drop ts.length).type? os us = e.type? os (ts ++ us)
  | .col i, h => by
    simp only [Expr.colsAll, decide_eq_true_eq] at h
    simp only [Expr.drop, Expr.type?, List.getElem?_append_right h]
  | .outer _, _ | .lit _ _, _ => rfl
  | .call f as, h => by simp only [Expr.drop, Expr.type?, Expr.types_right os ts us as h]
  | .safe f as, h => by simp only [Expr.drop, Expr.type?, Expr.types_right os ts us as h]
  | .conn _ as, h => by simp only [Expr.drop, Expr.type?, Expr.types_right os ts us as h]
  | .ite c x y, h => by
    simp only [Expr.colsAll, Bool.and_eq_true] at h
    simp only [Expr.drop, Expr.type?, c.type_right os ts us h.1.1, x.type_right os ts us h.1.2, y.type_right os ts us h.2]
  | .ifNull x y, h => by
    simp only [Expr.colsAll, Bool.and_eq_true] at h
    simp only [Expr.drop, Expr.type?, x.type_right os ts us h.1, y.type_right os ts us h.2]
theorem Expr.types_right (os ts us : List SqlType) : ∀ es : List Expr, Expr.colsAllList (ts.length ≤ ·) es = true →
    Expr.types? os us (Expr.dropList ts.length es) = Expr.types? os (ts ++ us) es
  | [], _ => rfl
  | e :: es, h => by
    simp only [Expr.colsAllList, Bool.and_eq_true] at h
    simp only [Expr.dropList, Expr.types?, e.type_right os ts us h.1, Expr.types_right os ts us es h.2]
end

/-! ## Splitting a condition at AND -/

/-- Every condition has a truth value or is NULL. -/
def Sound (env : Env) (o c : Cells) (e : Expr) : Prop :=
  (e.eval env o c).errs = [] ∧ (e.eval env o c).ok = true ∧ (e.eval env o c).val.isBoolish = true

/-- The condition is TRUE. -/
def holdsOn (env : Env) (o c : Cells) (e : Expr) : Bool := (e.eval env o c).val.isTrue

theorem EDen.conn_and {ds : List EDen} (h : ∀ d ∈ ds, d.ok = true ∧ d.val.isBoolish = true) :
    (EDen.conn false ds).ok = true ∧ (EDen.conn false ds).val.isBoolish = true ∧
      (EDen.conn false ds).val.isTrue = ds.all (·.val.isTrue) := by
  unfold EDen.conn
  simp only
  split
  · rename_i h1
    obtain ⟨d, hm, h1⟩ := List.any_eq_true.1 h1
    simp only [EDen.is, Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨rfl, rfl, (List.all_eq_false.2 ⟨d, hm, ?_⟩).symm⟩
    simp [h1.2, Value.isTrue]
  · rename_i h1
    split
    · rename_i h2
      obtain ⟨d, hm, h2⟩ := List.any_eq_true.1 h2
      simp [(h d hm).1] at h2
    · split
      · rename_i h3
        obtain ⟨d, hm, h3⟩ := List.any_eq_true.1 h3
        simp only [EDen.is, Bool.and_eq_true, decide_eq_true_eq] at h3
        refine ⟨rfl, rfl, (List.all_eq_false.2 ⟨d, hm, ?_⟩).symm⟩
        simp [h3.2, Value.isTrue]
      · rename_i h3
        have hall : ∀ d ∈ ds, d.val = some (.bool true) := by
          intro d hm
          simp only [List.any_eq_true, not_exists, not_and, EDen.is] at h1 h3
          have a1 := h1 d hm; have a3 := h3 d hm
          simp only [(h d hm).1, Bool.true_and, decide_eq_true_eq] at a1 a3
          exact ((boolish_cases (h d hm).2 false).resolve_left a3).resolve_left a1
        rw [ite_eq_left (List.all_eq_true.2 fun d hm => by simp [EDen.is, (h d hm).1, hall d hm])]
        refine ⟨rfl, rfl, (List.all_eq_true.2 fun d hm => ?_).symm⟩
        simp [hall d hm, Value.isTrue]

theorem Expr.eval_conn (env : Env) (o c : Cells) (abs : Bool) (es : List Expr) :
    (Expr.conn abs es).eval env o c = EDen.conn abs (es.map (·.eval env o c)) := by
  simp only [Expr.eval, Expr.evalList_eq]

theorem sound_conn {env : Env} {o c : Cells} {es : List Expr} (h : ∀ e ∈ es, Sound env o c e) :
    Sound env o c (.conn false es) ∧ holdsOn env o c (.conn false es) = es.all (holdsOn env o c) := by
  have h' : ∀ d ∈ es.map (·.eval env o c), d.ok = true ∧ d.val.isBoolish = true := by
    intro d hd; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd; exact (h e he).2
  obtain ⟨h1, h2, h3⟩ := EDen.conn_and h'
  refine ⟨?_, ?_⟩
  · unfold Sound
    rw [Expr.eval_conn]
    refine ⟨EDen.conn_errs_nil.2 fun d hd => ?_, h1, h2⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd; exact ⟨(h e he).1, (h e he).2.2⟩
  · unfold holdsOn
    rw [Expr.eval_conn, h3, List.all_map]; rfl

theorem sound_of_conn {env : Env} {o r : Row} {es : List Expr} (h : ((Expr.conn false es).eval env o.full r.full).errs = []) :
    ∀ e ∈ es, Sound env o.full r.full e := by
  intro e he
  unfold Expr.eval at h
  rw [Expr.evalList_eq] at h
  have := EDen.conn_errs_nil.1 h _ (List.mem_map_of_mem he)
  exact ⟨this.1, e.eval_good env o r this.1, this.2⟩

mutual
theorem Expr.conjs_spec (env : Env) (o c : Cells) : ∀ e : Expr, (∀ x ∈ e.conjs, Sound env o c x) →
    Sound env o c e ∧ holdsOn env o c e = e.conjs.all (holdsOn env o c)
  | .conn false es, h => by
    unfold Expr.conjs at h ⊢
    obtain ⟨h1, h2⟩ := Expr.conjsAll_spec env o c es h
    obtain ⟨h3, h4⟩ := sound_conn h1
    exact ⟨h3, h4.trans h2⟩
  | .conn true es, h => by simp only [Expr.conjs, List.mem_singleton, forall_eq] at h ⊢; simp [h]
  | .col _, h | .outer _, h | .call _ _, h | .safe _ _, h | .ite _ _ _, h | .ifNull _ _, h => by
    simp only [Expr.conjs, List.mem_singleton, forall_eq] at h ⊢; simp [h]
  | .lit t v, h => by
    by_cases ht : t = .bool ∧ v = some (.bool true)
    · obtain ⟨rfl, rfl⟩ := ht
      exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    · have e : (Expr.lit t v).conjs = [.lit t v] := by
        unfold Expr.conjs
        split
        · contradiction
        · rename_i he; cases he; exact absurd ⟨rfl, rfl⟩ ht
        · rfl
      rw [e] at h ⊢
      simp only [List.mem_singleton, forall_eq] at h
      simp [h]
theorem Expr.conjsAll_spec (env : Env) (o c : Cells) : ∀ es : List Expr, (∀ x ∈ Expr.conjsAll es, Sound env o c x) →
    (∀ e ∈ es, Sound env o c e) ∧ es.all (holdsOn env o c) = (Expr.conjsAll es).all (holdsOn env o c)
  | [], _ => ⟨nofun, rfl⟩
  | e :: es, h => by
    simp only [Expr.conjsAll, List.mem_append] at h
    obtain ⟨h1, h2⟩ := e.conjs_spec env o c fun x hx => h x (.inl hx)
    obtain ⟨h3, h4⟩ := Expr.conjsAll_spec env o c es fun x hx => h x (.inr hx)
    refine ⟨fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ h1) (h3 x), ?_⟩
    simp only [Expr.conjsAll, List.all_cons, List.all_append, h2, h4]
end

/-! ## Splitting the conditions of a join -/

theorem all_on {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.all f = l.all g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.all_cons, h x List.mem_cons_self, all_on fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem all_split {α : Type} (p₁ p₂ h : α → Bool) : ∀ cs : List α, cs.all h =
    ((cs.filter p₁).all h && ((cs.filter fun c => !p₁ c && p₂ c).all h && (cs.filter fun c => !p₁ c && !p₂ c).all h))
  | [] => rfl
  | c :: cs => by
    have ih := all_split p₁ p₂ h cs
    simp only [List.all_cons, ih, List.filter_cons]
    cases p₁ c <;> cases p₂ c <;> simp <;> cases h c <;> simp

/-- Dropping the rows of each side first, and then the pairs, is dropping the pairs. -/
theorem filter_pairs {α β γ : Type} {f : α → β → γ} {pl : α → Bool} {pr : β → Bool} {pb q : α → β → Bool} {p : γ → Bool}
    {rs : List β} : ∀ {ls : List α}, (∀ a ∈ ls, ∀ b ∈ rs, (pl a && (pr b && pb a b)) = (q a b && p (f a b))) →
    ((ls.filter pl).flatMap fun a => ((rs.filter pr).filter (pb a)).map (f a)) =
      (ls.flatMap fun a => (rs.filter (q a)).map (f a)).filter p
  | [], _ => rfl
  | a :: ls, h => by
    have ih := filter_pairs (ls := ls) fun a ha => h a (List.mem_cons_of_mem _ ha)
    have ha := h a List.mem_cons_self
    rw [List.flatMap_cons, List.filter_append, ← ih, List.filter_map, List.filter_filter, List.filter_cons]
    cases hp : pl a
    · simp only [hp, Bool.false_and] at ha
      have : rs.filter (fun b => (p ∘ f a) b && q a b) = [] :=
        List.filter_eq_nil_iff.2 fun b hb => by
          simp only [Function.comp]; rw [Bool.and_comm, ← ha b hb]; exact Bool.false_ne_true
      rw [this]; rfl
    · simp only [hp, Bool.true_and] at ha
      simp only [↓reduceIte, List.flatMap_cons, List.filter_filter]
      congr 2
      refine List.filter_congr fun b hb => ?_
      rw [Bool.and_comm, ha b hb, Bool.and_comm]; rfl

/-! ## The placed plan has the same types -/

mutual
theorem Expr.conjs_type {os ts : List SqlType} : ∀ e : Expr, e.type? os ts = some .bool → ∀ c ∈ e.conjs, c.type? os ts = some .bool
  | .conn false es, h => by
    simp only [Expr.type?] at h
    split at h
    · rename_i us hu
      split at h
      · rename_i hb
        unfold Expr.conjs; exact Expr.conjsAll_type es hu (by simpa using hb)
      · contradiction
    · contradiction
  | .conn true es, h => by simp only [Expr.conjs, List.mem_singleton, forall_eq]; exact h
  | .col _, h | .outer _, h | .call _ _, h | .safe _ _, h | .ite _ _ _, h | .ifNull _ _, h => by
    simp only [Expr.conjs, List.mem_singleton, forall_eq]; exact h
  | .lit t v, h => by
    unfold Expr.conjs
    split
    · contradiction
    · exact nofun
    · simp only [List.mem_singleton, forall_eq]; exact h
theorem Expr.conjsAll_type {os ts : List SqlType} : ∀ (es : List Expr) {us : List SqlType}, Expr.types? os ts es = some us →
    (∀ u ∈ us, u = .bool) → ∀ c ∈ Expr.conjsAll es, c.type? os ts = some .bool
  | [], _, _, _ => nofun
  | e :: es, us, h, hb => by
    simp only [Expr.types?] at h
    split at h
    · rename_i t us' h1 h2
      cases h
      intro c hc
      simp only [Expr.conjsAll, List.mem_append] at hc
      rcases hc with hc | hc
      · exact e.conjs_type (h1.trans (by rw [hb t List.mem_cons_self])) c hc
      · exact Expr.conjsAll_type es h2 (fun u hu => hb u (List.mem_cons_of_mem _ hu)) c hc
    · contradiction
end

theorem conn_type {os ts : List SqlType} {cs : List Expr} (h : ∀ c ∈ cs, c.type? os ts = some .bool) :
    (Expr.conn false cs).type? os ts = some .bool := by
  have : ∃ us, Expr.types? os ts cs = some us ∧ ∀ u ∈ us, u = .bool := by
    induction cs with
    | nil => exact ⟨[], rfl, nofun⟩
    | cons c cs ih =>
      obtain ⟨us, h1, h2⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      exact ⟨.bool :: us, by simp only [Expr.types?, h c List.mem_cons_self, h1], by simpa using h2⟩
  obtain ⟨us, h1, h2⟩ := this
  simp only [Expr.type?, h1]
  exact ite_eq_left (List.all_eq_true.2 fun u hu => by simp [h2 u hu])

theorem where_type {D : Decls} {os ts : List SqlType} {q : Rel} (h : q.type? D os = some ts) :
    ∀ {cs : List Expr}, (∀ c ∈ cs, c.type? os ts = some .bool) → (Rel.where cs q).type? D os = some ts
  | [], _ => h
  | c :: cs, hc => by simp only [Rel.where, Rel.type?, h, conn_type hc, ↓reduceIte]

/-- **The placed plan has the types of the query as written.**

意味: 条件を置き直しても、結果の列の型は変わらない。 -/
theorem Rel.push_type {D : Decls} : ∀ (q : Rel) {cs : List Expr} {os ts : List SqlType}, q.type? D os = some ts →
    (∀ c ∈ cs, c.type? os ts = some .bool) → (q.push cs).type? D os = some ts
  | .scan _, _, _, _, h, hc | .values _ _, _, _, _, h, hc => by unfold Rel.push; exact where_type h hc
  | .filter p q, cs, os, ts, h, hc => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    split at h <;> cases h
    unfold Rel.push
    refine q.push_type ‹_› fun c hm => ?_
    rcases List.mem_append.1 hm with hm | hm
    · exact p.conjs_type ‹_› c hm
    · exact hc c hm
  | .join k wl wr on l r, cs, os, ts, h, hc => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    rename_i us vs hl hr
    split at h <;> cases h
    rename_i ht
    obtain ⟨rfl, rfl, ht⟩ := ht
    have h0 : (Rel.join k us.length vs.length on (l.push []) (r.push [])).type? D os = some (us ++ vs) := by
      simp only [Rel.type?, l.push_type hl (cs := []) nofun, r.push_type hr (cs := []) nofun, ht, and_self, ↓reduceIte]
    cases k with
    | left | full => unfold Rel.push; exact where_type h0 hc
    | inner =>
      have hall : ∀ c ∈ on.conjs ++ cs, c.type? os (us ++ vs) = some .bool := fun c hm =>
        (List.mem_append.1 hm).elim (on.conjs_type ht c) (hc c)
      have h1 := l.push_type hl (cs := onLeft us.length (on.conjs ++ cs)) fun c hm => by
        have hm := List.mem_filter.1 hm
        rw [← c.type_left os us vs hm.2]; exact hall c hm.1
      have h2 := r.push_type hr (cs := onRight us.length (on.conjs ++ cs)) fun c hm => by
        obtain ⟨c, h', rfl⟩ := List.mem_map.1 hm
        have hm := List.mem_filter.1 h'
        rw [c.type_right os us vs (Bool.and_eq_true_iff.1 hm.2).2]; exact hall c hm.1
      have h3 : (Expr.conn false (onBoth us.length (on.conjs ++ cs))).type? os (us ++ vs) = some .bool :=
        conn_type fun c hm => hall c (List.mem_filter.1 hm).1
      unfold Rel.push
      simp only [Rel.type?, h1, h2, h3, and_self, ↓reduceIte]
  | .project _ q, cs, os, ts, h, hc | .agg _ _ q, cs, os, ts, h, hc | .window _ _ _ _ q, cs, os, ts, h, hc
  | .unnest _ _ q, cs, os, ts, h, hc | .distinct q, cs, os, ts, h, hc | .limit _ _ q, cs, os, ts, h, hc
  | .call _ _ _ q, cs, os, ts, h, hc | .rowwise _ _ _ _ q, cs, os, ts, h, hc | .table _ _ q, cs, os, ts, h, hc => by
    unfold Rel.push
    refine where_type ?_ hc
    cases hq : q.type? D os with
    | none => simp only [Rel.type?, hq] at h; contradiction
    | some us => simp only [Rel.type?, hq, q.push_type hq (cs := []) nofun] at h ⊢; exact h
  | .union l r, cs, os, ts, h, hc => by
    unfold Rel.push
    refine where_type ?_ hc
    cases hl : l.type? D os with
    | none => simp only [Rel.type?, hl] at h; contradiction
    | some us =>
      cases hr : r.type? D os with
      | none => simp only [Rel.type?, hl, hr] at h; contradiction
      | some vs =>
        simp only [Rel.type?, hl, hr, l.push_type hl (cs := []) nofun, r.push_type hr (cs := []) nofun] at h ⊢; exact h
  | .apply k n sub q, cs, os, ts, h, hc => by
    unfold Rel.push
    refine where_type ?_ hc
    cases hq : q.type? D os with
    | none => simp only [Rel.type?, hq] at h; contradiction
    | some us =>
      cases hs : sub.type? D us with
      | none => simp only [Rel.type?, hq, hs] at h; split at h <;> contradiction
      | some vs =>
        simp only [Rel.type?, hq, hs, q.push_type hq (cs := []) nofun, sub.push_type hs (cs := []) nofun] at h ⊢; exact h
  | .recur d b st, cs, os, ts, h, hc => by
    unfold Rel.push
    refine where_type ?_ hc
    obtain ⟨hb, hs, hd⟩ := Rel.type?_recur h
    simp only [Rel.type?, b.push_type hb (cs := []) nofun]
    exact ite_eq_left ⟨st.push_type hs (cs := []) nofun, hd⟩

/-! ## The placed plan and the written one -/

section
variable {w : World} {db : Database}

mutual
theorem Expr.conjs_drops : ∀ e : Expr, ∀ c ∈ e.conjs, c.drops = true
  | .conn false es, c, h => by simp only [Expr.conjs] at h; exact Expr.conjsAll_drops es c h
  | .conn true es, c, h => by simp only [Expr.conjs, List.mem_singleton] at h; subst h; rfl
  | .col _, c, h | .outer _, c, h | .call _ _, c, h | .safe _ _, c, h | .ite _ _ _, c, h | .ifNull _ _, c, h => by
    simp only [Expr.conjs, List.mem_singleton] at h; subst h; rfl
  | .lit t v, c, h => by
    unfold Expr.conjs at h
    split at h
    · contradiction
    · cases h
    · rename_i h1 h2
      cases List.mem_singleton.1 h
      unfold Expr.drops Expr.conjs
      split
      · exact absurd ‹_› (h1 _)
      · exact absurd ‹_› h2
      · rfl
theorem Expr.conjsAll_drops : ∀ es : List Expr, ∀ c ∈ Expr.conjsAll es, c.drops = true
  | [], _, h => by cases h
  | e :: es, c, h => by
    simp only [Expr.conjsAll, List.mem_append] at h
    exact h.elim (e.conjs_drops c) (Expr.conjsAll_drops es c)
end

theorem isEmpty_append {α : Type} {l r : List α} : (l ++ r).isEmpty = (l.isEmpty && r.isEmpty) := by cases l <;> rfl

theorem Expr.conjsAll_empty : ∀ {es : List Expr}, (∀ e ∈ es, e.drops = true) → (Expr.conjsAll es).isEmpty = es.isEmpty
  | [], _ => rfl
  | e :: es, h => by
    have := h e List.mem_cons_self
    simp only [Expr.drops, Bool.not_eq_true'] at this
    simp only [Expr.conjsAll, isEmpty_append, this, Bool.false_and, List.isEmpty_cons]

mutual
/-- A condition over the columns of the right side drops something if it did before. -/
theorem Expr.drops_drop (n : Nat) : ∀ e : Expr, (e.drop n).conjs.isEmpty = e.conjs.isEmpty
  | .conn false es => by simp only [Expr.drop, Expr.conjs]; exact Expr.dropsAll_drop n es
  | .conn true _ | .col _ | .outer _ | .call _ _ | .safe _ _ | .ite _ _ _ | .ifNull _ _ => by simp only [Expr.drop, Expr.conjs, List.isEmpty_cons]
  | .lit t v => by simp only [Expr.drop]
theorem Expr.dropsAll_drop (n : Nat) : ∀ es : List Expr, (Expr.conjsAll (Expr.dropList n es)).isEmpty = (Expr.conjsAll es).isEmpty
  | [] => rfl
  | e :: es => by simp only [Expr.dropList, Expr.conjsAll, isEmpty_append, e.drops_drop n, Expr.dropsAll_drop n es]
end

/-- The results of the written plan `q`, at the place `s'`, and of the placed plan `p` at `s`, which applies the
conditions `cs` in addition: `p` keeps exactly the rows of `q` on which they are TRUE. -/
structure Matches (w : World) (db : Database) (q p : Rel) (cs : List Expr) (s' s : Site) (o : Row) (ch' ch : Choice) : Prop where
  ok : (q.den w db ch' s' o.full).ok = true
  ok' : (p.den w db ch s o.full).ok = true
  rows : (p.den w db ch s o.full).rows =
    (q.den w db ch' s' o.full).rows.filter fun r => cs.all (holdsOn w.env o.full r.full)
  sound : ∀ r ∈ (q.den w db ch' s' o.full).rows, r.full ∈ (p.den w db ch s o.full).reach ∧
    ∀ c ∈ cs, Sound w.env o.full r.full c

/-- Without a possible error in `p`, every run of the one is a run of the other. -/
def Placed (w : World) (db : Database) (q p : Rel) (cs : List Expr) (s' s : Site) (o : Row) : Prop :=
  (∀ ch, (p.den w db ch s o.full).errs = []) →
    (∀ ch', ∃ ch, Matches w db q p cs s' s o ch' ch) ∧ ∀ ch, ∃ ch', Matches w db q p cs s' s o ch' ch

theorem Matches.of_core {q p : Rel} {s' s : Site} {o : Row} {ch' ch : Choice} (he : (p.den w db ch s o.full).errs = [])
    (h : (q.den w db ch' s' o.full).core = (p.den w db ch s o.full).core) : Matches w db q p [] s' s o ch' ch := by
  simp only [Den.core, Prod.mk.injEq] at h
  have hk := p.den_good w db ch s o he
  exact ⟨h.2.trans hk, hk, by rw [h.1]; exact (List.filter_eq_self.2 fun _ _ => rfl).symm, fun r hr => ⟨Den.rows_reach (h.1 ▸ hr), nofun⟩⟩

theorem Matches.core {q p : Rel} {s' s : Site} {o : Row} {ch' ch : Choice} (h : Matches w db q p [] s' s o ch' ch) :
    (q.den w db ch' s' o.full).core = (p.den w db ch s o.full).core := by
  have : (p.den w db ch s o.full).rows = (q.den w db ch' s' o.full).rows :=
    h.rows.trans (List.filter_eq_self.2 fun _ _ => rfl)
  simp only [Den.core, h.ok, h.ok', this]

theorem Placed.where {q p : Rel} {s : Site} {o : Row} : ∀ {cs : List Expr}, (∀ c ∈ cs, c.drops = true) →
    Placed w db q p [] (s.under !cs.isEmpty) (s.under !cs.isEmpty) o → Placed w db q (.where cs p) cs (s.under !cs.isEmpty) s o
  | [], _, h => h
  | c :: cs, hc, h => by
    have hd : (Expr.conn false (c :: cs)).drops = !(c :: cs).isEmpty := by
      simp only [Expr.drops, Expr.conjs, Expr.conjsAll_empty hc]
    generalize ht : s.under (!(c :: cs).isEmpty) = t at h ⊢
    intro he
    have hp : ∀ ch, (p.den w db ch t o.full).errs = [] := fun ch => by
      have := he (.node {} fun _ => ch)
      simp only [Rel.where, Rel.den, hd, ht, Den.filter, Den.settle_errs, List.append_eq_nil_iff] at this
      exact this.1
    have key : ∀ ch ch', Matches w db q p [] t t o ch' (ch.kid 0) → Matches w db q (.where (c :: cs) p) (c :: cs) t s o ch' ch := by
      intro ch ch' m
      have h1 := he ch
      have hrows : (p.den w db (ch.kid 0) t o.full).rows = (q.den w db ch' t o.full).rows := (Prod.mk.inj m.core).1.symm
      simp only [Rel.where, Rel.den, hd, ht, Den.filter, Den.settle_errs, List.append_eq_nil_iff] at h1
      have hs : ∀ r ∈ (p.den w db (ch.kid 0) t o.full).rows, ∀ e ∈ c :: cs, Sound w.env o.full r.full e := fun r hr =>
        sound_of_conn (errsOn_nil.1 h1.2 _ (Den.rows_reach hr) _ (List.mem_singleton.2 rfl))
      have hr : (p.den w db (ch.kid 0) t o.full).ready [(Expr.conn false (c :: cs)).eval w.env o.full] = true := by
        simp only [Den.ready, m.ok', Bool.true_and, List.all_eq_true, rowOk, List.mem_singleton, forall_eq]
        exact fun r hr => (sound_conn (hs r hr)).1.2.1
      refine ⟨m.ok, ?_, ?_, fun r hm => ⟨Den.filter_reach (Den.rows_reach (by rw [hd, ht, hrows]; exact hm)), hs r (hrows ▸ hm)⟩⟩
      · simp only [Rel.where, Rel.den, hd, ht, Den.filter, Den.settle_ok, hr, m.ok', Bool.and_self]
      · simp only [Rel.where, Rel.den, hd, ht, Den.filter, Den.settle_rows, hr, ↓reduceIte]
        rw [← hrows]
        exact List.filter_congr fun r hm => (sound_conn (hs r hm)).2
    constructor
    · intro ch'
      obtain ⟨ch, m⟩ := (h hp).1 ch'
      exact ⟨.node {} fun _ => ch, key _ _ m⟩
    · intro ch
      obtain ⟨ch', m⟩ := (h hp).2 (ch.kid 0)
      exact ⟨ch', key _ _ m⟩

/-- An operator with one input. -/
theorem Placed.unary_at {q p : Rel} {F : Rel → Rel} {s : Site} (s₀ : Site) {o : Row} (h : Placed w db q p [] s₀ s₀ o)
    (hin : (p, 0, s₀) ∈ (F p).inputs s)
    (hF : ∀ {ch ch' : Choice}, ch'.here.order = ch.here.order →
      (q.den w db (ch'.kid 0) s₀ o.full).core = (p.den w db (ch.kid 0) s₀ o.full).core →
      ((F q).den w db ch' s o.full).core = ((F p).den w db ch s o.full).core) : Placed w db (F q) (F p) [] s s o := by
  intro he
  have hp : ∀ ch, (p.den w db ch s₀ o.full).errs = [] := fun ch =>
    Classical.byContradiction fun hn => Rel.errs_input (ch := .node {} fun _ => ch) hin hn (he _)
  constructor
  · intro ch'
    obtain ⟨ch, m⟩ := (h hp).1 (ch'.kid 0)
    exact ⟨.node ch'.here fun _ => ch, .of_core (he _) (hF rfl m.core)⟩
  · intro ch
    obtain ⟨ch', m⟩ := (h hp).2 (ch.kid 0)
    exact ⟨.node ch.here fun _ => ch', .of_core (he _) (hF rfl m.core)⟩

theorem Placed.unary {q p : Rel} {F : Rel → Rel} {s : Site} {o : Row} (h : Placed w db q p [] (s.at 0) (s.at 0) o)
    (hin : (p, 0, s.at 0) ∈ (F p).inputs s)
    (hF : ∀ {ch ch' : Choice}, ch'.here.order = ch.here.order →
      (q.den w db (ch'.kid 0) (s.at 0) o.full).core = (p.den w db (ch.kid 0) (s.at 0) o.full).core →
      ((F q).den w db ch' s o.full).core = ((F p).den w db ch s o.full).core) : Placed w db (F q) (F p) [] s s o :=
  Placed.unary_at (s.at 0) h hin hF

/-- An operator with two inputs. -/
theorem Placed.binary {l l' r r' : Rel} {F : Rel → Rel → Rel} {s s₀ s₁ : Site} {o : Row} (hl : Placed w db l l' [] (s₀) (s₀) o)
    (hr : Placed w db r r' [] (s₁) (s₁) o) (hin : (F l' r').inputs s = [(l', 0, s₀), (r', 1, s₁)])
    (hF : ∀ {ch ch' : Choice}, (l.den w db (ch'.kid 0) (s₀) o.full).core = (l'.den w db (ch.kid 0) (s₀) o.full).core →
      (r.den w db (ch'.kid 1) (s₁) o.full).core = (r'.den w db (ch.kid 1) (s₁) o.full).core →
      ((F l r).den w db ch' s o.full).core = ((F l' r').den w db ch s o.full).core) : Placed w db (F l r) (F l' r') [] s s o := by
  intro he
  have hpl : ∀ ch, (l'.den w db ch (s₀) o.full).errs = [] := fun ch =>
    Classical.byContradiction fun hn => Rel.errs_input (i := 0) (ch := .node {} fun _ => ch) (by rw [hin]; simp) hn (he _)
  have hpr : ∀ ch, (r'.den w db ch (s₁) o.full).errs = [] := fun ch =>
    Classical.byContradiction fun hn => Rel.errs_input (i := 1) (ch := .node {} fun _ => ch) (by rw [hin]; simp) hn (he _)
  constructor
  · intro ch'
    obtain ⟨a, m⟩ := (hl hpl).1 (ch'.kid 0)
    obtain ⟨b, m'⟩ := (hr hpr).1 (ch'.kid 1)
    exact ⟨.node ch'.here fun i => if i = 0 then a else b, .of_core (he _) (hF m.core m'.core)⟩
  · intro ch
    obtain ⟨a, m⟩ := (hl hpl).2 (ch.kid 0)
    obtain ⟨b, m'⟩ := (hr hpr).2 (ch.kid 1)
    exact ⟨.node ch.here fun i => if i = 0 then a else b, .of_core (he _) (hF m.core m'.core)⟩

theorem mem_onRight {wl : Nat} {cs : List Expr} {c : Expr} (h : c ∈ cs) (h1 : c.colsAll (· < wl) = false)
    (h2 : c.colsAll (wl ≤ ·) = true) : c.drop wl ∈ onRight wl cs :=
  List.mem_map_of_mem (List.mem_filter.2 ⟨h, by simp [h1, h2]⟩)

/-- The conditions of an inner join, each on the side that has its columns. -/
theorem Placed.innerJoin {wl wr : Nat} {on : Expr} {l l' r r' : Rel} {cs : List Expr} {s' s : Site} {o : Row}
    (hs' : s'.left .inner = s.left .inner ∧ s'.right .inner = s.right .inner)
    (hl : Placed w db l l' (onLeft wl (on.conjs ++ cs)) (s.left .inner) (s.left .inner) o)
    (hr : Placed w db r r' (onRight wl (on.conjs ++ cs)) (s.right .inner) (s.right .inner) o)
    (hw : ∀ ch, ∀ a ∈ (l.den w db ch (s.left .inner) o.full).rows, a.length = wl) :
    Placed w db (.join .inner wl wr on l r) (.join .inner wl wr (.conn false (onBoth wl (on.conjs ++ cs))) l' r') cs s' s o := by
  intro he
  have hpl : ∀ ch, (l'.den w db ch (s.left .inner) o.full).errs = [] := fun ch =>
    Classical.byContradiction fun hn => Rel.errs_input (i := 0) (ch := .node {} fun _ => ch) (by simp [Rel.inputs]) hn (he _)
  have hpr : ∀ ch, (r'.den w db ch (s.right .inner) o.full).errs = [] := fun ch =>
    Classical.byContradiction fun hn => Rel.errs_input (i := 1) (ch := .node {} fun _ => ch) (by simp [Rel.inputs]) hn (he _)
  have key : ∀ ch ch', Matches w db l l' (onLeft wl (on.conjs ++ cs)) (s.left .inner) (s.left .inner) o (ch'.kid 0) (ch.kid 0) →
      Matches w db r r' (onRight wl (on.conjs ++ cs)) (s.right .inner) (s.right .inner) o (ch'.kid 1) (ch.kid 1) →
      Matches w db (.join .inner wl wr on l r) (.join .inner wl wr (.conn false (onBoth wl (on.conjs ++ cs))) l' r') cs s' s o ch' ch := by
    intro ch ch' ml mr
    have hs : ∀ a ∈ (l.den w db (ch'.kid 0) (s.left .inner) o.full).rows, ∀ b ∈ (r.den w db (ch'.kid 1) (s.right .inner) o.full).rows,
        (∀ e ∈ onBoth wl (on.conjs ++ cs), Sound w.env o.full (Row.full (a ++ b)) e) ∧
          ∀ e ∈ on.conjs ++ cs, Sound w.env o.full (Row.full (a ++ b)) e := by
      intro a ha b hb
      have hlen : (Row.full a).length = wl := by simp [Row.full, hw _ a ha]
      have hsplit : Row.full (a ++ b) = a.full ++ b.full := by simp [Row.full]
      have hboth : ∀ e ∈ onBoth wl (on.conjs ++ cs), Sound w.env o.full (Row.full (a ++ b)) e := by
        refine sound_of_conn (Classical.byContradiction fun hn => ?_)
        refine Den.join_errs (on := (Expr.conn false (onBoth wl (on.conjs ++ cs))).eval w.env o.full) (c := Row.full (a ++ b)) ?_ hn (he ch)
        rw [hsplit]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2
          ⟨_, (ml.sound a ha).1, List.mem_map_of_mem (mr.sound b hb).1⟩))
      refine ⟨hboth, fun e hm => ?_⟩
      by_cases h1 : e.colsAll (· < wl) = true
      · have := (ml.sound a ha).2 e (List.mem_filter.2 ⟨hm, h1⟩)
        unfold Sound at this ⊢
        rw [hsplit, e.eval_left _ _ _ _ (by rw [hlen]; exact h1)]; exact this
      · have h1 := Bool.eq_false_iff.2 h1
        by_cases h2 : e.colsAll (wl ≤ ·) = true
        · have := (mr.sound b hb).2 _ (mem_onRight hm h1 h2)
          unfold Sound at this ⊢
          rw [hsplit, ← e.eval_right _ _ _ _ (by rw [hlen]; exact h2), hlen]; exact this
        · exact hboth e (List.mem_filter.2 ⟨hm, by simp [h1, h2]⟩)
    have hon : ∀ a ∈ (l.den w db (ch'.kid 0) (s.left .inner) o.full).rows, ∀ b ∈ (r.den w db (ch'.kid 1) (s.right .inner) o.full).rows,
        Sound w.env o.full (Row.full (a ++ b)) on ∧ holdsOn w.env o.full (Row.full (a ++ b)) on =
          on.conjs.all (holdsOn w.env o.full (Row.full (a ++ b))) := fun a ha b hb =>
      on.conjs_spec _ _ _ fun e hm => (hs a ha b hb).2 e (List.mem_append_left _ hm)
    have hready : ((l.den w db (ch'.kid 0) (s.left .inner) o.full).ok && (r.den w db (ch'.kid 1) (s.right .inner) o.full).ok &&
        (Den.pairs (l.den w db (ch'.kid 0) (s.left .inner) o.full).rows (r.den w db (ch'.kid 1) (s.right .inner) o.full).rows).all fun x =>
          (on.eval w.env o.full (Row.full x)).ok) = true := by
      simp only [ml.ok, mr.ok, Bool.true_and, List.all_eq_true, Den.pairs, List.mem_flatMap, List.mem_map]
      rintro x ⟨a, ha, b, hb, rfl⟩
      exact (hon a ha b hb).1.2.1
    have hready' := Rel.den_good w db _ ch s o (he ch)
    simp only [Rel.den, Den.join] at hready'
    refine ⟨?_, Rel.den_good w db _ ch s o (he ch), ?_, ?_⟩
    · simp only [Rel.den, Den.join, hs'.1, hs'.2]; exact hready
    · simp only [Rel.den, Den.join, hs'.1, hs'.2, Den.settle_rows, hready, hready', ↓reduceIte, JoinKind.outerLeft, JoinKind.outerRight,
        Den.leftRows, Bool.and_false, Bool.false_eq_true, List.append_nil, Den.matched]
      rw [ml.rows, mr.rows]
      refine filter_pairs fun a ha b hb => ?_
      have hlen : (Row.full a).length = wl := by simp [Row.full, hw _ a ha]
      have hsplit : Row.full (a ++ b) = a.full ++ b.full := by simp [Row.full]
      have e1 := (sound_conn (hs a ha b hb).1).2
      have e2 := (hon a ha b hb).2
      show (_ && (_ && holdsOn w.env o.full _ _)) = (holdsOn w.env o.full _ _ && _)
      rw [e1, e2, ← List.all_append, all_split (fun c => c.colsAll (· < wl)) (fun c => c.colsAll (wl ≤ ·)) _ (on.conjs ++ cs)]
      congr 1
      · refine all_on fun e hm => ?_
        unfold holdsOn
        rw [hsplit, e.eval_left _ _ _ _ (by rw [hlen]; exact (List.mem_filter.1 hm).2)]
      · congr 1
        rw [onRight, List.all_map]
        refine all_on fun e hm => ?_
        have := (List.mem_filter.1 hm).2
        simp only [Bool.and_eq_true] at this
        unfold holdsOn
        rw [hsplit, ← e.eval_right _ _ _ _ (by rw [hlen]; exact this.2), hlen]; rfl
    · intro x hx
      simp only [Rel.den, Den.join, hs'.1, hs'.2, Den.settle_rows, hready, ↓reduceIte, JoinKind.outerLeft, JoinKind.outerRight,
        Den.leftRows, Bool.and_false, Bool.false_eq_true, List.append_nil, Den.matched, List.mem_flatMap, List.mem_map] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      refine ⟨Den.lone_reach ?_, fun e hm => (hs a ha b (List.mem_filter.1 hb).1).2 e (List.mem_append_right _ hm)⟩
      simp only [Rel.den, Den.join]
      rw [show Row.full (a ++ b) = a.full ++ b.full by simp [Row.full]]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2
        ⟨_, Den.settle_reach (ml.sound a ha).1, List.mem_map_of_mem (Den.settle_reach (mr.sound b (List.mem_filter.1 hb).1).1)⟩)))
  constructor
  · intro ch'
    obtain ⟨a, m⟩ := (hl hpl).1 (ch'.kid 0)
    obtain ⟨b, m'⟩ := (hr hpr).1 (ch'.kid 1)
    exact ⟨.node ch'.here fun i => if i = 0 then a else b, key _ _ m m'⟩
  · intro ch
    obtain ⟨a, m⟩ := (hl hpl).2 (ch.kid 0)
    obtain ⟨b, m'⟩ := (hr hpr).2 (ch.kid 1)
    exact ⟨.node ch.here fun i => if i = 0 then a else b, key _ _ m m'⟩

/-- A condition at its written place. -/
theorem Placed.filter {q p : Rel} {e : Expr} {cs : List Expr} {s' s : Site} {o : Row}
    (h : Placed w db q p (e.conjs ++ cs) (s'.under e.drops) s o) : Placed w db (.filter e q) p cs s' s o := by
  intro he
  have key : ∀ ch ch', Matches w db q p (e.conjs ++ cs) (s'.under e.drops) s o (ch'.kid 0) ch → Matches w db (.filter e q) p cs s' s o ch' ch := by
    intro ch ch' m
    have hs : ∀ r ∈ (q.den w db (ch'.kid 0) (s'.under e.drops) o.full).rows, Sound w.env o.full r.full e ∧
        holdsOn w.env o.full r.full e = e.conjs.all (holdsOn w.env o.full r.full) := fun r hr =>
      e.conjs_spec _ _ _ fun x hx => (m.sound r hr).2 x (List.mem_append_left _ hx)
    have hr : (q.den w db (ch'.kid 0) (s'.under e.drops) o.full).ready [e.eval w.env o.full] = true := by
      simp only [Den.ready, m.ok, Bool.true_and, List.all_eq_true, rowOk, List.mem_singleton, forall_eq]
      exact fun r hr => (hs r hr).1.2.1
    have hrows : ((Rel.filter e q).den w db ch' s' o.full).rows =
        (q.den w db (ch'.kid 0) (s'.under e.drops) o.full).rows.filter fun r => holdsOn w.env o.full r.full e := by
      simp only [Rel.den, Den.filter, Den.settle_rows, hr, ↓reduceIte]; rfl
    refine ⟨?_, m.ok', ?_, fun r hm => ?_⟩
    · simp only [Rel.den, Den.filter, Den.settle_ok, hr, m.ok, Bool.and_self]
    · rw [hrows, m.rows, List.filter_filter]
      refine List.filter_congr fun r hm => ?_
      rw [List.all_append, (hs r hm).2, Bool.and_comm]
    · rw [hrows] at hm
      have := m.sound r (List.mem_filter.1 hm).1
      exact ⟨this.1, fun c hc => this.2 c (List.mem_append_right _ hc)⟩
  constructor
  · intro ch'
    obtain ⟨ch, m⟩ := (h he).1 (ch'.kid 0)
    exact ⟨ch, key _ _ m⟩
  · intro ch
    obtain ⟨ch', m⟩ := (h he).2 ch
    exact ⟨.node {} fun _ => ch', key _ _ m⟩

theorem append_core_on {one one' : Nat → Cells → EDen} {more more' : Nat → Cells → List Cell} {part part' : Nat → Part}
    {place place' : Nat → Nat} {d d' : Den} (h : d.core = d'.core)
    (ho : ∀ x ∈ d'.rows.zipIdx, (one x.2 x.1.full).val = (one' x.2 x.1.full).val ∧
      (one x.2 x.1.full).ok = (one' x.2 x.1.full).ok) :
    (Den.append one more part place d).core = (Den.append one' more' part' place' d').core := by
  simp only [Den.core, Prod.mk.injEq] at h
  have hb : (d'.rows.zipIdx.all fun x => (one x.2 x.1.full).ok) = d'.rows.zipIdx.all fun x => (one' x.2 x.1.full).ok :=
    all_on fun x hx => (ho x hx).2
  simp only [Den.core, Den.append, Den.settle_rows, Den.settle_ok, h.1, h.2, hb, Prod.mk.injEq, and_true]
  split
  · exact List.map_congr_left fun x hx => by rw [(ho x hx).1]
  · rfl

theorem subVal_errs {k : SubKind} {d : Den} (h : (Den.subVal k d).errs = []) : d.errs = [] := by
  unfold Den.subVal at h
  split at h
  · exact h
  · split at h
    · exact h
    · split at h
      · exact h
      · exact h
      · simp at h

/-- A subquery per row. -/
theorem Placed.apply {k : SubKind} {n : Nat} {sub sub' q p : Rel} {s : Site} {o : Row}
    (h : Placed w db q p [] (s.at 0) (s.at 0) o)
    (hsub : ∀ ch, ∀ r ∈ (p.den w db ch (s.at 0) o.full).rows, ∀ s', Placed w db sub sub' [] s' s' r) :
    Placed w db (.apply k n sub q) (.apply k n sub' p) [] s s o := by
  intro he
  have hp : ∀ ch, (p.den w db ch (s.at 0) o.full).errs = [] := fun ch =>
    Classical.byContradiction fun hn => Rel.errs_input (i := 0) (ch := .node {} fun _ => ch) (by simp [Rel.inputs]) hn (he _)
  have hs : ∀ ch, ∀ x ∈ (p.den w db ch (s.at 0) o.full).rows.zipIdx, ∀ c,
      (sub'.den w db c ((s.at 1).at (x.2 + 1)) x.1.full).errs = [] := by
    intro ch x hx c
    have := he (.node {} fun j => if j = 0 then ch else c)
    simp only [Rel.den, Den.apply, Den.append, Den.settle_errs, List.append_eq_nil_iff] at this
    have := List.flatMap_eq_nil_iff.1 this.1.1.2 x hx
    exact subVal_errs this
  have core : ∀ ch ch' : Choice, ch'.here = ch.here →
      (q.den w db (ch'.kid 0) (s.at 0) o.full).core = (p.den w db (ch.kid 0) (s.at 0) o.full).core →
      (∀ x ∈ (p.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx,
        (sub.den w db (ch'.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1.full).core =
          (sub'.den w db (ch.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1.full).core) →
      ((Rel.apply k n sub q).den w db ch' s o.full).core = ((Rel.apply k n sub' p).den w db ch s o.full).core := by
    intro ch ch' _ h1 h2
    unfold Rel.den
    exact append_core_on (one := fun i c => Den.subVal k (sub.den w db (ch'.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c))
      (one' := fun i c => Den.subVal k (sub'.den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c))
      (more := fun _ _ => []) (more' := fun _ _ => []) (place := id) (place' := id) h1
      fun x hx => subVal_core (h2 x hx)
  constructor
  · intro ch'
    obtain ⟨a, m⟩ := (h hp).1 (ch'.kid 0)
    have : ∀ i, ∃ c, ∀ r, (r, i) ∈ (p.den w db a (s.at 0) o.full).rows.zipIdx →
        (sub.den w db (ch'.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) r.full).core =
          (sub'.den w db c ((s.at 1).at (i + 1)) r.full).core := by
      intro i
      cases hr : (p.den w db a (s.at 0) o.full).rows[i]? with
      | none => exact ⟨.plain, fun r hm => by rw [List.mem_zipIdx_iff_getElem?] at hm; simp [hr] at hm⟩
      | some r =>
        have hm : (r, i) ∈ (p.den w db a (s.at 0) o.full).rows.zipIdx := List.mem_zipIdx_iff_getElem?.2 hr
        obtain ⟨c, mc⟩ := (hsub a r (List.fst_mem_of_mem_zipIdx hm) _ (hs a _ hm)).1 (ch'.kid (i + 1 + 1))
        refine ⟨c, fun r' hm' => ?_⟩
        rw [List.mem_zipIdx_iff_getElem?] at hm'
        simp only [hr, Option.some.injEq] at hm'
        subst hm'; exact mc.core
    let f := fun i => Classical.choose (this i)
    have hf := fun i => Classical.choose_spec (this i)
    exact ⟨.node ch'.here fun j => match j with | 0 => a | 1 => a | i + 2 => f i,
      .of_core (he _) (core _ _ rfl m.core fun x hx => hf x.2 x.1 hx)⟩
  · intro ch
    obtain ⟨a, m⟩ := (h hp).2 (ch.kid 0)
    have : ∀ i, ∃ c, ∀ r, (r, i) ∈ (p.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx →
        (sub.den w db c ((s.at 1).at (i + 1)) r.full).core =
          (sub'.den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) r.full).core := by
      intro i
      cases hr : (p.den w db (ch.kid 0) (s.at 0) o.full).rows[i]? with
      | none => exact ⟨.plain, fun r hm => by rw [List.mem_zipIdx_iff_getElem?] at hm; simp [hr] at hm⟩
      | some r =>
        have hm : (r, i) ∈ (p.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx := List.mem_zipIdx_iff_getElem?.2 hr
        obtain ⟨c, mc⟩ := (hsub _ r (List.fst_mem_of_mem_zipIdx hm) _ (hs _ _ hm)).2 (ch.kid (i + 1 + 1))
        refine ⟨c, fun r' hm' => ?_⟩
        rw [List.mem_zipIdx_iff_getElem?] at hm'
        simp only [hr, Option.some.injEq] at hm'
        subst hm'; exact mc.core
    let f := fun i => Classical.choose (this i)
    have hf := fun i => Classical.choose_spec (this i)
    exact ⟨.node ch.here fun j => match j with | 0 => a | 1 => a | i + 2 => f i,
      .of_core (he _) (core _ _ rfl m.core fun x hx => hf x.2 x.1 hx)⟩

/-- **Two recursions agree if their iterations do.** `S` and `S'`: the iterations, given the number and the choices of each; `T`: what
is known of the rows an iteration starts with. -/
theorem Den.rounds_match {α : Type} {d : Bool} {S S' : Nat → α → List Row → Den} {T : List Row → Prop} (a0 : α)
    (m : ∀ i t, T t → (∀ c, (S' i c t).errs = []) → (∀ c', ∃ c, (S i c' t).core = (S' i c t).core) ∧ ∀ c, ∃ c', (S i c' t).core = (S' i c t).core)
    (good : ∀ i c t, (S' i c t).errs = [] → (S' i c t).ok = true) (keep : ∀ i c seen t, T t → T (fresh d seen (S i c t).rows)) :
    ∀ {f i : Nat} {seen new : List Row}, T new → (∀ g : Nat → α, (rounds d (fun j => S' j (g j)) f i seen new).errs = []) →
      (∀ g' : Nat → α, ∃ g : Nat → α, (rounds d (fun j => S j (g' j)) f i seen new).core = (rounds d (fun j => S' j (g j)) f i seen new).core) ∧
      ∀ g : Nat → α, ∃ g' : Nat → α, (rounds d (fun j => S j (g' j)) f i seen new).core = (rounds d (fun j => S' j (g j)) f i seen new).core := by
  intro f
  induction f with
  | zero => exact fun _ _ => ⟨fun _ => ⟨fun _ => a0, rfl⟩, fun _ => ⟨fun _ => a0, rfl⟩⟩
  | succ f ih =>
    intro i seen new hT he
    by_cases hn : new = []
    · subst hn
      exact ⟨fun _ => ⟨fun _ => a0, by rw [rounds_empty, rounds_empty]⟩, fun _ => ⟨fun _ => a0, by rw [rounds_empty, rounds_empty]⟩⟩
    have hs : ∀ c, (S' i c new).errs = [] := fun c => by
      have h := he fun _ => c
      rw [rounds_some hn, turn_errs] at h
      exact (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1).1
    -- the choices `c` of this iteration, and `g` of the later ones
    have glue : ∀ (U : Nat → α → List Row → Den) (g : Nat → α) (c : α), (U i c new).ok = true →
        rounds d (fun j => U j (if j = i then c else g j)) (f + 1) i seen new = after ((U i c new).errs ++ limitErrs f)
          (rounds d (fun j => U j (g j)) f (i + 1) (seen ++ fresh d seen (U i c new).rows) (fresh d seen (U i c new).rows)) := by
      intro U g c ho
      rw [rounds_ok (step := fun j => U j (if j = i then c else g j)) hn (by simpa using ho)]
      simp only [↓reduceIte]
      exact congrArg _ (rounds_congr fun k hk t => by simp only [show k ≠ i by omega, ↓reduceIte])
    have self : ∀ (U : Nat → α → List Row → Den) (g : Nat → α), (fun j => U j (if j = i then g i else g j)) = fun j => U j (g j) :=
      fun U g => funext fun j => by by_cases e : j = i <;> simp [e]
    have go : ∀ c' c, (S i c' new).core = (S' i c new).core →
        (∀ g' : Nat → α, ∃ g : Nat → α, (rounds d (fun j => S j (if j = i then c' else g' j)) (f + 1) i seen new).core =
          (rounds d (fun j => S' j (if j = i then c else g j)) (f + 1) i seen new).core) ∧
        ∀ g : Nat → α, ∃ g' : Nat → α, (rounds d (fun j => S j (if j = i then c' else g' j)) (f + 1) i seen new).core =
          (rounds d (fun j => S' j (if j = i then c else g j)) (f + 1) i seen new).core := by
      intro c' c h
      have h1 : (S i c' new).rows = (S' i c new).rows := congrArg Prod.fst h
      have h2 : (S i c' new).ok = (S' i c new).ok := congrArg Prod.snd h
      have o' := good i c new (hs c)
      have o := h2.trans o'
      have tail := ih (i := i + 1) (seen := seen ++ fresh d seen (S' i c new).rows) (new := fresh d seen (S' i c new).rows)
        (h1 ▸ keep i c' seen new hT) fun g => by
          have e := he fun j => if j = i then c else g j
          rw [glue S' g c o'] at e
          exact (List.append_eq_nil_iff.1 e).2
      refine ⟨fun g' => ?_, fun g => ?_⟩
      · obtain ⟨g, hg⟩ := tail.1 g'
        exact ⟨g, by rw [glue S g' c' o, glue S' g c o', h1]; exact hg⟩
      · obtain ⟨g', hg⟩ := tail.2 g
        exact ⟨g', by rw [glue S g' c' o, glue S' g c o', h1]; exact hg⟩
    obtain ⟨m1, m2⟩ := m i new hT hs
    constructor
    · intro g'
      obtain ⟨c, h⟩ := m1 (g' i)
      obtain ⟨g, hg⟩ := (go _ _ h).1 g'
      rw [self S g'] at hg
      exact ⟨fun j => if j = i then c else g j, hg⟩
    · intro g
      obtain ⟨c', h⟩ := m2 (g i)
      obtain ⟨g', hg⟩ := (go _ _ h).2 g
      rw [self S' g] at hg
      exact ⟨fun j => if j = i then c' else g' j, hg⟩

/-- A recursion of which the base and the iterations are placed. -/
theorem Placed.recur {d : Bool} {b b' st st' : Rel} {ts : List SqlType} {s : Site} {o : Row} (hb : Placed w db b b' [] (s.at 0) (s.at 0) o)
    (hbt : ∀ ch, ∀ r ∈ (b.den w db ch (s.at 0) o.full).rows, r.Typed ts)
    (hst : ∀ t : Table, (∀ r ∈ t, r.Typed ts) → ∀ s', Placed w (db.set workName t) st st' [] s' s' o)
    (htt : ∀ t : Table, (∀ r ∈ t, r.Typed ts) → ∀ ch s', ∀ r ∈ (st.den w (db.set workName t) ch s' o.full).rows, r.Typed ts) :
    Placed w db (.recur d b st) (.recur d b' st') [] s s o := by
  intro he
  have hp : ∀ ch, (b'.den w db ch (s.at 0) o.full).errs = [] := fun ch =>
    Classical.byContradiction fun hn => Rel.errs_input (i := 0) (ch := .node {} fun _ => ch) (by simp [Rel.inputs]) hn (he _)
  let S : Nat → Choice → List Row → Den := fun i c t => st.den w (db.set workName t) c ((s.at 1).at i) o.full
  let S' : Nat → Choice → List Row → Den := fun i c t => st'.den w (db.set workName t) c ((s.at 1).at i) o.full
  have key : ∀ c' c, (b.den w db c' (s.at 0) o.full).core = (b'.den w db c (s.at 0) o.full).core →
      (∀ g' : Nat → Choice, ∃ g : Nat → Choice, (Den.recur d (b.den w db c' (s.at 0) o.full) fun i => S i (g' i)).core =
        (Den.recur d (b'.den w db c (s.at 0) o.full) fun i => S' i (g i)).core) ∧
      ∀ g : Nat → Choice, ∃ g' : Nat → Choice, (Den.recur d (b.den w db c' (s.at 0) o.full) fun i => S i (g' i)).core =
        (Den.recur d (b'.den w db c (s.at 0) o.full) fun i => S' i (g i)).core := by
    intro c' c h
    have h1 : (b.den w db c' (s.at 0) o.full).rows = (b'.den w db c (s.at 0) o.full).rows := congrArg Prod.fst h
    have h2 : (b.den w db c' (s.at 0) o.full).ok = (b'.den w db c (s.at 0) o.full).ok := congrArg Prod.snd h
    have o' := b'.den_good w db c (s.at 0) o (hp c)
    have ok := h2.trans o'
    have all := Den.rounds_match (d := d) (S := S) (S' := S') (T := fun t => ∀ r ∈ t, r.Typed ts) Choice.plain
      (fun i t ht hn => ⟨fun a => let ⟨a', m⟩ := (hst t ht _ hn).1 a; ⟨a', m.core⟩, fun a => let ⟨a', m⟩ := (hst t ht _ hn).2 a; ⟨a', m.core⟩⟩)
      (fun i a t => st'.den_good w _ a _ o) (fun i a seen t ht r hr => htt t ht a _ r (Den.mem_fresh hr))
      (f := iterationLimit) (i := 0) (seen := Den.fresh d [] (b'.den w db c (s.at 0) o.full).rows)
      (new := Den.fresh d [] (b'.den w db c (s.at 0) o.full).rows) (fun r hr => hbt c' r (h1 ▸ Den.mem_fresh hr)) fun g => by
        have e : (Den.recur d (b'.den w db c (s.at 0) o.full) fun i => S' i (g i)).errs = [] := by
          have := he (.node {} fun j => match j with | 0 => c | j + 1 => g j)
          rw [Rel.den] at this; exact this
        rw [Den.recur, Den.turn_errs, ite_eq_left o'] at e
        exact (List.append_eq_nil_iff.1 e).2
    refine ⟨fun g' => ?_, fun g => ?_⟩
    · obtain ⟨g, hg⟩ := all.1 g'
      exact ⟨g, by unfold Den.recur Den.turn; rw [ite_eq_left ok, ite_eq_left o', h1]; exact hg⟩
    · obtain ⟨g', hg⟩ := all.2 g
      exact ⟨g', by unfold Den.recur Den.turn; rw [ite_eq_left ok, ite_eq_left o', h1]; exact hg⟩
  constructor
  · intro ch'
    obtain ⟨c, m⟩ := (hb hp).1 (ch'.kid 0)
    obtain ⟨g, hg⟩ := (key _ _ m.core).1 fun i => ch'.kid (i + 1)
    exact ⟨.node {} fun j => match j with | 0 => c | j + 1 => g j, .of_core (he _) (by rw [Rel.den, Rel.den]; exact hg)⟩
  · intro ch
    obtain ⟨c', m⟩ := (hb hp).2 (ch.kid 0)
    obtain ⟨g', hg⟩ := (key _ _ m.core).2 fun i => ch.kid (i + 1)
    exact ⟨.node {} fun j => match j with | 0 => c' | j + 1 => g' j, .of_core (he _) (by rw [Rel.den, Rel.den]; exact hg)⟩

/-- `Rel.push_placed` for tables of which the rows are typed only, such as the working table of a recursion. -/
theorem Rel.push_placed_given {D : Decls} {w : World} {db : Database} (hw : w.Conforms D.contracts) (hdb : D.Given db) : ∀ (q : Rel)
    {cs : List Expr}, (∀ c ∈ cs, c.drops = true) → ∀ {os ts : List SqlType}, q.type? D os = some ts → ∀ (s : Site) {o : Row}, o.Typed os →
    Placed w db q (q.push cs) cs (s.under !cs.isEmpty) s o
  | .scan _, cs, hc, _, _, _, _, _, _ => by
    unfold Rel.push; exact Placed.where hc (fun he => ⟨fun c => ⟨c, .of_core (he _) rfl⟩, fun c => ⟨c, .of_core (he _) rfl⟩⟩)
  | .values _ _, cs, hc, _, _, _, _, _, _ => by
    unfold Rel.push; exact Placed.where hc (fun he => ⟨fun c => ⟨c, .of_core (he _) rfl⟩, fun c => ⟨c, .of_core (he _) rfl⟩⟩)
  | .filter p q, cs, hc, os, ts, h, s, o, ho => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push
    have := q.push_placed_given hw hdb (cs := p.conjs ++ cs) (fun c h => (List.mem_append.1 h).elim (p.conjs_drops c) (hc c)) ‹_› s ho
    refine Placed.filter ?_
    rwa [isEmpty_append, Bool.not_and, ← Expr.drops, ← Site.under_under] at this
  | .project es q, cs, hc, os, ts, h, s, o, ho => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push
    refine Placed.where hc (Placed.unary (F := .project es) (q.push_placed_given hw hdb (cs := []) nofun ‹_› _ ho) (by simp [Rel.inputs]) ?_)
    intro ch ch' _ ih
    have hs := fun b => Den.settle_core (b := b) (p := ch'.here.part 1) (p' := ch.here.part 1) ih
    simp only [Den.core, Prod.mk.injEq] at hs
    simp only [Den.core, Rel.den, Den.project, Den.ready_core ih, (hs _).1, (hs _).2]
  | .join k wl wr on l r, cs, hd, os, ts, h, s, o, ho => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    rename_i us vs hl hr
    split at h; rotate_left; · contradiction
    rename_i hc
    cases k with
    | inner =>
      unfold Rel.push
      have hall : ∀ c ∈ on.conjs ++ cs, c.drops = true := fun c h => (List.mem_append.1 h).elim (on.conjs_drops c) (hd c)
      have h1 := l.push_placed_given hw hdb (cs := onLeft wl (on.conjs ++ cs)) (fun c h => hall c (List.mem_filter.1 h).1) hl (s.left .inner) ho
      have h2 := r.push_placed_given hw hdb (cs := onRight wl (on.conjs ++ cs)) (fun c h => by
        obtain ⟨c, h', rfl⟩ := List.mem_map.1 h
        have := hall c (List.mem_filter.1 h').1
        unfold Expr.drops at this ⊢; rw [c.drops_drop]; exact this) hr (s.right .inner) ho
      rw [Site.under_of_above (by rfl)] at h1 h2
      refine Placed.innerJoin ⟨rfl, rfl⟩ h1 h2 fun ch a ha => ?_
      have := (cellsTyped_full.2 ((l.den_given hw hdb hl ch _ (cellsTyped_full.2 ho)).rows a ha)).length
      simpa [Row.full, hc.1] using this
    | left | full =>
      unfold Rel.push
      refine Placed.where hd (Placed.binary (F := .join _ wl wr on) (l.push_placed_given hw hdb (cs := []) nofun hl _ ho) (r.push_placed_given hw hdb (cs := []) nofun hr _ ho)
        rfl ?_)
      intro ch ch' il ir
      simp only [Den.core, Prod.mk.injEq] at il ir
      simp only [Den.core, Rel.den, Den.join, Den.settle_rows, il.1, il.2, ir.1, ir.2]
  | .agg keys aggs q, cs, hc, os, ts, h, s, o, ho => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push
    refine Placed.where hc (Placed.unary (F := .agg keys aggs) (q.push_placed_given hw hdb (cs := []) nofun ‹_› _ ho) (by simp [Rel.inputs]) ?_)
    intro ch ch' e ih
    have hs := fun b => Den.settle_core (b := b) (p := ch'.here.part 1) (p' := ch.here.part 1) ih
    simp only [Den.core, Prod.mk.injEq] at hs
    have ha : ∀ s, aggSpec w aggs ch' s o.full = aggSpec w aggs ch s o.full := fun s => by unfold aggSpec; rw [e]
    simp only [Den.core, Rel.den, Den.agg, ha, Den.ready_core ih, (hs _).1, (hs _).2]
  | .window part order f args q, cs, hc, os, ts, h, s, o, ho => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push
    refine Placed.where hc (Placed.unary (F := .window part order f args) (q.push_placed_given hw hdb (cs := []) nofun ‹_› _ ho) (by simp [Rel.inputs]) ?_)
    intro ch ch' e ih
    have hs := fun b => Den.settle_core (b := b) (p := ch'.here.part 1) (p' := ch.here.part 1) ih
    simp only [Den.core, Prod.mk.injEq] at hs
    have hw' : ∀ s, winRun w f ch' s = winRun w f ch s := fun s => by unfold winRun; rw [e]
    simp only [Den.core, Rel.den, Den.window, hw', e, Den.ready_core ih, (hs _).1, (hs _).2]
  | .unnest e outer q, cs, hc, os, ts, h, s, o, ho => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push
    refine Placed.where hc (Placed.unary_at (F := .unnest e outer) (((s.under !cs.isEmpty).at 0).under (!outer)) (q.push_placed_given hw hdb (cs := []) nofun ‹_› _ ho) (by simp [Rel.inputs]) ?_)
    intro ch ch' _ ih
    have hs := fun b => Den.settle_core (b := b) (p := ch'.here.part 1) (p' := ch.here.part 1) ih
    simp only [Den.core, Prod.mk.injEq] at hs
    simp only [Den.core, Rel.den, Den.unnest, Den.ready_core ih, (hs _).1, (hs _).2]
  | .union l r, cs, hc, os, ts, h, s, o, ho => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    rename_i us vs hl hr
    unfold Rel.push
    refine Placed.where hc (Placed.binary (F := .union) (l.push_placed_given hw hdb (cs := []) nofun hl _ ho) (r.push_placed_given hw hdb (cs := []) nofun hr _ ho)
      rfl ?_)
    intro ch ch' il ir
    simp only [Den.core, Prod.mk.injEq] at il ir
    simp only [Den.core, Rel.den, Den.union, il.1, il.2, ir.1, ir.2]
  | .distinct q, cs, hc, os, ts, h, s, o, ho => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push
    refine Placed.where hc (Placed.unary (F := .distinct) (q.push_placed_given hw hdb (cs := []) nofun ‹_› _ ho) (by simp [Rel.inputs]) ?_)
    intro ch ch' _ ih
    simp only [Den.core, Prod.mk.injEq] at ih
    simp only [Den.core, Rel.den, Den.distinct, ih.1, ih.2]
  | .limit order n q, cs, hc, os, ts, h, s, o, ho => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push
    refine Placed.where hc (Placed.unary (F := .limit order n) (q.push_placed_given hw hdb (cs := []) nofun ‹_› _ ho) (by simp [Rel.inputs]) ?_)
    intro ch ch' e ih
    have hs := fun b => Den.settle_core (b := b) (p := ch'.here.part 1) (p' := ch.here.part 1) ih
    simp only [Den.core, Prod.mk.injEq] at hs
    simp only [Den.core, Rel.den, Den.limit, e, Den.ready_core ih, (hs _).1, (hs _).2]
  | .apply k n sub q, cs, hc, os, ts, h, s, o, ho => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    rename_i us hq
    split at h; rotate_left; · contradiction
    obtain ⟨vs, hv⟩ : ∃ vs, sub.type? D us = some vs := by
      split at h
      · exact ⟨_, ‹_›⟩
      · exact ⟨_, ‹_›⟩
      · contradiction
    unfold Rel.push
    have ih : Placed w db q (q.push []) [] ((s.under !cs.isEmpty).at 0) ((s.under !cs.isEmpty).at 0) o := q.push_placed_given hw hdb (cs := []) nofun hq ((s.under !cs.isEmpty).at 0) ho
    refine Placed.where hc (fun he => Placed.apply ih (fun ch r hr s' => sub.push_placed_given hw hdb (cs := []) nofun hv s' ?_) he)
    have hp : ∀ ch, ((q.push []).den w db ch ((s.under !cs.isEmpty).at 0) o.full).errs = [] := fun ch =>
      Classical.byContradiction fun hn => Rel.errs_input (i := 0) (ch := .node {} fun _ => ch) (by simp [Rel.inputs]) hn (he _)
    obtain ⟨ch', m⟩ := (ih hp).2 ch
    have ht := (q.den_given hw hdb hq ch' ((s.under !cs.isEmpty).at 0) (cellsTyped_full.2 ho)).rows
    rw [(Prod.mk.inj m.core).1] at ht
    exact ht r hr
  | .call f consts args q, cs, hc, os, ts, h, s, o, ho => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push
    refine Placed.where hc (Placed.unary (F := .call f consts args) (q.push_placed_given hw hdb (cs := []) nofun ‹_› _ ho) (by simp [Rel.inputs]) ?_)
    intro ch ch' _ ih
    unfold Rel.den
    have e := append_core_on (one := callAt w f consts (exprsOf w.env o.full args) (s.under !cs.isEmpty))
      (one' := callAt w f consts (exprsOf w.env o.full args) (s.under !cs.isEmpty)) (more := fun _ _ => []) (more' := fun _ _ => [])
      (part := ch'.here.part) (part' := ch.here.part) (place := id) (place' := id) ih fun _ _ => ⟨rfl, rfl⟩
    exact e
  | .rowwise f consts is n q, cs, hc, os, ts, h, s, o, ho => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push
    refine Placed.where hc (Placed.unary (F := .rowwise f consts is n) (q.push_placed_given hw hdb (cs := []) nofun ‹_› _ ho) (by simp [Rel.inputs]) ?_)
    intro ch ch' _ ih
    simp only [Den.core, Prod.mk.injEq] at ih
    simp only [Den.core, Rel.den, Den.rowwise, ih.1, ih.2]
  | .table f consts q, cs, hc, os, ts, h, s, o, ho => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push
    refine Placed.where hc (Placed.unary (F := .table f consts) (q.push_placed_given hw hdb (cs := []) nofun ‹_› _ ho) (by simp [Rel.inputs]) ?_)
    intro ch ch' e ih
    simp only [Den.core, Prod.mk.injEq] at ih
    have ha : ∀ s, tableRun w f consts ch' s = tableRun w f consts ch s := fun s => by unfold tableRun; rw [e]
    simp only [Den.core, Rel.den, Den.table, ha, ih.1, ih.2]
  | .recur d b st, cs, hc, os, ts, h, s, o, ho => by
    obtain ⟨hb, hs, -⟩ := Rel.type?_recur h
    have ho' := cellsTyped_full.2 ho
    unfold Rel.push
    exact Placed.where hc (Placed.recur (ts := ts) (b.push_placed_given hw hdb (cs := []) nofun hb _ ho) (fun ch => (b.den_given hw hdb hb ch _ ho').rows)
      (fun t ht s' => st.push_placed_given (D := D.set workName ts) hw (hdb.set ht) (cs := []) nofun hs s' ho)
      fun t ht ch s' => (st.den_given (D := D.set workName ts) hw (hdb.set ht) hs ch s' ho').rows)

/-- **Placing the conditions keeps the documented rows.** `q` is the query as it is written,
with every condition where it stands; `q.push cs` is the plan the core computes. If no error
is possible in the plan, both have the same runs: whatever the engine chooses, the written
query succeeds, and the plan keeps exactly its rows on which `cs` are TRUE.

意味: 条件を置き直した実行計画と、書かれたとおりの問い合わせは、起こりうるエラーが無ければ、同じ行を返す。 -/
theorem Rel.push_placed {D : Decls} (hw : w.Conforms D.contracts) (hdb : D.Fits db) : ∀ (q : Rel)
    {cs : List Expr}, (∀ c ∈ cs, c.drops = true) → ∀ {os ts : List SqlType}, q.type? D os = some ts → ∀ (s : Site) {o : Row}, o.Typed os →
    Placed w db q (q.push cs) cs (s.under !cs.isEmpty) s o := fun q _ hc _ _ h s _ ho => q.push_placed_given hw hdb.given hc h s ho

/-- **An established verification speaks about the query as written**: with every condition
where the author wrote it, and whatever order the engine takes the rows in, the query
succeeds and its rows satisfy the statement.

**検証が成立すれば、書かれたとおりの問い合わせ（条件を置き直さないもの）も成功し、その行は要求を満たす。** -/
theorem Holds.documented {D : Decls} (hw : w.Conforms D.contracts) (hdb : D.Fits db) {q : Rel} {ts : List SqlType}
    (hq : q.type? D [] = some ts) {post : Table → Prop} {node : String} (h : Holds w q db post node) (ch : Choice) :
    (q.den w db ch (.top node) []).ok = true ∧ ∀ t, (q.den w db ch (.top node) []).rows.Perm t → post t := by
  have he : ∀ ch, (q.run w db ch node).errs = [] := fun ch =>
    Classical.byContradiction fun he => h.noFailure ⟨ch, he⟩
  obtain ⟨ch', m⟩ := (q.push_placed hw hdb (cs := []) nofun hq (.top node) (o := []) trivial he).1 ch
  have hc := m.core
  simp only [Den.core, Prod.mk.injEq] at hc
  exact ⟨m.ok, fun t ht => h.post t ⟨ch', m.ok', hc.1 ▸ ht⟩⟩

end

end Flowtract.GoogleSql.Core
