import Flowtract.GoogleSql.Tree.SimExpr
import Flowtract.GoogleSql.Tree.Runs

/-!
# Flowtract.GoogleSql.Tree.RealExpr — an outcome of the tree for what the plan computes

The way back of `Tree.SimExpr`. A converted expression has been computed on a row, with a value or
without one. `RSim`: the tree permits an outcome of the same kind, and the same value.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Source Err Res Value Table Each EDen)

/-- 意味: 計算の結果 `d` に、木の結果 `r` が対応すること。値があれば同じ値、値が無ければ何かのエラー。 -/
def Tells (d : EDen) (r : Res) : Prop := (d.ok = true ∧ r = .ok d.val) ∨ (d.ok = false ∧ ∃ e, r = .error e)

theorem Tells.ok {d : EDen} {v : Value} (h : Tells d (.ok v)) : d.ok = true ∧ d.val = v := by
  rcases h with ⟨h, e⟩ | ⟨_, _, e⟩
  · cases e; exact ⟨h, rfl⟩
  · cases e
theorem Tells.error {d : EDen} {e : Err} (h : Tells d (.error e)) : d.ok = false := by
  rcases h with ⟨_, e⟩ | ⟨h, _⟩
  · cases e
  · exact h
theorem Tells.exists (d : EDen) : ∃ r, Tells d r := by
  cases h : d.ok with
  | true => exact ⟨_, .inl ⟨h, rfl⟩⟩
  | false => exact ⟨.error .external, .inr ⟨h, _, rfl⟩⟩
theorem Tells.of_ok {d : EDen} {r : Res} (h : Tells d r) (hk : d.ok = true) : r = .ok d.val := by
  rcases h with ⟨_, e⟩ | ⟨h, _⟩
  · exact e
  · rw [hk] at h; cases h

theorem tells_ok {d : EDen} {v : Value} (h : d.ok = true) (h' : d.val = v) : Tells d (.ok v) := .inl ⟨h, by rw [h']⟩
theorem tells_error {d : EDen} {e : Err} (h : d.ok = false) : Tells d (.error e) := .inr ⟨h, _, rfl⟩

/-- All have values, or one has failed. -/
theorem tells_all : ∀ {ds : List EDen} {rs : List Res}, Each Tells ds rs →
    ((∀ d ∈ ds, d.ok = true) ∧ rs = ds.map fun d => .ok d.val) ∨ (∃ d ∈ ds, d.ok = false) ∧ ∃ e, .error e ∈ rs
  | [], [], _ => .inl ⟨by simp, rfl⟩
  | d :: ds, r :: rs, h => by
    rcases h.1 with ⟨h1, rfl⟩ | ⟨h1, e, rfl⟩
    · rcases tells_all h.2 with ⟨h2, rfl⟩ | ⟨⟨d', hd, h2⟩, e, he⟩
      · exact .inl ⟨by simpa [h1] using h2, rfl⟩
      · exact .inr ⟨⟨d', .tail _ hd, h2⟩, e, .tail _ he⟩
    · exact .inr ⟨⟨d, .head _, h1⟩, e, .head _⟩

/-! ## Calls -/

section
variable {env : Core.Env} {o r : Row}

abbrev evalAt (env : Core.Env) (o r : Row) (e : Core.Expr) : EDen := e.eval env o.full r.full

theorem call_not {f : Core.Fn} {as : List Core.Expr} (h : ∃ a ∈ as, (evalAt env o r a).ok = false) : (evalAt env o r (.call f as)).ok = false := by
  obtain ⟨a, ha, h⟩ := h
  have : (as.map (evalAt env o r)).all (·.ok) = false := List.all_eq_false.2 ⟨_, List.mem_map_of_mem ha, by simp [h]⟩
  simp only [evalAt, Core.Expr.eval, Core.Expr.evalList_eq, EDen.call, EDen.ofRes] at this ⊢
  simp [this]

theorem eden_call_all {f : List Value → Except Err Value} {ds : List EDen} (h : ∀ d ∈ ds, d.ok = true) : Tells (EDen.call f ds) (f (ds.map (·.val))) := by
  simp only [EDen.call, EDen.ofRes, List.all_eq_true.2 h, ↓reduceIte]
  split
  · rename_i e; rw [e]; exact .inl ⟨rfl, rfl⟩
  · rename_i e; rw [e]; exact .inr ⟨rfl, _, rfl⟩

theorem call_all {f : Core.Fn} {as : List Core.Expr} (h : ∀ a ∈ as, (evalAt env o r a).ok = true) :
    Tells (evalAt env o r (.call f as)) (f.app env (as.map (valOf env o r))) := by
  have := eden_call_all (f := f.app env) (ds := as.map (evalAt env o r)) (by simpa using h)
  rw [List.map_map] at this
  simp only [evalAt, Core.Expr.eval, Core.Expr.evalList_eq]; exact this

theorem safe_not {f : Core.Fn} {as : List Core.Expr} (h : ∃ a ∈ as, (evalAt env o r a).ok = false) : (evalAt env o r (.safe f as)).ok = false := by
  obtain ⟨a, ha, h⟩ := h
  have : (as.map (evalAt env o r)).all (·.ok) = false := List.all_eq_false.2 ⟨_, List.mem_map_of_mem ha, by simp [h]⟩
  simp only [evalAt, Core.Expr.eval, Core.Expr.evalList_eq, EDen.safeCall, EDen.call, EDen.ofRes] at this ⊢
  simp [this]

theorem safe_all {f : Core.Fn} {as : List Core.Expr} (h : ∀ a ∈ as, (evalAt env o r a).ok = true) :
    Tells (evalAt env o r (.safe f as)) (made (f.app env (as.map (valOf env o r)))) := by
  have := eden_call_all (f := fun vs => match f.app env vs with
    | .error (.size k) => .error (.size k)
    | r => .ok (r.toOption.getD none)) (ds := as.map (evalAt env o r)) (by simpa using h)
  rw [List.map_map] at this
  have e : ∀ x : Except Err Value, (match x with
      | .error (.size k) => (.error (.size k) : Except Err Value)
      | r => .ok (r.toOption.getD none)) = match x with
      | .error (.size k) => .error (.size k)
      | .error _ => .ok none
      | .ok v => .ok v := by
    intro x
    match x with
    | .ok _ | .error (.size _) => rfl
    | .error e => cases e <;> rfl
  simp only [evalAt, Core.Expr.eval, Core.Expr.evalList_eq, EDen.safeCall]
  have h2 : made (f.app env (as.map (valOf env o r))) = _ := (e (f.app env (as.map (valOf env o r)))).symm
  rw [h2]; exact this

/-- AND and OR. -/
theorem conn_tells {abs : Bool} {as : List Core.Expr} {rs : List Res} (h : Each (fun a r' => Tells (evalAt env o r a) r') as rs) :
    (∃ res, Tells (evalAt env o r (.conn abs as)) res ∧ Core.OutN abs rs res) ∨
      ∃ v : Value, (.ok v : Res) ∈ rs ∧ v.isBoolish = false ∧ (evalAt env o r (.conn abs as)).ok = false := by
  have hE : evalAt env o r (.conn abs as) = EDen.conn abs (as.map (evalAt env o r)) := by
    simp only [evalAt, Core.Expr.eval, Core.Expr.evalList_eq]
  rw [hE]
  have h : Each Tells (as.map (evalAt env o r)) rs := Each.map_left.1 h
  have hg : ∀ d ∈ as.map (evalAt env o r), d.Good := by
    intro d hd; obtain ⟨e, _, rfl⟩ := List.mem_map.1 hd; exact e.eval_good _ _ _
  generalize as.map (evalAt env o r) = ds at h hg
  have hm : ∀ v : Value, (.ok v : Res) ∈ rs ↔ ds.any (·.is v) = true := by
    intro v
    simp only [List.any_eq_true, EDen.is, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro hv; obtain ⟨d, hd, ht⟩ := Each.of_mem h _ hv; exact ⟨d, hd, ht.ok⟩
    · rintro ⟨d, hd, h1, h2⟩
      obtain ⟨r', hr, ht⟩ := Each.of_mem (Each.flip h) _ hd
      rw [ht.of_ok h1, h2] at hr; exact hr
  have ha : ds.any (fun d => !d.ok && d.errs.isEmpty) = false := List.any_eq_false.2 fun d hd => by
    cases hk : d.ok with
    | true => simp
    | false =>
      have : d.errs ≠ [] := fun e => by have := hg d hd e; rw [hk] at this; cases this
      simpa using this
  unfold EDen.conn
  simp only [ha]
  cases h1 : ds.any (·.is (some (.bool abs)))
  · have n1 : (.ok (some (.bool abs)) : Res) ∉ rs := fun hv => by rw [(hm _).1 hv] at h1; cases h1
    cases h2 : ds.any (·.is none)
    · have n2 : (.ok none : Res) ∉ rs := fun hv => by rw [(hm _).1 hv] at h2; cases h2
      cases h3 : ds.all (·.is (some (.bool !abs)))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨d, hd, h3⟩ := List.all_eq_false.1 h3
        obtain ⟨r', hr, ht⟩ := Each.of_mem (Each.flip h) _ hd
        rcases ht with ⟨hk, rfl⟩ | ⟨hk, e, rfl⟩
        · cases hb : d.val.isBoolish with
          | false => exact .inr ⟨_, hr, hb, trivial⟩
          | true =>
            rcases Core.boolish_cases hb abs with e | e | e
            · rw [e] at hr; exact absurd hr n2
            · rw [e] at hr; exact absurd hr n1
            · simp [EDen.is, hk, e] at h3
        · exact .inl ⟨.error e, tells_error rfl, .inl ⟨e, hr, rfl⟩⟩
      · refine .inl ⟨_, .inl ⟨rfl, rfl⟩, .inr (.inr (.inr ⟨fun r' hr => ?_, rfl⟩))⟩
        obtain ⟨d, hd, ht⟩ := Each.of_mem h _ hr
        have := List.all_eq_true.1 h3 d hd
        simp only [EDen.is, Bool.and_eq_true, decide_eq_true_eq] at this
        rw [ht.of_ok this.1, this.2]
    · exact .inl ⟨_, .inl ⟨rfl, rfl⟩, .inr (.inr (.inl ⟨(hm _).2 h2, fun h => absurd h n1, rfl⟩))⟩
  · exact .inl ⟨_, .inl ⟨rfl, rfl⟩, .inr (.inl ⟨(hm _).2 h1, rfl⟩)⟩

/-- A comparison, whatever became of the operands. -/
theorem cmp_tells {g : Core.Fn} {f : Core.Datum → Core.Datum → Option Bool} (hg : ∀ env, g.app env = Core.cmp f) {a b : Core.Expr} {x y : Res}
    (ha : Tells (evalAt env o r a) x) (hb : Tells (evalAt env o r b) y) : ∃ c, Tells (evalAt env o r (.call g [a, b])) c ∧ Compared f x y c := by
  rcases ha with ⟨h1, rfl⟩ | ⟨h1, e, rfl⟩
  · rcases hb with ⟨h2, rfl⟩ | ⟨h2, e, rfl⟩
    · exact ⟨_, call_all (by simp [h1, h2]), .inr (.inr ⟨_, _, rfl, rfl, by rw [hg]; rfl⟩)⟩
    · exact ⟨_, tells_error (call_not ⟨b, by simp, h2⟩), .inr (.inl ⟨e, rfl, rfl⟩)⟩
  · exact ⟨_, tells_error (call_not ⟨a, by simp, h1⟩), .inl ⟨e, rfl, rfl⟩⟩

theorem cmp_boolish {f : Core.Datum → Core.Datum → Option Bool} {v u z : Value} (h : Core.cmp f [v, u] = .ok z) : z.isBoolish = true := by
  unfold Core.cmp at h
  cases v <;> cases u <;> simp only [Core.strict2, Except.ok.injEq] at h
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · split at h <;> cases h; rfl

theorem compared_boolish {f : Core.Datum → Core.Datum → Option Bool} {x y : Res} {z : Value} (h : Compared f x y (.ok z)) : z.isBoolish = true := by
  rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩
  · cases h
  · cases h
  · exact cmp_boolish h.symm

theorem conn_compared {abs : Bool} {as : List Core.Expr} {rs : List Res} (h : Each (fun a r' => Tells (evalAt env o r a) r') as rs)
    (hb : ∀ v : Value, (.ok v : Res) ∈ rs → v.isBoolish = true) : ∃ res, Tells (evalAt env o r (.conn abs as)) res ∧ Core.OutN abs rs res :=
  (conn_tells h).resolve_right fun ⟨v, h1, h2, _⟩ => by rw [hb v h1] at h2; cases h2

theorem ite_tells {c a b : Core.Expr} {x : Value} (h : Tells (evalAt env o r c) (.ok x)) (hb : x.isBoolish = true) {res : Res}
    (h' : Tells (evalAt env o r (if x.isTrue then a else b)) res) : Tells (evalAt env o r (.ite c a b)) res := by
  obtain ⟨h1, rfl⟩ := h.ok
  simp only [evalAt, Core.Expr.eval, EDen.ite] at h1 hb h' ⊢
  cases ht : (c.eval env o.full r.full).val.isTrue <;>
    simp only [h1, hb, ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h' ⊢ <;> exact h'

theorem ite_not {c a b : Core.Expr} (h : (evalAt env o r c).ok = false ∨ (evalAt env o r c).val.isBoolish = false) :
    (evalAt env o r (.ite c a b)).ok = false := by
  simp only [evalAt, Core.Expr.eval, EDen.ite] at h ⊢
  rcases h with h | h
  · simp [h]
  · cases hk : (c.eval env o.full r.full).ok <;> simp [h]

theorem ifNull_not {a b : Core.Expr} (h : (evalAt env o r a).ok = false) : (evalAt env o r (.ifNull a b)).ok = false := by
  simp only [evalAt, Core.Expr.eval, EDen.ifNull] at h ⊢; simp [h]
theorem ifNull_some {a b : Core.Expr} {d : Core.Datum} (h : Tells (evalAt env o r a) (.ok (some d))) : Tells (evalAt env o r (.ifNull a b)) (.ok (some d)) := by
  obtain ⟨h1, h2⟩ := h.ok
  simp only [evalAt, Core.Expr.eval, EDen.ifNull] at h1 h2 ⊢
  simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]; exact tells_ok h1 h2
theorem ifNull_none {a b : Core.Expr} {res : Res} (h : Tells (evalAt env o r a) (.ok none)) (h' : Tells (evalAt env o r b) res) :
    Tells (evalAt env o r (.ifNull a b)) res := by
  obtain ⟨h1, h2⟩ := h.ok
  simp only [evalAt, Core.Expr.eval, EDen.ifNull] at h1 h2 h' ⊢
  simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact h'

theorem concat_not : ∀ (as : List Core.Expr) {a : Core.Expr}, (∃ x ∈ a :: as, (evalAt env o r x).ok = false) →
    (evalAt env o r (as.foldl (fun x y => .call .concat [x, y]) a)).ok = false
  | [], a, ⟨x, hx, h⟩ => by cases List.mem_singleton.1 hx; exact h
  | b :: as, a, ⟨x, hx, h⟩ => by
    refine concat_not as ?_
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, .head _, call_not ⟨x, by simp, h⟩⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, .head _, call_not ⟨x, by simp, h⟩⟩
      · exact ⟨x, .tail _ hx, h⟩

theorem concat_all : ∀ (as : List Core.Expr) {a : Core.Expr}, (∀ x ∈ a :: as, (evalAt env o r x).ok = true) →
    Tells (evalAt env o r (as.foldl (fun x y => .call .concat [x, y]) a)) (Op.value env .concat ((a :: as).map (valOf env o r)))
  | [], a, h => .inl ⟨h a (.head _), rfl⟩
  | b :: as, a, h => by
    have h1 := call_all (env := env) (o := o) (r := r) (f := .concat) (as := [a, b]) (by simp [h a (.head _), h b (.tail _ (.head _))])
    simp only [Op.value, List.map_cons, List.map_nil, List.foldlM_cons, List.foldl_cons] at h1 ⊢
    cases e : Core.Fn.app env .concat [valOf env o r a, valOf env o r b] with
    | ok v =>
      rw [e] at h1
      have h2 := concat_all as (a := .call .concat [a, b]) fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h1.ok.1
        · exact h x (.tail _ (.tail _ hx))
      simp only [Op.value, List.map_cons, show valOf env o r (.call .concat [a, b]) = v from h1.ok.2] at h2
      exact h2
    | error x =>
      rw [e] at h1
      exact tells_error (concat_not as ⟨_, .head _, h1.error⟩)

/-- 意味: 式が、引数のどれかの値が無ければ値を持たず、すべてあれば、関数の値と同じ結果を持つこと。 -/
def Strict (env : Core.Env) (o r : Row) (op : Op) (es : List Core.Expr) (e : Core.Expr) : Prop :=
  ((∃ x ∈ es, (evalAt env o r x).ok = false) → (evalAt env o r e).ok = false) ∧
    ((∀ x ∈ es, (evalAt env o r x).ok = true) → Tells (evalAt env o r e) (op.value env (es.map (valOf env o r))))

/-- What the tree permits for a call, by the outcomes of its arguments. -/
def Op.Permits (env : Core.Env) (op : Op) (rs : List Res) (res : Res) : Prop :=
  (∃ x, .error x ∈ rs ∧ res = .error x) ∨ (∃ vs : List Value, rs = vs.map .ok ∧ res = op.value env vs) ∨ op.Early env rs res

theorem Strict.permits {op : Op} {es : List Core.Expr} {e : Core.Expr} (h : Strict env o r op es e) {rs : List Res}
    (hr : Each (fun a r' => Tells (evalAt env o r a) r') es rs) : ∃ res, Tells (evalAt env o r e) res ∧ op.Permits env rs res := by
  have hr := Each.map_left.1 hr
  rcases tells_all hr with ⟨h1, rfl⟩ | ⟨⟨d, hd, h1⟩, x, hx⟩
  · exact ⟨_, h.2 fun x hx => h1 _ (List.mem_map_of_mem hx), .inr (.inl ⟨es.map (valOf env o r), by simp, rfl⟩)⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    exact ⟨.error x, tells_error (h.1 ⟨a, ha, h1⟩), .inl ⟨x, hx, rfl⟩⟩

theorem notEqual_tells {a b : Core.Expr} {rs : List Res} (hr : Each (fun a r' => Tells (evalAt env o r a) r') [a, b] rs) : ∃ res, Tells (evalAt env o r (.call .not [.call .eq [a, b]])) res ∧ Op.Permits env .notEqual rs res := by
  refine Strict.permits (op := .notEqual) (es := [a, b]) ⟨fun h => call_not ⟨_, .head _, call_not h⟩, fun h => ?_⟩ hr
  have h1 := call_all (f := .eq) h
  have h2 : eqValue (valOf env o r a) (valOf env o r b) = Core.Fn.eq.app env ([a, b].map (valOf env o r)) := rfl
  simp only [Op.value, List.map_cons, List.map_nil] at h2 ⊢
  rw [h2]
  cases e : Core.Fn.eq.app env [valOf env o r a, valOf env o r b] with
  | ok v =>
    simp only [List.map_cons, List.map_nil, e] at h1
    have h3 := call_all (env := env) (o := o) (r := r) (f := .not) (as := [.call .eq [a, b]]) (by simpa using h1.ok.1)
    simp only [List.map_cons, List.map_nil, show valOf env o r (.call .eq [a, b]) = v from h1.ok.2] at h3
    exact h3
  | error x =>
    simp only [List.map_cons, List.map_nil, e] at h1
    exact tells_error (call_not ⟨_, .head _, h1.error⟩)

theorem nullIf_tells {t : Core.SqlType} {a b : Core.Expr} {rs : List Res} (hr : Each (fun a r' => Tells (evalAt env o r a) r') [a, b] rs) : ∃ res, Tells (evalAt env o r (.ite (.call .eq [a, b]) (.lit t none) a)) res ∧ Op.Permits env .nullIf rs res := by
  refine Strict.permits (op := .nullIf) (es := [a, b]) ⟨fun h => ite_not (.inl (call_not h)), fun h => ?_⟩ hr
  have h1 := call_all (f := .eq) h
  have h2 : eqValue (valOf env o r a) (valOf env o r b) = Core.Fn.eq.app env ([a, b].map (valOf env o r)) := rfl
  simp only [Op.value, List.map_cons, List.map_nil] at h2 ⊢
  rw [h2]
  cases e : Core.Fn.eq.app env [valOf env o r a, valOf env o r b] with
  | ok v =>
    simp only [List.map_cons, List.map_nil, e] at h1
    refine ite_tells h1 (cmp_boolish e) ?_
    show Tells _ (if v = some (.bool true) then .ok none else .ok (valOf env o r a))
    by_cases ht : v = some (.bool true)
    · rw [ite_eq_left ht, ite_eq_left (Value.isTrue_iff.2 ht)]; exact .inl ⟨rfl, rfl⟩
    · rw [ite_eq_right ht, ite_eq_right fun h => ht (Value.isTrue_iff.1 h)]; exact .inl ⟨h a (.head _), rfl⟩
  | error x =>
    simp only [List.map_cons, List.map_nil, e] at h1
    exact tells_error (ite_not (.inl h1.error))

theorem each_cons {α β : Type} {R : α → β → Prop} {a : α} {l : List α} : ∀ {l' : List β}, Each R (a :: l) l' → ∃ b m, l' = b :: m ∧ R a b ∧ Each R l m
  | b :: m, h => ⟨b, m, rfl, h.1, h.2⟩

theorem between_tells {x a b : Core.Expr} {rs : List Res} (hr : Each (fun a r' => Tells (evalAt env o r a) r') [x, a, b] rs) : ∃ res, Tells (evalAt env o r (.conn false [.call .le [a, x], .call .le [x, b]])) res ∧ Op.Permits env .between rs res := by
  obtain ⟨rx, _, rfl, hx, hr⟩ := each_cons hr
  obtain ⟨ra, _, rfl, ha, hr⟩ := each_cons hr
  obtain ⟨rb, m, rfl, hb, hr⟩ := each_cons hr
  obtain rfl : m = [] := by cases m with | nil => rfl | cons => exact hr.elim
  obtain ⟨c, h1, h2⟩ := cmp_tells (g := .le) (f := Core.leD) (fun _ => rfl) ha hx
  obtain ⟨d, h3, h4⟩ := cmp_tells (g := .le) (f := Core.leD) (fun _ => rfl) hx hb
  obtain ⟨res, h5, h6⟩ := conn_compared (abs := false) (as := [.call .le [a, x], .call .le [x, b]]) (rs := [c, d]) ⟨h1, h3, trivial⟩
    (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact compared_boolish h2
      · exact compared_boolish h4)
  exact ⟨res, h5, .inr (.inr ⟨c, d, h2, h4, h6⟩)⟩

theorem dateSub_tells {d n : Core.Expr} {rs : List Res} (hr : Each (fun a r' => Tells (evalAt env o r a) r') [d, n] rs) : ∃ res, Tells (evalAt env o r (.call .dateAdd [d, .call .neg [n]])) res ∧ Op.Permits env .dateSub rs res := by
  match rs, hr with
  | [rd, rn], hr =>
  rcases hr.2.1 with ⟨h2, rfl⟩ | ⟨h2, x, rfl⟩
  · have h3 := call_all (env := env) (o := o) (r := r) (f := .neg) (as := [n]) (by simpa using h2)
    cases e : Core.Fn.neg.app env [valOf env o r n] with
    | error x =>
      simp only [List.map_cons, List.map_nil, e] at h3
      exact ⟨.error x, tells_error (call_not ⟨_, .tail _ (.head _), h3.error⟩), .inr (.inr ⟨x, e, rfl⟩)⟩
    | ok m =>
      simp only [List.map_cons, List.map_nil, e] at h3
      refine Strict.permits (op := .dateSub) (es := [d, n]) ⟨fun h => ?_, fun h => ?_⟩ hr
      · obtain ⟨x, hx, h⟩ := h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact call_not ⟨_, .head _, h⟩
        · rw [h2] at h; cases h
      · have h4 := call_all (env := env) (o := o) (r := r) (f := .dateAdd) (as := [d, .call .neg [n]])
          (by simp [h d (.head _), h3.ok.1])
        simp only [List.map_cons, List.map_nil, show valOf env o r (.call .neg [n]) = m from h3.ok.2] at h4 ⊢
        refine (?_ : Core.Fn.dateAdd.app env [valOf env o r d, m] = Op.value env .dateSub [valOf env o r d, valOf env o r n]) ▸ h4
        generalize valOf env o r d = d' at *
        generalize valOf env o r n = n' at *
        simp only [Core.Fn.app] at e ⊢
        match d', n', e with
        | none, _, e => cases m <;> rfl
        | some d', none, e => cases e; cases d' <;> rfl
        | some d', some (.int k), e =>
          simp only [Core.strict1, Core.int64?] at e
          split at e <;> cases e
          cases d' <;> simp only [Core.strict2, Op.value, Int.sub_eq_add_neg]
        | some d', some (.float k), e => cases e; cases d' <;> rfl
  · exact ⟨.error x, tells_error (call_not ⟨_, .tail _ (.head _), call_not ⟨n, .head _, h2⟩⟩), .inl ⟨x, by simp, rfl⟩⟩

theorem inList_tells {x a : Core.Expr} {as : List Core.Expr} {rs : List Res} (hr : Each (fun a r' => Tells (evalAt env o r a) r') (x :: a :: as) rs) : ∃ res, Tells (evalAt env o r (.conn true ((a :: as).map fun b => .call .eq [x, b]))) res ∧ Op.Permits env .inList rs res := by
  match rs, hr with
  | rx :: rs, hr =>
  have : ∀ {bs : List Core.Expr} {rs : List Res}, Each (fun a r' => Tells (evalAt env o r a) r') bs rs →
      ∃ cs, Each (fun b c => Tells (evalAt env o r (.call .eq [x, b])) c) bs cs ∧ Each (fun r' c => Compared Core.eqD rx r' c) rs cs := by
    intro bs
    induction bs with
    | nil => intro rs h; cases rs with | nil => exact ⟨[], trivial, trivial⟩ | cons => exact h.elim
    | cons b bs ih =>
      intro rs h
      match rs, h with
      | r1 :: rs, h =>
        obtain ⟨cs, h1, h2⟩ := ih h.2
        obtain ⟨c, h3, h4⟩ := cmp_tells (g := .eq) (f := Core.eqD) (fun _ => rfl) hr.1 h.1
        exact ⟨c :: cs, ⟨h3, h1⟩, h4, h2⟩
  obtain ⟨cs, h1, h2⟩ := this hr.2
  obtain ⟨res, h5, h6⟩ := conn_compared (abs := true) (Each.map_left.1 h1) (fun v hv => by
    obtain ⟨_, _, h⟩ := Each.of_mem h2 _ hv; exact compared_boolish h)
  exact ⟨res, h5, .inr (.inr ⟨cs, h2, h6⟩)⟩

/-- The moment the statement begins is a value without an error. -/
theorem now_all {es : List Core.Expr} (h : ∀ x ∈ es, (evalAt env o r x).ok = true) :
    ∀ x ∈ (.call .now [] :: es : List Core.Expr), (evalAt env o r x).ok = true := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · rfl
  · exact h x hx

/-- **What the expression computes, the function permits.** -/
theorem Op.expr_tells {t : Core.SqlType} : ∀ {op : Op} {es : List Core.Expr} {e : Core.Expr}, op.expr t es = some e →
    ∀ {rs : List Res}, Each (fun a r' => Tells (evalAt env o r a) r') es rs → ∃ res, Tells (evalAt env o r e) res ∧ op.Permits env rs res
  | .fn f, es, _, h, _, hr => by cases h; exact Strict.permits ⟨call_not, call_all⟩ hr
  | .safe f, es, _, h, _, hr => by cases h; exact Strict.permits ⟨safe_not, safe_all⟩ hr
  | .atNow false f, es, _, h, _, hr => by
    cases h
    exact Strict.permits ⟨fun ⟨x, hx, h⟩ => call_not ⟨x, .tail _ hx, h⟩, fun h => call_all (as := .call .now [] :: es) (now_all h)⟩ hr
  | .atNow true f, es, _, h, _, hr => by
    cases h
    exact Strict.permits ⟨fun ⟨x, hx, h⟩ => safe_not ⟨x, .tail _ hx, h⟩, fun h => safe_all (as := .call .now [] :: es) (now_all h)⟩ hr
  | .greater true, [a, b], _, h, _, hr => by
    cases h
    exact Strict.permits ⟨fun ⟨x, hx, h⟩ => call_not ⟨x, by simpa [or_comm] using hx, h⟩,
      fun h => call_all (f := .lt) (as := [b, a]) fun x hx => h x (by simpa [or_comm] using hx)⟩ hr
  | .greater false, [a, b], _, h, _, hr => by
    cases h
    exact Strict.permits ⟨fun ⟨x, hx, h⟩ => call_not ⟨x, by simpa [or_comm] using hx, h⟩,
      fun h => call_all (f := .le) (as := [b, a]) fun x hx => h x (by simpa [or_comm] using hx)⟩ hr
  | .notEqual, [a, b], _, h, _, hr => by cases h; exact notEqual_tells hr
  | .between, [x, a, b], _, h, _, hr => by cases h; exact between_tells hr
  | .inList, x :: a :: as, _, h, _, hr => by cases h; exact inList_tells hr
  | .nullIf, [a, b], _, h, _, hr => by cases h; exact nullIf_tells hr
  | .concat, a :: as, _, h, _, hr => by cases h; exact Strict.permits ⟨concat_not as, concat_all as⟩ hr
  | .dateSub, [d, n], _, h, _, hr => by cases h; exact dateSub_tells hr
end

/-! ## The operators below an expression -/

section
variable (w : World) (G : Core.Reading) (node : String) (ρo : Row)

/-- The value one hoisted operator has appended, without an error. -/
def Hoist.Ran (h : Hoist) (ρ : Row) (v : Value) : Prop :=
  match h with
  | .sub k q => ∃ t, q.Runs w G node ρ t ∧ (Core.Den.subVal k ⟨t, true, [], [], []⟩).ok = true ∧ v = (Core.Den.subVal k ⟨t, true, [], [], []⟩).val
  | .call f as => Core.OkOn w ρo as [ρ] ∧ w.Answers node f [] [Core.rowOf (Core.exprsOf w.env ρo.full as) ρ] (.ok [[v]])
  | .value e => Core.OkOn w ρo [e] [ρ] ∧ v = valOf w.env ρo ρ e
  | .fresh f => f.Allows v = true

def HRuns : List Hoist → Row → Row → Prop
  | [], ρ, ρ' => ρ' = ρ
  | h :: hs, ρ, ρ' => ∃ v, h.Ran w G node ρo ρ v ∧ HRuns hs (ρ ++ [v]) ρ'
end

section
variable {w : World} {G : Core.Reading} {node : String} {ρo : Row}

theorem HRuns.ext : ∀ {hs : List Hoist} {ρ ρ' : Row}, HRuns w G node ρo hs ρ ρ' → ∃ e, ρ' = ρ ++ e ∧ e.length = hs.length
  | [], _, _, h => ⟨[], by simpa [HRuns] using h, rfl⟩
  | _ :: _, ρ, _, ⟨v, _, h⟩ => by
    obtain ⟨e, rfl, hl⟩ := HRuns.ext h
    exact ⟨v :: e, by simp, by simp [hl]⟩

theorem HRuns.split : ∀ {hs hs' : List Hoist} {ρ ρ'' : Row}, HRuns w G node ρo (hs ++ hs') ρ ρ'' →
    ∃ ρ', HRuns w G node ρo hs ρ ρ' ∧ HRuns w G node ρo hs' ρ' ρ''
  | [], _, ρ, _, h => ⟨ρ, rfl, h⟩
  | _ :: _, _, _, _, ⟨v, h1, h⟩ => by
    obtain ⟨ρ', h2, h3⟩ := HRuns.split h
    exact ⟨ρ', ⟨v, h1, h2⟩, h3⟩

theorem Each.trans_split {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop} (h : ∀ a b c, R a b → S b c → T a c) :
    ∀ {l : List α} {m : List β} {n : List γ}, Each R l m → Each S m n → Each T l n
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h1, h2 => ⟨h _ _ _ h1.1 h2.1, Each.trans_split h h1.2 h2.2⟩

theorem fresh_runs {f : Core.FreshFn} {q : Core.Rel} {m : Table} (h : (Core.Rel.window [] [] (.pos (.fresh f) 0 none []) [] q).Runs w G node ρo m) :
    ∃ u out, q.Runs w G node ρo u ∧ Each (fun ρ ρ' => ∃ v, f.Allows v = true ∧ ρ' = ρ ++ [v]) u out ∧ out.Perm m := by
  obtain ⟨u, h1, -, out, h2, h3⟩ := h
  by_cases hu : u = []
  · subst hu
    cases out with
    | nil => exact ⟨[], [], h1, trivial, h3⟩
    | cons => exact h2.elim
  · rw [groups_one _ _ u hu] at h2
    obtain ⟨rs, rfl⟩ : ∃ rs, out = [rs] := by
      match out, h2 with
      | [rs], _ => exact ⟨rs, rfl⟩
      | _ :: _ :: _, h => exact h.2.elim
    obtain ⟨⟨p, vs, h4, -, ⟨s, sh, -, -, rfl⟩, rfl⟩, -⟩ := h2
    rw [List.flatten_singleton] at h3
    refine ⟨p, _, h1.perm _ _ _ h4.symm, fresh_join ?_ fun v hv => ?_, h3⟩
    · rw [List.length_map, List.length_range, List.length_map]
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
    rw [fresh_run]; exact f.value_allowed _

/-- The input of the hoisted operators, row by row. -/
theorem hoist_runs : ∀ (hs : List Hoist) (n : Nat) (q : Core.Rel) {u' : Table}, (∀ u, q.Runs w G node ρo u → ∀ ρ ∈ u, ρ.length = n) → (hoist hs n q).Runs w G node ρo u' →
    ∃ u v, q.Runs w G node ρo u ∧ Each (HRuns w G node ρo hs) u v ∧ v.Perm u'
  | [], _, _, u', _, h => ⟨u', u', h, by
      have := Each.of_map (R := HRuns w G node ρo []) id id (l := u') fun _ _ => rfl
      simpa using this, .refl _⟩
  | h :: hs, n, q, u', hn, hr => by
    have back : ∀ m, (h.over n q).Runs w G node ρo m → ∃ u out, q.Runs w G node ρo u ∧ Each (fun ρ ρ' => ∃ v, h.Ran w G node ρo ρ v ∧ ρ' = ρ ++ [v]) u out ∧ out.Perm m := by
      intro m h1
      match h, h1 with
      | .sub k s, ⟨u, h4, out, h5, h6⟩ => exact ⟨u, out, h4, Each.mono (fun a b ⟨t, h7, h8, h9⟩ => ⟨_, ⟨t, h7, h8, rfl⟩, h9⟩) h5, h6⟩
      | .call f as, ⟨u, h4, h0, out, h5, h6⟩ =>
        exact ⟨u, out, h4, Each.mono_mem (fun a ha b ⟨v, h7, h8⟩ => ⟨v, ⟨fun r hr => by cases List.mem_singleton.1 hr; exact h0 a ha, h7⟩, h8⟩) h5, h6⟩
      | .value e, ⟨u, h4, h0, h6⟩ =>
        refine ⟨u, _, h4, Each.map_right.1 (Each.same fun ρ hρ => ⟨_, ⟨fun r hr e' he => ?_, rfl⟩, row_value e (hn u h4 ρ hρ)⟩), h6⟩
        rw [List.mem_singleton.1 hr, List.mem_singleton.1 he]; exact h0 ρ hρ e (by simp)
      | .fresh f, h1 => exact fresh_runs h1
    obtain ⟨m, v, h1, h2, h3⟩ := hoist_runs hs (n + 1) (h.over n q) (fun m hm ρ hρ => by
      obtain ⟨u, out, h4, h5, h6⟩ := back m hm
      obtain ⟨a, ha, _, _, e⟩ := Each.of_mem h5 _ (h6.mem_iff.2 hρ)
      simp [e, hn u h4 a ha]) hr
    obtain ⟨u, out, h4, h5, h6⟩ := back m h1
    obtain ⟨u1, h7, h8⟩ := Each.perm h6 (Each.flip h5)
    exact ⟨u1, v, h4.perm _ _ _ h7, Each.trans_split (fun a b c ⟨v, h9, h10⟩ h11 => ⟨v, h9, h10 ▸ h11⟩) (Each.flip h8) h2, h3⟩

/-! ## Expressions -/

variable {D : Decls} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots}

section
variable (M : Meaning) (x : Ctx) (o : Asn) (w : World) (G : Core.Reading) (node : String) (ρo : Row)

/-- 意味: 計画の行 `ρ'`（`ρ` に、下に置いた演算 `hs` の値を足したもの）の上で計算した式 `e` の結果に対応する結果が、木の式 `a` にも
許されること。 -/
def RSim (cur : Slots) (a : Expr) (e : Core.Expr) (hs : List Hoist) : Prop :=
  ∀ ρ ρ' r, HRuns w G node ρo hs ρ ρ' → Reads cur r ρ → ∀ tail, ∃ res, Tells (evalAt w.env ρo (ρ' ++ tail) e) res ∧ Expr.Ev M x o r a res

def RLSim (cur : Slots) (as : List Expr) (es : List Core.Expr) (hs : List Hoist) : Prop :=
  ∀ ρ ρ' r, HRuns w G node ρo hs ρ ρ' → Reads cur r ρ → ∀ tail, ∃ rs, Each (fun e r' => Tells (evalAt w.env ρo (ρ' ++ tail) e) r') es rs ∧
    Operands.Ev M x o r as rs

/-- What a subquery, or any scan, has to satisfy: every table of a success is one the tree permits.

意味: 計画が成功して返すどのテーブルも、行ごとに、木の走査に許される結果であること。順序に意味のない走査では、行の順も
同じにできる。 -/
def RSSim (O : Outer) (s : Scan) (P : Plan) : Prop :=
  ∀ o ρo t, Sees O o ρo → P.rel.Runs w G node ρo t →
    ∃ l t', (if s.head.ordered then t'.Perm t else t' = t) ∧ Scan.Ev M x o s (.ok l) ∧ Each (Reads (slots P.cols)) l t' ∧ ∀ r ∈ l, r.Within P.cols
end

theorem RLSim.nil : RLSim M x o w G node ρo cur [] [] [] := fun _ _ _ _ _ _ => ⟨[], trivial, .nil⟩

theorem RLSim.cons {a : Expr} {as : List Expr} {e : Core.Expr} {es : List Core.Expr} {hs hs' : List Hoist}
    (h : RSim M x o w G node ρo cur a e hs) (h' : RLSim M x o w G node ρo (cur ++ hs.map fun _ => none) as es hs') :
    RLSim M x o w G node ρo cur (a :: as) (e :: es) (hs ++ hs') := by
  intro ρ ρ'' r hh hr tail
  obtain ⟨ρ', h1, h2⟩ := hh.split
  obtain ⟨ext, rfl, hx⟩ := h1.ext
  obtain ⟨ext', rfl, -⟩ := h2.ext
  obtain ⟨res, h3, h4⟩ := h ρ _ r h1 hr (ext' ++ tail)
  obtain ⟨rs, h5, h6⟩ := h' _ _ r h2 (hr.nones hx) tail
  exact ⟨res :: rs, ⟨by rw [List.append_assoc]; exact h3, h5⟩, .cons h4 h6⟩

theorem RLSim.append {as as' : List Expr} {es es' : List Core.Expr} {hs hs' : List Hoist}
    (h : RLSim M x o w G node ρo cur as es hs) (h' : RLSim M x o w G node ρo (cur ++ hs.map fun _ => none) as' es' hs') :
    RLSim M x o w G node ρo cur (as ++ as') (es ++ es') (hs ++ hs') := by
  intro ρ ρ'' r hh hr tail
  obtain ⟨ρ', h1, h2⟩ := hh.split
  obtain ⟨ext, rfl, hx⟩ := h1.ext
  obtain ⟨ext', rfl, -⟩ := h2.ext
  obtain ⟨rs, h3, h4⟩ := h ρ _ r h1 hr (ext' ++ tail)
  obtain ⟨rs', h5, h6⟩ := h' _ _ r h2 (hr.nones hx) tail
  have app : ∀ {as : List Expr} {rs : List Res}, Operands.Ev M x o r as rs → Operands.Ev M x o r (as ++ as') (rs ++ rs') := by
    intro as
    induction as with
    | nil => intro rs h; cases h; exact h6
    | cons a as ih => intro rs h; cases h with | cons h1 h2 => exact .cons h1 (ih h2)
  refine ⟨rs ++ rs', ?_, app h4⟩
  rw [← List.append_assoc] at h3
  clear h h4 app
  induction es generalizing rs with
  | nil => cases rs with | nil => exact h5 | cons => exact h3.elim
  | cons e es ih => cases rs with | nil => exact h3.elim | cons r1 rs => exact ⟨h3.1, ih _ h3.2⟩

/-- Values for all operands, or an error of one. -/
theorem operands_all {r : Asn} : ∀ {as : List Expr} {rs : List Res}, Operands.Ev M x o r as rs →
    (∃ vs : List Value, rs = vs.map .ok ∧ Exprs.Ev M x o r as (.ok vs)) ∨ ∃ e, .error e ∈ rs
  | _, _, .nil => .inl ⟨[], rfl, .nil⟩
  | _, _, .cons (v := v) h h' => by
    match v, h with
    | .error e, _ => exact .inr ⟨e, .head _⟩
    | .ok v, h =>
      rcases operands_all h' with ⟨vs, rfl, h2⟩ | ⟨e, h2⟩
      · exact .inl ⟨v :: vs, rfl, .cons h h2⟩
      · exact .inr ⟨e, .tail _ h2⟩

theorem operands_vals {r : Asn} : ∀ {as : List Expr} {vs : List Value}, Operands.Ev M x o r as (vs.map .ok) → Exprs.Ev M x o r as (.ok vs)
  | [], [], _ => .nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, .cons h h' => .cons h (operands_vals h')

theorem operands_error {r : Asn} {e : Err} : ∀ {as : List Expr} {rs : List Res}, Operands.Ev M x o r as rs → .error e ∈ rs →
    Exprs.Ev M x o r as (.error e)
  | _, _, .cons h _, .head _ => .err (.head _) h
  | _, _, .cons _ h', .tail _ hm => by
    cases operands_error h' hm with | err ha h => exact .err (.tail _ ha) h

/-- An expression without operators below it. -/
theorem rsim_plain {a : Expr} {e : Core.Expr} (h : ∀ ρ r, Reads cur r ρ → ∃ v, Expr.Ev M x o r a (.ok v) ∧ ∀ tail, Tells (evalAt w.env ρo (ρ ++ tail) e) (.ok v)) :
    RSim M x o w G node ρo cur a e [] := by
  rintro ρ _ r rfl hr tail
  obtain ⟨v, h1, h2⟩ := h _ r hr
  exact ⟨_, h2 tail, h1⟩

theorem rsim_lit {t : Ty} {l : Lit} {e : _} {f : _} {v : Value} {s : Core.SqlType} (h : l.value? = some v) :
    RSim M x o w G node ρo cur (.lit t l e f) (.lit s v) [] := rsim_plain fun _ _ _ => ⟨v, .lit h, fun _ => .inl ⟨rfl, rfl⟩⟩

theorem tells_col {ρ : Row} {i : Nat} {v : Value} (h : ρ[i]? = some v) (tail : Row) : Tells (evalAt w.env ρo (ρ ++ tail) (.col i)) (.ok v) := by
  have : (ρ ++ tail)[i]? = some v := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
  simp only [evalAt, Core.Expr.eval, Core.cellAt_full this]; exact .inl ⟨rfl, rfl⟩

theorem rsim_colExpr {O : Outer} {c : Col} {k : Bool} {e : Core.Expr} (hO : Sees O o ρo) (h : colExpr O cur c k = .ok e) :
    RSim M x o w G node ρo cur (.col c k) e [] := by
  unfold colExpr at h
  cases k with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Except.ok.injEq] at h
    obtain ⟨i, h1, rfl⟩ := h
    refine rsim_plain fun ρ r hr => ?_
    obtain ⟨v, h2, h3⟩ := hr.place h1
    exact ⟨v, .col h2, tells_col h3⟩
  | true =>
    simp only [↓reduceIte] at h
    split at h
    · rename_i c' i hf
      split at h
      · rename_i e'; cases h; subst e'
        refine rsim_plain fun ρ r _ => ?_
        obtain ⟨v, h1, h2⟩ := hO _ i (List.mem_of_find?_eq_some hf)
        exact ⟨v, .outer h1, fun _ => by simp only [evalAt, Core.Expr.eval, Core.cellAt_full h2]; exact .inl ⟨rfl, rfl⟩⟩
      · simp at h
    · simp at h

theorem rsim_call {f : Fn} {t : Ty} {as : List Expr} {es : List Core.Expr} {hs : List Hoist} {op : Op} {s : Core.SqlType} {e : Core.Expr}
    (hn : f.name ∉ lazyNames) (hc : scalarCallee D f = none) (hg : freshOf f.name = none)
    (ht : t.sql? = some s) (ho : calledOp f.name (as.filterMap partOf) f.safe (some s) es.length = some op) (he : op.expr s es = some e)
    (L : RLSim (meaning D w node) x o w G node ρo cur (valueArgs as) es hs) :
    RSim (meaning D w node) x o w G node ρo cur (.call f t as) e hs := by
  intro ρ ρ' r hh hr tail
  obtain ⟨rs, h1, h2⟩ := L ρ ρ' r hh hr tail
  obtain ⟨res, h3, h4⟩ := Op.expr_tells he h1
  refine ⟨res, h3, ?_⟩
  rcases h4 with ⟨e, h5, rfl⟩ | ⟨vs, rfl, rfl⟩ | h5
  · exact .callErr hn (operands_error h2 h5)
  · have hl := Each.length h1
    rw [List.length_map] at hl
    exact .call hn (operands_vals h2) (by simp only [meaning, hc, hg, ht, ← hl]; exact ⟨op, ho, rfl⟩)
  · exact .callForm hn h2 ⟨hc, hg, op, early_called ho h5, h5⟩

/-- The column a hoisted operator has appended. -/
theorem tells_last {hs : List Hoist} {ρ ρ' : Row} (hl : ρ.length = cur.length) (h : HRuns w G node ρo hs ρ ρ') (v : Value) (tail : Row) :
    Tells (evalAt w.env ρo (ρ' ++ [v] ++ tail) (.col (cur.length + hs.length))) (.ok v) := by
  obtain ⟨e, rfl, he⟩ := h.ext
  refine tells_col ?_ tail
  rw [List.getElem?_append_right (by simp [hl, he]), List.length_append, hl, he, Nat.sub_self]; rfl

theorem rsim_fresh {f : Fn} {t : Ty} {g : Core.FreshFn} (hn : f.name ∉ lazyNames) (hc : scalarCallee D f = none) (hg : freshOf f.name = some g) :
    RSim (meaning D w node) x o w G node ρo cur (.call f t []) (.col cur.length) [.fresh g] := by
  rintro ρ _ r ⟨v, h1, rfl⟩ hr tail
  exact ⟨.ok v, tells_last (G := G) (node := node) (hs := []) hr.1 rfl v tail, .call hn (vs := []) .nil (by simp only [meaning, hc, hg]; exact ⟨v, h1, rfl⟩)⟩

theorem rsim_extern {f : Fn} {t : Ty} {as : List Expr} {es : List Core.Expr} {hs : List Hoist} {c : Callee}
    (hn : f.name ∉ lazyNames) (hc : scalarCallee D f = some c)
    (L : RLSim (meaning D w node) x o w G node ρo cur (valueArgs as) es hs) :
    RSim (meaning D w node) x o w G node ρo cur (.call f t as) (.col (cur.length + hs.length)) (hs ++ [.call c es]) := by
  intro ρ ρ'' r hh hr tail
  obtain ⟨ρ', h1, v, ⟨h2, s, hs', h3⟩, rfl⟩ := hh.split
  obtain ⟨rs, h4, h5⟩ := L ρ ρ' r h1 hr []
  rw [List.append_nil] at h4
  rcases tells_all (Each.map_left.1 h4) with ⟨-, h6⟩ | ⟨⟨d, hd, h6⟩, -⟩
  · refine ⟨.ok v, tells_last hr.1 h1 v tail, .call hn (vs := es.map (valOf w.env ρo ρ')) (operands_vals ?_) ?_⟩
    · rw [h6, List.map_map] at h5; rw [List.map_map]; exact h5
    · simp only [meaning, hc]
      refine ⟨s, hs', ?_⟩
      have : [Core.rowOf (Core.exprsOf w.env ρo.full es) ρ'] = [es.map (valOf w.env ρo ρ')] := by simp [Core.rowOf, Core.exprsOf]
      rw [← this, h3]; rfl
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    rw [show (evalAt w.env ρo ρ' e).ok = true from h2 ρ' (List.mem_singleton.2 rfl) e he] at h6; cases h6

/-! ## Forms that do not evaluate all operands -/

section
variable {ρ : Row} {r : Asn}

theorem first_real : ∀ {as : List Expr} {rs : List Res} {es : List Core.Expr} {e : Core.Expr}, firstExpr es = some e → Operands.Ev M x o r as rs →
    Each (fun e r' => Tells (evalAt w.env ρo ρ e) r') es rs → ∃ res, Tells (evalAt w.env ρo ρ e) res ∧ FirstNonNull.Ev M x o r as res
  | _, _, [e1], _, he, ha, hg => by
    cases he
    obtain ⟨v, m, rfl, h1, h2⟩ := each_cons hg
    obtain rfl : m = [] := by cases m with | nil => rfl | cons => exact h2.elim
    cases ha with | cons h h' =>
    cases h'
    refine ⟨v, hg.1, ?_⟩
    match v, h with
    | .error _, h => exact .err h
    | .ok none, h => exact .next h .nil
    | .ok (some _), h => exact .found h
  | _, _, e1 :: e2 :: es, _, he, ha, hg => by
    obtain ⟨v, m, rfl, _, _⟩ := each_cons hg
    cases ha with | cons h h' =>
    simp only [firstExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨e3, he3, rfl⟩ := he
    match v, h, hg with
    | .error x, h, hg => exact ⟨.error x, tells_error (ifNull_not hg.1.error), .err h⟩
    | .ok (some d), h, hg => exact ⟨_, ifNull_some hg.1, .found h⟩
    | .ok none, h, hg =>
      obtain ⟨res, h1, h2⟩ := first_real he3 h' hg.2
      exact ⟨res, ifNull_none hg.1 h1, .next h h2⟩

/-- 意味: WHEN の条件の式 `test e` が、比べる値 `v` と `e` の値との比較を計算すること。 -/
def TestsR (w : World) (ρo ρ : Row) (v : Value) (test : Core.Expr → Core.Expr) : Prop :=
  ∀ e, ((evalAt w.env ρo ρ e).ok = false → (evalAt w.env ρo ρ (test e)).ok = false) ∧ ((evalAt w.env ρo ρ e).ok = true →
    (∃ x, Core.cmp Core.eqD [v, valOf w.env ρo ρ e] = .error x ∧
      ((evalAt w.env ρo ρ (test e)).ok = false ∨ (evalAt w.env ρo ρ (test e)).val.isBoolish = false)) ∨
    ∃ z, Tells (evalAt w.env ρo ρ (test e)) (.ok z) ∧ z.isBoolish = true ∧ z.isTrue = sameValue v (valOf w.env ρo ρ e))

theorem case_real {v : Value} {test : Core.Expr → Core.Expr} (ht : TestsR w ρo ρ v test) : ∀ {es : List Core.Expr} {e : Core.Expr} {as : List Expr}
    {rs : List Res}, caseExpr test es = some e → Operands.Ev M x o r as rs → Each (fun e r' => Tells (evalAt w.env ρo ρ e) r') es rs →
    ∃ res, Tells (evalAt w.env ρo ρ e) res ∧ Case.Ev M x o r v as res
  | [e1], _, _, _, he, ha, hg => by
    cases he
    obtain ⟨v, m, rfl, _, h2⟩ := each_cons hg
    obtain rfl : m = [] := by cases m with | nil => rfl | cons => exact h2.elim
    cases ha with | cons h h' =>
    cases h'
    exact ⟨_, hg.1, .else h⟩
  | e1 :: e2 :: es, _, _, _, he, ha, hg => by
    obtain ⟨v1, m, rfl, _, h2⟩ := each_cons hg
    obtain ⟨v2, m, rfl, _, _⟩ := each_cons h2
    cases ha with | cons h ha =>
    cases ha with | cons h2 h3 =>
    simp only [caseExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨e3, he3, rfl⟩ := he
    match v1, h, hg with
    | .error x, h, hg => exact ⟨.error x, tells_error (ite_not (.inl ((ht e1).1 hg.1.error))), .err h⟩
    | .ok u, h, hg =>
      obtain ⟨hk, rfl⟩ := hg.1.ok
      rcases (ht e1).2 hk with ⟨x, h4, h5⟩ | ⟨z, h4, h5, h6⟩
      · exact ⟨.error x, tells_error (ite_not h5), .bad h h4⟩
      · cases hz : z.isTrue with
        | true => exact ⟨_, ite_tells h4 h5 (by rw [hz]; exact hg.2.1), .hit h (h6 ▸ hz) h2⟩
        | false =>
          obtain ⟨res, h7, h8⟩ := case_real ht he3 h3 hg.2.2
          exact ⟨res, ite_tells h4 h5 (by rw [hz]; exact h7), .miss h (h6 ▸ hz) h8⟩

theorem testsR_id : TestsR w ρo ρ (some (.bool true)) id := by
  intro e
  refine ⟨id, fun hk => ?_⟩
  simp only [id]
  unfold valOf
  cases hb : (evalAt w.env ρo ρ e).val.isBoolish with
  | false =>
    refine .inl ⟨.typeMismatch, ?_, .inr rfl⟩
    simp only [evalAt] at hb
    generalize (e.eval w.env ρo.full ρ.full).val = v at hb ⊢
    cases v with
    | none => cases hb
    | some d => cases d <;> first | (cases hb; done) | rfl
  | true =>
    refine .inr ⟨_, .inl ⟨hk, rfl⟩, hb, ?_⟩
    rcases Core.boolish_cases hb true with h | h | h <;> simp only [evalAt] at h ⊢ <;> simp only [h] <;> rfl

theorem cmp_same {v u z : Value} (h : Core.cmp Core.eqD [v, u] = .ok z) : z.isTrue = sameValue v u := by
  unfold Core.cmp at h
  unfold sameValue
  cases v <;> cases u <;> simp only [Core.strict2, Except.ok.injEq] at h
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · simp only [Option.bind_eq_bind, Option.bind_some]
    split at h
    · rename_i c hc; cases h; rw [hc]; cases c <;> rfl
    · cases h

theorem testsR_eq {e : Core.Expr} (hk : (evalAt w.env ρo ρ e).ok = true) : TestsR w ρo ρ (valOf w.env ρo ρ e) fun a => .call .eq [e, a] := by
  intro a
  refine ⟨fun h => call_not ⟨a, by simp, h⟩, fun h => ?_⟩
  have h1 := call_all (env := w.env) (o := ρo) (r := ρ) (f := .eq) (as := [e, a]) (by simp [hk, h])
  have h2 : Core.Fn.eq.app w.env ([e, a].map (valOf w.env ρo ρ)) = Core.cmp Core.eqD [valOf w.env ρo ρ e, valOf w.env ρo ρ a] := rfl
  rw [h2] at h1
  cases hc : Core.cmp Core.eqD [valOf w.env ρo ρ e, valOf w.env ρo ρ a] with
  | error x => rw [hc] at h1; exact .inl ⟨x, rfl, .inl h1.error⟩
  | ok z => rw [hc] at h1; exact .inr ⟨z, h1, cmp_boolish hc, cmp_same hc⟩

theorem operands_length {r : Asn} : ∀ {as : List Expr} {rs : List Res}, Operands.Ev M x o r as rs → rs.length = as.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) (operands_length h)
end

/-- The forms whose operands are not all evaluated. -/
theorem rsim_lazy {f : Fn} {t : Ty} {as : List Expr} {es : List Core.Expr} {hs : List Hoist} {e : Core.Expr}
    (he : lazyExpr f.name es = some e) (L : RLSim M x o w G node ρo cur as es hs) :
    RSim M x o w G node ρo cur (.call f t as) e hs := by
  intro ρ ρ' r hh hr tail
  obtain ⟨rs, hg, ha⟩ := L ρ ρ' r hh hr tail
  generalize ρ' ++ tail = ρ1 at hg ⊢
  have hconn : ∀ {abs : Bool}, (isAnd f ∧ abs = false) ∨ (isOr f ∧ abs = true) →
      ∃ res, Tells (evalAt w.env ρo ρ1 (.conn abs es)) res ∧ Expr.Ev M x o r (.call f t as) res := by
    intro abs hf
    rcases conn_tells (abs := abs) hg with ⟨res, h1, h2⟩ | ⟨v, h1, h2, h3⟩
    · exact ⟨res, h1, .conn hf ha h2⟩
    · exact ⟨_, tells_error h3, .connBad (hf.imp (·.1) (·.1)) ha h1 h2⟩
  unfold lazyExpr at he
  split at he
  · cases he; exact hconn (.inl ⟨by assumption, rfl⟩)
  split at he
  · cases he; exact hconn (.inr ⟨by assumption, rfl⟩)
  split at he
  · rename_i hf
    split at he
    · rename_i c a b
      cases he
      obtain ⟨v, m, rfl, _, g1⟩ := each_cons hg
      obtain ⟨_, m, rfl, _, g2⟩ := each_cons g1
      obtain ⟨_, m, rfl, _, g3⟩ := each_cons g2
      obtain rfl : m = [] := by cases m with | nil => rfl | cons => exact g3.elim
      cases ha with | cons h1 ha =>
      cases ha with | cons h2 ha =>
      cases ha with | cons h3 ha =>
      cases ha with | nil =>
        match v, h1, hg with
        | .error x, h1, hg => exact ⟨.error x, tells_error (ite_not (.inl hg.1.error)), .ifErr hf h1⟩
        | .ok v, h1, hg =>
          cases hb : v.isBoolish with
          | false => exact ⟨_, tells_error (ite_not (.inr (by rw [hg.1.ok.2]; exact hb))), .ifBad hf h1 hb⟩
          | true =>
            by_cases ht : v = some (.bool true)
            · subst ht; exact ⟨_, ite_tells hg.1 hb hg.2.1, .ifTrue hf h1 h2⟩
            · have : v.isTrue = false := by cases e : v.isTrue with | false => rfl | true => exact absurd (Value.isTrue_iff.1 e) ht
              exact ⟨_, ite_tells hg.1 hb (by rw [this]; exact hg.2.2.1), .ifElse hf h1 ht h3⟩
    · cases he
  split at he
  · rename_i hf
    obtain ⟨res, h1, h2⟩ := first_real he ha hg
    exact ⟨res, h1, .first hf.symm h2⟩
  split at he
  · rename_i hf
    obtain ⟨res, h1, h2⟩ := case_real testsR_id he ha hg
    exact ⟨res, h1, .caseNo hf h2⟩
  split at he
  · rename_i hf
    split at he
    · rename_i e1 e2 e3 es
      obtain ⟨v, m, rfl, _, _⟩ := each_cons hg
      cases ha with | cons h1 h2 =>
        match v, h1, hg with
        | .error x, h1, hg =>
          simp only [caseExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
          obtain ⟨e4, _, rfl⟩ := he
          exact ⟨.error x, tells_error (ite_not (.inl (call_not ⟨e1, .head _, hg.1.error⟩))), .caseErr hf h1⟩
        | .ok v, h1, hg =>
          obtain ⟨hk, rfl⟩ := hg.1.ok
          obtain ⟨res, h3, h4⟩ := case_real (testsR_eq hk) he h2 hg.2
          exact ⟨res, h3, .caseWith hf h1 h4⟩
    · cases he
  · cases he

/-! ## One operand -/

theorem rsim_cast {t : Ty} {a : Expr} {s : Bool} {e : Core.Expr} {f : Core.Fn} {hs : List Hoist}
    (h1 : ¬ a.type = t) (hf : castOf a.type t = some f)
    (h : RSim (meaning D w node) x o w G node ρo cur a e hs) :
    RSim (meaning D w node) x o w G node ρo cur (.cast t a s) (if s then .safe f [e] else .call f [e]) hs := by
  intro ρ ρ' r hh hr tail
  obtain ⟨res, h2, h3⟩ := h ρ ρ' r hh hr tail
  match res, h2, h3 with
  | .error x, h2, h3 =>
    refine ⟨.error x, tells_error ?_, .castErr h3⟩
    cases s
    · exact call_not ⟨e, .head _, h2.error⟩
    · exact safe_not ⟨e, .head _, h2.error⟩
  | .ok v, h2, h3 =>
    obtain ⟨hk, rfl⟩ := h2.ok
    refine ⟨_, ?_, .cast h3 (by simp only [meaning, h1, ↓reduceIte]; exact ⟨f, hf, rfl⟩)⟩
    cases s
    · exact call_all (by simpa using hk)
    · exact safe_all (by simpa using hk)

theorem rsim_cast_same {t : Ty} {a : Expr} {s : Bool} {e : Core.Expr} {hs : List Hoist} (ht : a.type = t)
    (h : RSim (meaning D w node) x o w G node ρo cur a e hs) : RSim (meaning D w node) x o w G node ρo cur (.cast t a s) e hs := by
  intro ρ ρ' r hh hr tail
  obtain ⟨res, h2, h3⟩ := h ρ ρ' r hh hr tail
  match res, h2, h3 with
  | .error x, h2, h3 => exact ⟨.error x, h2, .castErr h3⟩
  | .ok v, h2, h3 => exact ⟨.ok v, h2, .cast h3 (by simp only [meaning, ht, ↓reduceIte])⟩

theorem rsim_field {t : Ty} {a : Expr} {i : Nat} {e : Core.Expr} {hs : List Hoist}
    (h : RSim M x o w G node ρo cur a e hs) : RSim M x o w G node ρo cur (.getField t a i) (.call (.field i) [e]) hs := by
  intro ρ ρ' r hh hr tail
  obtain ⟨res, h2, h3⟩ := h ρ ρ' r hh hr tail
  match res, h2, h3 with
  | .error x, h2, h3 => exact ⟨.error x, tells_error (call_not ⟨e, .head _, h2.error⟩), .getErr h3⟩
  | .ok v, h2, h3 =>
    obtain ⟨hk, rfl⟩ := h2.ok
    have h4 := call_all (env := w.env) (o := ρo) (r := ρ' ++ tail) (f := .field i) (as := [e]) (by simpa using hk)
    simp only [List.map_cons, List.map_nil, Core.Fn.app] at h4
    simp only [evalAt, valOf] at h3 h4 ⊢
    generalize (e.eval w.env ρo.full (Row.full (ρ' ++ tail))).val = v at h3 h4
    match v, h3, h4 with
    | none, h3, h4 => exact ⟨_, h4, .getNull h3⟩
    | some d, h3, h4 =>
      by_cases hx : ∃ xs y, d = .struct xs ∧ xs[i]? = some y
      · obtain ⟨xs, y, rfl, hy⟩ := hx
        simp only [Core.strict1, hy] at h4
        exact ⟨_, h4, .getField h3 hy⟩
      · refine ⟨.error .typeMismatch, ?_, .getBad h3 fun xs e => ?_⟩
        · cases d <;> try exact h4
          rename_i xs
          cases hy : xs[i]? with
          | none => simp only [Core.strict1, hy] at h4; exact h4
          | some y => exact absurd ⟨xs, y, rfl, hy⟩ hx
        · cases hy : xs[i]? with
          | none => rfl
          | some y => exact absurd ⟨xs, y, e, hy⟩ hx

theorem rsim_struct {t : Ty} {as : List Expr} {names : List String} {es : List Core.Expr} {hs : List Hoist} (hl : names.length = es.length)
    (L : RLSim M x o w G node ρo cur as es hs) : RSim M x o w G node ρo cur (.makeStruct t as) (.call (.struct names) es) hs := by
  intro ρ ρ' r hh hr tail
  obtain ⟨rs, h1, h2⟩ := L ρ ρ' r hh hr tail
  rcases tells_all (Each.map_left.1 h1) with ⟨h3, rfl⟩ | ⟨⟨d, hd, h3⟩, e, he⟩
  · have h4 := call_all (env := w.env) (o := ρo) (r := ρ' ++ tail) (f := .struct names) (as := es) (by simpa using h3)
    simp only [Core.Fn.app, List.length_map, hl, ↓reduceIte] at h4
    refine ⟨_, h4, .makeStruct (operands_vals ?_)⟩
    rw [List.map_map] at h2 ⊢; exact h2
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    exact ⟨.error e, tells_error (call_not ⟨a, ha, h3⟩), .makeErr (operands_error h2 he)⟩

/-! ## Subqueries -/

theorem const_runs : ∀ {outs : List Hoist} {vs : List Value} {ρ ρ' : Row}, Each (Const ρo) outs vs → HRuns w G node ρo outs ρ ρ' → ρ' = ρ ++ vs
  | [], [], _, _, _, h => by rw [List.append_nil]; exact h
  | _ :: _, _ :: _, _, _, ⟨⟨j, rfl, hj⟩, hc⟩, ⟨v, ⟨_, h1⟩, h⟩ => by
    obtain rfl : v = _ := h1
    rw [const_runs hc h, valOf, outer_pure hj, List.append_assoc]; rfl

theorem Handing.real {n : Nat} {ps : List (Col × Bool)} {cols : List (Col × Nat)} {outs : List Hoist} (h : Handing o ρo cur n ps cols outs)
    {r : Asn} {ρ ext ρ' : Row} (hr : Reads cur r ρ) (hn : (ρ ++ ext).length = n) (hh : HRuns w G node ρo outs (ρ ++ ext) ρ') : Hands o r ρ' ps cols := by
  obtain ⟨vs, h1, h2⟩ := h
  rw [const_runs h1 hh]; exact h2 r ρ ext hr hn

theorem rsim_subquery {t : Ty} {k : Core.SubKind} {kind : String} {ps : List (Col × Bool)} {s : Scan} {cols : List (Col × Nat)}
    {types : List Core.SqlType} {P : Plan} (hk : (kind = "SCALAR" ∧ k = .scalar ∧ P.cols.length = 1) ∨ (kind = "EXISTS" ∧ k = .exists))
    (hcols : P.cols = s.head.cols)
    {outs : List Hoist} (hc : Handing o ρo cur cur.length ps cols outs)
    (h : RSSim M x w G node ⟨cols, types⟩ s P) :
    RSim M x o w G node ρo cur (.subquery t kind ps none s) (.col (cur.length + outs.length)) (outs ++ [.sub k P.rel]) := by
  intro ρ _ r hh hr tail
  obtain ⟨ρ1, h0, v, ⟨t1, h1, h2, h3⟩, rfl⟩ := hh.split
  have hands := hc.real (ext := []) hr (by simpa using hr.1) (by simpa using h0)
  obtain ⟨p, hp⟩ := hands.exists
  obtain ⟨l, t', h4, h5, h6, -⟩ := h p ρ1 t1 (hands.sees hp) h1
  replace h4 : t'.Perm t1 := by split at h4 <;> first | exact h4 | exact h4 ▸ .refl _
  refine ⟨.ok v, tells_last hr.1 h0 v tail, ?_⟩
  rcases hk with ⟨rfl, rfl, hl⟩ | ⟨rfl, rfl⟩
  · match l, t', t1, h6, h4.length_eq with
    | [], [], [], _, _ => subst h3; exact .scalarNone hp h5
    | [a], [ρ1], [ρ2], h6, _ =>
      have h4 : ρ1 = ρ2 := by simpa using h4
      subst h4
      subst h3
      obtain ⟨c, hc'⟩ := List.length_eq_one_iff.1 hl
      have h7 := h6.1
      rw [hc'] at h7
      refine .scalarOne hp h5 (mapM_some.2 ?_)
      simp only [Head.ids, ← hcols, hc', List.map_cons, List.map_nil, Each, and_true]
      have h8 := h7.2 0 c rfl
      match ρ1, h7.1, h8 with
      | [v'], _, h8 => exact h8
    | _, _, _ :: _ :: _, _, _ => simp [Core.Den.subVal] at h2
    | _ :: _, [], _, h6, _ => exact h6.elim
    | _, _ :: _ :: _, [_], _, h => simp at h
    | _ :: _ :: _, [_], _, h6, _ => exact h6.2.elim
  · subst h3
    have : l.isEmpty = t1.isEmpty := by
      rw [← h4.isEmpty_eq]; cases l <;> cases t' <;> first | exact h6.elim | rfl
    have h7 := Expr.Ev.exists (r := r) (t := t) hp h5
    rw [this] at h7; exact h7
end

end Flowtract.GoogleSql.Tree
