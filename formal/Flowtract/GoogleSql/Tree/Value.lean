import Flowtract.GoogleSql.Tree.Convert

/-!
# Flowtract.GoogleSql.Tree.Value — an expression of the core computes the function it stands for

`Op.expr` writes a function of GoogleSQL with functions of the core, `Op.value` states what it
computes. `Op.expr_value`: where the expression meets no error, both give the same value.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Datum Err SqlType EDen Row)

theorem call_spec {f : List Value → Except Err Value} {ds : List EDen} (hg : ∀ d ∈ ds, d.Good)
    (he : (EDen.call f ds).errs = []) : (∀ d ∈ ds, d.errs = []) ∧ f (ds.map (·.val)) = .ok (EDen.call f ds).val := by
  have h := EDen.call_errs he
  refine ⟨h, ?_⟩
  have hk : ds.all (·.ok) = true := List.all_eq_true.2 fun d hd => hg d hd (h d hd)
  unfold EDen.call EDen.ofRes at he ⊢
  simp only [hk, ↓reduceIte] at he ⊢
  split at he
  · rename_i v hv; simp only [hv]
  · simp at he

theorem conn_spec {abs : Bool} {ds : List EDen} (hg : ∀ d ∈ ds, d.Good) (he : (EDen.conn abs ds).errs = []) :
    (∀ d ∈ ds, d.errs = []) ∧ (EDen.conn abs ds).val = if abs then anyTrue (ds.map (·.val)) else allTrue (ds.map (·.val)) := by
  have h := EDen.conn_errs_nil.1 he
  refine ⟨fun d hd => (h d hd).1, ?_⟩
  have := (EDen.conn_outN hg he (.ok (if abs then anyTrue (ds.map (·.val)) else allTrue (ds.map (·.val))))).1 ?_
  · exact (Except.ok.inj this).symm
  have hb : ∀ v ∈ ds.map (·.val), v = none ∨ v = some (.bool abs) ∨ v = some (.bool !abs) := by
    intro v hv
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hv
    exact Core.boolish_cases (h d hd).2 abs
  have hm : ∀ v : Value, (Except.ok v ∈ ds.map fun d => (Except.ok d.val : Core.Res)) ↔ v ∈ ds.map (·.val) := by
    intro v; simp only [List.mem_map, Except.ok.injEq]
  have hall : (∀ r ∈ ds.map fun d => (Except.ok d.val : Core.Res), r = .ok (some (.bool !abs))) ↔
      ∀ v ∈ ds.map (·.val), v = some (.bool !abs) := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Except.ok.injEq]
  unfold Core.OutN
  rw [hm, hm, hall]
  cases abs <;> simp only [Bool.false_eq_true, ↓reduceIte, allTrue, anyTrue, Bool.not_true, Bool.not_false] at hb ⊢ <;>
  · split
    · exact .inr (.inl ⟨‹_›, rfl⟩)
    · rename_i h1
      split
      · exact .inr (.inr (.inl ⟨‹_›, fun h => absurd h h1, rfl⟩))
      · rename_i h2
        refine .inr (.inr (.inr ⟨fun v hv => ?_, rfl⟩))
        rcases hb v hv with rfl | rfl | rfl
        · exact absurd hv h2
        · exact absurd hv h1
        · rfl

section
variable {env : Core.Env} {o r : Row}

abbrev valOf (env : Core.Env) (o r : Row) (e : Core.Expr) : Value := (e.eval env o.full r.full).val
abbrev Fine (env : Core.Env) (o r : Row) (e : Core.Expr) : Prop := (e.eval env o.full r.full).errs = []

theorem fine_call {f : Core.Fn} {as : List Core.Expr} (h : Fine env o r (.call f as)) :
    (∀ a ∈ as, Fine env o r a) ∧ f.app env (as.map (valOf env o r)) = .ok (valOf env o r (.call f as)) := by
  unfold Fine valOf at *
  simp only [Core.Expr.eval, Core.Expr.evalList_eq] at h ⊢
  have := call_spec (by simpa using fun a _ => a.eval_good env o r) h
  simpa [Function.comp_def] using this

theorem fine_safe {f : Core.Fn} {as : List Core.Expr} (h : Fine env o r (.safe f as)) :
    (∀ a ∈ as, Fine env o r a) ∧ made (f.app env (as.map (valOf env o r))) = .ok (valOf env o r (.safe f as)) := by
  unfold Fine valOf at *
  simp only [Core.Expr.eval, Core.Expr.evalList_eq, EDen.safeCall] at h ⊢
  have := call_spec (by simpa using fun a _ => a.eval_good env o r) h
  refine ⟨by simpa using this.1, ?_⟩
  have h2 := this.2
  simp only [List.map_map, Function.comp_def] at h2 ⊢
  rw [← h2]
  generalize f.app env _ = x
  match x with
  | .ok _ | .error .divByZero | .error .overflow | .error (.size _) => rfl
  | .error e => cases e <;> rfl

theorem fine_conn {abs : Bool} {as : List Core.Expr} (h : Fine env o r (.conn abs as)) :
    (∀ a ∈ as, Fine env o r a) ∧
      valOf env o r (.conn abs as) = if abs then anyTrue (as.map (valOf env o r)) else allTrue (as.map (valOf env o r)) := by
  unfold Fine valOf at *
  simp only [Core.Expr.eval, Core.Expr.evalList_eq] at h ⊢
  have := conn_spec (by simpa using fun a _ => a.eval_good env o r) h
  simpa [Function.comp_def] using this

theorem fine_ite {c a b : Core.Expr} (h : Fine env o r (.ite c a b)) : Fine env o r c ∧
    (if (valOf env o r c).isTrue then Fine env o r a else Fine env o r b) ∧
    valOf env o r (.ite c a b) = if (valOf env o r c).isTrue then valOf env o r a else valOf env o r b := by
  have hc := c.eval_good env o r
  unfold Fine valOf at *
  simp only [Core.Expr.eval, EDen.ite] at h ⊢
  cases hok : (c.eval env o.full r.full).ok
  · simp only [hok, Bool.not_false, ↓reduceIte] at h
    have := hc h; rw [hok] at this; cases this
  · cases hB : (c.eval env o.full r.full).val.isBoolish
    · simp [hok, hB] at h
    · cases ht : (c.eval env o.full r.full).val.isTrue <;>
        simp only [hok, hB, ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_eq_nil_iff] at h ⊢ <;> exact ⟨h.1, h.2, trivial⟩

theorem fine_ifNull {a b : Core.Expr} (h : Fine env o r (.ifNull a b)) : Fine env o r a ∧
    (valOf env o r a = none → Fine env o r b ∧ valOf env o r (.ifNull a b) = valOf env o r b) ∧
    (valOf env o r a ≠ none → valOf env o r (.ifNull a b) = valOf env o r a) := by
  have hc := a.eval_good env o r
  unfold Fine valOf at *
  simp only [Core.Expr.eval, EDen.ifNull] at h ⊢
  cases hok : (a.eval env o.full r.full).ok
  · simp only [hok, Bool.not_false, ↓reduceIte] at h
    have := hc h; rw [hok] at this; cases this
  · by_cases hn : (a.eval env o.full r.full).val = none
    · simp only [hok, hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_eq_nil_iff] at h ⊢
      exact ⟨h.1, fun _ => ⟨h.2, trivial⟩, fun h => absurd rfl h⟩
    · simp only [hok, hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ⟨h, fun h => h.elim, fun _ => trivial⟩

theorem fine_concat : ∀ (as : List Core.Expr) {a : Core.Expr}, Fine env o r (as.foldl (fun x y => .call .concat [x, y]) a) →
    (∀ x ∈ a :: as, Fine env o r x) ∧
      Op.value env .concat ((a :: as).map (valOf env o r)) = .ok (valOf env o r (as.foldl (fun x y => .call .concat [x, y]) a))
  | [], a, h => ⟨by simpa using h, rfl⟩
  | b :: as, a, h => by
    have h1 := fine_concat as h
    have h2 := fine_call (h1.1 _ List.mem_cons_self)
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact h2.1 _ List.mem_cons_self
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact h2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact h1.1 _ (List.mem_cons_of_mem _ hx)
    · have e := h1.2
      have e2 : Core.Fn.app env .concat [valOf env o r a, valOf env o r b] = _ := h2.2
      simp only [Op.value, List.map_cons, List.foldlM_cons, e2] at e ⊢
      exact e

theorem bothTrue_error {x y : Except Err Value} (hx : ∀ e, x = .error e → e = .typeMismatch) (hy : ∀ e, y = .error e → e = .typeMismatch) {e : Err}
    (h : Core.bothTrue x y = .error e) : e = .typeMismatch := by
  unfold Core.bothTrue at h
  split at h <;> cases h <;> first | rfl | exact hx _ rfl | exact hy _ rfl

theorem eqD_error {l : List Value} {e : Err} (h : Core.cmp Core.eqD l = .error e) : e = .typeMismatch := by
  unfold Core.cmp Core.strict2 at h
  split at h
  · dsimp only at h
    split at h <;> cases h
    rfl
  · cases h
  · cases h; rfl

mutual
theorem eqFields_error : ∀ (xs ys : List Value) (e : Err), Core.eqFields xs ys = .error e → e = .typeMismatch
  | [], [], _, h => by simp [Core.eqFields] at h
  | x :: xs, y :: ys, _, h => by
    rw [Core.eqFields] at h
    exact bothTrue_error (eqCell_error x y) (eqFields_error xs ys) h
  | [], _ :: _, _, h => by simp [Core.eqFields] at h; exact h.symm
  | _ :: _, [], _, h => by simp [Core.eqFields] at h; exact h.symm
theorem eqCell_error : ∀ (a b : Option Datum) (e : Err), Core.eqCell a b = .error e → e = .typeMismatch
  | some a, some b, _, h => by rw [Core.eqCell] at h; exact eqDatum_error a b _ h
  | none, _, _, h => by simp [Core.eqCell] at h
  | some _, none, _, h => by simp [Core.eqCell] at h
theorem eqDatum_error : ∀ (a b : Datum) (e : Err), Core.eqDatum a b = .error e → e = .typeMismatch
  | a, b, e, h => by
    unfold Core.eqDatum at h
    split at h
    · exact eqFields_error _ _ _ h
    · exact eqD_error h
end

/-- `NULLIF` and `CONCAT` fail only on values of the wrong types, which the analyzer lets through nowhere: `SAFE.` has nothing to hide. -/
theorem plain_error {op : Op} (h : op = .nullIf ∨ op = .concat) {vs : List Value} {e : Err} (he : op.value env vs = .error e) : e = .typeMismatch := by
  have eq : ∀ {a b : Value} {e : Err}, eqValue a b = .error e → e = .typeMismatch := by
    intro a b e h
    unfold eqValue Core.equal at h
    split at h
    · exact eqFields_error _ _ _ h
    · exact eqD_error h
  have two : ∀ {a b : Value} {e : Err}, Core.Fn.app env .concat [a, b] = .error e → e = .typeMismatch := by
    intro a b e h
    rcases a with _ | a <;> rcases b with _ | b <;> try cases h
    cases a <;> cases b <;> cases h <;> rfl
  have all : ∀ {vs : List Value} {v : Value} {e : Err}, vs.foldlM (fun a b => Core.Fn.app env .concat [a, b]) v = .error e → e = .typeMismatch := by
    intro vs
    induction vs with
    | nil => intro v e h; cases h
    | cons b vs ih =>
      intro v e h
      rw [List.foldlM_cons] at h
      cases h1 : Core.Fn.app env .concat [v, b] with
      | error x => rw [h1] at h; cases h; exact two h1
      | ok x => rw [h1] at h; exact ih h
  rcases h with rfl | rfl
  · match vs with
    | [a, b] =>
      simp only [Op.value] at he
      cases h1 : eqValue a b with
      | error x => rw [h1] at he; cases he; exact eq h1
      | ok x =>
        rw [h1] at he
        change (if x = some (.bool true) then Except.ok none else Except.ok a) = _ at he
        split at he <;> cases he
    | [] | [_] | _ :: _ :: _ :: _ => cases he; rfl
  · cases vs with
    | nil => cases he; rfl
    | cons v vs => exact all he

theorem allOk_map {α : Type} {f : α → Except Err Value} {g : α → Value} : ∀ {l : List α}, (∀ x ∈ l, f x = .ok (g x)) →
    allOk (l.map f) = .ok (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, allOk, h x List.mem_cons_self, allOk_map fun y hy => h y (List.mem_cons_of_mem _ hy)]; rfl

/-- **The expression computes the function**: where it meets no error, no argument has one, and
the value is the one the function has.

**変換で作った式は、エラーが起こりえなければ、引数の値に対する関数の値を計算する。** -/
theorem Op.expr_value {t : SqlType} : ∀ {op : Op} {es : List Core.Expr} {e : Core.Expr}, op.expr t es = some e → Fine env o r e →
    (∀ x ∈ es, Fine env o r x) ∧ op.value env (es.map (valOf env o r)) = .ok (valOf env o r e)
  | .fn f, es, _, h, he => by cases h; exact fine_call he
  | .safe f, es, _, h, he => by cases h; exact fine_safe he
  | .atNow false f, es, _, h, he => by
    cases h; have := fine_call he
    exact ⟨fun x hx => this.1 x (.tail _ hx), this.2⟩
  | .atNow true f, es, _, h, he => by
    cases h; have := fine_safe he
    exact ⟨fun x hx => this.1 x (.tail _ hx), this.2⟩
  | .greater true, [a, b], _, h, he => by
    cases h; have := fine_call he
    exact ⟨by simpa [and_comm] using this.1, this.2⟩
  | .greater false, [a, b], _, h, he => by
    cases h; have := fine_call he
    exact ⟨by simpa [and_comm] using this.1, this.2⟩
  | .notEqual, [a, b], _, h, he => by
    cases h; have h1 := fine_call he
    have h2 := fine_call (h1.1 _ List.mem_cons_self)
    refine ⟨h2.1, ?_⟩
    have h3 : eqValue (valOf env o r a) (valOf env o r b) = _ := h2.2
    simp only [Op.value, List.map_cons, List.map_nil, h3]
    exact h1.2
  | .between, [x, a, b], _, h, he => by
    cases h; have h1 := fine_conn he
    have h2 := fine_call (h1.1 _ List.mem_cons_self)
    have h3 := fine_call (h1.1 _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have g2 := h2.1; have g3 := h3.1
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at g2 g3
    refine ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨g2.2, g2.1, g3.2⟩, ?_⟩
    have e2 : Core.cmp Core.leD [valOf env o r a, valOf env o r x] = _ := h2.2
    have e3 : Core.cmp Core.leD [valOf env o r x, valOf env o r b] = _ := h3.2
    have h4 := h1.2
    simp only [Op.value, List.map_cons, List.map_nil, e2, e3, allOk] at h4 ⊢
    rw [h4]; rfl
  | .inList, x :: a :: as, _, h, he => by
    cases h; have h1 := fine_conn he
    have h2 : ∀ y ∈ a :: as, _ := fun y hy => fine_call (h1.1 _ (List.mem_map_of_mem hy))
    refine ⟨fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact (h2 a List.mem_cons_self).1 _ List.mem_cons_self
      · exact (h2 y hy).1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rw [h1.2]
      have h4 : allOk (((a :: as).map (valOf env o r)).map (eqValue (valOf env o r x))) =
          .ok ((a :: as).map fun y => valOf env o r (.call .eq [x, y])) := by
        rw [List.map_map]
        exact allOk_map (g := fun y => valOf env o r (.call .eq [x, y])) fun y hy => (h2 y hy).2
      show (do Except.ok (anyTrue (← allOk (((a :: as).map (valOf env o r)).map (eqValue (valOf env o r x)))))) = _
      rw [h4, List.map_map]
      rfl
  | .nullIf, [a, b], _, h, he => by
    cases h
    have hi := fine_ite he
    have h1 := fine_call hi.1
    have h3 : eqValue (valOf env o r a) (valOf env o r b) = _ := h1.2
    refine ⟨h1.1, ?_⟩
    simp only [Op.value, List.map_cons, List.map_nil, h3, hi.2.2]
    show (if _ then _ else _) = _
    by_cases ht : valOf env o r (.call .eq [a, b]) = some (.bool true)
    · rw [ite_eq_left ht, ite_eq_left (Value.isTrue_iff.2 ht)]; rfl
    · rw [ite_eq_right ht, ite_eq_right (fun h => ht (Value.isTrue_iff.1 h))]
  | .concat, a :: as, _, h, he => by
    cases h
    exact fine_concat as he
  | .dateSub, [d, n], _, h, he => by
    cases h
    have h1 := fine_call he
    have h2 := fine_call (h1.1 _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have g1 := h1.1; have g2 := h2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at g1 g2
    refine ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨g1.1, g2⟩, ?_⟩
    have e1 := h1.2; have e2 := h2.2
    simp only [List.map_cons, List.map_nil] at e1 e2 ⊢
    generalize valOf env o r (.call .neg [n]) = m at e1 e2
    generalize valOf env o r (.call .dateAdd [d, .call .neg [n]]) = z at e1 ⊢
    generalize valOf env o r d = d at e1 ⊢
    generalize valOf env o r n = n at e2 ⊢
    simp only [Core.Fn.app] at e1 e2
    match d, n, e2 with
    | none, _, e2 => cases m <;> (simp only [Core.strict2] at e1; simpa only [Op.value] using e1)
    | some d, none, e2 => cases e2; simp only [Core.strict2] at e1; simpa only [Op.value] using e1
    | some d, some (.int k), e2 =>
      simp only [Core.strict1, Core.int64?] at e2
      split at e2
      · cases e2
        cases d <;> simp only [Core.strict2] at e1 <;> first | (cases e1; done) | skip
        simpa only [Op.value, Int.sub_eq_add_neg] using e1
      · cases e2
    | some d, some (.float k), e2 => cases e2; cases d <;> cases e1

end

end Flowtract.GoogleSql.Tree
