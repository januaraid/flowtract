import Flowtract.GoogleSql.Tree.FailExpr
import Flowtract.GoogleSql.Tree.PlainCall
import Flowtract.GoogleSql.Tree.Same

/-!
# Flowtract.GoogleSql.Tree.PlainPivot — PIVOT is the grouping written for it

`plainPivot_ev`: what `Tree.Sem` permits for `PIVOT` is exactly what it permits for the grouping `Tree.Plain` writes, in which every
aggregate reads the rows with the greatest mark, and a row has the mark TRUE if it matches the value of the column, else NULL.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each World)

variable {M : Meaning} {x : Ctx} {o : Asn}

/-- The mark of a truth value. -/
def markOf (v : Value) : Value := if v = some (.bool true) then some (.bool true) else none

/-- 意味: 式 `p` の値が、いつも真偽値か NULL であること。 -/
def Boolish (M : Meaning) (x : Ctx) (p : Expr) : Prop := ∀ o r v, Expr.Ev M x o r p (.ok v) → v.isBoolish = true

theorem mark_ok {r : Asn} {p : Expr} {v : Value} (h : Expr.Ev M x o r p (.ok v)) : Expr.Ev M x o r (mark p) (.ok (markOf v)) := by
  unfold markOf
  split
  · rename_i e; exact .ifTrue rfl (e ▸ h) (.lit rfl)
  · rename_i e; exact .ifElse rfl h e (.lit rfl)

/-- 意味: `IF` の結果のすべて。 -/
theorem if_ev [hM : M.Whole] {r : Asn} {f : Fn} (hf : f.name = "GoogleSQL:if") {t : Ty} {c a b : Expr} {res} (h : Expr.Ev M x o r (.call f t [c, a, b]) res) :
    (Expr.Ev M x o r c (.ok (some (.bool true))) ∧ Expr.Ev M x o r a res) ∨
    (∃ v, Expr.Ev M x o r c (.ok v) ∧ v ≠ some (.bool true) ∧ (Expr.Ev M x o r b res ∨ v.isBoolish = false)) ∨
    ∃ e, res = .error e ∧ (Expr.Ev M x o r c (.error e) ∨ ∃ q ∈ [a, b], ∃ s, Apart M q s ∧ Expr.Ev M x o r s (.error e)) := by
  have hl : f.name ∈ lazyNames := by rw [hf]; decide
  cases h with
  | call h _ _ | callErr h _ | callForm h _ _ => exact absurd hl h
  | conn h _ _ => unfold isAnd isOr at h; rw [hf] at h; rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)
  | connBad h _ _ _ => unfold isAnd isOr at h; rw [hf] at h; exact absurd h (by decide)
  | first h _ => rw [hf] at h; exact absurd h (by decide)
  | caseNo h _ => rw [hf] at h; exact absurd h (by decide)
  | caseWith h _ _ => rw [hf] at h; exact absurd h (by decide)
  | caseErr h _ => rw [hf] at h; exact absurd h (by decide)
  | ifTrue _ h1 h2 => exact .inl ⟨h1, h2⟩
  | ifElse _ h1 h2 h3 => exact .inr (.inl ⟨_, h1, h2, .inl h3⟩)
  | ifErr _ h1 => exact .inr (.inr ⟨_, rfl, .inl h1⟩)
  | ifBad _ h1 h2 => exact .inr (.inl ⟨_, h1, (by rintro rfl; cases h2), .inr h2⟩)
  | early _ h1 h2 h3 =>
    refine .inr (.inr ⟨_, rfl, ?_⟩)
    rcases List.mem_cons.1 (List.mem_filter.1 h1).1 with rfl | h1
    · exact .inl (apart_error h2 h3)
    · exact .inr ⟨_, h1, _, h2, h3⟩

/-- 意味: 印の式の結果は、条件の値の印か、条件のエラーである。 -/
theorem mark_iff [hM : M.Whole] {r : Asn} {p : Expr} (hp : Boolish M x p) {res} : Expr.Ev M x o r (mark p) res ↔
    (∃ v, res = .ok (markOf v) ∧ Expr.Ev M x o r p (.ok v)) ∨ ∃ e, res = .error e ∧ Expr.Ev M x o r p (.error e) := by
  constructor
  · intro h
    rcases if_ev rfl h with ⟨h1, h2⟩ | ⟨v, h1, h2, h3 | h3⟩ | ⟨e, rfl, h1 | ⟨q, h1, s, h2, h3⟩⟩
    · cases h2 with
      | lit h2 => cases h2; exact .inl ⟨_, by simp [markOf], h1⟩
    · cases h3 with
      | lit h3 => cases h3; exact .inl ⟨_, by simp [markOf, h2], h1⟩
    · rw [hp _ _ _ h1] at h3; cases h3
    · exact .inr ⟨_, rfl, h1⟩
    · rcases List.mem_cons.1 h1 with rfl | h1
      · cases h2
      · cases List.mem_singleton.1 h1; cases h2
  · rintro (⟨v, rfl, h⟩ | ⟨e, rfl, h⟩)
    · exact mark_ok h
    · exact .ifErr rfl h

/-! ## Rows with marks -/

/-- 意味: 位置 `k` の値を、その印に替えた行。 -/
def markAt (k : Nat) (r : List Value) : List Value := r.modify k markOf

theorem exprs_mark [M.Whole] {r : Asn} : ∀ {as : List Expr} {k : Nat} {p : Expr}, as[k]? = some p → Boolish M x p → ∀ {res},
    (Exprs.Ev M x o r (as.modify k mark) res ↔ (∃ vs, res = .ok (markAt k vs) ∧ Exprs.Ev M x o r as (.ok vs)) ∨ ∃ e, res = .error e ∧ Exprs.Ev M x o r as (.error e))
  | a :: as, 0, p, h, hp, res => by
    cases h
    simp only [List.modify_zero_cons, markAt]
    constructor
    · intro h
      cases h with
      | cons h1 h2 =>
        rcases (mark_iff hp).1 h1 with ⟨v, e, h3⟩ | ⟨e, h, _⟩
        · cases e; exact .inl ⟨v :: _, rfl, .cons h3 h2⟩
        · cases h
      | err h1 h2 =>
        rcases List.mem_cons.1 h1 with rfl | h1
        · rcases (mark_iff hp).1 h2 with ⟨v, e, _⟩ | ⟨e, h, h1⟩
          · cases e
          · cases h; exact .inr ⟨_, rfl, .err (List.mem_cons_self ..) h1⟩
        · exact .inr ⟨_, rfl, .err (List.mem_cons_of_mem _ h1) h2⟩
    · rintro (⟨vs, rfl, h⟩ | ⟨e, rfl, h⟩)
      · cases h with
        | cons h1 h2 => exact .cons (mark_ok h1) h2
      · cases h with
        | err h1 h2 =>
          rcases List.mem_cons.1 h1 with rfl | h1
          · exact .err (List.mem_cons_self ..) (.ifErr rfl h2)
          · exact .err (List.mem_cons_of_mem _ h1) h2
  | a :: as, k + 1, p, h, hp, res => by
    have ih := fun res => exprs_mark (r := r) (as := as) (k := k) (by simpa using h) hp (res := res)
    simp only [List.modify_succ_cons, markAt]
    constructor
    · intro h
      cases h with
      | cons h1 h2 =>
        rcases (ih _).1 h2 with ⟨vs, e, h3⟩ | ⟨e, h, _⟩
        · cases e; exact .inl ⟨_ :: vs, rfl, .cons h1 h3⟩
        · cases h
      | err h1 h2 =>
        rcases List.mem_cons.1 h1 with rfl | h1
        · exact .inr ⟨_, rfl, .err (List.mem_cons_self ..) h2⟩
        · rcases (ih _).1 (.err h1 h2) with ⟨vs, e, _⟩ | ⟨e, h, h1⟩
          · cases e
          · cases h; cases h1 with
            | err h1 h2 => exact .inr ⟨_, rfl, .err (List.mem_cons_of_mem _ h1) h2⟩
    · rintro (⟨vs, rfl, h⟩ | ⟨e, rfl, h⟩)
      · cases h with
        | cons h1 h2 => exact .cons h1 ((ih _).2 (.inl ⟨_, rfl, h2⟩))
      · cases h with
        | err h1 h2 =>
          rcases List.mem_cons.1 h1 with rfl | h1
          · exact .err (List.mem_cons_self ..) h2
          · have h3 := (ih _).2 (.inr ⟨_, rfl, .err h1 h2⟩)
            generalize as.modify k mark = as' at h3
            cases h3 with
            | err h1 h2 => exact .err (List.mem_cons_of_mem _ h1) h2

theorem argRows_mark [M.Whole] {as : List Expr} {k : Nat} {p : Expr} (h : as[k]? = some p) (hp : Boolish M x p) : ∀ {l : List Asn} {res},
    (ArgRows.Ev M x o (as.modify k mark) l res ↔
      (∃ vs, res = .ok (vs.map (markAt k)) ∧ ArgRows.Ev M x o as l (.ok vs)) ∨ ∃ e, res = .error e ∧ ArgRows.Ev M x o as l (.error e))
  | [], res => by
    constructor
    · intro h; cases h with
      | nil => exact .inl ⟨[], rfl, .nil⟩
      | err h _ => cases h
    · rintro (⟨vs, rfl, h⟩ | ⟨e, rfl, h⟩)
      · cases h; exact .nil
      · cases h with | err h _ => cases h
  | r :: l, res => by
    have ih := fun res => argRows_mark h hp (l := l) (res := res)
    constructor
    · intro hv
      cases hv with
      | cons h1 h2 =>
        rcases (exprs_mark h hp).1 h1 with ⟨v, e, h3⟩ | ⟨e, h, _⟩
        · rcases (ih _).1 h2 with ⟨vs, e', h4⟩ | ⟨e, h, _⟩
          · cases e; cases e'; exact .inl ⟨v :: vs, rfl, .cons h3 h4⟩
          · cases h
        · cases h
      | err h1 h2 =>
        rcases (exprs_mark h hp).1 h2 with ⟨v, e, _⟩ | ⟨e, he, h2⟩
        · cases e
        · cases he; exact .inr ⟨_, rfl, .err h1 h2⟩
    · rintro (⟨vs, rfl, hv⟩ | ⟨e, rfl, hv⟩)
      · cases hv with
        | cons h1 h2 => exact .cons ((exprs_mark h hp).2 (.inl ⟨_, rfl, h1⟩)) ((ih _).2 (.inl ⟨_, rfl, h2⟩))
      · cases hv with
        | err h1 h2 => exact .err h1 ((exprs_mark h hp).2 (.inr ⟨_, rfl, h2⟩))

/-- **The rows with the greatest mark are the rows where the condition is TRUE.** -/
theorem chosen_mark (k : Nat) (rows : List (List Value)) : chosenRows (some "MAX") k (rows.map (markAt k)) = (chosenRows (some "WHERE") k rows).map (markAt k) := by
  have get : ∀ r : List Value, (markAt k r)[k]? = r[k]?.map markOf := fun r => by simp [markAt]
  simp only [chosenRows, List.filter_map]
  congr 1
  refine List.filter_congr fun r hr => ?_
  have e : Extreme "MAX" k (rows.map (markAt k)) (markAt k r) ↔ r[k]? = some (some (.bool true)) := by
    simp only [Extreme, get, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · rintro ⟨v, h, -⟩
      obtain ⟨u, h1, h2⟩ := Option.map_eq_some_iff.1 h
      unfold markOf at h2; split at h2
      · rename_i e; rw [h1, e]
      · cases h2
    · intro h
      refine ⟨.bool true, by rw [h]; rfl, fun r' _ y hy => ?_⟩
      obtain ⟨u, h1, h2⟩ := Option.map_eq_some_iff.1 hy
      unfold markOf at h2; split at h2
      · cases h2; exact ⟨rfl, rfl⟩
      · cases h2
  simp only [Function.comp, ↓reduceIte, show ("MAX" = "WHERE") = False by simp, e]

theorem readOf_mark {choose choose' : List (List Value) → List (List Value)} {f : Fn} {k : Nat} {d : Bool} {n : String} {is : List OrderItem} {l : Option Expr} {w : Nat}
    (hw : w - is.length - 1 = k) (hch : ∀ rows, choose (rows.map (markAt k)) = (choose' rows).map (markAt k)) {From From' : List (List Value) → Prop}
    (hF : ∀ rows', From rows' ↔ ∃ g, From' g ∧ rows' = g.map (markAt k)) {used : List (List Value)} :
    ReadOf choose From f w d n (some "MAX") is l used ↔ ReadOf choose' From' f w d n (some "WHERE") is l used := by
  have hd : ∀ r : List Value, (markAt k r).drop (k + 1) = r.drop (k + 1) := fun r => by
    refine List.ext_getElem? fun i => ?_
    simp only [markAt, List.getElem?_drop, List.getElem?_modify]
    have : k ≠ k + 1 + i := by omega
    simp [this]
  have ht : ∀ r : List Value, (markAt k r).take k = r.take k := fun r => by
    refine List.ext_getElem? fun i => ?_
    simp only [markAt, List.getElem?_take, List.getElem?_modify]
    split
    · have : k ≠ i := by omega
      simp [this]
    · rfl
  have hc : ∀ rows : List (List Value), (choose (rows.map (markAt k))).map (·.take k) = (choose' rows).map (·.take k) := fun rows => by
    rw [hch, List.map_map]; exact List.map_congr_left fun r _ => ht r
  unfold ReadOf
  simp only [Option.toList_some, List.length_singleton, hw]
  constructor
  · rintro ⟨rows', m, h1, h2, -, h4, h5, h6⟩
    obtain ⟨g, h7, rfl⟩ := (hF _).1 h4
    refine ⟨g, m, h1, h2, by simp, h7, ?_, by rw [← hc]; exact h6⟩
    exact (List.pairwise_map.1 h5).imp fun {a b} h => by simpa only [hd] using h
  · rintro ⟨g, m, h1, h2, -, h4, h5, h6⟩
    refine ⟨g.map (markAt k), m, h1, h2, by simp, (hF _).2 ⟨g, h4, rfl⟩, List.pairwise_map.2 (h5.imp fun {a b} h => by simpa only [hd] using h), by rw [hc]; exact h6⟩

/-- The mark is not among the arguments, so the same rows can be left out before. -/
theorem readFrom_mark {f : Fn} {k : Nat} {rows rows' : List (List Value)} :
    ReadFrom f (some "MAX") k (rows.map (markAt k)) rows' ↔ ∃ g, ReadFrom f (some "WHERE") k rows g ∧ rows' = g.map (markAt k) := by
  have ht : ∀ r : List Value, (markAt k r).take k = r.take k := fun r => by
    refine List.ext_getElem? fun i => ?_
    simp only [markAt, List.getElem?_take, List.getElem?_modify]
    split
    · have : k ≠ i := by omega
      simp [this]
    · rfl
  have hm : (rows.map (markAt k)).filter (fun r => ((r.take k).headD none).isSome) = (rows.filter fun r => ((r.take k).headD none).isSome).map (markAt k) := by
    rw [List.filter_map]; simp only [Function.comp_def, ht]
  constructor
  · rintro (h4 | ⟨ha, hb, h4⟩)
    · obtain ⟨g, h7, rfl⟩ := perm_map h4; exact ⟨g, .inl h7, rfl⟩
    · rw [hm] at h4; obtain ⟨g, h7, rfl⟩ := perm_map h4; exact ⟨g, .inr ⟨ha, rfl, h7⟩, rfl⟩
  · rintro ⟨g, h, rfl⟩
    exact h.imp (·.map _) fun h => ⟨h.1, rfl, by rw [hm]; exact h.2.2.map _⟩

theorem readRows_mark {f : Fn} {k : Nat} {d : Bool} {n : String} {is : List OrderItem} {l : Option Expr} {w : Nat} (hw : w - is.length - 1 = k) {rows used : List (List Value)} :
    ReadRows f w d n (some "MAX") is l (rows.map (markAt k)) used ↔ ReadRows f w d n (some "WHERE") is l rows used := by
  unfold ReadRows
  simp only [Option.toList_some, List.length_singleton, hw]
  exact readOf_mark hw (chosen_mark k) fun _ => readFrom_mark

/-- The rows with the mark TRUE are the rows where the condition is TRUE; there is no other mark besides NULL. -/
theorem rowsWith_mark (k : Nat) (rows : List (List Value)) :
    rowsWith k (.bool true) (rows.map (markAt k)) = (chosenRows (some "WHERE") k rows).map (markAt k) := by
  have get : ∀ r : List Value, (markAt k r)[k]? = r[k]?.map markOf := fun r => by simp [markAt]
  simp only [rowsWith, chosenRows, List.filter_map]
  congr 1
  refine List.filter_congr fun r hr => ?_
  have e : (∃ y, (markAt k r)[k]? = some (some y) ∧ Core.Value.le (some y) (some (.bool true)) = true ∧
      Core.Value.le (some (.bool true)) (some y) = true) ↔ r[k]? = some (some (.bool true)) := by
    rw [get]
    constructor
    · rintro ⟨v, h, -⟩
      obtain ⟨u, h1, h2⟩ := Option.map_eq_some_iff.1 h
      unfold markOf at h2; split at h2
      · rename_i e; rw [h1, e]
      · cases h2
    · intro h; exact ⟨.bool true, by rw [h]; rfl, rfl, rfl⟩
  simp only [Function.comp, ↓reduceIte, e]

/-- The marked call has the results of the call with the condition: the only mark an engine can meet before the greatest is the greatest. -/
theorem called_mark {M : Meaning} {f : Fn} {t : Ty} {k : Nat} {d : Bool} {n : String} {is : List OrderItem} {l : Option Expr} {w : Nat} (hw : w - is.length - 1 = k)
    {rows : List (List Value)} {res : Except Err Value} :
    Called M f t w d n (some "MAX") is l (rows.map (markAt k)) res ↔ Called M f t w d n (some "WHERE") is l rows res := by
  constructor
  · rintro (⟨used, h1, h2⟩ | ⟨used, e, rfl, ⟨-, x, -, h2⟩, h3⟩)
    · exact .inl ⟨used, (readRows_mark hw).1 h1, h2⟩
    · simp only [Option.toList_some, List.length_singleton, hw] at h2
      obtain ⟨_, _, _, _, _, ⟨h4, r, hr, h1⟩, _⟩ := id h2
      obtain ⟨g, -, rfl⟩ := readFrom_mark.1 h4
      obtain ⟨r', -, rfl⟩ := List.mem_map.1 hr
      have hx : x = .bool true := by
        obtain ⟨u, -, h⟩ := Option.map_eq_some_iff.1 (show r'[k]?.map markOf = some (some x) by simpa [markAt] using h1)
        unfold markOf at h; split at h <;> cases h; rfl
      subst hx
      refine .inl ⟨used, ?_, h3⟩
      unfold ReadRows
      simp only [Option.toList_some, List.length_singleton, hw]
      exact (readOf_mark hw (rowsWith_mark k) fun _ => readFrom_mark).1 (h2.imp And.left)
  · rintro (⟨used, h1, h2⟩ | ⟨_, _, _, ⟨h, _⟩, _⟩)
    · exact .inl ⟨used, (readRows_mark hw).2 h1, h2⟩
    · simp at h

/-- 意味: 条件の値が真偽値か NULL なら、条件の行だけを読む集約と、印で書いた集約は、同じ結果を許す。 -/
theorem marked_same [M.Whole] {f : Fn} {t : Ty} {as : List Expr} {d : Bool} {n : String} {is : List OrderItem} {l : Option Expr} {p : Expr}
    (h : as[as.length - is.length - 1]? = some p) (hp : Boolish M x p) :
    Agg.Same M x x (.mk f t as d n (some "WHERE") is l) (Agg.marked (.mk f t as d n (some "WHERE") is l)) := by
  intro o rows res
  simp only [Agg.marked, ↓reduceIte]
  constructor
  · intro hv
    cases hv with
    | mk h1 h2 =>
      exact .mk ((argRows_mark h hp).2 (.inl ⟨_, rfl, h1⟩)) (by rw [List.length_modify]; exact (called_mark rfl).2 h2)
    | err h1 => exact .err ((argRows_mark h hp).2 (.inr ⟨_, rfl, h1⟩))
  · intro hv
    cases hv with
    | mk h1 h2 =>
      rcases (argRows_mark h hp).1 h1 with ⟨vs, e, h4⟩ | ⟨e, h, _⟩
      · cases e; rw [List.length_modify] at h2; exact .mk h4 ((called_mark rfl).1 h2)
      · cases h
    | err h1 =>
      rcases (argRows_mark h hp).1 h1 with ⟨vs, e, _⟩ | ⟨e, he, h1⟩
      · cases e
      · cases he; exact .err h1

/-! ## PIVOT -/

variable {D : Decls} {w : World} {node : String}

theorem same_boolish {t v : Expr} (hf : Extern.leaves D.externs (builtin "$is_not_distinct_from") = true) :
    Boolish (meaning D w node) x (.call (builtin "$is_not_distinct_from") boolTy [t, v]) := by
  intro o r u h
  obtain ⟨vs, -, h⟩ | ⟨e, h, -⟩ := leaf_ev (Leaf.same hf) h
  · revert h
    show Except.ok u = Core.OtherFn.app (.distinct true) vs → _
    unfold Core.OtherFn.app
    split <;> (try cases ‹Core.OtherFn.distinct true = _›) <;> intro h
    · split at h <;> cases h; rfl
    · cases h
  · cases h

theorem whereSame_eq {t v : Expr} : ∀ {a b : Agg}, a.whereSame t v = some b → ∃ f ty as d n is l,
    b = .mk f ty as d n (some "WHERE") is l ∧ as[as.length - is.length - 1]? = some (.call (builtin "$is_not_distinct_from") boolTy [t, v])
  | .mk f ty as d n none is l, b, h => by
    cases h
    refine ⟨f, ty, _, d, n, is, l, rfl, ?_⟩
    have hk : (as.take (as.length - is.length)).length = as.length - is.length := by rw [List.length_take]; omega
    have : (as.take (as.length - is.length) ++ (.call (builtin "$is_not_distinct_from") boolTy [t, v] : Expr) :: as.drop (as.length - is.length)).length - is.length - 1 =
        (as.take (as.length - is.length)).length := by
      rw [List.length_append, List.length_cons, List.length_drop, hk]; omega
    refine (congrArg _ this).trans ?_
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  | .mk _ _ _ _ _ (some _) _ _, _, h => by cases h

/-- **PIVOT is the grouping written for it.** -/
theorem plainPivot_ev (h : Head) (i : Scan) (ks : List (Col × Expr)) (calls : List Agg) (t : Expr) (vs : List Expr) (cs : List (Col × Int × Int)) (res : Except Err (List Asn)) :
    Scan.Ev (meaning D w node) x o (.pivot h i ks calls t vs cs) res ↔ Scan.Ev (meaning D w node) x o (plainPivot D.externs h i ks calls t vs cs) res := by
  unfold plainPivot
  split
  · rename_i as h1
    split
    · rename_i hf
      have ha : AggsSame (meaning D w node) x x as (as.map fun a => (a.1, a.2.marked)) := by
        refine Each.map_right.1 (each_self fun a hm => ?_)
        obtain ⟨⟨c, i, j⟩, -, h2⟩ := Each.of_mem (mapM_some.1 h1) a hm
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h2
        obtain ⟨a', -, v, -, b, h3, h4⟩ := h2
        cases h4
        obtain ⟨f, ty, as, d, n, is, l, rfl, h5⟩ := whereSame_eq h3
        exact ⟨rfl, marked_same h5 (same_boolish hf)⟩
      refine Iff.trans ⟨fun h => ?_, fun h => .pivot h1 h⟩ ((aggregate_same h (.same _) (each_self fun _ _ => ⟨rfl, .same _⟩) ha).ev ..)
      cases h with
      | pivot h2 h3 => rw [h1] at h2; cases h2; exact h3
      | input hm _ => cases hm
    · exact .rfl
  · exact .rfl

theorem plainPivot_head (E : List Extern) (h : Head) (i : Scan) (ks : List (Col × Expr)) (calls : List Agg) (t : Expr) (vs : List Expr) (cs : List (Col × Int × Int)) :
    (plainPivot E h i ks calls t vs cs).head = h := by
  unfold plainPivot; split
  · split <;> rfl
  · rfl

end Flowtract.GoogleSql.Tree
