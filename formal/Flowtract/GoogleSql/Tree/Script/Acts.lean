import Flowtract.GoogleSql.Tree.Script.Joined

/-!
# Flowtract.GoogleSql.Tree.Script.Acts — which clause of a MERGE applies, and what it writes

The second query of a MERGE has one row for every row of the join: the number of the row of the table, the number of the clause
that applies (0 for none) and the new values (`acts_agree`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)
open Build

variable {M : Meaning} {T : Tables} {t : Target} {x : Ctx} {o : Asn}

/-! ## The clause that applies -/

theorem apart_if (hP : Helpers M) {ty : Ty} {c a b p : Expr} : Apart M (ifE ty c a b) p ↔ Apart M c p ∨ Apart M a p ∨ Apart M b p := by
  unfold ifE; rw [apart_call (hP.apart _ (by simp))]; simp

theorem apart_chain (hP : Helpers M) {p : Expr} : ∀ {cs : List (Nat × Clause)}, Apart M (chain cs) p ↔ ∃ c ∈ cs, Apart M c.2.cond p
  | [] => ⟨fun h => absurd h (quiet_lit _), by simp⟩
  | (n, c) :: cs => by
    unfold chain
    rw [apart_if hP, apart_chain hP (cs := cs)]
    have : ¬ Apart M (num n) p := quiet_lit _
    simp [this]

section
variable {r r' : Asn}

/-- 意味: 番号の式の値は、当てはまる最初の句の番号。 -/
theorem chain_ok : ∀ {cs : List (Nat × Clause)} {v : Value}, (∀ c ∈ cs, Asn.Same c.2.cond.reads r r') →
    (Expr.Ev M x .empty r (chain cs) (.ok v) ↔ ∃ n : Nat, Chosen.Ev M x r' cs (.ok n) ∧ v = some (.int n))
  | [], v, _ => by
    refine (is_num 0 _).trans ⟨fun h => ⟨0, .nil, by cases h; rfl⟩, ?_⟩
    rintro ⟨n, h, rfl⟩; cases h; rfl
  | (n, c) :: cs, v, h => by
    have ih := @chain_ok cs v fun c hc => h c (List.mem_cons_of_mem _ hc)
    have h1 := fun res => Expr.ev_on (M := M) (x := x) (o := .empty) (res := res) (h _ List.mem_cons_self)
    have h2 : ∀ res, Expr.Ev M x .empty r (num n) res ↔ res = .ok (some (.int n)) := is_num n
    unfold chain
    rw [if_ok]
    simp only [h1, h2, ih, Except.ok.injEq]
    constructor
    · rintro (⟨h3, rfl⟩ | ⟨u, h3, h4, m, h5, rfl⟩)
      · exact ⟨n, .hit h3, rfl⟩
      · exact ⟨m, .miss h3 h4 h5, rfl⟩
    · rintro ⟨m, h3, rfl⟩
      cases h3 with
      | hit h3 => exact .inl ⟨h3, rfl⟩
      | miss h3 h4 h5 => exact .inr ⟨_, h3, h4, m, h5, rfl⟩

/-- 意味: 番号の式がエラーになりうるのは、句の条件がエラーになりうるとき。 -/
theorem chain_err (hP : Helpers M) : ∀ {cs : List (Nat × Clause)}, (∀ c ∈ cs, Asn.Same c.2.cond.reads r r') →
    ((∃ e, Expr.Ev M x .empty r (chain cs) (.error e)) ↔ (∃ e, Chosen.Ev M x r' cs (.error e)) ∨
      ∃ c ∈ cs, ∃ p e, Apart M c.2.cond p ∧ Expr.Ev M x .empty r' p (.error e))
  | [], _ => by
    refine ⟨fun ⟨e, h⟩ => (by cases (is_num 0 _).1 h), ?_⟩
    rintro (⟨e, h⟩ | ⟨_, h, _⟩)
    · cases h
    · cases h
  | (n, c) :: cs, h => by
    have ih := @chain_err hP cs fun c hc => h c (List.mem_cons_of_mem _ hc)
    have h1 := fun res => Expr.ev_on (M := M) (x := x) (o := .empty) (res := res) (h _ List.mem_cons_self)
    have h2 : ∀ res, Expr.Ev M x .empty r (num n) res ↔ res = .ok (some (.int n)) := is_num n
    have h3 : ∀ c' ∈ (n, c) :: cs, ∀ p, Apart M c'.2.cond p → ∀ res, Expr.Ev M x .empty r p res ↔ Expr.Ev M x .empty r' p res :=
      fun c' hc p hp res => Expr.ev_on ((h c' hc).sub hp.reads)
    unfold chain
    simp only [if_iff, h1, h2]
    constructor
    · rintro ⟨e, ⟨_, h4⟩ | ⟨v, h4, h5, h6⟩ | ⟨e', h4, _⟩ | ⟨v, h4, h5, _⟩ | ⟨a, h4, p, e', h5, h6, _⟩⟩
      · cases h4
      · rcases ih.1 ⟨e, h6⟩ with ⟨e, h7⟩ | ⟨c', h7, h8⟩
        · exact .inl ⟨e, .miss h4 h5 h7⟩
        · exact .inr ⟨c', List.mem_cons_of_mem _ h7, h8⟩
      · exact .inl ⟨e', .err h4⟩
      · exact .inl ⟨_, .bad h4 h5⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
        rcases h4 with rfl | rfl | rfl
        · exact .inr ⟨_, List.mem_cons_self, p, e', h5, (h3 _ List.mem_cons_self p h5 _).1 h6⟩
        · exact absurd h5 (quiet_lit _)
        · obtain ⟨c', h7, h8⟩ := (apart_chain hP).1 h5
          exact .inr ⟨c', List.mem_cons_of_mem _ h7, p, e', h8, (h3 _ (List.mem_cons_of_mem _ h7) p h8 _).1 h6⟩
    · rintro (⟨e, h4⟩ | ⟨c', h4, p, e, h5, h6⟩)
      · cases h4 with
        | miss h4 h5 h6 =>
          obtain ⟨e, h7⟩ := ih.2 (.inl ⟨_, h6⟩)
          exact ⟨e, .inr (.inl ⟨_, h4, h5, h7⟩)⟩
        | err h4 => exact ⟨e, .inr (.inr (.inl ⟨_, h4, rfl⟩))⟩
        | bad h4 h5 => exact ⟨_, .inr (.inr (.inr (.inl ⟨_, h4, h5, rfl⟩)))⟩
      · refine ⟨e, .inr (.inr (.inr (.inr ?_)))⟩
        rcases List.mem_cons.1 h4 with rfl | h7
        · exact ⟨c.cond, by simp, p, e, h5, (h3 _ h4 p h5 _).2 h6, rfl⟩
        · exact ⟨chain cs, by simp, p, e, (apart_chain hP).2 ⟨c', h7, h5⟩, (h3 _ h4 p h5 _).2 h6, rfl⟩

end

theorem mem_clausesFor {side : Side} {cs : List Clause} {c : Nat × Clause} (h : c ∈ clausesFor side cs) : c.2 ∈ cs := by
  obtain ⟨p, h1, rfl⟩ := List.mem_map.1 (List.mem_filter.1 h).1
  exact List.fst_mem_of_mem_zipIdx h1

theorem of_clausesFor {cs : List Clause} {c : Clause} (h : c ∈ cs) : ∃ n, (n, c) ∈ clausesFor c.side cs := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i + 1, List.mem_filter.2 ⟨List.mem_map.2 ⟨(cs[i], i), List.mem_iff_getElem.2 ⟨i, by simpa using hi, by simp⟩, rfl⟩, by simp⟩⟩

section
variable {s : Scan} {b : ColId} {k : MergeCols} {cs : List Clause} {j : Joined Nat} {r : Asn}

/-- 意味: 印の列の値は、どちらの側に行があるかを表す。 -/
theorem act_ok (h : Stands k t s j r) (hc : ∀ c ∈ cs, ∀ i ∈ c.cond.reads, i ∈ t.ids ++ s.head.ids) {v : Value} :
    Expr.Ev M x .empty r (actExpr k cs) (.ok v) ↔ ∃ n : Nat, Chosen.Ev M x j.row (clausesFor j.side cs) (.ok n) ∧ v = some (.int n) := by
  have hs : ∀ side, ∀ c ∈ clausesFor side cs, Asn.Same c.2.cond.reads r j.row := fun _ c hm => h.same.sub (hc _ (mem_clausesFor hm))
  have h1 : ∀ res, Expr.Ev M x .empty r (at_ k.inTable) res ↔ res = .ok (if j.side = .source then none else some (.bool true)) := is_at h.inTable
  have h2 : ∀ res, Expr.Ev M x .empty r (at_ k.inSource) res ↔ res = .ok (if j.side = .target then none else some (.bool true)) := is_at h.inSource
  unfold actExpr
  simp only [if_ok, h1, h2, chain_ok (hs _)]
  cases j.side <;> simp

theorem act_err (hP : Helpers M) (h : Stands k t s j r) (hc : ∀ c ∈ cs, ∀ i ∈ c.cond.reads, i ∈ t.ids ++ s.head.ids) :
    (∃ e, Expr.Ev M x .empty r (actExpr k cs) (.error e)) ↔ (∃ e, Chosen.Ev M x j.row (clausesFor j.side cs) (.error e)) ∨
      ∃ c ∈ cs, ∃ p e, Apart M c.cond p ∧ Expr.Ev M x .empty j.row p (.error e) := by
  have hs : ∀ side, ∀ c ∈ clausesFor side cs, Asn.Same c.2.cond.reads r j.row := fun _ c hm => h.same.sub (hc _ (mem_clausesFor hm))
  have h1 : Is M x .empty r (at_ k.inTable) (if j.side = .source then none else some (.bool true)) := is_at h.inTable
  have h2 : Is M x .empty r (at_ k.inSource) (if j.side = .target then none else some (.bool true)) := is_at h.inSource
  have hch := fun side => chain_err (x := x) hP (hs side)
  -- the parts that are computed early are those of the conditions
  have hearly : ∀ e, (EarlyErr M x .empty r [at_ k.inSource, chain (clausesFor .both cs), chain (clausesFor .target cs)] (.error e) ∨
      EarlyErr M x .empty r [at_ k.inTable, ifE intT (at_ k.inSource) (chain (clausesFor .both cs)) (chain (clausesFor .target cs)), chain (clausesFor .source cs)] (.error e)) →
      ∃ c ∈ cs, ∃ p e, Apart M c.cond p ∧ Expr.Ev M x .empty j.row p (.error e) := by
    have hq : ∀ {c : Col} {p}, ¬ Apart M (at_ c) p := fun {c p} => quiet_col p
    have hone : ∀ {side p e}, Apart M (chain (clausesFor side cs)) p → Expr.Ev M x .empty r p (.error e) →
        ∃ c ∈ cs, ∃ p e, Apart M c.cond p ∧ Expr.Ev M x .empty j.row p (.error e) := fun {side p e} h3 h4 => by
      obtain ⟨c, h5, h6⟩ := (apart_chain hP).1 h3
      exact ⟨c.2, mem_clausesFor h5, p, e, h6, (Expr.ev_on ((hs _ c h5).sub h6.reads)).1 h4⟩
    rintro e (⟨a, h3, p, e', h4, h5, _⟩ | ⟨a, h3, p, e', h4, h5, _⟩) <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    · rcases h3 with rfl | rfl | rfl
      · exact absurd h4 hq
      · exact hone h4 h5
      · exact hone h4 h5
    · rcases h3 with rfl | rfl | rfl
      · exact absurd h4 hq
      · rcases (apart_if hP).1 h4 with h4 | h4 | h4
        · exact absurd h4 hq
        · exact hone h4 h5
        · exact hone h4 h5
      · exact hone h4 h5
  have hbool : ∀ p : Prop, [Decidable p] → Core.Value.isBoolish (if p then none else some (.bool true)) = true := fun p _ => by split <;> rfl
  have hin : ∀ res, Expr.Ev M x .empty r (actExpr k cs) res ↔ Expr.Ev M x .empty r (chain (clausesFor j.side cs)) res ∨
      (j.side ≠ .source ∧ EarlyErr M x .empty r [at_ k.inSource, chain (clausesFor .both cs), chain (clausesFor .target cs)] res) ∨
      EarlyErr M x .empty r [at_ k.inTable, ifE intT (at_ k.inSource) (chain (clausesFor .both cs)) (chain (clausesFor .target cs)), chain (clausesFor .source cs)] res := fun res => by
    unfold actExpr
    rw [if_known h1, hbool]
    cases hj : j.side <;> simp only [reduceCtorEq, ite_false, ite_true, Bool.true_eq_false, false_and, false_or, ne_eq, not_true_eq_false, not_false_eq_true, true_and]
    all_goals first
      | (rw [if_known h2, hbool, hj]; simp [or_assoc]; done)
      | rfl
  simp only [hin]
  constructor
  · rintro ⟨e, h3 | ⟨_, h3⟩ | h3⟩
    · rcases (hch _).1 ⟨e, h3⟩ with h4 | ⟨c, h4, h5⟩
      · exact .inl h4
      · exact .inr ⟨c.2, mem_clausesFor h4, h5⟩
    · exact .inr (hearly e (.inl h3))
    · exact .inr (hearly e (.inr h3))
  · rintro (h3 | ⟨c, h3, p, e, h4, h5⟩)
    · obtain ⟨e, h4⟩ := (hch _).2 (.inl h3); exact ⟨e, .inl h4⟩
    · obtain ⟨n, h6⟩ := of_clausesFor h3
      have h7 : Apart M (chain (clausesFor c.side cs)) p := (apart_chain hP).2 ⟨_, h6, h4⟩
      have h8 : Expr.Ev M x .empty r p (.error e) := (Expr.ev_on ((hs _ _ h6).sub h4.reads)).2 h5
      refine ⟨e, .inr (.inr ?_)⟩
      cases hs : c.side <;> rw [hs] at h7
      · exact ⟨ifE intT (at_ k.inSource) (chain (clausesFor .both cs)) (chain (clausesFor .target cs)), by simp, p, e, (apart_if hP).2 (.inr (.inl h7)), h8, rfl⟩
      · exact ⟨ifE intT (at_ k.inSource) (chain (clausesFor .both cs)) (chain (clausesFor .target cs)), by simp, p, e, (apart_if hP).2 (.inr (.inr h7)), h8, rfl⟩
      · exact ⟨chain (clausesFor .source cs), by simp, p, e, h7, h8, rfl⟩

end

/-! ## What the clause writes -/

/-- NULL is the same as no value. -/
theorem same_none (v : Value) : sameValue none v = false := by
  rcases v with _ | v
  · rfl
  · cases v <;> rfl

theorem none_same (v : Value) : sameValue v none = false := by
  rcases v with _ | v
  · rfl
  · cases v <;> rfl

theorem same_int {a b : Int} : sameValue (some (.int a)) (some (.int b)) = decide (a = b) := by
  simp [sameValue, Core.equal?, Core.equal, Core.cmp, Core.strict2, Core.eqD]

theorem numbered_nodup {cs : List Clause} : ((numbered cs).map (·.1)).Nodup := by
  have : (numbered cs).map (·.1) = (List.range cs.length).map (· + 1) := by
    unfold numbered
    apply List.ext_getElem?
    intro i
    simp only [List.map_map, List.getElem?_map, List.getElem?_zipIdx]
    by_cases h : i < cs.length
    · simp [h]
    · simp [h]
  rw [this]
  exact List.pairwise_map.2 (List.nodup_range.imp fun h e => h (Nat.succ.inj e))

/-- 意味: 番号で選ぶ CASE の枝は、その番号の、書く句のもの。 -/
theorem branch_written {g : List Expr → Expr} {d : Expr} {n : Nat} : ∀ {l : List (Nat × Clause)}, (l.map (·.1)).Nodup →
    branch (some (.int n)) ((l.filterMap fun c => c.2.act.map (c.1, ·)).map fun w => (some (.int w.1), g w.2)) d =
      match (l.lookup n).bind (·.act) with
      | some es => g es
      | none => d
  | [], _ => rfl
  | (m, c) :: l, hn => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    have ih := branch_written (g := g) (d := d) (n := n) h2
    by_cases h : n = m
    · subst h
      have h3 : l.lookup n = none := by
        rw [List.lookup_eq_none_iff]
        intro p hp
        simp only [bne_iff_ne, ne_eq]
        exact fun e => h1 (List.mem_map.2 ⟨p, hp, e.symm⟩)
      rw [h3] at ih
      simp only [List.lookup_cons, beq_self_eq_true, Option.bind_some, List.filterMap_cons]
      cases ha : c.act with
      | none => simpa using ih
      | some es => simp [branch, same_int]
    · have h3 : (n == m) = false := by simpa using h
      simp only [List.lookup_cons, h3, List.filterMap_cons]
      cases ha : c.act with
      | none => simpa using ih
      | some es =>
        have h4 : ¬ (n : Int) = m := fun e => h (Int.ofNat.inj e)
        simpa [branch, same_int, h4] using ih

theorem mem_writers {cs : List Clause} {w : Nat × List Expr} (h : w ∈ writers cs) : ∃ c ∈ cs, c.act = some w.2 := by
  obtain ⟨p, h1, h2⟩ := List.mem_filterMap.1 h
  obtain ⟨es, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
  obtain ⟨q, h4, rfl⟩ := List.mem_map.1 h1
  exact ⟨q.1, List.fst_mem_of_mem_zipIdx h4, h3⟩

theorem writers_mem {cs : List Clause} {c : Clause} {es : List Expr} (h : c ∈ cs) (ha : c.act = some es) : ∃ n, (n, es) ∈ writers cs := by
  obtain ⟨n, h1⟩ := of_clausesFor h
  exact ⟨n, List.mem_filterMap.2 ⟨_, (List.mem_filter.1 h1).1, by simp [ha]⟩⟩

theorem mem_of_written {cs : List Clause} {n : Nat} {es : List Expr} (h : written cs n = some es) : ∃ c ∈ cs, c.act = some es := by
  obtain ⟨c, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, h3⟩ := List.lookup_eq_some_iff.1 h1 |>.imp fun _ h => h
  obtain ⟨_, h3, _⟩ := h3
  have : (n, c) ∈ numbered cs := by rw [h3]; simp
  obtain ⟨q, h4, h5⟩ := List.mem_map.1 this
  cases h5
  exact ⟨_, List.fst_mem_of_mem_zipIdx h4, h2⟩

section
variable {k : MergeCols} {cs : List Clause} {r r' : Asn} {n : Nat}

/-- 意味: 書く句の番号で選ぶ CASE に許される結果。 -/
theorem pick_iff {ty : Ty} {g : List Expr → Expr} {d : Expr} (ha : r k.act.id = some (some (.int n))) (hd : Calm M d) {res} :
    Expr.Ev M x o r (caseE ty (at_ k.act) ((writers cs).map fun w => (num w.1, g w.2)) d) res ↔
      Expr.Ev M x o r (match written cs n with | some es => g es | none => d) res ∨ EarlyErr M x o r ((writers cs).map fun w => g w.2) res := by
  have h := case_iff (M := M) (x := x) (o := o) (t := ty) (d := d) (is_at ha) (.inr ⟨_, rfl⟩) quiet_col hd
    (ws := (writers cs).map fun w => (num w.1, some (.int w.1), g w.2))
    (by
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun w _ => ⟨is_num _, .inr ⟨_, rfl⟩, quiet_lit⟩) (res := res)
  simp only [List.map_map] at h
  refine h.trans (or_congr ?_ .rfl)
  have := branch_written (g := g) (d := d) (n := n) (numbered_nodup (cs := cs))
  rw [show (List.map ((·.2) ∘ fun w : Nat × List Expr => (num w.1, (some (.int w.1) : Value), g w.2)) (writers cs)) =
    ((numbered cs).filterMap fun c => c.2.act.map (c.1, ·)).map fun w => (some (.int w.1), g w.2) from rfl, this]
  rfl

theorem writes_is (ha : r k.act.id = some (some (.int n))) : Is M x o r (writesExpr k cs) (some (.bool (written cs n).isSome)) := by
  intro res
  unfold writesExpr
  refine (pick_iff (g := fun _ => yes) ha quiet_lit).trans ?_
  rw [or_iff_left (quiet_early (by simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; exact fun _ _ => quiet_lit))]
  cases written cs n
  · exact is_no res
  · exact is_yes res

theorem writes_quiet (hP : Helpers M) : Calm M (writesExpr k cs) := by
  unfold writesExpr caseE
  split
  · exact quiet_lit
  · refine quiet_call (hP.apart _ (by simp)) ?_
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false]
    rintro a (rfl | ⟨_, ⟨w, _, rfl⟩, rfl | rfl⟩ | rfl)
    · exact quiet_col
    · exact quiet_lit
    · exact quiet_lit
    · exact quiet_lit

/-- 意味: 句が書く行の値。書かなければ、どの列も NULL。 -/
def Target.line (t : Target) (w : Option (List Value)) : List Value := w.getD (t.cols.map fun _ => none)

/-- 意味: 新しい値の式の並びが値を返すのは、句が書く行の値のとき。 -/
theorem values_ok (ha : r k.act.id = some (some (.int n))) (hl : ∀ c ∈ cs, ∀ es, c.act = some es → es.length = t.cols.length)
    (hs : ∀ c ∈ cs, ∀ a ∈ c.values, Asn.Same a.reads r r') {vs : List Value} :
    Exprs.Ev M x .empty r (t.cols.zipIdx.map (valueExpr k cs)) (.ok vs) ↔ ∃ w, Wrote M x cs r' n w ∧ vs = t.line w := by
  have h1 : ∀ c v, Expr.Ev M x .empty r (valueExpr k cs c) (.ok v) ↔
      Expr.Ev M x .empty r (match written cs n with | some es => (es[c.2]?).getD (nullOf c.1) | none => nullOf c.1) (.ok v) := fun c v => by
    unfold valueExpr
    refine (pick_iff (g := fun es => (es[c.2]?).getD (nullOf c.1)) ha quiet_lit).trans (or_iff_left ?_)
    rintro ⟨_, _, _, _, _, _, h⟩; cases h
  rw [exprs_each]
  simp only [h1, Wrote]
  cases hw : written cs n with
  | none =>
    simp only [exists_eq_left, Target.line, Option.getD_none]
    rw [← List.map_id t.cols.zipIdx, each_fun (g := fun _ => none) fun c _ v => ?_]
    · rw [show (t.cols.zipIdx.map fun _ => (none : Value)) = (t.cols.zipIdx.map (·.1)).map fun _ => none from by rw [List.map_map]; rfl, List.zipIdx_map_fst]
    · exact (is_null _ _).trans (by simp)
  | some es =>
    obtain ⟨c, h2, h3⟩ := mem_of_written hw
    have h4 := hl c h2 es h3
    have h5 : es = t.cols.zipIdx.map fun c => (es[c.2]?).getD (nullOf c.1) := by
      apply List.ext_getElem?
      intro i
      simp only [List.getElem?_map, List.getElem?_zipIdx]
      by_cases h : i < es.length
      · simp [h, h4 ▸ h]
      · simp [List.getElem?_eq_none (Nat.le_of_not_lt h), List.getElem?_eq_none (Nat.le_of_not_lt (h4 ▸ h))]
    have h6 : Exprs.Ev M x .empty r es (.ok vs) ↔ Exprs.Ev M x .empty r' es (.ok vs) := by
      refine Exprs.ev_on fun i hi => ?_
      obtain ⟨a, h7, h8⟩ := mem_readsAll.1 hi
      exact hs c h2 a (by simpa [Clause.values, h3] using h7) i h8
    simp only
    rw [← exprs_each (M := M) (x := x) (o := .empty) (f := fun c : Col × Nat => (es[c.2]?).getD (nullOf c.1)), ← h5, h6]
    constructor
    · exact fun h => ⟨_, ⟨vs, rfl, h⟩, rfl⟩
    · rintro ⟨_, ⟨vs, rfl, h⟩, rfl⟩; exact h

theorem values_err (ha : r k.act.id = some (some (.int n))) (hl : ∀ c ∈ cs, ∀ es, c.act = some es → es.length = t.cols.length)
    (hs : ∀ c ∈ cs, ∀ a ∈ c.values, Asn.Same a.reads r r') :
    (∃ e, Exprs.Ev M x .empty r (t.cols.zipIdx.map (valueExpr k cs)) (.error e)) ↔
      (∃ es, written cs n = some es ∧ ∃ e, Exprs.Ev M x .empty r' es (.error e)) ∨
      ∃ c ∈ cs, ∃ a ∈ c.values, ∃ p e, Apart M a p ∧ Expr.Ev M x .empty r' p (.error e) := by
  have h1 : ∀ c e, Expr.Ev M x .empty r (valueExpr k cs c) (.error e) ↔ _ := fun c e => by
    unfold valueExpr
    exact pick_iff (M := M) (x := x) (o := .empty) (ty := c.1.type) (cs := cs) (g := fun es => (es[c.2]?).getD (nullOf c.1)) (d := nullOf c.1) ha quiet_lit
  have hnull : ∀ c e, ¬ Expr.Ev M x .empty r (nullOf c) (.error e) := fun c e h => by cases (is_null c _).1 h
  have hon : ∀ c ∈ cs, ∀ a ∈ c.values, ∀ p, (∀ i ∈ p.reads, i ∈ a.reads) → ∀ res, Expr.Ev M x .empty r p res ↔ Expr.Ev M x .empty r' p res :=
    fun c hc a h p hp res => Expr.ev_on ((hs c hc a h).sub hp)
  simp only [exprs_err, List.mem_map]
  constructor
  · rintro ⟨e, _, ⟨c, h2, rfl⟩, h3⟩
    rcases (h1 c e).1 h3 with h4 | ⟨a, h4, p, e', h5, h6, _⟩
    · cases hw : written cs n with
      | none => rw [hw] at h4; exact absurd h4 (hnull _ _)
      | some es =>
        rw [hw] at h4
        simp only at h4
        cases hi : es[c.2]? with
        | none => rw [hi] at h4; exact absurd h4 (hnull _ _)
        | some a =>
          rw [hi] at h4
          obtain ⟨d, h7, h8⟩ := mem_of_written hw
          have h9 : a ∈ es := List.mem_of_getElem? hi
          exact .inl ⟨es, rfl, e, a, h9, (hon d h7 a (by simpa [Clause.values, h8] using h9) a (fun _ h => h) _).1 h4⟩
    · obtain ⟨w, h7, rfl⟩ := List.mem_map.1 h4
      cases hi : w.2[c.2]? with
      | none => rw [hi] at h5; exact absurd h5 (quiet_lit _)
      | some a =>
        rw [hi] at h5
        obtain ⟨d, h8, h9⟩ := mem_writers h7
        have h10 : a ∈ d.values := by simpa [Clause.values, h9] using List.mem_of_getElem? hi
        exact .inr ⟨d, h8, a, h10, p, e', h5, (hon d h8 a h10 p h5.reads _).1 h6⟩
  · have hidx : ∀ {es : List Expr} {a}, es.length = t.cols.length → a ∈ es → ∃ c ∈ t.cols.zipIdx, es[c.2]? = some a := by
      intro es a h2 h3
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h3
      exact ⟨(t.cols[i]'(h2 ▸ hi), i), List.mem_iff_getElem.2 ⟨i, by simpa using h2 ▸ hi, by simp⟩, List.getElem?_eq_getElem hi⟩
    rintro (⟨es, h2, e, a, h3, h4⟩ | ⟨d, h2, a, h3, p, e, h4, h5⟩)
    · obtain ⟨d, h7, h8⟩ := mem_of_written h2
      obtain ⟨c, h9, h10⟩ := hidx (hl d h7 es h8) h3
      refine ⟨e, _, ⟨c, h9, rfl⟩, (h1 c e).2 (.inl ?_)⟩
      rw [h2]; simp only [h10, Option.getD_some]
      exact (hon d h7 a (by simpa [Clause.values, h8] using h3) a (fun _ h => h) _).2 h4
    · cases h8 : d.act with
      | none => simp [Clause.values, h8] at h3
      | some es =>
        have h3' : a ∈ es := by simpa [Clause.values, h8] using h3
        obtain ⟨c, h9, h10⟩ := hidx (hl d h2 es h8) h3'
        obtain ⟨m, h11⟩ := writers_mem h2 h8
        exact ⟨e, _, ⟨c, h9, rfl⟩, (h1 c e).2 (.inr ⟨a, List.mem_map.2 ⟨_, h11, by simp [h10]⟩, p, e, h4, (hon d h2 a h3 p h4.reads _).2 h5, rfl⟩)⟩

end

end Flowtract.GoogleSql.Tree
