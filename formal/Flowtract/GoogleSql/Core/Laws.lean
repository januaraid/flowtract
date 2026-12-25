import Flowtract.GoogleSql.Core.Rounds

/-!
# Flowtract.GoogleSql.Core.Laws — general laws of the meaning

* `Rel.den_good` — **progress**: a plan without possible errors succeeds. So "no error is
  possible" already gives a successful run.
* `Holds` — what an established verification says about one query, one world and one content
  of the tables; `Rel.holds_iff` — it is the same as: for every choice of the engine no error
  is possible and the computed rows satisfy the statement.
* `Rel.refuted`, `Rel.fails` — a counterexample is one choice; everything else is computed.
-/

namespace Flowtract.GoogleSql.Core

/-- A computed table without a possible error is a success. -/
def Den.Good (d : Den) : Prop := d.errs = [] → d.ok = true

/-- An expression that has a value on every full row on which it has no possible error. -/
def GoodFn (f : CellFn) : Prop := ∀ r : Row, (f r.full).Good

theorem errsOn_nil {fs : List CellFn} {cs : List Cells} :
    errsOn fs cs = [] ↔ ∀ c ∈ cs, ∀ f ∈ fs, (f c).errs = [] := by
  simp only [errsOn, List.flatMap_eq_nil_iff]

namespace Den

theorem rows_reach {d : Den} {r : Row} (h : r ∈ d.rows) : r.full ∈ d.reach := by
  simp only [reach, List.append_assoc, List.mem_append]
  exact .inl (List.mem_map_of_mem h)

@[simp] theorem settle_true (p : Part) (d : Den) : d.settle true p = d := rfl

@[simp] theorem settle_ok (b : Bool) (p : Part) (d : Den) : (d.settle b p).ok = (b && d.ok) := by
  cases b <;> simp [settle]

@[simp] theorem settle_errs (b : Bool) (p : Part) (d : Den) : (d.settle b p).errs = d.errs := by
  cases b <;> rfl

theorem ready_ok {fs : List CellFn} {d : Den} (h : d.ready fs = true) : d.ok = true := by
  simp only [ready, Bool.and_eq_true] at h; exact h.1

/-- Without possible errors every row can be computed. -/
theorem ready_of {fs : List CellFn} {d : Den} (hd : d.Good) (hf : ∀ f ∈ fs, GoodFn f) (h : d.errs = [])
    (he : errsOn fs d.reach = []) : d.ready fs = true := by
  simp only [ready, hd h, Bool.true_and, List.all_eq_true, rowOk]
  exact fun r hr f hm => hf f hm r (errsOn_nil.1 he _ (rows_reach hr) f hm)

theorem filter_good {p : CellFn} {part : Nat → Part} {d : Den} (hd : d.Good) (hp : GoodFn p) :
    (d.filter p part).Good := by
  intro h
  simp only [filter, settle_errs, List.append_eq_nil_iff] at h
  simp [filter, ready_of hd (by simpa using hp) h.1 h.2, hd h.1]

theorem project_good {fs : List CellFn} {part : Nat → Part} {d : Den} (hd : d.Good) (hf : ∀ f ∈ fs, GoodFn f) :
    (d.project fs part).Good := by
  intro h
  simp only [project, settle_errs, List.append_eq_nil_iff] at h
  simp [project, ready_of hd hf h.1 h.2, hd h.1]

theorem join_good {k : JoinKind} {wl wr : Nat} {on : CellFn} {gl gr : Bool} {part : Nat → Part} {j : Bool} {l r : Den} (hl : l.Good) (hr : r.Good)
    (ho : GoodFn on) : (join k wl wr on gl gr part j l r).Good := by
  intro h
  simp only [join, List.append_eq_nil_iff] at h
  simp only [join, hl h.1.1, hr h.1.2, Bool.true_and, List.all_eq_true]
  intro x hx
  refine ho x (errsOn_nil.1 h.2 _ ?_ on (by simp))
  obtain ⟨a, ha, b, hb, rfl⟩ : ∃ a ∈ l.rows, ∃ b ∈ r.rows, a ++ b = x := by
    simpa [pairs, List.mem_flatMap] using hx
  simp only [onCells, pairs, List.mem_append, List.mem_flatMap, List.mem_map]
  exact .inl (.inl ⟨_, rows_reach ha, _, rows_reach hb, by simp [Row.full]⟩)

theorem agg_good {keys : List CellFn} {aggs : AggSpec} {part : Nat → Part} {place : Nat → Nat} {d : Den}
    (hd : d.Good) (hk : ∀ f ∈ keys ++ aggs.args, GoodFn f) (ha : ∀ a ∈ aggs, ∀ i g, (a.2 i g).Good) :
    (agg keys aggs part place d).Good := by
  intro h
  simp only [agg, settle_errs, List.append_eq_nil_iff] at h
  have hr := ready_of hd hk h.1.1.1 h.1.1.2
  simp only [agg, hr, settle_true, hd h.1.1.1, Bool.true_and, List.all_eq_true] at h ⊢
  intro x hx y hy
  have he := List.flatMap_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 h.1.2 x hx) y hy
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨a, hm, rfl⟩ := List.mem_map.1 hy
  exact ha a hm _ _ he

theorem window_good {keys order : List CellFn} {dirs : List Dir} {args : List CellFn}
    {run : Nat → List Row → Nat → EDen} {sh : Nat → Shuffle Row} {sh' : Nat → Shuffle Cells} {part : Nat → Part}
    {place : Nat → Nat} {d : Den} (hd : d.Good) (hk : ∀ f ∈ keys ++ order ++ args, GoodFn f) (hr : ∀ j g i, (run j g i).Good) :
    (window keys order dirs args run sh sh' part place d).Good := by
  intro h
  simp only [window, settle_errs, List.append_eq_nil_iff] at h
  have hr' := ready_of hd (by simpa only [List.append_assoc] using hk) h.1.1.1 h.1.1.2
  simp only [window, hr', settle_true, hd h.1.1.1, Bool.true_and, List.all_eq_true] at h ⊢
  intro x hx
  have he := List.flatMap_eq_nil_iff.1 h.1.2 x hx
  simp only [windowOf, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨z, -, y, -, rfl⟩ := hx
  exact hr _ _ _ he

theorem unnest_good {e : CellFn} {outer gone : Bool} {part : Nat → Part} {d : Den} (hd : d.Good) (he : GoodFn e) :
    (unnest e outer gone part d).Good := by
  intro h
  simp only [unnest, settle_errs, List.append_eq_nil_iff] at h
  simp [unnest, ready_of hd (by simpa using he) h.1 h.2, hd h.1]

theorem union_good {l r : Den} (hl : l.Good) (hr : r.Good) : (union l r).Good := by
  intro h
  simp only [union, List.append_eq_nil_iff] at h
  simp [union, hl h.1, hr h.2]

theorem limit_good {order : List CellFn} {dirs : List Dir} {n : Span} {sh : Shuffle Row} {part : Nat → Part} {d : Den}
    (hd : d.Good) (hf : ∀ f ∈ order, GoodFn f) : (limit order dirs n sh part d).Good := by
  intro h
  simp only [limit, settle_errs, List.append_eq_nil_iff] at h
  simp [limit, ready_of hd hf h.1 h.2, hd h.1]

theorem append_ready {one : Nat → Cells → EDen} {d : Den} (hd : d.Good) (hg : ∀ i (r : Row), (one i r.full).Good)
    (h1 : d.errs = []) (h2 : (d.rows.zipIdx.flatMap fun x => (one x.2 x.1.full).errs) = []) :
    (d.ok && d.rows.zipIdx.all fun x => (one x.2 x.1.full).ok) = true := by
  simp only [hd h1, Bool.true_and, List.all_eq_true]
  exact fun x hx => hg _ _ (List.flatMap_eq_nil_iff.1 h2 x hx)

theorem append_good {one : Nat → Cells → EDen} {more : Nat → Cells → List Cell} {part : Nat → Part}
    {place : Nat → Nat} {d : Den} (hd : d.Good) (hg : ∀ i (r : Row), (one i r.full).Good) :
    (append one more part place d).Good := by
  intro h
  simp only [append, settle_errs, List.append_eq_nil_iff] at h
  show (settle _ _ _).ok = true
  rw [settle_ok]
  exact Bool.and_eq_true_iff.2 ⟨append_ready hd hg h.1.1 h.1.2, hd h.1.1⟩

theorem subVal_good {k : SubKind} {s : Den} (h : s.Good) : (subVal k s).Good := by
  unfold subVal EDen.Good
  cases hs : s.ok
  · intro he; simp only [Bool.not_false, ↓reduceIte] at he; exact absurd (h he) (by simp [hs])
  · cases k
    · exact fun _ => rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · exact fun _ => rfl
      · exact fun _ => rfl
      · intro he; simp at he

theorem fullRow_full : ∀ r : Row, fullRow? r.full = some r
  | [] => rfl
  | v :: r => by simp [Row.full, fullRow?] at *; exact fullRow_full r

/-- A complete row gives a complete argument. -/
@[simp] theorem argRow_full (is : List Nat) (r : Row) : argRow? is r.full = some (argRow is r) := by
  unfold argRow?
  rw [← fullRow_full (argRow is r)]
  congr 1
  simp only [argRow, Row.full, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Function.comp_apply]
  cases r[i]? <;> rfl

end Den

theorem sizeDen_good (k : SizeKind) (n : Nat) : (sizeDen k n).Good := by
  unfold sizeDen EDen.Good
  by_cases h : InInt64 n <;> simp [h, EDen.pure]

theorem sumMap_le {vs : List Value} : negSum vs ≤ sumInt vs ∧ sumInt vs ≤ posSum vs := by
  induction vs with
  | nil => simp [negSum, sumInt, posSum]
  | cons v vs ih => simp only [negSum, sumInt, posSum, List.map_cons, List.sum_cons] at ih ⊢; omega

theorem sumDen_good (vs : List Value) : (sumDen vs).Good := by
  unfold sumDen EDen.Good
  simp only
  split
  · simp
  · split
    · exact fun _ => rfl
    · show (if InInt64 _ ∧ InInt64 _ then [] else [Err.overflow]) = [] → decide _ = true
      split
      · rename_i h
        have := sumMap_le (vs := nonNull vs)
        intro _
        refine decide_eq_true (?_ : InInt64 _)
        simp only [InInt64, int64Min, int64Max] at h ⊢
        omega
      · simp

theorem oneValue_good (o : Except Err Table) : (oneValue o).Good := by
  unfold oneValue
  split
  · exact fun _ => rfl
  · exact fun h => by simp at h
  · exact fun h => by simp at h

theorem AggFn.run_good (w : World) (s : Site) (ord : Shuffle Row) (rows : List Row) (a : AggFn) :
    (a.run w s ord rows).Good := by
  induction a generalizing ord rows
  case of m a ih =>
    simp only [AggFn.run]
    split
    · exact fun h => by simp at h
    · exact fun h => ih _ _ (List.append_eq_nil_iff.1 h).1
  case lib f => exact f.ok.good _ _
  case arrayAgg | arrayAggBy =>
    simp only [AggFn.run]
    split
    · exact fun _ => rfl
    · split
      · exact fun _ => rfl
      · exact fun h => by simp at h
  all_goals first
    | exact sizeDen_good _ _
    | exact sumDen_good _
    | exact oneValue_good _
    | exact fun _ => rfl

theorem WinFn.run_good (w : World) (s : Site) (ord : Shuffle Row) (rows : List Row) (i : Nat) (f : WinFn) :
    (f.run w s ord rows i).Good := by
  cases f with
  | rowNumber => exact sizeDen_good _ _
  | sumRows => exact sumDen_good _
  | whole a => exact a.run_good w s _ rows
  | lag => exact fun _ => rfl
  | lead => exact fun _ => rfl
  | frame a => exact a.run_good w s _ _
  | pos f => exact f.run_good _ _
  | ext f consts =>
    show EDen.Good (match w.ext s f ⟨consts, rows⟩ with
      | .ok t => match t[i]? with
        | some [v] => .pure v
        | _ => ⟨none, false, [.typeMismatch]⟩
      | .error _ => ⟨none, false, [.external]⟩)
    split
    · split
      · exact fun _ => rfl
      · exact fun h => by simp at h
    · exact fun h => by simp at h

theorem exprsOf_good (env : Env) (o : Row) (es : List Expr) : ∀ f ∈ exprsOf env o.full es, GoodFn f := by
  intro f hf
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hf
  exact fun r => e.eval_good env o r

/-- **Progress**: a plan without possible errors succeeds.

**起こりうるエラーの無い実行計画の評価は、成功する。** -/
theorem Rel.den_good (w : World) (db : Database) : ∀ (q : Rel) (ch : Choice) (s : Site) (o : Row),
    (q.den w db ch s o.full).Good
  | .scan n, _, _, _ => by
    unfold Rel.den
    cases db n with
    | some t => exact fun _ => rfl
    | none => exact fun h => by simp at h
  | .values _ _, _, _, _ => fun _ => rfl
  | .filter p q, ch, s, o => Den.filter_good (q.den_good w db _ _ o) (p.eval_good w.env o)
  | .project es q, ch, s, o => Den.project_good (q.den_good w db _ _ o) (exprsOf_good w.env o es)
  | .join k wl wr on l r, ch, s, o =>
    Den.join_good (l.den_good w db _ _ o) (r.den_good w db _ _ o) (on.eval_good w.env o)
  | .agg keys aggs q, ch, s, o => by
    refine Den.agg_good (q.den_good w db _ _ o) (fun f hf => ?_) fun a ha i g => ?_
    · rcases List.mem_append.1 hf with hf | hf
      · exact exprsOf_good w.env o keys f hf
      · obtain ⟨a, ha, hf⟩ := List.mem_flatMap.1 hf
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
        exact exprsOf_good w.env o _ f hf
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      exact AggFn.run_good _ _ _ _ _
  | .window part order f args q, ch, s, o => by
    refine Den.window_good (q.den_good w db _ _ o) (fun g hg => ?_) fun j g i => WinFn.run_good _ _ _ _ _ _
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg <;> exact exprsOf_good w.env o _ g hg
  | .unnest e _ q, ch, s, o => Den.unnest_good (q.den_good w db _ _ o) (e.eval_good w.env o)
  | .union l r, ch, s, o => Den.union_good (l.den_good w db _ _ o) (r.den_good w db _ _ o)
  | .distinct q, ch, s, o => q.den_good w db _ _ o
  | .limit order n q, ch, s, o => Den.limit_good (q.den_good w db _ _ o) (exprsOf_good w.env o _)
  | .apply k n sub q, ch, s, o => by
    intro h
    unfold Rel.den Den.apply at h ⊢
    simp only [List.append_eq_nil_iff] at h
    exact Den.append_good (q.den_good w db _ _ o) (fun i r => Den.subVal_good (sub.den_good w db _ _ r)) h.1
  | .call f consts args q, ch, s, o => by
    intro h
    unfold Rel.den Den.call at h ⊢
    simp only [List.append_eq_nil_iff] at h
    have hd := q.den_good w db (ch.kid 0) (s.at 0) o
    have h1 := h.1
    simp only [Den.append, Den.settle_errs, List.append_eq_nil_iff] at h1
    have hr := Den.ready_of hd (exprsOf_good w.env o args) h1.1.1 h.2
    simp only [Den.ready, Bool.and_eq_true, List.all_eq_true] at hr
    have hfull : ∀ r ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows,
        fullRow? (cellsOf (exprsOf w.env o.full args) r.full) = some (rowOf (exprsOf w.env o.full args) r) := by
      intro r hm
      rw [← Den.fullRow_full (rowOf _ r)]
      congr 1
      simp only [cellsOf, rowOf, Row.full, List.map_map]
      refine List.map_congr_left fun f hf => ?_
      simp [EDen.cell, show (f (List.map some r)).ok = true from List.all_eq_true.1 (hr.2 r hm) f hf]
    have hall : ((q.den w db (ch.kid 0) (s.at 0) o.full).ok &&
        (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx.all fun x =>
          (match fullRow? (cellsOf (exprsOf w.env o.full args) x.1.full) with
            | some r => oneValue (extRun w f consts s x.2 [r])
            | none => .absent).ok) = true := by
      simp only [hr.1, Bool.true_and, List.all_eq_true]
      intro x hx
      have hx' := List.flatMap_eq_nil_iff.1 h1.1.2 x hx
      simp only [hfull x.1 (List.fst_mem_of_mem_zipIdx hx)] at hx' ⊢
      exact oneValue_good _ hx'
    show (Den.settle _ _ _).ok = true
    rw [Den.settle_ok]
    exact Bool.and_eq_true_iff.2 ⟨hall, hr.1⟩
  | .rowwise f consts is n q, ch, s, o => by
    intro h
    unfold Rel.den Den.rowwise at h ⊢
    simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
    simp only [q.den_good w db _ _ o h.1.1, Bool.true_and, List.all_eq_true]
    intro x hx
    simp [h.1.2 x hx]
  | .table f consts q, ch, s, o => by
    intro h
    unfold Rel.den Den.table at h ⊢
    simp only [List.append_eq_nil_iff] at h
    have hq := q.den_good w db _ _ o h.1.1
    simp only [hq, ↓reduceIte, Bool.true_and] at h ⊢
    simp [h.1.2]
  | .recur d b st, ch, s, o => Den.recur_good (b.den_good w db _ _ o) fun _ _ => st.den_good w _ _ _ o

/-! ## From the computed rows to every permitted outcome -/

/-- **What an established verification says** about one world and one content of the tables: a
successful run exists, no run fails, every permitted result satisfies the statement.

意味: 1 つの世界と、テーブルの 1 つの内容について、検証が成立したときに言えること。成功する実行があり、失敗する
実行は無く、許されるどの結果も `post` を満たす。 -/
structure Holds (w : World) (q : Rel) (db : Database) (post : Table → Prop) (node : String := "") : Prop where
  succeeds : ∃ t, q.Sem w db node (.success t)
  noFailure : ¬ q.Sem w db node .failure
  post : ∀ t, q.Sem w db node (.success t) → post t

/-- A statement that does not depend on the order of the rows. -/
def BagInvariant (post : Table → Prop) : Prop := ∀ s t : Table, s.Perm t → post s → post t

/-- **How a requirement is proved, without a loss**: for every choice of the engine no error
is possible and the computed rows satisfy the statement.

**検証の成立は、エンジンのどの選択に対しても、起こりうるエラーが無く、計算した行が要求を満たすことと同じ
である。** -/
theorem Rel.holds_iff {w : World} {q : Rel} {db : Database} {post : Table → Prop} {node : String}
    (hbag : BagInvariant post) :
    Holds w q db post node ↔ ∀ ch, (q.run w db ch node).errs = [] ∧ post (q.run w db ch node).rows := by
  constructor
  · intro h ch
    have he : (q.run w db ch node).errs = [] := Classical.byContradiction fun he => h.noFailure ⟨ch, he⟩
    exact ⟨he, h.post _ ⟨ch, (q.push []).den_good w db ch _ [] he, .refl _⟩⟩
  · intro h
    refine ⟨⟨_, .plain, (q.push []).den_good w db _ _ [] (h _).1, .refl _⟩, ?_, ?_⟩
    · rintro ⟨ch, hc⟩; exact hc (h ch).1
    · rintro t ⟨ch, -, hp⟩; exact hbag _ _ hp (h ch).2

/-- A counterexample to a statement: one choice, and the rows it gives. -/
theorem Rel.refuted {w : World} {q : Rel} {db : Database} {post : Table → Prop} {node : String} (ch : Choice)
    (hok : (q.run w db ch node).ok = true) (hn : ¬ post (q.run w db ch node).rows) : ¬ Holds w q db post node :=
  fun h => hn (h.post _ ⟨ch, hok, .refl _⟩)

/-- A counterexample to normal execution: one choice with a possible error. -/
theorem Rel.fails {w : World} {q : Rel} {db : Database} {post : Table → Prop} {node : String} (ch : Choice)
    (he : (q.run w db ch node).errs ≠ []) : ¬ Holds w q db post node :=
  fun h => h.noFailure ⟨ch, he⟩

end Flowtract.GoogleSql.Core
