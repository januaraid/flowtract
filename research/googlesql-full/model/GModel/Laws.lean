import GModel.Rel

/-!
# General laws

* `Rel.den_sound` — **progress**: a query without possible errors succeeds.
* `Rel.verified` — how a requirement is proved: no possible error, and the statement for the
  computed rows, for every choice of the engine. From this follow all three parts of an
  established verification: no failing run, a successful run exists, and every permitted
  result satisfies the statement.
* `Rel.det_unique` — a plan without order-dependent operators has the same denotation for
  every choice, so its result is unique up to the order of rows.
-/

namespace GModel

theorem errsOn_nil {f : RowFn} {rows : List Row} : errsOn f rows = [] ↔ ∀ r ∈ rows, (f r).errs = [] :=
  List.flatMap_eq_nil_iff

theorem errsOnAll_nil {fs : List RowFn} {rows : List Row} :
    errsOnAll fs rows = [] ↔ ∀ f ∈ fs, ∀ r ∈ rows, (f r).errs = [] := by
  simp only [errsOnAll, List.flatMap_eq_nil_iff, errsOn_nil]

theorem condErrs_nil {f : RowFn} {rows : List Row} (h : condErrs f rows = []) {r : Row} (hr : r ∈ rows)
    (hg : (f r).Good) : condOk f r = true := by
  have := List.flatMap_eq_nil_iff.1 h r hr
  simp only [List.append_eq_nil_iff] at this
  have hok := hg this.1
  have h2 := this.2
  simp only [hok, Bool.true_and] at h2
  cases hb : (f r).val.isBoolish
  · simp [hb] at h2
  · simp [condOk, hok, hb]

/-! ## AND and OR with any number of operands

`a AND b AND c` reaches the conversion as one call with three operands. Nesting the binary
connective gives it a meaning that does not depend on the nesting. -/

/-- The value is NULL where there is no success (every `Expr.den` of a condition is so). -/
def EDen.Norm (d : EDen) : Prop := d.ok = false → d.val = .null

theorem EDen.conn_assoc (abs : Bool) {a b c : EDen} (ha : a.val.isBoolish = true)
    (hb : b.val.isBoolish = true) (hc : c.val.isBoolish = true) (na : a.Norm) (nb : b.Norm) (nc : c.Norm) :
    EDen.conn abs (EDen.conn abs a b) c = EDen.conn abs a (EDen.conn abs b c) := by
  have four : ∀ d : EDen, d.val.isBoolish = true → d.Norm → ∃ v ok, d = ⟨v, ok, d.errs⟩ ∧
      ((v = .null ∧ ok = false) ∨ (v = .null ∧ ok = true) ∨ (v = .bool abs ∧ ok = true) ∨
        (v = .bool !abs ∧ ok = true)) := by
    rintro ⟨v, ok, e⟩ hv hn
    refine ⟨v, ok, rfl, ?_⟩
    cases ok
    · exact .inl ⟨hn rfl, rfl⟩
    · cases v <;> simp [Val.isBoolish] at hv ⊢
      rename_i x; cases x <;> cases abs <;> simp
  obtain ⟨av, ao, ea, ka⟩ := four a ha na
  obtain ⟨bv, bo, eb, kb⟩ := four b hb nb
  obtain ⟨cv, co, ec, kc⟩ := four c hc nc
  rw [ea, eb, ec]
  rcases ka with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases kb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases kc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    cases abs <;> simp [EDen.conn, Val.isBoolish]

def GoodFn (f : RowFn) : Prop := ∀ r, (f r).Good

theorem allOk_of {fs : List RowFn} {rows : List Row} (h : errsOnAll fs rows = [])
    (hg : ∀ f ∈ fs, GoodFn f) {r : Row} (hr : r ∈ rows) : allOk fs r = true :=
  List.all_eq_true.2 fun f hf => hg f hf r (errsOnAll_nil.1 h f hf r hr)

/-- What every operator keeps: without possible errors there is a result, and its rows are
among the rows that may be evaluated above. -/
structure Den.Sound (d : Den) : Prop where
  ok : d.errs = [] → d.ok = true
  sub : d.errs = [] → ∀ r ∈ d.rows, r ∈ d.reach

theorem sumDen_good (vs : List Val) : (sumDen vs).Good := by
  intro h
  unfold sumDen at h ⊢
  simp only at h ⊢
  split
  · rename_i hc; simp [hc] at h
  · rename_i hc
    split
    · rfl
    · rename_i hn
      split
      · rfl
      · rename_i hs; simp [hc, hn, hs] at h

namespace Den

theorem filter_sound {p : RowFn} {d : Den} (hd : d.Sound) (hp : GoodFn p) : (filter p d).Sound where
  ok h := by
    simp only [filter, List.append_eq_nil_iff] at h
    simp only [filter, Bool.and_eq_true, List.all_eq_true]
    exact ⟨hd.ok h.1, fun r hr => condErrs_nil h.2 (hd.sub h.1 r hr) (hp r)⟩
  sub h r hr := by
    simp only [filter, List.append_eq_nil_iff] at h
    exact hd.sub h.1 r (List.mem_filter.1 hr).1

theorem project_sound {fs : List RowFn} {d : Den} (hd : d.Sound) (hg : ∀ f ∈ fs, GoodFn f) :
    (project fs d).Sound where
  ok h := by
    simp only [project, List.append_eq_nil_iff] at h
    simp only [project, Bool.and_eq_true, List.all_eq_true]
    exact ⟨hd.ok h.1, fun r hr => allOk_of h.2 hg (hd.sub h.1 r hr)⟩
  sub h r hr := by
    simp only [project, List.append_eq_nil_iff] at h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
    have := hd.sub h.1 a ha
    exact List.mem_map.2 ⟨a, List.mem_filter.2 ⟨this, allOk_of h.2 hg this⟩, rfl⟩

theorem mem_pairs {xs ys : List Row} {r : Row} : r ∈ pairs xs ys ↔ ∃ a ∈ xs, ∃ b ∈ ys, a ++ b = r := by
  simp [pairs, List.mem_flatMap, List.mem_map]

theorem join_sound {k : JoinKind} {wl wr : Nat} {on : RowFn} {l r : Den} (hl : l.Sound) (hr : r.Sound)
    (hg : GoodFn on) : (join k wl wr on l r).Sound where
  ok h := by
    simp only [join, List.append_eq_nil_iff] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [join, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨hl.ok h1, hr.ok h2⟩, fun x hx => condErrs_nil h3 ?_ (hg x)⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_pairs.1 hx
    exact mem_pairs.2 ⟨a, hl.sub h1 a ha, b, hr.sub h2 b hb, rfl⟩
  sub h x hx := by
    simp only [join, List.append_eq_nil_iff] at h
    obtain ⟨⟨h1, h2⟩, -⟩ := h
    simp only [join, List.mem_append, List.mem_flatMap] at hx ⊢
    rcases hx with ⟨a, ha, hx⟩ | hx
    · unfold leftRows at hx
      split at hx
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        cases List.mem_singleton.1 hx
        exact Or.inr (Or.inl (by rw [hc.2]; exact List.mem_map.2 ⟨a, hl.sub h1 a ha, rfl⟩))
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        exact Or.inl (mem_pairs.2 ⟨a, hl.sub h1 a ha, b, hr.sub h2 b (List.mem_filter.1 hb).1, rfl⟩)
    · split at hx
      · rename_i hc
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        exact Or.inr (Or.inr (by
          rw [ite_eq_left hc]; exact List.mem_map.2 ⟨b, hr.sub h2 b (List.mem_filter.1 hb).1, rfl⟩))
      · simp at hx

theorem agg_sound {keys args : List RowFn} {aggs : List (Nat → List Row → EDen)} {d : Den} (hd : d.Sound)
    (hk : ∀ f ∈ keys ++ args, GoodFn f) (ha : ∀ a ∈ aggs, ∀ i g, (a i g).Good) :
    (agg keys args aggs d).Sound where
  ok h := by
    simp only [agg, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
    simp only [agg, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨hd.ok h.1.1, fun r hr => allOk_of h.1.2 hk (hd.sub h.1.1 r hr)⟩, fun x hx y hy => ?_⟩
    have he := h.2 x hx y hy
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, haa, rfl⟩ := List.mem_map.1 hy
    exact ha a haa _ _ he
  sub _ r hr := hr

theorem window_sound {part order : List RowFn} {dirs : List Dir} {args : List RowFn}
    {sh : List Row → List Row} {f : List Row → Nat → EDen} {d : Den} (hd : d.Sound)
    (hk : ∀ g ∈ part ++ order ++ args, GoodFn g) (hf : ∀ s i, (f s i).Good) :
    (window part order dirs args sh f d).Sound where
  ok h := by
    simp only [window, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
    simp only [window, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨hd.ok h.1.1, fun r hr => allOk_of h.1.2 hk (hd.sub h.1.1 r hr)⟩, fun x hx => ?_⟩
    have he := h.2 x hx
    obtain ⟨s, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact hf _ _ he
  sub _ r hr := hr

theorem unnest_sound {e : RowFn} {outer : Bool} {d : Den} (hd : d.Sound) (hg : GoodFn e) :
    (unnest e outer d).Sound where
  ok h := by
    simp only [unnest, List.append_eq_nil_iff] at h
    simp only [unnest, Bool.and_eq_true, List.all_eq_true]
    exact ⟨hd.ok h.1, fun r hr => hg r (errsOn_nil.1 h.2 r (hd.sub h.1 r hr))⟩
  sub h r hr := by
    simp only [unnest, List.append_eq_nil_iff] at h
    obtain ⟨a, ha, hr⟩ := List.mem_flatMap.1 hr
    exact List.mem_flatMap.2 ⟨a, hd.sub h.1 a ha, hr⟩

theorem union_sound {l r : Den} (hl : l.Sound) (hr : r.Sound) : (union l r).Sound where
  ok h := by
    simp only [union, List.append_eq_nil_iff] at h
    simp [union, hl.ok h.1, hr.ok h.2]
  sub h x hx := by
    simp only [union, List.append_eq_nil_iff] at h
    simp only [union, List.mem_append] at hx ⊢
    exact hx.imp (hl.sub h.1 x) (hr.sub h.2 x)

theorem distinct_sound {d : Den} (hd : d.Sound) : (distinct d).Sound where
  ok h := hd.ok h
  sub h r hr := hd.sub h r (List.mem_eraseDups.1 hr)

theorem limit_sound {order : List RowFn} {dirs : List Dir} {n : Nat} {sh : List Row → List Row} {d : Den}
    (hs : ∀ l, (sh l).Perm l) (hd : d.Sound) (hg : ∀ f ∈ order, GoodFn f) :
    (limit order dirs n sh d).Sound where
  ok h := by
    simp only [limit, List.append_eq_nil_iff] at h
    simp only [limit, Bool.and_eq_true, List.all_eq_true]
    exact ⟨hd.ok h.1, fun r hr => allOk_of h.2 hg (hd.sub h.1 r hr)⟩
  sub h r hr := by
    simp only [limit, List.append_eq_nil_iff] at h
    exact hd.sub h.1 r ((hs _).mem_iff.1 ((sortBy_perm _ _).mem_iff.1 (List.mem_of_mem_take hr)))

theorem applyWith_sound {one : Nat → Row → EDen} {d : Den} (hd : d.Sound) (hg : ∀ i r, (one i r).Good) :
    (applyWith one d).Sound where
  ok h := by
    simp only [applyWith, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
    simp only [applyWith, Bool.and_eq_true, List.all_eq_true]
    exact ⟨hd.ok h.1, fun x hx => hg _ _ (h.2 x (List.mem_append_left _ hx))⟩
  sub h r hr := by
    simp only [applyWith, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    have := List.mem_append_left d.reach.zipIdx hx
    exact List.mem_map.2 ⟨x, List.mem_filter.2 ⟨this, hg _ _ (h.2 x this)⟩, rfl⟩

theorem subVal_good {k : SubKind} {s : Den} (h : s.Sound) : (subVal k s).Good := by
  intro he
  cases k with
  | «exists» => exact h.ok he
  | scalar =>
    unfold subVal at he ⊢
    simp only at he ⊢
    split at he
    · exact h.ok he
    · exact h.ok he
    · simp at he

theorem ifNeeded_good {n e : EDen} (h : e.Good) : (ifNeeded n e).Good := by
  unfold ifNeeded
  split
  · exact h
  · exact fun _ => rfl

end Den

theorem Agg.den_good (w : World) (ch : Choice) (p : List Nat) (out : Row) (g : List Row) (a : Agg) :
    (a.den w ch p out g).Good := by
  cases a <;> first | exact fun _ => rfl | exact sumDen_good _

theorem WinFn.den_good (f : WinFn) (ev : Expr → RowFn) (s : List Row) (i : Nat) : (f.den ev s i).Good := by
  cases f <;> first | exact fun _ => rfl | exact sumDen_good _

theorem mapFn_good (w : World) (out : Row) {α : Type} (f : α → Expr) (es : List α) :
    ∀ g ∈ es.map (fun e r => (f e).den w (out ++ r)), GoodFn g := by
  intro g hg
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hg
  exact fun r => (f e).den_good w _

/-- **Progress for relations.** -/
theorem Rel.den_sound (w : World) (ch : Choice) (db : Database) :
    ∀ (q : Rel) (p : List Nat) (out : Row), (q.den w ch db p out).Sound
  | .table n, p, out => by
    unfold Rel.den
    cases db n with
    | some t => exact { ok := fun _ => rfl, sub := fun _ _ h => h }
    | none => exact { ok := fun h => by simp at h, sub := fun _ _ h => by simp at h }
  | .values rows, _, _ => { ok := fun _ => rfl, sub := fun _ _ h => h }
  | .filter e q, p, out => Den.filter_sound (q.den_sound w ch db _ _) fun r => e.den_good w _
  | .project es q, p, out => Den.project_sound (q.den_sound w ch db _ _) (mapFn_good w out (·) es)
  | .join k wl wr on l r, p, out =>
    Den.join_sound (l.den_sound w ch db _ _) (r.den_sound w ch db _ _) fun r => on.den_good w _
  | .agg keys aggs q, p, out => by
    refine Den.agg_sound (q.den_sound w ch db _ _) (fun f hf => ?_) fun a ha i g => ?_
    · rcases List.mem_append.1 hf with hf | hf
      · exact mapFn_good w out (·) keys f hf
      · exact mapFn_good w out (·) _ f hf
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      exact Agg.den_good _ _ _ _ _ _
  | .window part order f q, p, out => by
    refine Den.window_sound (q.den_sound w ch db _ _) (fun g hg => ?_) fun s i => WinFn.den_good _ _ _ _
    rcases List.mem_append.1 hg with hg | hg
    · rcases List.mem_append.1 hg with hg | hg
      · exact mapFn_good w out (·) part g hg
      · exact mapFn_good w out (·.1) order g hg
    · exact mapFn_good w out (·) _ g hg
  | .unnest e _ q, p, out => Den.unnest_sound (q.den_sound w ch db _ _) fun r => e.den_good w _
  | .union l r, p, out => Den.union_sound (l.den_sound w ch db _ _) (r.den_sound w ch db _ _)
  | .distinct q, p, out => Den.distinct_sound (q.den_sound w ch db _ _)
  | .limit order n q, p, out =>
    Den.limit_sound (ch.perm _) (q.den_sound w ch db _ _) (mapFn_good w out (·.1) order)
  | .apply k need sub q, p, out => by
    unfold Rel.den
    exact Den.applyWith_sound (q.den_sound w ch db _ _) fun i r => Den.ifNeeded_good (Den.subVal_good (sub.den_sound w ch db _ _))
  | .volatile q, p, out => by
    unfold Rel.den
    exact Den.applyWith_sound (q.den_sound w ch db _ _) fun _ _ _ => rfl

/-! ## From the computed rows to every permitted outcome -/

/-- What an established verification says about one input. -/
def Verified (w : World) (q : Rel) (db : Database) (post : Table → Prop) : Prop :=
  (∃ t, q.Sem w db (.success t)) ∧ ¬ q.Sem w db .failure ∧ ∀ t, q.Sem w db (.success t) → post t

theorem Rel.verified {w : World} {q : Rel} {db : Database} {post : Table → Prop}
    (hbag : ∀ s t : Table, s.Perm t → post s → post t)
    (h : ∀ ch, (q.run w ch db).errs = [] ∧ post (q.run w ch db).rows) : Verified w q db post := by
  refine ⟨⟨_, Choice.id, (q.den_sound w _ db _ _).ok (h _).1, .refl _⟩, ?_, ?_⟩
  · rintro ⟨ch, hc⟩; exact hc (h ch).1
  · rintro t ⟨ch, -, hp⟩; exact hbag _ _ hp (h ch).2

/-- Conversely an established verification gives both facts: nothing is lost by proving them. -/
theorem Rel.verified_iff {w : World} {q : Rel} {db : Database} {post : Table → Prop}
    (hbag : ∀ s t : Table, s.Perm t → post s → post t) :
    Verified w q db post ↔ ∀ ch, (q.run w ch db).errs = [] ∧ post (q.run w ch db).rows := by
  refine ⟨fun h ch => ?_, Rel.verified hbag⟩
  have he : (q.run w ch db).errs = [] := by
    cases hn : (q.run w ch db).errs with
    | nil => rfl
    | cons a l => exact absurd ⟨ch, by rw [hn]; exact List.cons_ne_nil _ _⟩ h.2.1
  exact ⟨he, h.2.2 _ ⟨ch, (q.den_sound w ch db _ _).ok he, .refl _⟩⟩

/-- A counterexample to a statement: one choice and the rows it gives. Everything but the
statement itself is computed. -/
theorem Rel.refuted {w : World} {q : Rel} {db : Database} {post : Table → Prop} (ch : Choice)
    (hok : (q.run w ch db).ok = true) (hn : ¬ post (q.run w ch db).rows) : ¬ Verified w q db post :=
  fun h => hn (h.2.2 _ ⟨ch, hok, .refl _⟩)

/-- A counterexample to normal execution. -/
theorem Rel.fails {w : World} {q : Rel} {db : Database} {post : Table → Prop} (ch : Choice)
    (he : (q.run w ch db).errs ≠ []) : ¬ Verified w q db post :=
  fun h => h.2.1 ⟨ch, he⟩

/-! ## Plans without choices -/

def Agg.det : Agg → Bool
  | .anyValue _ | .arrayAgg _ => false
  | _ => true

/-- No operator depends on an order or on a volatile function. (Conservative: a window with
order keys that are unique in the data is not recognised.) -/
def Rel.det : Rel → Bool
  | .table _ | .values _ => true
  | .filter _ q | .project _ q | .unnest _ _ q | .distinct q => q.det
  | .join _ _ _ _ l r | .union l r => l.det && r.det
  | .agg _ aggs q => aggs.all Agg.det && q.det
  | .apply _ _ sub q => sub.det && q.det
  | .window .. | .limit .. | .volatile _ => false

theorem Agg.det_eq {w : World} {ch ch' : Choice} {p p' : List Nat} {out : Row} {g : List Row} {a : Agg}
    (h : a.det = true) : a.den w ch p out g = a.den w ch' p' out g := by
  cases a <;> first | rfl | cases h

theorem Rel.det_den {w : World} {ch ch' : Choice} {db : Database} : ∀ (q : Rel), q.det = true →
    ∀ (p p' : List Nat) (out : Row), q.den w ch db p out = q.den w ch' db p' out
  | .table _, _, _, _, _ => rfl
  | .values _, _, _, _, _ => rfl
  | .filter e q, h, p, p', out => by simp only [Rel.den, det_den (ch' := ch') q h (0 :: p) (0 :: p') out]
  | .project es q, h, p, p', out => by simp only [Rel.den, det_den (ch' := ch') q h (0 :: p) (0 :: p') out]
  | .unnest e o q, h, p, p', out => by simp only [Rel.den, det_den (ch' := ch') q h (0 :: p) (0 :: p') out]
  | .distinct q, h, p, p', out => by simp only [Rel.den, det_den (ch' := ch') q h (0 :: p) (0 :: p') out]
  | .join k wl wr on l r, h, p, p', out => by
    simp only [Rel.det, Bool.and_eq_true] at h
    simp only [Rel.den, det_den (ch' := ch') l h.1 (0 :: p) (0 :: p') out, det_den (ch' := ch') r h.2 (1 :: p) (1 :: p') out]
  | .union l r, h, p, p', out => by
    simp only [Rel.det, Bool.and_eq_true] at h
    simp only [Rel.den, det_den (ch' := ch') l h.1 (0 :: p) (0 :: p') out, det_den (ch' := ch') r h.2 (1 :: p) (1 :: p') out]
  | .agg keys aggs q, h, p, p', out => by
    simp only [Rel.det, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Rel.den, det_den (ch' := ch') q h.2 (0 :: p) (0 :: p') out]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    funext i g
    exact Agg.det_eq (h.1 _ (List.fst_mem_of_mem_zipIdx hx))
  | .apply k need sub q, h, p, p', out => by
    simp only [Rel.det, Bool.and_eq_true] at h
    simp only [Rel.den, det_den (ch' := ch') q h.2 (0 :: p) (0 :: p') out]
    congr 1
    funext i r
    exact det_den sub h.1 _ _ _

/-- **A plan without choices has one result**, up to the order of rows. -/
theorem Rel.det_unique {w : World} {q : Rel} {db : Database} (h : q.det = true) {s t : Table}
    (hs : q.Sem w db (.success s)) (ht : q.Sem w db (.success t)) : s.Perm t := by
  obtain ⟨c, -, hs⟩ := hs
  obtain ⟨c', -, ht⟩ := ht
  rw [Rel.run, Rel.det_den (ch' := c') q h _ [] _] at hs
  exact hs.symm.trans ht

/-! ## A query inside a query -/

/-- The choices seen from the place `p` of a plan. -/
def Choice.at (ch : Choice) (p : List Nat) : Choice :=
  ⟨fun q => ch.order (q ++ p), fun q => ch.perm (q ++ p), fun q => ch.fresh (q ++ p)⟩

theorem Agg.den_at (w : World) (ch : Choice) (p q : List Nat) (out : Row) (g : List Row) (a : Agg) :
    a.den w ch (q ++ p) out g = a.den w (ch.at p) q out g := by
  cases a <;> rfl

/-- **Compositionality**: inside a plan a query has a meaning it also has alone. What is
proved about a query for every choice holds wherever it stands. -/
theorem Rel.den_at (w : World) (ch : Choice) (db : Database) (p : List Nat) : ∀ (q : Rel) (r : List Nat) (out : Row),
    q.den w ch db (r ++ p) out = q.den w (ch.at p) db r out
  | .table _, _, _ => rfl
  | .values _, _, _ => rfl
  | .filter e q, r, out => by simp only [Rel.den, ← List.cons_append, den_at w ch db p q]
  | .project es q, r, out => by simp only [Rel.den, ← List.cons_append, den_at w ch db p q]
  | .unnest e o q, r, out => by simp only [Rel.den, ← List.cons_append, den_at w ch db p q]
  | .distinct q, r, out => by simp only [Rel.den, ← List.cons_append, den_at w ch db p q]
  | .join k wl wr on a b, r, out => by simp only [Rel.den, ← List.cons_append, den_at w ch db p a, den_at w ch db p b]
  | .union a b, r, out => by simp only [Rel.den, ← List.cons_append, den_at w ch db p a, den_at w ch db p b]
  | .agg keys aggs q, r, out => by
    simp only [Rel.den, ← List.cons_append, den_at w ch db p q, Agg.den_at]
  | .window part order f q, r, out => by
    simp only [Rel.den, ← List.cons_append, den_at w ch db p q]; rfl
  | .limit order n q, r, out => by
    simp only [Rel.den, ← List.cons_append, den_at w ch db p q]; rfl
  | .apply k need sub q, r, out => by
    simp only [Rel.den, ← List.cons_append, den_at w ch db p q, den_at w ch db p sub]
  | .volatile q, r, out => by
    simp only [Rel.den, ← List.cons_append, den_at w ch db p q]; rfl

end GModel
