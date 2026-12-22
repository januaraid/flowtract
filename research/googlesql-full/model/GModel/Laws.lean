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
connective gives it a meaning that does not depend on the nesting. This holds for the
definitions of this model and not for the present one of `formal/` (`Bridge.Nary`). -/

/-- The value is NULL where there is no success (every `Expr.den` of a condition is so). -/
def EDen.Norm (d : EDen) : Prop := d.ok = false → d.val = .null

theorem EDen.call_norm (f : List Val → Except Err Val) (as : List EDen) : (EDen.call f as).Norm := by
  unfold EDen.call EDen.ofRes EDen.Norm
  repeat' split
  all_goals simp

theorem EDen.conn_norm (abs : Bool) (a b : EDen) : (EDen.conn abs a b).Norm := by
  intro h
  unfold EDen.conn at h ⊢
  dsimp only at h ⊢
  exact ite_eq_right (by rw [h]; exact Bool.false_ne_true)

/-- `Norm` holds for every expression: it is no premise of a use of `conn_assoc`. -/
theorem Expr.den_norm (w : World) (r : Row) : (e : Expr) → (e.den w r).Norm
  | .col i => by
    unfold Expr.den; split
    · intro h; cases h
    · exact fun _ => rfl
  | .lit _ => fun h => nomatch h
  | .call f as => by unfold Expr.den; exact EDen.call_norm _ _
  | .safe f as => by unfold Expr.den EDen.safeCall; exact EDen.call_norm _ _
  | .and a b => by unfold Expr.den; exact EDen.conn_norm _ _ _
  | .or a b => by unfold Expr.den; exact EDen.conn_norm _ _ _
  | .ite c a b => by
    have := a.den_norm w r; have := b.den_norm w r
    unfold Expr.den EDen.ite; unfold EDen.Norm at *
    repeat' split
    all_goals simp_all
  | .ifNull a b => by
    have := a.den_norm w r; have := b.den_norm w r
    unfold Expr.den EDen.ifNull; unfold EDen.Norm at *
    repeat' split
    all_goals simp_all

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

/-- What every operator keeps: without possible errors there is a result. -/
def Den.Sound (d : Den) : Prop := d.errs = [] → d.ok = true

theorem Den.rows_reach {d : Den} {r : Row} (h : r ∈ d.rows) : r ∈ d.reach :=
  List.mem_append_left _ (List.mem_append_left _ h)

theorem Den.mem_reach {d : Den} {r : Row} : r ∈ d.reach ↔ r ∈ d.rows ∨ r ∈ d.drop ∨ r ∈ d.lone := by
  simp [Den.reach]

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

theorem filter_sound {p : RowFn} {d : Den} (hd : d.Sound) (hp : GoodFn p) : (filter p d).Sound := by
  intro h
  simp only [filter, List.append_eq_nil_iff] at h
  simp only [filter, Bool.and_eq_true, List.all_eq_true]
  exact ⟨hd h.1, fun r hr => condErrs_nil h.2 (rows_reach hr) (hp r)⟩

/-- A filter does not change which rows an expression above may meet. -/
theorem mem_filter_reach {p : RowFn} {d : Den} {r : Row} : r ∈ (filter p d).reach ↔ r ∈ d.reach := by
  simp only [mem_reach, filter, List.mem_append, List.mem_filter]
  cases hv : (p r).val.isTrue <;> simp only [Bool.not_false, Bool.not_true, and_true, and_false,
    Bool.false_eq_true, false_or, or_assoc]

theorem project_sound {fs : List RowFn} {d : Den} (hd : d.Sound) (hg : ∀ f ∈ fs, GoodFn f) :
    (project fs d).Sound := by
  intro h
  simp only [project, List.append_eq_nil_iff] at h
  simp only [project, Bool.and_eq_true, List.all_eq_true]
  exact ⟨hd h.1, fun r hr => allOk_of h.2 hg (rows_reach hr)⟩

theorem mem_pairs {xs ys : List Row} {r : Row} : r ∈ pairs xs ys ↔ ∃ a ∈ xs, ∃ b ∈ ys, a ++ b = r := by
  simp [pairs, List.mem_flatMap, List.mem_map]

theorem pairs_onRows {wl wr : Nat} {xs ys : List Row} {a b : Row} (ha : a ∈ xs) (hb : b ∈ ys) :
    a ++ b ∈ onRows wl wr xs ys :=
  List.mem_append_left _ (mem_pairs.2 ⟨a, ha, b, hb, rfl⟩)

theorem join_sound {k : JoinKind} {wl wr : Nat} {on : RowFn} {l r : Den} (hl : l.Sound) (hr : r.Sound)
    (hg : GoodFn on) : (join k wl wr on l r).Sound := by
  intro h
  simp only [join, List.append_eq_nil_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only [join, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨hl h1, hr h2⟩, fun x hx => condErrs_nil h3 ?_ (hg x)⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_pairs.1 hx
  exact pairs_onRows (rows_reach ha) (rows_reach hb)

theorem over_good {args : List RowFn} {g : List Row} {e : EDen} (h : e.Good) (ha : ∀ f ∈ args, GoodFn f) :
    (e.over args g).Good := by
  intro he
  simp only [EDen.over, List.append_eq_nil_iff] at he
  simp only [EDen.over, Bool.and_eq_true, List.all_eq_true]
  exact ⟨h he.2, fun r hr => allOk_of he.1 ha hr⟩

theorem agg_sound {keys args needs : List RowFn} {aggs : List (Nat → List Row → EDen)}
    {late : List Row → List Row} {d : Den} (hd : d.Sound)
    (hk : ∀ f ∈ keys ++ args, GoodFn f) (ha : ∀ a ∈ aggs, ∀ i g, (a i g).Good) :
    (agg keys args needs aggs late d).Sound := by
  intro h
  simp only [agg, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  simp only [agg, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨hd h.1.1, fun r hr => List.all_eq_true.2 fun f hf => ?_⟩, fun x hx y hy => .inl ?_⟩
  · exact hk f (List.mem_append_left _ hf) r (errsOnAll_nil.1 h.1.2 f (List.mem_append_left _ hf) r (rows_reach hr))
  · have hy := (List.of_mem_zip hy).2
    have he := h.2 x (List.mem_append_left _ hx) _ hy
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, haa, hya⟩ := List.mem_map.1 hy
    rw [← hya] at he ⊢
    exact ha a haa _ _ he

theorem window_sound {part order : List RowFn} {dirs : List Dir} {args : List RowFn} {need : RowFn}
    {sh late : List Row → List Row} {f : List Row → Nat → EDen} {d : Den} (hd : d.Sound)
    (hk : ∀ g ∈ part ++ order ++ args, GoodFn g) (hf : ∀ s i, (f s i).Good) :
    (window part order dirs args need sh f late d).Sound := by
  intro h
  simp only [window, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  simp only [window, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨hd h.1.1, fun r hr => List.all_eq_true.2 fun f hf => ?_⟩, fun x hx => .inl ?_⟩
  · exact hk f (List.mem_append_left _ hf) r (errsOnAll_nil.1 h.1.2 f (List.mem_append_left _ hf) r (rows_reach hr))
  · have he := h.2 x (List.mem_append_left _ hx)
    obtain ⟨s, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact hf _ _ he

theorem unnest_sound {e : RowFn} {outer : Bool} {d : Den} (hd : d.Sound) (hg : GoodFn e) :
    (unnest e outer d).Sound := by
  intro h
  simp only [unnest, List.append_eq_nil_iff] at h
  simp only [unnest, Bool.and_eq_true, List.all_eq_true]
  exact ⟨hd h.1, fun r hr => hg r (errsOn_nil.1 h.2 r (rows_reach hr))⟩

theorem union_sound {l r : Den} (hl : l.Sound) (hr : r.Sound) : (union l r).Sound := by
  intro h
  simp only [union, List.append_eq_nil_iff] at h
  simp [union, hl h.1, hr h.2]

theorem distinct_sound {d : Den} (hd : d.Sound) : (distinct d).Sound := fun h => hd h

theorem limit_sound {order : List RowFn} {dirs : List Dir} {n : Nat} {sh : List Row → List Row} {d : Den}
    (hd : d.Sound) (hg : ∀ f ∈ order, GoodFn f) : (limit order dirs n sh d).Sound := by
  intro h
  simp only [limit, List.append_eq_nil_iff] at h
  simp only [limit, Bool.and_eq_true, List.all_eq_true]
  exact ⟨hd h.1, fun r hr => allOk_of h.2 hg (rows_reach hr)⟩

theorem rows_zipIdx {d : Den} {x : Row × Nat} (h : x ∈ d.rows.zipIdx) : x ∈ d.reach.zipIdx := by
  simp only [Den.reach, List.zipIdx_append, List.mem_append]
  exact .inl (.inl h)

theorem applyWith_sound {one : Nat → Row → EDen} {d : Den} (hd : d.Sound) (hg : ∀ i r, (one i r).Good) :
    (applyWith one d).Sound := by
  intro h
  simp only [applyWith, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  simp only [applyWith, Bool.and_eq_true, List.all_eq_true]
  exact ⟨hd h.1, fun x hx => hg _ _ (h.2 x (rows_zipIdx hx))⟩

theorem subVal_good {k : SubKind} {s : Den} (h : s.Sound) : (subVal k s).Good := by
  intro he
  cases k with
  | «exists» => exact h he
  | scalar =>
    unfold subVal at he ⊢
    simp only at he ⊢
    split at he
    · exact h he
    · exact h he
    · simp at he

theorem ifNeeded_good {n e : EDen} (h : e.Good) : (ifNeeded n e).Good := by
  unfold ifNeeded
  split
  · exact h
  · exact fun _ => rfl

end Den

theorem Agg.den_good (w : World) (ch : Choice) (p : List Nat) (out : Row) (g : List Row) (a : Agg) :
    (a.den w ch p out g).Good := by
  induction a <;> first | assumption | exact fun _ => rfl | exact sumDen_good _

theorem WinFn.den_good (f : WinFn) (ev : Expr → RowFn) (s : List Row) (i : Nat) : (f.den ev s i).Good := by
  induction f <;> first | assumption | exact fun _ => rfl | exact sumDen_good _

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
    | some t => exact fun _ => rfl
    | none => exact fun h => by simp at h
  | .values rows, _, _ => fun _ => rfl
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
      exact Den.over_good (Agg.den_good _ _ _ _ _ _) (mapFn_good w out (·) _)
  | .window part order f q, p, out => by
    refine Den.window_sound (q.den_sound w ch db _ _) (fun g hg => ?_) fun s i =>
      Den.over_good (WinFn.den_good _ _ _ _) (mapFn_good w out (·) _)
    rcases List.mem_append.1 hg with hg | hg
    · rcases List.mem_append.1 hg with hg | hg
      · exact mapFn_good w out (·) part g hg
      · exact mapFn_good w out (·.1) order g hg
    · exact mapFn_good w out (·) _ g hg
  | .unnest e _ q, p, out => Den.unnest_sound (q.den_sound w ch db _ _) fun r => e.den_good w _
  | .union l r, p, out => Den.union_sound (l.den_sound w ch db _ _) (r.den_sound w ch db _ _)
  | .distinct q, p, out => Den.distinct_sound (q.den_sound w ch db _ _)
  | .limit order n q, p, out =>
    Den.limit_sound (q.den_sound w ch db _ _) (mapFn_good w out (·.1) order)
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
  refine ⟨⟨_, Choice.id, q.den_sound w _ db _ _ (h _).1, .refl _⟩, ?_, ?_⟩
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
  exact ⟨he, h.2.2 _ ⟨ch, q.den_sound w ch db _ _ he, .refl _⟩⟩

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
  | .onlyIf _ a => a.det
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
  induction a <;> first | rfl | (cases h; done) | (rename_i ih; exact ih h)

/-- The rows and the success of a plan without choices do not depend on the oracle. Its
possible errors do: which dropped rows are aggregated is a choice (`Choice.late`). -/
theorem Rel.det_den {w : World} {ch ch' : Choice} {db : Database} : ∀ (q : Rel), q.det = true →
    ∀ (p p' : List Nat) (out : Row), (q.den w ch db p out).rows = (q.den w ch' db p' out).rows ∧
      (q.den w ch db p out).ok = (q.den w ch' db p' out).ok
  | .table _, _, _, _, _ => ⟨rfl, rfl⟩
  | .values _, _, _, _, _ => ⟨rfl, rfl⟩
  | .filter e q, h, p, p', out => by
    have ih := det_den (ch := ch) (ch' := ch') (w := w) (db := db) q h (0 :: p) (0 :: p') out
    simp only [Rel.den, Den.filter, ih.1, ih.2, and_self]
  | .project es q, h, p, p', out => by
    have ih := det_den (ch := ch) (ch' := ch') (w := w) (db := db) q h (0 :: p) (0 :: p') out
    simp only [Rel.den, Den.project, ih.1, ih.2, and_self]
  | .unnest e o q, h, p, p', out => by
    have ih := det_den (ch := ch) (ch' := ch') (w := w) (db := db) q h (0 :: p) (0 :: p') out
    simp only [Rel.den, Den.unnest, ih.1, ih.2, and_self]
  | .distinct q, h, p, p', out => by
    have ih := det_den (ch := ch) (ch' := ch') (w := w) (db := db) q h (0 :: p) (0 :: p') out
    simp only [Rel.den, Den.distinct, ih.1, ih.2, and_self]
  | .join k wl wr on l r, h, p, p', out => by
    simp only [Rel.det, Bool.and_eq_true] at h
    have il := det_den (ch := ch) (ch' := ch') (w := w) (db := db) l h.1 (0 :: p) (0 :: p') out
    have ir := det_den (ch := ch) (ch' := ch') (w := w) (db := db) r h.2 (1 :: p) (1 :: p') out
    simp only [Rel.den, Den.join, il.1, il.2, ir.1, ir.2, and_self]
  | .union l r, h, p, p', out => by
    simp only [Rel.det, Bool.and_eq_true] at h
    have il := det_den (ch := ch) (ch' := ch') (w := w) (db := db) l h.1 (0 :: p) (0 :: p') out
    have ir := det_den (ch := ch) (ch' := ch') (w := w) (db := db) r h.2 (1 :: p) (1 :: p') out
    simp only [Rel.den, Den.union, il.1, il.2, ir.1, ir.2, and_self]
  | .agg keys aggs q, h, p, p', out => by
    simp only [Rel.det, Bool.and_eq_true, List.all_eq_true] at h
    have ih := det_den (ch := ch) (ch' := ch') (w := w) (db := db) q h.2 (0 :: p) (0 :: p') out
    have ha : (aggs.zipIdx.map fun (x : Agg × Nat) (i : Nat) (g : List Row) =>
        (x.1.den w ch (i :: x.2 :: 1 :: p) out g).over (x.1.args.map fun (e : Expr) (r : Row) => e.den w (out ++ r)) g) =
        (aggs.zipIdx.map fun (x : Agg × Nat) (i : Nat) (g : List Row) =>
          (x.1.den w ch' (i :: x.2 :: 1 :: p') out g).over (x.1.args.map fun (e : Expr) (r : Row) => e.den w (out ++ r)) g) := by
      refine List.map_congr_left fun x hx => ?_
      funext i g
      simp only [Agg.det_eq (ch' := ch') (p' := i :: x.2 :: 1 :: p') (h.1 _ (List.fst_mem_of_mem_zipIdx hx))]
    simp only [Rel.den, Den.agg, ih.1, ih.2, ha, and_self]
  | .apply k need sub q, h, p, p', out => by
    simp only [Rel.det, Bool.and_eq_true] at h
    have ih := det_den (ch := ch) (ch' := ch') (w := w) (db := db) q h.2 (0 :: p) (0 :: p') out
    have hs : ∀ (i : Nat) (r : Row),
        let one := fun (c : Choice) (p : List Nat) => Den.ifNeeded (need.den w (out ++ r))
          (Den.subVal k (sub.den w c db (i :: 1 :: p) (out ++ r)))
        (one ch p).val = (one ch' p').val ∧ (one ch p).ok = (one ch' p').ok := by
      intro i r
      have := det_den (ch := ch) (ch' := ch') (w := w) (db := db) sub h.1 (i :: 1 :: p) (i :: 1 :: p') (out ++ r)
      simp only [Den.ifNeeded]
      split
      · cases k
        · simp only [Den.subVal, this.1, this.2, and_self]
        · simp only [Den.subVal, this.1, this.2]
          split <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    simp only [Rel.den, Den.apply, Den.applyWith, ih.1, ih.2, (hs _ _).1, (hs _ _).2, and_self]

/-- **A plan without choices has one result**, up to the order of rows. -/
theorem Rel.det_unique {w : World} {q : Rel} {db : Database} (h : q.det = true) {s t : Table}
    (hs : q.Sem w db (.success s)) (ht : q.Sem w db (.success t)) : s.Perm t := by
  obtain ⟨c, -, hs⟩ := hs
  obtain ⟨c', -, ht⟩ := ht
  rw [Rel.run, (Rel.det_den (ch' := c') q h _ [] _).1] at hs
  exact hs.symm.trans ht

/-! ## A query inside a query -/

/-- The choices seen from the place `p` of a plan. -/
def Choice.at (ch : Choice) (p : List Nat) : Choice :=
  ⟨fun q => ch.order (q ++ p), fun q => ch.perm (q ++ p), fun q => ch.fresh (q ++ p),
    fun q => ch.late (q ++ p), fun q => ch.late_sub (q ++ p)⟩

theorem Agg.den_at (w : World) (ch : Choice) (p q : List Nat) (out : Row) (g : List Row) (a : Agg) :
    a.den w ch (q ++ p) out g = a.den w (ch.at p) q out g := by
  induction a <;> first | rfl | assumption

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
    simp only [Rel.den, ← List.cons_append, den_at w ch db p q, Agg.den_at]; rfl
  | .window part order f q, r, out => by
    simp only [Rel.den, ← List.cons_append, den_at w ch db p q]; rfl
  | .limit order n q, r, out => by
    simp only [Rel.den, ← List.cons_append, den_at w ch db p q]; rfl
  | .apply k need sub q, r, out => by
    simp only [Rel.den, ← List.cons_append, den_at w ch db p q, den_at w ch db p sub]
  | .volatile q, r, out => by
    simp only [Rel.den, ← List.cons_append, den_at w ch db p q]; rfl

end GModel
