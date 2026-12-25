import Flowtract.GoogleSql.Tree.Realize

/-!
# Flowtract.GoogleSql.Tree.DocClean — no error in the documented evaluation

`Rel.Clean` speaks of one run: of choices of the engine and of places. `Rel.DocClean` says the
same of every documented evaluation (`Rel.Doc`), without them. The conversion is measured with it.
-/

namespace Flowtract.GoogleSql.Core

variable (w : World) (db : Source) (node : String)

/-- 意味: 外側の行 `o` の下で、書かれたとおりのどの評価も、エラーに出会わないこと。 -/
def Rel.DocClean (w : World) (db : Source) (node : String) : Rel → Row → Prop
  | .scan n, o => db.clean n o
  | .values _ _, _ => True
  | .filter p q, o => q.DocClean w db node o ∧ ∀ u, q.Doc w db node o u → ∀ r ∈ u, (p.eval w.env o.full r.full).errs = []
  | .project es q, o => q.DocClean w db node o ∧
      ∀ u, q.Doc w db node o u → ∀ r ∈ u, ∀ e ∈ es, (e.eval w.env o.full r.full).errs = []
  | .join _ _ _ on l r, o => l.DocClean w db node o ∧ r.DocClean w db node o ∧
      ∀ a b, l.Doc w db node o a → r.Doc w db node o b → ∀ x ∈ a, ∀ y ∈ b, (on.eval w.env o.full (Row.full (x ++ y))).errs = []
  | .agg keys aggs q, o => q.DocClean w db node o ∧ ∀ u, q.Doc w db node o u →
      (∀ r ∈ u, ∀ e ∈ keys ++ aggs.flatMap (·.args), (e.eval w.env o.full r.full).errs = []) ∧
      ∀ g ∈ Den.keptGroups (exprsOf w.env o.full keys) u, ∀ a ∈ aggs, ∀ (s : Site) (sh : Shuffle Row), s.node = node →
        (a.fn.run w s sh (g.2.map (rowOf (exprsOf w.env o.full a.args)))).errs = []
  | .window part order f args q, o => q.DocClean w db node o ∧ ∀ u, q.Doc w db node o u →
      (∀ r ∈ u, ∀ e ∈ part ++ order.map (·.1) ++ args, (e.eval w.env o.full r.full).errs = []) ∧
      ∀ g ∈ Den.groups (rowOf (exprsOf w.env o.full part)) u, ∀ p : List Row, p.Perm g.2 →
        p.Pairwise (fun a b => keysLe (order.map (·.2)) (rowOf (exprsOf w.env o.full (order.map (·.1))) a)
          (rowOf (exprsOf w.env o.full (order.map (·.1))) b) = true) →
        ∀ (s : Site) (sh : Shuffle Row), s.node = node → ∀ i < p.length,
          (f.run w s sh (p.map (rowOf (exprsOf w.env o.full args))) i).errs = []
  | .unnest e _ q, o => q.DocClean w db node o ∧ ∀ u, q.Doc w db node o u → ∀ r ∈ u, (e.eval w.env o.full r.full).errs = []
  | .union l r, o => l.DocClean w db node o ∧ r.DocClean w db node o
  | .distinct q, o => q.DocClean w db node o
  | .limit order _ q, o => q.DocClean w db node o ∧
      ∀ u, q.Doc w db node o u → ∀ r ∈ u, ∀ e ∈ order.map (·.1), (e.eval w.env o.full r.full).errs = []
  | .apply k _ sub q, o => q.DocClean w db node o ∧ ∀ u, q.Doc w db node o u → ∀ r ∈ u, sub.DocClean w db node r ∧
      ∀ t, sub.Doc w db node r t → (Den.subVal k ⟨t, true, [], [], []⟩).errs = []
  | .call f consts args q, o => q.DocClean w db node o ∧ ∀ u, q.Doc w db node o u → ∀ r ∈ u,
      (∀ e ∈ args, (e.eval w.env o.full r.full).errs = []) ∧ ∀ s : Site, s.node = node →
        (oneValue (w.ext s f ⟨consts, [rowOf (exprsOf w.env o.full args) r]⟩)).errs = []
  | .rowwise f consts is _ q, o => q.DocClean w db node o ∧ ∀ u, q.Doc w db node o u → ∀ r ∈ u,
      ∀ s : Site, s.node = node → ∃ t, w.ext s f ⟨consts, [Den.argRow is r]⟩ = .ok t
  | .table f consts q, o => q.DocClean w db node o ∧ ∀ u, q.Doc w db node o u →
      ∀ s : Site, s.node = node → ∃ t, w.ext s f ⟨consts, u⟩ = .ok t
  | .recur d b st, o => b.DocClean w db node o ∧ ∀ u, b.Doc w db node o u → ∀ i seen new,
      Den.LoopAt d (fun x y => st.Doc w (db.bind x) node o y) i seen new 0 (Den.fresh d [] u) (Den.fresh d [] u) → new ≠ [] →
        i + 2 < iterationLimit ∧ st.DocClean w (db.bind new) node o

/-- 意味: 名前 `n` を読むことについて、行の順序を除いて同じことを言う 2 つの内容。 -/
def Source.AlikeAt (db db' : Source) (n : String) : Prop := db.GivesAt db' n ∧ ∀ o, db.clean n o ↔ db'.clean n o

theorem Source.AlikeAt.bind {db db' : Source} {n : String} (x : Table) (h : n ≠ workName → db.AlikeAt db' n) : (db.bind x).AlikeAt (db'.bind x) n :=
  ⟨.bind x fun e => (h e).1, fun o => by
    by_cases e : n = workName
    · simp only [Source.bind, ite_eq_left e]
    · simpa only [Source.bind, ite_eq_right e] using (h e).2 o⟩

/-- Whether a plan meets an error depends on the tables that are read only. -/
theorem Rel.docClean_alike {w : World} {node : String} (q : Rel) : ∀ {db db' : Source}, (∀ n ∈ q.tables, db.AlikeAt db' n) →
    ∀ o, q.DocClean w db node o ↔ q.DocClean w db' node o := by
  have hd := fun (q : Rel) {db db' : Source} (h : ∀ n ∈ q.tables, db.AlikeAt db' n) => Rel.doc_alike (w := w) (node := node) q fun n hn => (h n hn).1
  induction q with
  | scan n => exact fun h o => (h n (List.mem_singleton.2 rfl)).2 o
  | values ts rows => exact fun _ _ => .rfl
  | join k wl wr on l r ihl ihr | union l r ihl ihr =>
    intro db db' h o
    have h1 := fun n hn => h n (List.mem_append_left _ hn)
    have h2 := fun n hn => h n (List.mem_append_right _ hn)
    simp only [Rel.DocClean, ihl h1, ihr h2, hd _ h1, hd _ h2]
  | apply k n sub q ihs ih =>
    intro db db' h o
    have h1 := fun n hn => h n (List.mem_append_left _ hn)
    have h2 := fun n hn => h n (List.mem_append_right _ hn)
    simp only [Rel.DocClean, ihs h1, ih h2, hd _ h1, hd _ h2]
  | recur d b st ihb ihs =>
    intro db db' h o
    have h1 := fun n hn => h n (List.mem_append_left _ hn)
    have h2 : ∀ x, ∀ n ∈ st.tables, (db.bind x).AlikeAt (db'.bind x) n := fun x n hn =>
      .bind x fun hw => h n (List.mem_append_right _ (List.mem_filter.2 ⟨hn, by simpa using hw⟩))
    have hl : ∀ j s t i seen new, Den.LoopAt d (fun x y => st.Doc w (db.bind x) node o y) j s t i seen new ↔
        Den.LoopAt d (fun x y => st.Doc w (db'.bind x) node o y) j s t i seen new := fun _ _ _ _ _ _ => Den.LoopAt.congr fun x y => hd st (h2 x) o y
    simp only [Rel.DocClean, ihb h1, hd _ h1, hl, ihs (h2 _)]
  | _ => rename_i q ih; intro db db' h o; simp only [Rel.DocClean, ih h, hd q h]

theorem Source.set_alike {db : Database} {x y : Table} (h : y.Perm x) (n : String) :
    Source.AlikeAt (db.set workName y : Database) ((db : Source).bind x) n := ⟨Source.set_gives h n, fun o => by
  by_cases e : n = workName
  · simp only [Database.set, Source.bind, ite_eq_left e, iff_true]; exact ⟨y, rfl⟩
  · simp only [Database.set, Source.bind, ite_eq_right e]⟩

end Flowtract.GoogleSql.Core

namespace Flowtract.GoogleSql.Tree

open Core

variable {w : World} {db : Database} {node : String}

/-- A run with the documented table `u` of the first input, and any world for the rest. -/
theorem run_with {q : Rel} {s : Site} {o : Row} {u : Table} {F : World → Choice → Prop} (hs : s.node = node)
    (hq : Always w db q (s.at 0) o) (hu : q.Doc w db node o u) (ord : Nat → Shuffle Row) (σ : Site) (hσ : σ.node = node)
    (H : ∀ w', w.Varies w' → ∀ ch, F w' ch) :
    ∃ w' ch, w.Varies w' ∧ (∀ i, ch.here.order i = ord i) ∧ (q.den w' db (ch.kid 0) (s.at 0) o.full).rows.Perm u ∧
      (∀ i j, w'.ext ((s.at (i + 1)).at j) = w.ext σ) ∧ F w' ch := by
  obtain ⟨w1, c, hv, hr⟩ := doc_run q (s := s.at 0) hs hq hu
  have hf : ∀ j, w.Varies (if j = 0 then w1 else w.move (s.at j) fun _ => σ) := fun j => by
    split
    · exact hv
    · exact World.move_varies
  refine ⟨w.glue s fun j => if j = 0 then w1 else w.move (s.at j) fun _ => σ, .node { order := ord } fun _ => c,
    World.glue_varies hf, fun _ => rfl, ?_, fun i j => ?_, H _ (World.glue_varies hf) _⟩
  · rw [glue_den hf q 0]; exact hr
  · rw [glue_ext]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    exact World.move_ext (σ := fun _ => σ) (hσ.trans hs.symm)

theorem always_kid {F q : Rel} {s s' : Site} {o : Row} (H : Always w db F s o)
    (h : ∀ w' ch, F.Clean w' db (.node {} fun _ => ch) s o → q.Clean w' db ch s' o) : Always w db q s' o :=
  fun w' hv ch => h w' ch (H w' hv _)

/-- The choice of the order `t`, for whatever listing of these rows; the values of open functions are those of `sh`. -/
noncomputable def fixed {α : Type} (sh : Shuffle α) (t : List α) : Shuffle α := by
  classical exact ⟨fun x => if x.Perm t then t else x, fun x => by split <;> first | exact List.Perm.symm ‹_› | exact .refl _, sh.free, sh.each⟩

theorem fixed_run {α : Type} {sh : Shuffle α} {t x : List α} (h : x.Perm t) : (fixed sh t).run x = t := by
  unfold fixed; simp only [h, ↓reduceIte]

theorem AggFn.run_fixed {w : World} {s : Site} {rows rows' : List Row} (h : rows'.Perm rows) (a : AggFn) (ord : Shuffle Row) :
    a.run w s (fixed ord (ord.run rows)) rows' = a.run w s ord rows := by
  have ho := fixed_run (sh := ord) (h.trans (ord.perm rows).symm)
  have h := h.symm
  cases a <;> simp only [AggFn.run, ho]
  case countStar => rw [h.length_eq]
  case count => exact congrArg _ ((firstCol_perm h).filter _).length_eq.symm
  case countDistinct => exact congrArg _ (eraseDups_perm_length (((firstCol_perm h).filter _).map _)).symm
  case sum => exact (sumDen_perm (firstCol_perm h)).symm
  case arrayAgg | arrayAggBy => rw [h.isEmpty_eq]
  case of => rfl
  case lib => rfl

theorem subVal_errs_bag {k : SubKind} {d d' : Den} (hk : d.ok = true) (hk' : d'.ok = true) (h : d.rows.Perm d'.rows)
    (he : (Den.subVal k { d with errs := [] }).errs = []) (hd : d'.errs = []) : (Den.subVal k d').errs = [] := by
  unfold Den.subVal at he ⊢
  simp only [hk, hk', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he ⊢
  cases k with
  | «exists» => exact hd
  | scalar =>
    match e : d.rows, e' : d'.rows, h.length_eq with
    | [], [], _ => exact hd
    | [a], [b], _ => exact hd
    | _ :: _ :: _, _ :: _ :: _, _ => rw [e] at he; simp at he

/-- 意味: どの選択でも、どの世界でもエラーに出会わない問い合わせは、書かれたとおりのどの評価でもエラーに出会わない。 -/
theorem docClean_of_always {db : Database} : ∀ (q : Rel) {s : Site} {o : Row}, s.node = node → Always w db q s o → q.DocClean w db node o
  | .scan n, _, _, _, H => H w (.refl w) .plain
  | .values _ _, _, _, _, _ => trivial
  | .filter p q, s, o, hs, H => by
    have Hq : Always w db q (s.under p.drops) o := always_kid H fun _ _ h => h.1
    refine ⟨docClean_of_always q (s := s.under p.drops) hs Hq, fun u hu r hr => ?_⟩
    obtain ⟨w1, c, hv, hp⟩ := doc_run q (s := s.under p.drops) hs Hq hu
    have := ((H w1 hv (.node {} fun _ => c)).2 r (hp.mem_iff.2 hr)).1
    rwa [hv.env] at this
  | .project es q, s, o, hs, H => by
    have Hq : Always w db q (s.at 0) o := always_kid H fun _ _ h => h.1
    refine ⟨docClean_of_always q (s := s.at 0) hs Hq, fun u hu r hr e he => ?_⟩
    obtain ⟨w1, c, hv, hp⟩ := doc_run q (s := s.at 0) hs Hq hu
    have := (H w1 hv (.node {} fun _ => c)).2 r (hp.mem_iff.2 hr) e he
    rwa [hv.env] at this
  | .unnest e outer q, s, o, hs, H => by
    have Hq : Always w db q ((s.at 0).under (!outer)) o := always_kid H fun _ _ h => h.1
    refine ⟨docClean_of_always q (s := (s.at 0).under (!outer)) hs Hq, fun u hu r hr => ?_⟩
    obtain ⟨w1, c, hv, hp⟩ := doc_run q (s := (s.at 0).under (!outer)) hs Hq hu
    have := (H w1 hv (.node {} fun _ => c)).2 r (hp.mem_iff.2 hr)
    rwa [hv.env] at this
  | .distinct q, s, o, hs, H => docClean_of_always q (s := s.at 0) hs (always_kid H fun _ _ h => h)
  | .limit order n q, s, o, hs, H => by
    have Hq : Always w db q (s.at 0) o := always_kid H fun _ _ h => h.1
    refine ⟨docClean_of_always q (s := s.at 0) hs Hq, fun u hu r hr e he => ?_⟩
    obtain ⟨w1, c, hv, hp⟩ := doc_run q (s := s.at 0) hs Hq hu
    have := (H w1 hv (.node {} fun _ => c)).2 r (hp.mem_iff.2 hr) e he
    rwa [hv.env] at this
  | .union l r, s, o, hs, H =>
    ⟨docClean_of_always l (s := s.at 0) hs (always_kid H fun _ _ h => h.1),
      docClean_of_always r (s := s.at 1) hs (always_kid H fun _ _ h => h.2)⟩
  | .join k wl wr on l r, s, o, hs, H => by
    have Hl : Always w db l (s.left k) o := always_kid H fun _ _ h => h.1
    have Hr : Always w db r (s.right k) o := always_kid H fun _ _ h => h.2.1
    refine ⟨docClean_of_always l (s := s.left k) hs Hl, docClean_of_always r (s := s.right k) hs Hr, fun a b ha hb x hx y hy => ?_⟩
    obtain ⟨w1, c1, hv1, h1⟩ := doc_run l (s := s.left k) hs Hl ha
    obtain ⟨w2, c2, hv2, h2⟩ := doc_run r (s := s.right k) hs Hr hb
    have hf : ∀ i, w.Varies (if i = 0 then w1 else w2) := fun i => by split <;> assumption
    have := (H _ (World.glue_varies (s := s) hf) (.node {} fun i => if i = 0 then c1 else c2)).2.2 x
      (by rw [Site.left, glue_den_under hf l 0]; exact h1.mem_iff.2 hx) y (by rw [Site.right, glue_den_under hf r 1]; exact h2.mem_iff.2 hy)
    exact this
  | .agg keys aggs q, s, o, hs, H => by
    have Hq : Always w db q (s.at 0) o := always_kid H fun _ _ h => h.1
    refine ⟨docClean_of_always q (s := s.at 0) hs Hq, fun u hu => ⟨fun r hr e he => ?_, fun g hg a ha s' sh hs' => ?_⟩⟩
    · obtain ⟨w1, ch, hv, -, hp, -, h⟩ := run_with hs Hq hu (fun _ => default) s hs H
      have := h.2.1 r (hp.mem_iff.2 hr) e he
      rwa [hv.env] at this
    · obtain ⟨w1, ch, hv, ho, hp, hx, h⟩ := run_with hs Hq hu
        (fun _ => fixed sh (sh.run (g.2.map (rowOf (exprsOf w.env o.full a.args))))) s' hs' H
      obtain ⟨gs, hg1, hg2⟩ := keptGroups_bag (keys := exprsOf w.env o.full keys) hp
      obtain ⟨i, hi⟩ := List.getElem?_of_mem (hg1.mem_iff.1 hg)
      obtain ⟨g', hi', hr⟩ : ∃ g', (Den.keptGroups (exprsOf w.env o.full keys) (q.den w1 db (ch.kid 0) (s.at 0) o.full).rows)[i]? = some g' ∧
          g'.2.Perm g.2 := by
        cases e : (Den.keptGroups (exprsOf w.env o.full keys) (q.den w1 db (ch.kid 0) (s.at 0) o.full).rows)[i]? with
        | none =>
          have := List.getElem?_eq_none_iff.1 e
          rw [Each.length hg2] at this
          rw [List.getElem?_eq_none this] at hi; cases hi
        | some g' =>
          obtain ⟨b, h1, h2⟩ := Each.get hg2 e
          rw [hi] at h1; cases h1; exact ⟨g', rfl, h2.2⟩
      obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
      have := h.2.2 (g', i) (by rw [hv.env]; exact List.mem_zipIdx_iff_getElem?.2 hi')
        (a.fn.run w1 ((s.at (1 + j)).at i) (ch.here.order (i * aggs.length + j)) (g'.2.map (rowOf (exprsOf w1.env o.full a.args)))) (by
          unfold Den.AggSpec.kept aggSpec
          rw [List.map_map]
          exact List.mem_map.2 ⟨(a, j), List.mem_zipIdx_iff_getElem?.2 hj, rfl⟩)
      rw [AggFn.run_ext (w := w) (s := s') (by rw [Nat.add_comm]; exact hx j i), ho, hv.env, AggFn.run_fixed (hr.map _)] at this
      exact this
  | .window part order f args q, s, o, hs, H => by
    have Hq : Always w db q (s.at 0) o := always_kid H fun _ _ h => h.1
    refine ⟨docClean_of_always q (s := s.at 0) hs Hq, fun u hu => ⟨fun r hr e he => ?_, fun g hg p hpg hps s' sh hs' i hi => ?_⟩⟩
    · obtain ⟨w1, ch, hv, -, hp, -, h⟩ := run_with hs Hq hu (fun _ => default) s hs H
      have := h.2.1 r (hp.mem_iff.2 hr) e he
      rwa [hv.env] at this
    · obtain ⟨w1, ch, hv, ho, hp, hx, h⟩ := run_with hs Hq hu (fun m => if m % 2 = 0 then fixed default p else sh) s' hs' H
      obtain ⟨gs, hg1, hg2⟩ := groups_bag (key := rowOf (exprsOf w.env o.full part)) hp
      obtain ⟨j, hj⟩ := List.getElem?_of_mem (hg1.mem_iff.1 hg)
      obtain ⟨g', hj', hr⟩ : ∃ g', (Den.groups (rowOf (exprsOf w.env o.full part)) (q.den w1 db (ch.kid 0) (s.at 0) o.full).rows)[j]? = some g' ∧
          g'.2.Perm g.2 := by
        cases e : (Den.groups (rowOf (exprsOf w.env o.full part)) (q.den w1 db (ch.kid 0) (s.at 0) o.full).rows)[j]? with
        | none =>
          have := List.getElem?_eq_none_iff.1 e
          rw [Each.length hg2] at this
          rw [List.getElem?_eq_none this] at hj; cases hj
        | some g' =>
          obtain ⟨b, h1, h2⟩ := Each.get hg2 e
          rw [hj] at h1; cases h1; exact ⟨g', rfl, h2.2⟩
      have o1 : 2 * j % 2 = 0 := by omega
      have o3 : ¬ (2 * j + 1) % 2 = 0 := by omega
      have hsort : Den.sorted (rowOf (exprsOf w.env o.full (order.map (·.1)))) (order.map (·.2)) (ch.here.order (2 * j)) g'.2 = p := by
        unfold Den.sorted
        rw [ho, ite_eq_left o1, fixed_run (hr.trans hpg.symm), sortBy_id hps]
      have := h.2.2 (p[i], winRun w1 f ch s j (p.map (rowOf (exprsOf w1.env o.full args))) i) (by
        rw [hv.env]
        refine List.mem_flatMap.2 ⟨(g', j), List.mem_zipIdx_iff_getElem?.2 hj', ?_⟩
        simp only [hsort, id]
        exact List.mem_map.2 ⟨(p[i], i), List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi), rfl⟩)
      simp only [winRun] at this
      rwa [WinFn.run_ext (w := w) (s := s') (hx 0 j), ho, ite_eq_right o3, hv.env] at this
  | .apply k n sub q, s, o, hs, H => by
    have Hq : Always w db q (s.at 0) o := always_kid H fun _ _ h => h.1
    refine ⟨docClean_of_always q (s := s.at 0) hs Hq, fun u hu r hr => ?_⟩
    obtain ⟨w1, c, hv, hp⟩ := doc_run q (s := s.at 0) hs Hq hu
    obtain ⟨i, hi⟩ := List.getElem?_of_mem (hp.mem_iff.2 hr)
    have key : ∀ w2, w.Varies w2 → ∀ c2, sub.Clean w2 db c2 ((s.at 1).at (i + 1)) r ∧
        (Den.subVal k { sub.den w2 db c2 ((s.at 1).at (i + 1)) r.full with errs := [] }).errs = [] := by
      intro w2 hv2 c2
      have hf : ∀ j, w.Varies (if j = 0 then w1 else w2) := fun j => by split <;> assumption
      have := (H _ (World.glue_varies (s := s) hf) (.node {} fun j => if j = 0 then c else c2)).2 (r, i) (by
        rw [glue_den hf q 0]; exact List.mem_zipIdx_iff_getElem?.2 hi)
      have a1 : w2.Agree ((s.at 1).at (i + 1)) (w.glue s fun j => if j = 0 then w1 else w2) :=
        (World.glue_agree (w := w) (s := s) (f := fun j => if j = 0 then w1 else w2) 1 hv2.env).at _
      have e := sub.den_agree db c2 a1 r.full
      refine ⟨(clean_local sub c2 a1 r).1 this.1, ?_⟩
      rw [← e]; exact this.2
    have Hs : Always w db sub ((s.at 1).at (i + 1)) r := fun w2 hv2 c2 => (key w2 hv2 c2).1
    refine ⟨docClean_of_always sub (s := (s.at 1).at (i + 1)) hs Hs, fun t ht => ?_⟩
    obtain ⟨w2, c2, hv2, h3⟩ := doc_run sub (s := (s.at 1).at (i + 1)) hs Hs ht
    exact subVal_errs_bag (sub.clean_ok (key w2 hv2 c2).1) (d' := ⟨t, true, [], [], []⟩) rfl h3 (key w2 hv2 c2).2 rfl
  | .call f consts args q, s, o, hs, H => by
    have Hq : Always w db q (s.at 0) o := always_kid H fun _ _ h => h.1
    refine ⟨docClean_of_always q (s := s.at 0) hs Hq, fun u hu r hr => ⟨fun e he => ?_, fun s' hs' => ?_⟩⟩
    · obtain ⟨w1, ch, hv, -, hp, -, h⟩ := run_with hs Hq hu (fun _ => default) s hs H
      have := h.2.1 r (hp.mem_iff.2 hr) e he
      rwa [hv.env] at this
    · obtain ⟨w1, ch, hv, -, hp, hx, h⟩ := run_with hs Hq hu (fun _ => default) s' hs' H
      obtain ⟨i, hi⟩ := List.getElem?_of_mem (hp.mem_iff.2 hr)
      have := h.2.2 (r, i) (List.mem_zipIdx_iff_getElem?.2 hi)
      unfold extRun at this
      rwa [hx 0 i, hv.env] at this
  | .rowwise f consts is n q, s, o, hs, H => by
    have Hq : Always w db q (s.at 0) o := always_kid H fun _ _ h => h.1
    refine ⟨docClean_of_always q (s := s.at 0) hs Hq, fun u hu r hr s' hs' => ?_⟩
    obtain ⟨w1, ch, hv, -, hp, hx, h⟩ := run_with hs Hq hu (fun _ => default) s' hs' H
    obtain ⟨i, hi⟩ := List.getElem?_of_mem (hp.mem_iff.2 hr)
    have := h.2 (r, i) (List.mem_zipIdx_iff_getElem?.2 hi)
    unfold extRun at this
    rwa [hx 0 i] at this
  | .table f consts q, s, o, hs, H => by
    have Hq : Always w db q (s.at 0) o := always_kid H fun _ _ h => h.1
    refine ⟨docClean_of_always q (s := s.at 0) hs Hq, fun u hu s' hs' => ?_⟩
    obtain ⟨w1, ch, hv, ho, hp, hx, h⟩ := run_with hs Hq hu (fun _ => fixed default u) s' hs' H
    have := h.2
    unfold tableRun extRun at this
    rwa [hx 0 0, ho, fixed_run hp] at this
  | .recur d b st, s, o, hs, H => by
    have Hb : Always w db b (s.at 0) o := always_kid H fun _ _ h => h.1
    refine ⟨docClean_of_always b (s := s.at 0) hs Hb, fun u hu i seen new hl hn => ?_⟩
    obtain ⟨w1, c0, hv1, h1⟩ := doc_run b (s := s.at 0) hs Hb hu
    have HR := reached_of_always (c0 := c0) H hv1
    obtain ⟨g, c, x, y, hg, hx, hy, hT⟩ := loopAt_run HR
      (fun i new u hA hd => doc_run (db := db.set workName new) st (s := (s.at 1).at i) hs hA hd) hl (g := fun _ => w) (c := fun _ => .plain)
      (fun _ => .refl w) (Den.fresh_perm (.refl []) h1) (Den.fresh_perm (.refl []) h1) ⟨b.clean_ok (Hb w1 hv1 c0), .here⟩
    have hn' : y ≠ [] := fun e => hn (by subst e; exact hy.symm.eq_nil)
    exact ⟨(HR g c i x y hg hT hn').1, (Rel.docClean_alike st (fun n _ => Source.set_alike hy n) o).1
      (docClean_of_always (db := db.set workName y) st (s := (s.at 1).at i) hs (always_step HR hg hT hn'))⟩

/-! ## There is a documented table -/

theorem Each.exists {α β : Type} {R : α → β → Prop} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, R a b) → ∃ l', Each R l l'
  | [], _ => ⟨[], trivial⟩
  | a :: _, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨l', hl⟩ := Each.exists fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨b :: l', hb, hl⟩

theorem oneValue_ok {r : Except Err Table} (h : (oneValue r).errs = []) : ∃ v, r = .ok [[v]] := by
  unfold oneValue at h
  split at h
  · exact ⟨_, rfl⟩
  · simp at h
  · simp at h

/-- **A plan that meets no error has a documented table**: the evaluation is not stuck. -/
theorem doc_exists {db : Source} : ∀ (q : Rel) {o : Row}, q.DocClean w db node o → ∃ t, q.Doc w db node o t
  | .scan _, _, h => (db.total h).imp fun t ht => ⟨t, ht, .refl _⟩
  | .values _ rows, _, _ => ⟨rows, .refl _⟩
  | .filter _ q, _, h | .project _ q, _, h | .unnest _ _ q, _, h =>
    let ⟨u, hu⟩ := doc_exists q h.1; ⟨_, u, hu, .refl _⟩
  | .distinct q, _, h => let ⟨u, hu⟩ := doc_exists q h; ⟨_, u, hu, .refl _⟩
  | .limit order n q, o, h => by
    obtain ⟨u, hu⟩ := doc_exists q h.1
    let sh : Shuffle Row := default
    exact ⟨_, u, hu, Den.sorted (rowOf (exprsOf w.env o.full (order.map (·.1)))) (order.map (·.2)) sh u,
      Den.sorted_perm _ _ _ _, Den.sorted_pairwise (fun a => by simp [rowOf, exprsOf]) sh u, .refl _⟩
  | .join _ _ _ _ l r, _, h | .union l r, _, h =>
    let ⟨a, ha⟩ := doc_exists l h.1; let ⟨b, hb⟩ := doc_exists r (by first | exact h.2.1 | exact h.2)
    ⟨_, a, b, ha, hb, .refl _⟩
  | .agg keys aggs q, o, h => by
    obtain ⟨u, hu⟩ := doc_exists q h.1
    obtain ⟨out, ho⟩ := Each.exists (l := Den.keptGroups (exprsOf w.env o.full keys) u) (R := fun (g : Row × List Row) (r : Row) =>
        ∃ vs, r = g.1 ++ vs ∧ Each (fun (a : AggCall) v => a.fn.Gives w node (g.2.map (rowOf (exprsOf w.env o.full a.args))) v) aggs vs)
      fun g _ => by
        obtain ⟨vs, hv⟩ := Each.exists (l := aggs) (R := fun (a : AggCall) v =>
          a.fn.Gives w node (g.2.map (rowOf (exprsOf w.env o.full a.args))) v) fun a _ => ⟨_, (.top node), default, rfl, rfl⟩
        exact ⟨_, vs, rfl, hv⟩
    exact ⟨_, u, hu, out, ho, .refl _⟩
  | .window part order f args q, o, h => by
    obtain ⟨u, hu⟩ := doc_exists q h.1
    let sh : Shuffle Row := default
    obtain ⟨out, ho⟩ := Each.exists (l := Den.groups (rowOf (exprsOf w.env o.full part)) u) (R := fun (g : Row × List Row) (rs : List Row) =>
        ∃ (p : List Row) (vs : List Value), p.Perm g.2 ∧
        p.Pairwise (fun a b => keysLe (order.map (·.2)) (rowOf (exprsOf w.env o.full (order.map (·.1))) a)
          (rowOf (exprsOf w.env o.full (order.map (·.1))) b) = true) ∧
        f.Gives w node (p.map (rowOf (exprsOf w.env o.full args))) vs ∧ rs = List.zipWith (fun r v => r ++ [v]) p vs)
      fun g _ => ⟨_, Den.sorted (rowOf (exprsOf w.env o.full (order.map (·.1)))) (order.map (·.2)) sh g.2, _,
        Den.sorted_perm _ _ _ _, Den.sorted_pairwise (fun a => by simp [rowOf, exprsOf]) sh g.2, ⟨(.top node), sh, rfl, rfl⟩, rfl⟩
    exact ⟨_, u, hu, out, ho, .refl _⟩
  | .apply k _ sub q, o, h => by
    obtain ⟨u, hu⟩ := doc_exists q h.1
    obtain ⟨out, ho⟩ := Each.exists (l := u) (R := fun r r' => ∃ s, sub.Doc w db node r s ∧
        r' = r ++ [(Den.subVal k ⟨s, true, [], [], []⟩).val]) fun r hr =>
      let ⟨s, hs⟩ := doc_exists sub (h.2 u hu r hr).1; ⟨_, s, hs, rfl⟩
    exact ⟨_, u, hu, out, ho, .refl _⟩
  | .call f consts args q, o, h => by
    obtain ⟨u, hu⟩ := doc_exists q h.1
    obtain ⟨out, ho⟩ := Each.exists (l := u) (R := fun r r' => ∃ v, w.Answers node f consts [rowOf (exprsOf w.env o.full args) r] (.ok [[v]]) ∧
        r' = r ++ [v]) fun r hr =>
      let ⟨v, hv⟩ := oneValue_ok ((h.2 u hu r hr).2 (.top node) rfl); ⟨_, v, ⟨_, rfl, hv⟩, rfl⟩
    exact ⟨_, u, hu, out, ho, .refl _⟩
  | .rowwise f consts is _ q, o, h => by
    obtain ⟨u, hu⟩ := doc_exists q h.1
    obtain ⟨out, ho⟩ := Each.exists (l := u) (R := fun r rs => ∃ a, w.Answers node f consts [Core.Den.argRow is r] (.ok a) ∧ rs = a.map (r ++ ·)) fun r hr =>
      let ⟨a, ha⟩ := h.2 u hu r hr (.top node) rfl; ⟨_, a, ⟨_, rfl, ha⟩, rfl⟩
    exact ⟨_, u, hu, out, ho, .refl _⟩
  | .table f consts q, _, h =>
    let ⟨u, hu⟩ := doc_exists q h.1; let ⟨a, ha⟩ := h.2 u hu (.top node) rfl
    ⟨a, u, hu, a, ⟨_, rfl, ha⟩, .refl _⟩
  | .recur d b st, o, h => by
    obtain ⟨u, hu⟩ := doc_exists b h.1
    -- an iteration below the limit gives a table; at the limit there is no new row
    have key : ∀ f i seen new, i + f = iterationLimit →
        Core.Den.LoopAt d (fun x y => st.Doc w (db.bind x) node o y) i seen new 0 (Core.Den.fresh d [] u) (Core.Den.fresh d [] u) →
        ∃ v, Core.Den.Loop d (fun x y => st.Doc w (db.bind x) node o y) f seen new v := by
      intro f
      induction f with
      | zero =>
        intro i seen new hf hl
        by_cases hn : new = []
        · subst hn; exact ⟨seen, .done⟩
        · have := (h.2 u hu i seen new hl hn).1; omega
      | succ f ih =>
        intro i seen new hf hl
        by_cases hn : new = []
        · subst hn; exact ⟨seen, .done⟩
        · obtain ⟨y, hy⟩ := doc_exists (db := db.bind new) st (h.2 u hu i seen new hl hn).2
          obtain ⟨v, hv⟩ := ih (i + 1) _ _ (by omega) (hl.snoc hn hy)
          exact ⟨v, .next hn hy hv⟩
    obtain ⟨v, hv⟩ := key iterationLimit 0 _ _ (Nat.zero_add _) .here
    exact ⟨v, u, hu, v, hv, .refl _⟩

end Flowtract.GoogleSql.Tree
