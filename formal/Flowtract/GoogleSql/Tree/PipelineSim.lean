import Flowtract.GoogleSql.Tree.Pipeline
import Flowtract.GoogleSql.Tree.View
import Flowtract.GoogleSql.Tree.Preserve

/-!
# Flowtract.GoogleSql.Tree.PipelineSim — an established verification speaks about the trees

`Pipeline.preserved`: if the converted pipeline holds in the core, then no run of the pipeline,
as the trees of its statements say it, fails, and every content of the target it permits
satisfies the statement. The parts are one statement (`Stmt.sim`), one plan of the core against
its placed form (`plan_docs`), and the nodes one after the other (`Nodes.sim`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (World RunWorld Site Row Source Database Err Value Table Each Rel Views Closure SqlType Choice)

/-! ## One statement -/

/-- **A converted statement permits what its tree permits.** Where the plan meets no error, the
statement has none, and its rows are rows of the plan. -/
theorem Stmt.sim {D : Decls} {w : World} {db : Source} {node : String} {T : Tables} {s : Stmt} {cols : List (String × SqlType)} {r : Rel}
    (h : s.conv D = .ok (cols, r)) (hT : TablesOk D T db) {ρo : Row} (hc : r.DocClean w db node ρo) {res}
    (hv : Stmt.Ev (meaning D w node) T s res) :
    ∃ t, res = .ok t ∧ r.Doc w db node ρo t ∧ ∀ ρ ∈ t, ρ.length = (cols.map (·.2)).length := by
  simp only [Stmt.conv, bind_ok] at h
  obtain ⟨q, h1, ps, h2, ts, h3, h⟩ := h
  generalize hr : (if ps = List.range q.cols.length then q.rel else Rel.project (ps.map .col) q.rel) = r' at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h2 := mapM_ok h2
    have hx : CtxOk D w db node [] (.mk T []) := ⟨hT, trivial⟩
    have hs := Scan.sim hx s.scan h1
    obtain ⟨c1, c2⟩ := select_doc (w := w) (db := db) (node := node) (ρo := ρo) hr.symm
    have hlen : ps.length = ((s.output.map (·.1)).zip ts |>.map (·.2)).length := by
      rw [List.length_map, List.length_zip, List.length_map, ← (mapM_ok h3).length, ← h2.length, Nat.min_self]
    cases hv with
    | err hv => obtain ⟨_, _, h4, _⟩ := hs _ ρo _ (Sees.empty _ _) (c1 hc) hv; cases h4
    | rows hv h4 hp =>
      obtain ⟨_, t, h5, h6, h7, _⟩ := hs _ ρo _ (Sees.empty _ _) (c1 hc) hv
      cases h5
      have h8 := c2 h6 fun ρ hρ => by rw [Rows.length_mem h7 ρ hρ]; simp [slots]
      have h9 := Each.eq_map (Each.join h7 (mapM_some.1 h4) fun a ρ b hr hab => by
        have := vals_place (w := w) (ρo := ρo) hr (cs := s.output.map (·.2)) (Each.map_left.1 h2)
        rw [List.map_map] at this
        exact Option.some.inj (this.symm.trans hab))
      subst h9
      refine ⟨_, rfl, h8.perm w db node hp.symm, fun ρ hρ => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 hρ)
      rw [at_length, hlen]
  · simp at h

/-! ## The plan as it is written and as it is computed -/

variable {E E' : RunWorld} {w : World} {db : Database} {node : String}

/-- **What a plan may give as it is written is what some run of it gives**, if no run of it, in any
world with the same answers, has a possible error. -/
theorem plan_docs {C : Core.Decls} {q : Rel} {ts : List SqlType} (hw : w.Conforms C.contracts) (hf : C.Fits db)
    (hq : q.type? C [] = some ts) (he : ∀ w', w.Varies w' → ∀ ch, (q.run w' db ch node).errs = []) :
    q.DocClean w db node [] ∧ ∀ t, q.Doc w db node [] t →
      (∀ r ∈ t, r.Typed ts) ∧ ∃ w' ch, w.Varies w' ∧ (q.run w' db ch node).rows.Perm t := by
  have ht : Row.Typed [] [] := by simp [Core.Row.Typed, Core.Datum.FieldsHaveType]
  have ha : Always w db q ⟨node, []⟩ [] := fun w' hv ch => q.clean (hv.conforms hw) hf [] hq _ ht (he w' hv) ch
  refine ⟨docClean_of_always (s := ⟨node, []⟩) q rfl ha, fun t hd => ?_⟩
  obtain ⟨w', ch, hv, hp⟩ := doc_run q rfl ha hd
  refine ⟨fun r hr => (q.den_typed (hv.conforms hw) hf hq ch _ (Core.cellsTyped_full.2 ht)).rows r (hp.mem_iff.2 hr), ?_⟩
  obtain ⟨ch', m⟩ := (q.push_placed (hv.conforms hw) hf [] hq ⟨node, []⟩ ht (he w' hv)).1 ch
  have := (Prod.mk.inj m.core).1
  exact ⟨w', ch', hv, by rw [this] at hp; exact hp⟩

theorem Each.same {α : Type} {R : α → α → Prop} : ∀ {l : List α}, (∀ x ∈ l, R x x) → Each R l l
  | [], _ => trivial
  | x :: _, h => ⟨h x (.head _), Each.same fun y hy => h y (.tail _ hy)⟩

/-! ## Worlds with the same answers -/

/-- 意味: どのノードでも、`E` のそのノードの中のどこかと同じ答えをする世界。日付は同じ。 -/
def _root_.Flowtract.GoogleSql.Core.RunWorld.Varies (E E' : RunWorld) : Prop :=
  E'.day = E.day ∧ ∀ s f a, ∃ s' : Site, s'.node = s.node ∧ E'.ext s f a = E.ext s' f a

theorem varies_at (h : E.Varies E') (n : String) : (E.at n).Varies (E'.at n) := ⟨congrFun h.1 n, h.2⟩

theorem varies_of {n : String} (h : (E.at n).Varies w) : E.Varies ⟨E.day, w.ext⟩ ∧ (⟨E.day, w.ext⟩ : RunWorld).at n = w :=
  ⟨⟨rfl, h.ext⟩, by obtain ⟨e, x⟩ := w; have := h.env; simp only [RunWorld.at] at this ⊢; rw [this]⟩

theorem varies_conforms (h : E.Varies E') {cs : List Core.Contract} (hE : E.Conforms cs) : E'.Conforms cs :=
  fun n => (varies_at h n).conforms (hE n)

/-- The world `E'`, but `w` in the node `n`. -/
def patch (E' : RunWorld) (n : String) (w : World) : RunWorld := ⟨E'.day, fun s => if s.node = n then w.ext s else E'.ext s⟩

theorem patch_varies {n : String} (h : E.Varies E') (hw : (E.at n).Varies w) : E.Varies (patch E' n w) :=
  ⟨h.1, fun s f a => by
    simp only [patch]
    split
    · exact hw.ext s f a
    · exact h.2 s f a⟩

theorem run_local {n : String} (hd : E.day n = E'.day n) (hx : ∀ s : Site, s.node = n → E.ext s = E'.ext s) (q : Rel) (ch : Choice) :
    q.run (E.at n) db ch n = q.run (E'.at n) db ch n :=
  Core.Rel.den_agree db _ ch (s := ⟨n, []⟩) ⟨hd, fun t ht => hx t ht.1⟩ _

/-- **The nodes that follow ask the world at their own places only.** -/
theorem good_local {inv : Database → Prop} : ∀ (nodes : Closure) {vs : Views} {db : Database},
    (∀ x ∈ nodes, E.day x.1 = E'.day x.1 ∧ ∀ s : Site, s.node = x.1 → E.ext s = E'.ext s) →
    Closure.Good E vs nodes db inv → Closure.Good E' vs nodes db inv
  | [], _, _, _, h => Closure.good_nil.2 (Closure.good_nil.1 h)
  | (n, .view q) :: rest, _, _, hx, h =>
    Closure.good_view.2 (good_local rest (fun x hm => hx x (.tail _ hm)) (Closure.good_view.1 h))
  | (n, .table q) :: rest, _, _, hx, h => Closure.good_table.2 fun ch => by
    have h1 := hx _ (.head _)
    obtain ⟨h2, h3⟩ := Closure.good_table.1 h ch
    rw [run_local h1.1 h1.2] at h2 h3
    exact ⟨h2, fun t ht => good_local rest (fun x hm => hx x (.tail _ hm)) (h3 t ht)⟩

/-! ## The names of the pipeline so far -/

theorem seen_none {T : Tables} {M : Meaning} {n : String} {r} : ∀ {its : List (String × Item)}, its.lookup n = none →
    seen T M its n r → T n r
  | [], _, h => h
  | (m, i) :: its, hl, h => by
    by_cases e : n = m
    · subst e; simp at hl
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hl
      unfold seen at h; rw [ite_eq_right e] at h
      exact seen_none hl h

theorem seen_some {T : Tables} {M : Meaning} {n : String} {r} : ∀ {its : List (String × Item)}, its.lookup n ≠ none →
    seen T M its n r → ∃ r', Content T M its n r' ∧ r = r'.map (·.map store)
  | [], hl, _ => absurd rfl hl
  | (m, i) :: its, hl, h => by
    unfold seen at h; unfold Content
    by_cases e : n = m
    · rw [ite_eq_left e] at h; simp only [e, ↓reduceIte]
      cases i with
      | table rows => exact ⟨_, rfl, h⟩
      | view s => exact h
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hl
      rw [ite_eq_right e] at h; simp only [e, ↓reduceIte]
      exact seen_some hl h

theorem content_table {T : Tables} {M : Meaning} {n : String} {r} {rows} : ∀ {its : List (String × Item)}, its.lookup n = some (.table rows) →
    Content T M its n r → r = .ok rows
  | (m, i) :: its, hl, h => by
    unfold Content at h
    by_cases e : n = m
    · subst e; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl; subst hl
      simpa using h
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hl
      rw [ite_eq_right e] at h
      exact content_table hl h

/-- 意味: 列の型が `ts` で、どの列も読める表。 -/
def whole (ts : List SqlType) : Layout := ⟨ts, (List.range ts.length).map some⟩

/-- **What holds between the nodes**: the trees and the core see the same tables under the names so far.

意味: いくつかのノードを変換した後の、解析器の木の側（`D`、`its`）と中核の側（`C`、`vs`、`db`）の対応。 -/
structure Agree (D0 D : Decls) (C : Core.Decls) (T : Tables) (its : List (String × Item)) (vs : Views) (db0 db : Database) : Prop where
  externs : D.externs = D0.externs
  contracts : C.contracts = D0.core.contracts
  fits : C.Fits db
  known : ∀ n, (C.tables n).isSome → (D.tables n).isSome
  views : ∀ n p, vs.lookup n = some p → (D.tables n).isSome ∧ ∀ m ∈ p.tables, (C.tables m).isSome
  old : ∀ n, its.lookup n = none → D.tables n = D0.tables n ∧ vs.lookup n = none ∧ db n = db0 n
  new : ∀ n, its.lookup n ≠ none → ∃ ts, D.tables n = some (whole ts) ∧ ∀ (w : World) (node : String) (ρo : Row),
    (Source.over w node vs db).clean n ρo → ∀ r, Content T (meaning D0 w node) its n r →
      ∃ t, r = .ok t ∧ (Source.over w node vs db).gives n ρo t ∧ ∀ ρ ∈ t, ρ.length = ts.length
  tables : ∀ n rows, its.lookup n = some (.table rows) → db n = some rows

theorem meaning_externs {D D0 : Decls} (h : D.externs = D0.externs) (w : World) (node : String) : meaning D w node = meaning D0 w node := by
  have h1 : D.extern? = D0.extern? := by funext a b; simp only [Decls.extern?, h]
  have h2 : scalarCallee D = scalarCallee D0 := by funext f; simp only [scalarCallee, h1]
  simp only [meaning, h1, h2]

variable {D0 D : Decls} {C : Core.Decls} {T : Tables} {its : List (String × Item)} {vs : Views} {db0 : Database}

theorem Agree.tables_ok (h : Agree D0 D C T its vs db0 db) (hT : TablesOk D0 T db0) (w : World) (node : String) :
    TablesOk D (seen T (meaning D0 w node) its) (.over w node vs db) := by
  intro n l hl ρo hc res hr
  cases hi : its.lookup n with
  | none =>
    obtain ⟨h1, h2, h3⟩ := h.old n hi
    simp only [Source.over, h2, Option.getD_none, Core.Rel.DocClean, Core.Rel.Doc] at hc ⊢
    obtain ⟨t, u, h4, h5, h6⟩ := hT n l (h1 ▸ hl) ρo (by simpa only [h3] using hc) res (seen_none hi hr)
    exact ⟨t, u, h4, ⟨u, h3.trans h5, .refl _⟩, h6⟩
  | some i =>
    have hi : its.lookup n ≠ none := by simp [hi]
    obtain ⟨ts, h1, h2⟩ := h.new n hi
    obtain ⟨r', h3, rfl⟩ := seen_some hi hr
    obtain ⟨t, rfl, h4, h5⟩ := h2 w node ρo hc r' h3
    cases h1.symm.trans hl
    refine ⟨_, t, rfl, h4, ?_⟩
    refine Each.map_left.1 (Each.same fun ρ hρ => ⟨h5 ρ hρ, fun i p hp => ?_⟩)
    have hi := h5 ρ hρ
    simp only [whole, List.getElem?_map, Option.map_eq_some_iff, Option.some.injEq, exists_eq_right] at hp
    obtain ⟨hp1, hp2⟩ := List.getElem?_eq_some_iff.1 hp
    simp only [List.getElem_range, List.length_range] at hp1 hp2
    subst hp2
    exact ⟨ρ[i], List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)⟩

/-- A new name is not in use on either side. -/
theorem Agree.fresh (h : Agree D0 D C T its vs db0 db) {n : String} (hn : D.tables n = none) :
    its.lookup n = none ∧ vs.lookup n = none ∧ C.tables n = none := by
  refine ⟨Classical.byContradiction fun hi => ?_, ?_, ?_⟩
  · obtain ⟨ts, h1, _⟩ := h.new n hi; simp [hn] at h1
  · cases hv : vs.lookup n with
    | none => rfl
    | some p => have := (h.views n p hv).1; simp [hn] at this
  · cases hc : C.tables n with
    | none => rfl
    | some p => have := h.known n (by simp [hc]); simp [hn] at this

/-- A view more. -/
theorem Agree.view (h : Agree D0 D C T its vs db0 db) (hT : TablesOk D0 T db0) {n : String} {s : Stmt} {cols : List (String × SqlType)}
    {r : Rel} (hs : s.conv D = .ok (cols, r)) (hn : D.tables n = none) (hp : ∀ m ∈ (vs.plan r).tables, (C.tables m).isSome) :
    Agree D0 (D.add n (cols.map (·.2))) C T ((n, .view s) :: its) ((n, vs.plan r) :: vs) db0 db where
  externs := h.externs
  contracts := h.contracts
  fits := h.fits
  known m hm := by
    have := h.known m hm
    simp only [Decls.add]; split
    · rfl
    · exact this
  views m p hm := by
    simp only [Decls.add]
    by_cases e : m = n
    · subst e; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hm; subst hm
      simpa using hp
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hm
      simp only [e, ↓reduceIte]; exact h.views m p hm
  old m hm := by
    by_cases e : m = n
    · subst e; simp at hm
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hm ⊢
      simp only [Decls.add, e, ↓reduceIte]; exact h.old m hm
  new m hm := by
    by_cases e : m = n
    · subst e
      refine ⟨cols.map (·.2), by simp [Decls.add, whole], fun w node ρo hc r' hr => ?_⟩
      simp only [Source.over, List.lookup_cons, beq_self_eq_true, Option.getD_some, Content, ↓reduceIte] at hc hr ⊢
      rw [← meaning_externs h.externs] at hr
      have hd := Core.Rel.doc_inline (w := w) (node := node) (vs := vs) (db := db) r
      have hT' := h.tables_ok hT w node
      rw [← meaning_externs h.externs] at hT'
      obtain ⟨t, h1, h2, h3⟩ := Stmt.sim hs hT' ((hd.2 ρo).2 hc) hr
      exact ⟨t, h1, (hd.1 ρo t).1 h2, h3⟩
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hm
      simp only [Decls.add, e, ↓reduceIte, Content, Source.over, List.lookup_cons, beq_eq_false_iff_ne.2 e]
      exact h.new m hm
  tables m rows hm := by
    by_cases e : m = n
    · subst e; simp at hm
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hm
      exact h.tables m rows hm

/-- A table more: the names so far keep their content. -/
theorem Agree.table (h : Agree D0 D C T its vs db0 db) {n : String} {ts : List SqlType} {rows : Table}
    (hn : D.tables n = none) (hr : ∀ r ∈ rows, r.Typed ts) :
    Agree D0 (D.add n ts) (addTable C n ts) T ((n, .table rows) :: its) vs db0 (db.set n rows) := by
  obtain ⟨f1, f2, f3⟩ := h.fresh hn
  have same : ∀ (w : World) (node m : String), m ≠ n → (Source.over w node vs db).SameAt (.over w node vs (db.set n rows)) m := by
    intro w node m e
    refine Core.Rel.doc_same _ fun k hk => ?_
    have hk : k ≠ n := by
      rintro rfl
      cases hv : vs.lookup m with
      | none => rw [hv] at hk; exact e (List.mem_singleton.1 hk).symm
      | some p => rw [hv] at hk; have := (h.views m p hv).2 _ hk; simp [f3] at this
    exact ⟨fun _ _ => by simp [Database.set, hk], fun _ => by simp [Database.set, hk]⟩
  refine ⟨h.externs, h.contracts, fun m us hm => ?_, fun m hm => ?_, fun m p hm => ?_, fun m hm => ?_, fun m hm => ?_, fun m rs hm => ?_⟩
  · simp only [addTable, Database.set] at hm ⊢
    split at hm
    · cases hm; rename_i e; exact ⟨rows, by simp [e], hr⟩
    · rename_i e; simp only [e, ↓reduceIte]; exact h.fits m us hm
  · simp only [addTable, Decls.add] at hm ⊢
    split at hm
    · rename_i e; simp [e]
    · rename_i e; simp only [e, ↓reduceIte]; exact h.known m hm
  · obtain ⟨h1, h2⟩ := h.views m p hm
    refine ⟨?_, fun k hk => ?_⟩
    · simp only [Decls.add]; split
      · rfl
      · exact h1
    · simp only [addTable]; split
      · rfl
      · exact h2 k hk
  · by_cases e : m = n
    · subst e; simp at hm
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hm
      simp only [Decls.add, Database.set, e, ↓reduceIte]; exact h.old m hm
  · by_cases e : m = n
    · subst e
      refine ⟨ts, by simp [Decls.add, whole], fun w node ρo hc r' hr' => ?_⟩
      simp only [Content, ↓reduceIte] at hr'
      refine ⟨rows, hr', ?_, fun ρ hρ => by simpa [Core.Row.full] using (Core.cellsTyped_full.2 (hr ρ hρ)).length⟩
      simp only [Source.over, f2, Option.getD_none, Core.Rel.Doc]
      exact ⟨rows, by simp [Database.set], .refl _⟩
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hm
      obtain ⟨us, h1, h2⟩ := h.new m hm
      refine ⟨us, by simpa only [Decls.add, e, ↓reduceIte] using h1, fun w node ρo hc r' hr' => ?_⟩
      simp only [Content, e, ↓reduceIte] at hr'
      obtain ⟨t, h3, h4, h5⟩ := h2 w node ρo (((same w node m e).2 ρo).2 hc) r' hr'
      exact ⟨t, h3, ((same w node m e).1 ρo t).1 h4, h5⟩
  · by_cases e : m = n
    · subst e; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, Item.table.injEq] at hm
      simp [Database.set, hm]
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hm
      simp only [Database.set, e, ↓reduceIte]; exact h.tables m rs hm

end Flowtract.GoogleSql.Tree
