import Flowtract.GoogleSql.Tree.PlainEv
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
  replace h : (s.plain D.externs).convPlain D = .ok (cols, r) := Stmt.conv_ok h
  rw [Stmt.plain_ev] at hv
  generalize s.plain D.externs = s at h hv
  simp only [Stmt.convPlain, bind_ok] at h
  obtain ⟨q, h1, ts, h3, ps, h2, h⟩ := h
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
  have ha : Always w db q (.top node) [] := fun w' hv ch => q.clean (hv.conforms hw) hf (cs := []) nofun hq _ ht (he w' hv) ch
  refine ⟨docClean_of_always (s := (.top node)) q rfl ha, fun t hd => ?_⟩
  obtain ⟨w', ch, hv, hp⟩ := doc_run q rfl ha hd
  refine ⟨fun r hr => (q.den_typed (hv.conforms hw) hf hq ch _ (Core.cellsTyped_full.2 ht)).rows r (hp.mem_iff.2 hr), ?_⟩
  obtain ⟨ch', m⟩ := (q.push_placed (hv.conforms hw) hf (cs := []) nofun hq (.top node) ht (he w' hv)).1 ch
  have : (q.den w' db ch (.top node) (Core.Row.full [])).rows = _ := (Prod.mk.inj m.core).1
  exact ⟨w', ch', hv, by rw [this] at hp; exact hp⟩

/-! ## Worlds with the same answers -/

/-- 意味: どのノードでも、`E` のそのノードの中のどこかと同じ答えをする世界。時刻と、組み込み関数の値は同じ。 -/
def _root_.Flowtract.GoogleSql.Core.RunWorld.Varies (E E' : RunWorld) : Prop :=
  E'.env = E.env ∧ ∀ s f a, ∃ s' : Site, s'.node = s.node ∧ E'.ext s f a = E.ext s' f a

theorem varies_at (h : E.Varies E') (n : String) : (E.at n).Varies (E'.at n) := ⟨congrFun h.1 n, h.2⟩

theorem varies_of {n : String} (h : (E.at n).Varies w) : E.Varies { E with ext := w.ext } ∧ ({ E with ext := w.ext } : RunWorld).at n = w :=
  ⟨⟨rfl, h.ext⟩, by obtain ⟨e, x⟩ := w; have := h.env; simp only [RunWorld.at] at this ⊢; rw [this]; rfl⟩

theorem varies_conforms (h : E.Varies E') {cs : List Core.Contract} (hE : E.Conforms cs) : E'.Conforms cs :=
  fun n => (varies_at h n).conforms (hE n)

/-- The world `E'`, but `w` in the node `n`. -/
def patch (E' : RunWorld) (n : String) (w : World) : RunWorld := { E' with ext := fun s => if s.node = n then w.ext s else E'.ext s }

theorem patch_varies {n : String} (h : E.Varies E') (hw : (E.at n).Varies w) : E.Varies (patch E' n w) :=
  ⟨h.1, fun s f a => by
    simp only [patch]
    split
    · exact hw.ext s f a
    · exact h.2 s f a⟩

theorem run_local {n : String} (hd : E.env n = E'.env n) (hx : ∀ s : Site, s.node = n → E.ext s = E'.ext s) (q : Rel) (ch : Choice) :
    q.run (E.at n) db ch n = q.run (E'.at n) db ch n :=
  Core.Rel.den_agree db _ ch (s := (.top n)) ⟨hd, fun t ht => hx t ht.1⟩ _

/-- **The nodes that follow ask the world at their own places only.** -/
theorem good_local {inv : Database → Prop} : ∀ (nodes : Closure) {vs : Views} {db : Database},
    (∀ x ∈ nodes, E.env x.1 = E'.env x.1 ∧ ∀ s : Site, s.node = x.1 → E.ext s = E'.ext s) →
    Closure.Good E vs nodes db inv → Closure.Good E' vs nodes db inv
  | [], _, _, _, h => Closure.good_nil.2 (Closure.good_nil.1 h)
  | (n, .view q _) :: rest, _, _, hx, h =>
    Closure.good_view.2 (good_local rest (fun x hm => hx x (.tail _ hm)) (Closure.good_view.1 h))
  | (n, .result q _) :: rest, _, _, hx, h => Closure.good_table.2 fun ch => by
    have h1 := hx _ (.head _)
    obtain ⟨h2, h3⟩ := Closure.good_table.1 h ch
    simp only [Rel.answer, run_local h1.1 h1.2] at h2 h3
    exact ⟨h2, fun t ht => good_local rest (fun x hm => hx x (.tail _ hm)) (h3 t ht)⟩

/-! ## The names of the pipeline so far -/

/-- 意味: 名前 `n` を読んだときに見える行。ビューなら、書き込む前の結果。 -/
def Raw (T : Tables) (M : Meaning) : List (String × Item) → String → Except Err (List (List Value)) → Prop
  | [], _, _ => False
  | (m, i) :: its, n, r => if n = m then
      match i with
      | .table rows => r = .ok rows
      | .view s => Stmt.Ev M (seen T M its) s r
    else Raw T M its n r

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
    seen T M its n r → ∃ r', Raw T M its n r' ∧ r = r'.map (·.map store)
  | [], hl, _ => absurd rfl hl
  | (m, i) :: its, hl, h => by
    unfold seen at h; unfold Raw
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
def whole (ns : List String) (ts : List SqlType) : Layout := ⟨ns, ts, (List.range ts.length).map some⟩

/-- **What holds between the nodes**: the trees and the core see the same tables under the names so far.

意味: いくつかのノードを変換した後の、解析器の木の側（`D`、`its`）と中核の側（`C`、`vs`、`db`）の対応。 -/
structure Agree (D0 D : Decls) (C : Core.Decls) (T : Tables) (its : List (String × Item)) (vs : Views) (db0 db : Database) : Prop where
  externs : D.externs = D0.externs ∧ D.models = D0.models
  contracts : C.contracts = D0.core.contracts
  fits : C.Fits db
  known : ∀ n, (C.tables n).isSome → (D.tables n).isSome
  views : ∀ n p, vs.lookup n = some p → (D.tables n).isSome ∧ ∀ m ∈ p.tables, m ≠ Core.workName ∧ (C.tables m).isSome
  old : ∀ n, its.lookup n = none → D.tables n = D0.tables n ∧ vs.lookup n = none ∧ db n = db0 n
  new : ∀ n, its.lookup n ≠ none → ∃ ns ts, D.tables n = some (whole ns ts) ∧ ∀ (w : World) (node : String) (ρo : Row),
    (Source.over w node vs db).clean n ρo → ∀ r, Raw T (meaning D0 w node) its n r →
      ∃ t, r = .ok t ∧ (Source.over w node vs db).gives n ρo t ∧ ∀ ρ ∈ t, ρ.length = ts.length
  tables : ∀ n rows, its.lookup n = some (.table rows) → db n = some rows

variable {D0 D : Decls} {C : Core.Decls} {T : Tables} {its : List (String × Item)} {vs : Views} {db0 : Database}

/-- Rows of the length of the columns are what a table all of whose columns are read holds. -/
theorem whole_rows {ns : List String} {ts : List SqlType} {t : Table} (h : ∀ ρ ∈ t, ρ.length = ts.length) : Each (fun (r : Stored) (ρ : Row) => ρ.length = (whole ns ts).types.length ∧
    ∀ i p, (whole ns ts).pos[i]? = some (some p) → ∃ v, r i = some v ∧ ρ[p]? = some v) (t.map store) t := by
  refine Each.map_left.1 (Each.same fun ρ hρ => ⟨h ρ hρ, fun i p hp => ?_⟩)
  have hi := h ρ hρ
  simp only [whole, List.getElem?_map, Option.map_eq_some_iff, Option.some.injEq, exists_eq_right] at hp
  obtain ⟨hp1, hp2⟩ := List.getElem?_eq_some_iff.1 hp
  simp only [List.getElem_range, List.length_range] at hp1 hp2
  subst hp2
  exact ⟨ρ[i], List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)⟩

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
    obtain ⟨ns, ts, h1, h2⟩ := h.new n hi
    obtain ⟨r', h3, rfl⟩ := seen_some hi hr
    obtain ⟨t, rfl, h4, h5⟩ := h2 w node ρo hc r' h3
    cases h1.symm.trans hl
    refine ⟨_, t, rfl, h4, ?_⟩
    exact whole_rows h5

/-- No view reads the working table of a recursion around it. -/
theorem Agree.unread (h : Agree D0 D C T its vs db0 db) : ∀ n p, vs.lookup n = some p → Core.workName ∉ p.tables :=
  fun n p hn hm => ((h.views n p hn).2 _ hm).1 rfl

/-- A new name is not in use on either side. -/
theorem Agree.fresh (h : Agree D0 D C T its vs db0 db) {n : String} (hn : D.tables n = none) :
    its.lookup n = none ∧ vs.lookup n = none ∧ C.tables n = none := by
  refine ⟨Classical.byContradiction fun hi => ?_, ?_, ?_⟩
  · obtain ⟨_, _, h1, _⟩ := h.new n hi; simp [hn] at h1
  · cases hv : vs.lookup n with
    | none => rfl
    | some p => have := (h.views n p hv).1; simp [hn] at this
  · cases hc : C.tables n with
    | none => rfl
    | some p => have := h.known n (by simp [hc]); simp [hn] at this

/-- A view more. -/
theorem Agree.view (h : Agree D0 D C T its vs db0 db) (hT : TablesOk D0 T db0) {n : String} {s : Stmt} {cols : List (String × SqlType)}
    {r : Rel} (hs : s.conv D = .ok (cols, r)) (hn : D.tables n = none) (hp : ∀ m ∈ (vs.plan r).tables, m ≠ Core.workName ∧ (C.tables m).isSome) :
    Agree D0 (D.add n (cols.map (·.1)) (cols.map (·.2))) C T ((n, .view s) :: its) ((n, vs.plan r) :: vs) db0 db where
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
      refine ⟨cols.map (·.1), cols.map (·.2), by simp [Decls.add, whole], fun w node ρo hc r' hr => ?_⟩
      simp only [Source.over, List.lookup_cons, beq_self_eq_true, Option.getD_some, Raw, ↓reduceIte] at hc hr ⊢
      rw [← meaning_externs h.externs] at hr
      have hd := Core.Rel.doc_inline (w := w) (node := node) (vs := vs) (db := db) h.unread r
      have hT' := h.tables_ok hT w node
      rw [← meaning_externs h.externs] at hT'
      obtain ⟨t, h1, h2, h3⟩ := Stmt.sim hs hT' ((hd.2 ρo).2 hc) hr
      exact ⟨t, h1, (hd.1 ρo t).1 h2, h3⟩
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hm
      simp only [Decls.add, e, ↓reduceIte, Raw, Source.over, List.lookup_cons, beq_eq_false_iff_ne.2 e]
      exact h.new m hm
  tables m rows hm := by
    by_cases e : m = n
    · subst e; simp at hm
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hm
      exact h.tables m rows hm

theorem leaveTable_stored {C : Core.Decls} {n : String} {ts : List SqlType} {g : Option Core.Gate} : leaveTable C n ⟨ts, false, g⟩ = addTable C n ts := rfl

theorem leaveTable_tables {C : Core.Decls} {n m : String} {d : Core.Delivery} :
    (leaveTable C n d).tables m = if m = n then (if d.asRead then C.tables n else some d.types) else C.tables m := by
  obtain ⟨ts, _ | _, g⟩ := d
  · simp [leaveTable, addTable]
  · simp only [leaveTable, ↓reduceIte]; split
    · rename_i e; rw [e]
    · rfl

theorem leaveTable_contracts {C : Core.Decls} {n : String} {d : Core.Delivery} : (leaveTable C n d).contracts = C.contracts := by
  obtain ⟨ts, _ | _, g⟩ := d <;> rfl

/-- A table under a new name changes nothing under the names so far. -/
theorem Agree.same_set (h : Agree D0 D C T its vs db0 db) {n : String} (hn : D.tables n = none) {rows : Table} (w : World) (node : String) {m : String} (e : m ≠ n) :
    (Source.over w node vs db).SameAt (.over w node vs (db.set n rows)) m := by
  obtain ⟨-, -, f3⟩ := h.fresh hn
  refine Core.Rel.doc_same _ fun k hk => ?_
  have hk : k ≠ n := by
    rintro rfl
    cases hv : vs.lookup m with
    | none => rw [hv] at hk; exact e (List.mem_singleton.1 hk).symm
    | some p => rw [hv] at hk; have := (h.views m p hv).2 _ hk; simp [f3] at this
  exact ⟨fun _ _ => by simp [Database.set, hk], fun _ => by simp [Database.set, hk]⟩

/-- A table more: the names so far keep their content. A result that is not stored has rows of its types only (`Row.Delivered`). -/
theorem Agree.table (h : Agree D0 D C T its vs db0 db) {n : String} {ns : List String} {d : Core.Delivery} {rows : Table}
    (hn : D.tables n = none) (hr : ∀ r ∈ rows, r.Delivered d) :
    Agree D0 (D.add n ns d.types) (leaveTable C n d) T ((n, .table rows) :: its) vs db0 (db.set n rows) := by
  obtain ⟨f1, f2, f3⟩ := h.fresh hn
  have same := fun w node m e => h.same_set hn w node (m := m) (rows := rows) e
  refine ⟨h.externs, leaveTable_contracts.trans h.contracts, fun m us hm => ?_, fun m hm => ?_, fun m p hm => ?_, fun m hm => ?_, fun m hm => ?_, fun m rs hm => ?_⟩
  · simp only [leaveTable_tables, Database.set] at hm ⊢
    split at hm
    · rename_i e
      split at hm
      · rw [f3] at hm; cases hm
      · rename_i hd; cases hm; exact ⟨rows, by simp [e], fun r hr' => (hr r hr').stored (Bool.eq_false_iff.2 hd)⟩
    · rename_i e; simp only [e, ↓reduceIte]; exact h.fits m us hm
  · simp only [leaveTable_tables] at hm
    simp only [Decls.add]
    split at hm
    · rename_i e; simp [e]
    · rename_i e; simp only [e, ↓reduceIte]; exact h.known m hm
  · obtain ⟨h1, h2⟩ := h.views m p hm
    refine ⟨?_, fun k hk => ?_⟩
    · simp only [Decls.add]; split
      · rfl
      · exact h1
    · refine ⟨(h2 k hk).1, ?_⟩
      have hk := (h2 k hk).2
      simp only [leaveTable_tables]; split
      · rename_i e; subst e; rw [f3] at hk; cases hk
      · exact hk
  · by_cases e : m = n
    · subst e; simp at hm
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hm
      simp only [Decls.add, Database.set, e, ↓reduceIte]; exact h.old m hm
  · by_cases e : m = n
    · subst e
      refine ⟨ns, d.types, by simp [Decls.add, whole], fun w node ρo hc r' hr' => ?_⟩
      simp only [Raw, ↓reduceIte] at hr'
      refine ⟨rows, hr', ?_, fun ρ hρ => by simpa [Core.Row.full] using (Core.cellsTyped_full.2 (hr ρ hρ).typed).length⟩
      simp only [Source.over, f2, Option.getD_none, Core.Rel.Doc]
      exact ⟨rows, by simp [Database.set], .refl _⟩
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hm
      obtain ⟨ms, us, h1, h2⟩ := h.new m hm
      refine ⟨ms, us, by simpa only [Decls.add, e, ↓reduceIte] using h1, fun w node ρo hc r' hr' => ?_⟩
      simp only [Raw, e, ↓reduceIte] at hr'
      obtain ⟨t, h3, h4, h5⟩ := h2 w node ρo (((same w node m e).2 ρo).2 hc) r' hr'
      exact ⟨t, h3, ((same w node m e).1 ρo t).1 h4, h5⟩
  · by_cases e : m = n
    · subst e; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, Item.table.injEq] at hm
      simp [Database.set, hm]
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hm
      simp only [Database.set, e, ↓reduceIte]; exact h.tables m rs hm

/-! ## One statement with the rule for writing -/

theorem Stmt.conv_types {s : Stmt} {cols : List (String × SqlType)} {r : Rel} (h : s.conv D = .ok (cols, r)) :
    s.types = cols.map (·.2) := by
  change (s.plain D.externs).types = _
  replace h : (s.plain D.externs).convPlain D = .ok (cols, r) := Stmt.conv_ok h
  generalize s.plain D.externs = s at h
  simp only [Stmt.convPlain, bind_ok] at h
  obtain ⟨q, -, ts, h1, ps, -, h⟩ := h
  generalize (if ps = List.range q.cols.length then q.rel else Rel.project (ps.map .col) q.rel) = r' at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have h2 := mapM_ok h1
    rw [List.map_snd_zip (by rw [← h2.length]; simp)]
    have : ∀ {l : List (String × Col)} {ts : List SqlType}, Each (fun a b => sqlType a.2.type = .ok b) l ts → l.filterMap (·.2.type.sql?) = ts := by
      intro l
      induction l with
      | nil => intro ts h; cases ts <;> simp_all [Each]
      | cons a l ih =>
        intro ts h
        cases ts with
        | nil => simp [Each] at h
        | cons b ts =>
          have h3 := h.1
          simp only [sqlType] at h3
          split at h3
          · rename_i e; cases h3; simp [e, ih h.2]
          · simp [refuse] at h3
    exact this h2
  · simp [bad, refuse] at h

theorem mapM_filterMap {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x ≠ none) → l.mapM f = some (l.filterMap f)
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (h x (.head _))
    simp [List.mapM_cons, hy, mapM_filterMap fun z hz => h z (.tail _ hz)]

/-- **What a statement delivers is what some run of its plan delivers.** -/
theorem answered {q : Rel} {d : Core.Delivery} (hw : w.Conforms C.contracts) (hf : C.Fits db)
    (hq : q.type? C [] = some d.types) (he : ∀ w', w.Varies w' → ∀ ch, (q.answer d w' db ch node).errs = []) :
    q.DocClean w db node [] ∧ ∀ t, q.Doc w db node [] t → ∀ s : Stmt, s.types = d.types → s.asRead = d.asRead →
      ∃ t' : Table, s.written t = .ok t' ∧ (∀ r ∈ t', r.Delivered d) ∧ ∃ w' ch, w.Varies w' ∧ (q.answer d w' db ch node).rows.Perm t' := by
  obtain ⟨h1, h2⟩ := plan_docs hw hf hq fun w' hv ch => (Rel.answer_errs.1 (he w' hv ch)).1
  refine ⟨h1, fun t ht s hs hs' => ?_⟩
  have hs : ∀ r : Core.Row, r.give s.delivery = r.give d := fun r => by
    obtain ⟨ts, b, g⟩ := d; obtain rfl := hs; obtain rfl := hs'; unfold Stmt.delivery; cases s.asRead <;> rfl
  obtain ⟨h3, w', ch, hv, hp⟩ := h2 t ht
  have hn : ∀ r ∈ t, Core.Row.give r d ≠ none := fun r hr => (Rel.answer_errs.1 (he w' hv ch)).2 r (hp.mem_iff.2 hr)
  refine ⟨t.filterMap (Core.Row.give · d), ?_, fun r hr => ?_, w', ch, hv, hp.filterMap _⟩
  · simp only [Stmt.written, hs, mapM_filterMap hn]
  · obtain ⟨r0, h4, h5⟩ := List.mem_filterMap.1 hr
    exact .of_give (h3 r0 h4) h5

/-! ## The nodes one after the other -/

theorem nodesConv_cons {x : Node} {rest : List Node} {cl : Closure} : nodesConv D C vs (x :: rest) = .ok cl →
    D.tables x.name = none ∧ ∃ cols r cl', x.stmt.conv D = .ok (cols, r) ∧ (vs.plan r).type? C [] = some (cols.map (·.2)) ∧
      (∀ m ∈ (vs.plan r).tables, m ≠ Core.workName ∧ (C.tables m).isSome) ∧ x.gated D C vs (cols.map (·.2)) = true ∧
      ((x.isView = true ∧ nodesConv (D.add x.name (cols.map (·.1)) (cols.map (·.2))) C ((x.name, vs.plan r) :: vs) rest = .ok cl' ∧
          cl = (x.name, .view r (cols.map (·.2))) :: cl') ∨
        (x.isView = false ∧ nodesConv (D.add x.name (cols.map (·.1)) (cols.map (·.2))) (leaveTable C x.name ⟨cols.map (·.2), x.stmt.asRead, x.gate⟩) vs rest = .ok cl' ∧
          cl = (x.name, .result r ⟨cols.map (·.2), x.stmt.asRead, x.gate⟩) :: cl')) := by
  intro h
  simp only [nodesConv, bind_ok, bad_else] at h
  obtain ⟨h1, ⟨cols, r⟩, h2, h3, h4, hg, h⟩ := h
  replace h4 : ∀ m ∈ (vs.plan r).tables, m ≠ Core.workName ∧ (C.tables m).isSome := by simpa [Option.isSome_iff_ne_none] using h4
  refine ⟨by simpa using h1, cols, r, ?_⟩
  cases hv : x.isView <;> simp only [hv, Bool.false_eq_true, ↓reduceIte, bind_ok, Except.ok.injEq] at h <;>
    obtain ⟨cl', h5, rfl⟩ := h
  · exact ⟨cl', h2, by simpa using h3, h4, by simpa using hg, .inr ⟨rfl, h5, rfl⟩⟩
  · exact ⟨cl', h2, by simpa using h3, h4, by simpa using hg, .inl ⟨rfl, h5, rfl⟩⟩

/-- A view has no condition. -/
theorem Node.gated_view {vs : Views} {n : String} {s : Stmt} {g : Option Core.Gate} {ts : List SqlType} (h : Node.gated D C vs ⟨n, true, s, g⟩ ts = true) : g = none := by
  cases g with
  | none => rfl
  | some g => simp [Node.gated] at h

theorem add_none {n m : String} {ns ts} (h : (D.add n ns ts).tables m = none) : m ≠ n ∧ D.tables m = none := by
  simp only [Decls.add] at h
  split at h
  · simp at h
  · exact ⟨‹_›, h⟩

/-- The nodes of the closure are the nodes given, with new and distinct names. -/
theorem nodesConv_names : ∀ (nodes : List Node) {D : Decls} {C : Core.Decls} {vs : Views} {cl : Closure}, nodesConv D C vs nodes = .ok cl →
    cl.map (fun x => (x.1, x.2.isView)) = nodes.map (fun x => (x.name, x.isView)) ∧
    (∀ x ∈ nodes, D.tables x.name = none) ∧ (nodes.map (·.name)).Nodup
  | [], _, _, _, _, h => by cases h; simp
  | x :: rest, _, _, _, _, h => by
    obtain ⟨h1, cols, r, cl', -, -, -, -, h⟩ := nodesConv_cons h
    rcases h with ⟨hv, h2, rfl⟩ | ⟨hv, h2, rfl⟩ <;>
    · obtain ⟨i1, i2, i3⟩ := nodesConv_names rest h2
      refine ⟨by rw [List.map_cons, i1, List.map_cons, hv]; rfl, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact h1
        · exact (add_none (i2 y hy)).2
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, i3⟩
        obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
        exact (add_none (i2 y hy)).1 e

/-! ## A statement that is run on some paths only -/

theorem first_values {ps : List (Option Nat)} {k : Nat} (h0 : ps[0]? = some (some 0)) : ∀ {t : List Stored} {u : Table}, (∀ ρ ∈ u, ρ.length = 1) →
    Each (fun (r : Stored) (ρ : Row) => ρ.length = k ∧ ∀ i p, ps[i]? = some (some p) → ∃ v, r i = some v ∧ ρ[p]? = some v) t u →
    (Opened t ↔ u = [[some (.bool true)]]) := by
  have key : ∀ {t : List Stored} {u : Table},
      Each (fun (r : Stored) (ρ : Row) => ρ.length = k ∧ ∀ i p, ps[i]? = some (some p) → ∃ v, r i = some v ∧ ρ[p]? = some v) t u →
      t.map (· 0) = u.map (·[0]?) := by
    intro t
    induction t with
    | nil => intro u h; cases u <;> first | rfl | cases h
    | cons a t ih =>
      intro u h
      cases u with
      | nil => cases h
      | cons b u =>
        obtain ⟨v, e1, e2⟩ := h.1.2 0 0 h0
        rw [List.map_cons, List.map_cons, ih h.2, e1, e2]
  intro t u hl h
  unfold Opened
  rw [key h]
  constructor
  · intro e
    match u, hl, e with
    | [ρ], hl, e =>
      obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 (hl ρ (.head _))
      simpa using e
    | [], _, e => simp at e
    | _ :: _ :: _, _, e => simp at e
  · rintro rfl; rfl

/-- What the trees and the core read under the flag agrees on whether the statement is run. -/
theorem flag_ok {S : Tables} {w : World} {node : String} (hf : C.Fits db) (ok : TablesOk D S (.over w node vs db)) {f : String} (h1 : C.tables f = some [.bool]) (h2 : vs.lookup f = none)
    (h3 : (D.tables f).map (·.pos) = some [some 0]) {res} (hr : S f res) :
    ∃ l, res = .ok l ∧ (Opened l ↔ db f = some [[some (.bool true)]]) := by
  obtain ⟨lay, h4, h5⟩ := Option.map_eq_some_iff.1 h3
  obtain ⟨rows, h10, h11⟩ := hf f _ h1
  have hc : (Source.over w node vs db).clean f [] := by simp [Source.over, h2, Core.Rel.DocClean, h10]
  obtain ⟨t, u, rfl, h6, h7⟩ := ok f lay h4 [] hc res hr
  simp only [Source.over, h2, Option.getD_none, Core.Rel.Doc] at h6
  obtain ⟨u0, h8, h9⟩ := h6
  cases h10.symm.trans h8
  refine ⟨t, rfl, (first_values (by rw [h5]; rfl) (fun ρ hρ => ?_) h7).trans ?_⟩
  · simpa [Core.Row.full] using (Core.cellsTyped_full.2 (h11 ρ (h9.mem_iff.2 hρ)).typed).length
  · rw [h10, Option.some.injEq]
    exact ⟨fun e => List.perm_singleton.1 (e ▸ h9), fun e => List.perm_singleton.1 (e ▸ h9.symm)⟩

/-- 意味: 条件のあるノードで、条件のテーブルを読んだ結果があること。 -/
def Readable (T : Tables) (M : Meaning) (its : List (String × Item)) (g : Option Core.Gate) : Prop := ∀ g0, g = some g0 → ∃ res, seen T M its g0.flag res

/-- **What a node computes is a statement of its own**, on the trees as in the core: the statement as written, or the one that keeps the version before.
Where there is no version before, it computes nothing and has no rows. -/
theorem ran_ok {ι : Type} {w : ι → World} {node : ι → String} {S : ι → Tables} {M : ι → Meaning} (hfits : C.Fits db) (ok : ∀ i, TablesOk D (S i) (.over (w i) (node i) vs db)) {n : String} {s : Stmt} {g : Option Core.Gate} {cols : List (String × SqlType)} {r : Rel}
    (h2 : s.conv D = .ok (cols, r)) (h3 : (vs.plan r).type? C [] = some (cols.map (·.2))) (hg : Node.gated D C vs ⟨n, false, s, g⟩ (cols.map (·.2)) = true) :
    (∃ s' cols' r', s'.conv D = .ok (cols', r') ∧ cols'.map (·.2) = cols.map (·.2) ∧ s'.asRead = s.asRead ∧ (vs.plan r').type? C [] = some (cols.map (·.2)) ∧
      Core.Delivery.pick ⟨cols.map (·.2), s.asRead, g⟩ db (vs.plan r) = vs.plan r' ∧ ∀ i out,
        (Ran (S i) (M i) [] g s out → Written (S i) (M i) [] s' out) ∧
        (Readable (S i) (M i) [] g → Written (S i) (M i) [] s' out → Ran (S i) (M i) [] g s out)) ∨
    (Core.Delivery.pick ⟨cols.map (·.2), s.asRead, g⟩ db (vs.plan r) = .values (cols.map (·.2)) [] ∧ ∀ i out,
        (Ran (S i) (M i) [] g s out → out = .ok []) ∧ (Readable (S i) (M i) [] g → out = .ok [] → Ran (S i) (M i) [] g s out)) := by
  cases g with
  | none => exact .inl ⟨s, cols, r, h2, rfl, rfl, h3, rfl, fun _ _ => ⟨id, fun _ => id⟩⟩
  | some g =>
    simp only [Node.gated, Option.all_some, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hg
    obtain ⟨⟨⟨⟨-, g1⟩, g2⟩, g3⟩, g4⟩ := hg
    have hf := fun {i res} => flag_ok (res := res) hfits (ok i) g1 g2 g3
    by_cases ho : db g.flag = some [[some (.bool true)]]
    · refine .inl ⟨s, cols, r, h2, rfl, rfl, h3, by simp [Core.Delivery.pick, Core.Gate.open, ho], fun i out => ⟨?_, fun hr hw => ?_⟩⟩
      · rintro ⟨res, k1, k2⟩
        obtain ⟨l, rfl, k3⟩ := hf k1
        rcases k2 with k2 | k2
        · exact k2.2
        · exact absurd (k3.2 ho) k2.1
      · obtain ⟨res, k1⟩ := hr g rfl
        obtain ⟨l, rfl, k3⟩ := hf k1
        exact ⟨_, k1, .inl ⟨k3.2 ho, hw⟩⟩
    · cases hb : g.before with
      | none =>
        refine .inr ⟨by simp [Core.Delivery.pick, Core.Gate.open, ho, Core.Gate.idle, hb], fun i out => ⟨?_, fun hr hw => ?_⟩⟩
        · rintro ⟨res, k1, k2⟩
          obtain ⟨l, rfl, k3⟩ := hf k1
          rw [hb] at k2
          rcases k2 with k2 | k2
          · exact absurd (k3.1 k2.1) ho
          · exact k2.2
        · obtain ⟨res, k1⟩ := hr g rfl
          obtain ⟨l, rfl, k3⟩ := hf k1
          exact ⟨_, k1, .inr ⟨fun k => ho (k3.1 k), by rw [hb]; exact hw⟩⟩
      | some b =>
        rw [hb] at g4
        simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at g4
        obtain ⟨⟨⟨b1, b2⟩, -⟩, b4⟩ := g4
        split at b4
        · rename_i cols' m b5
          obtain ⟨rfl, b6⟩ := of_decide_eq_true b4
          have hp : vs.plan (.scan m) = .scan m := by simp [Views.plan, Core.Rel.inline, b2]
          refine .inl ⟨s.keeps m, cols', .scan m, b5, b6, rfl, by rw [hp]; simpa [Core.Rel.type?] using b1,
            by rw [hp]; simp [Core.Delivery.pick, Core.Gate.open, ho, Core.Gate.idle, hb], fun i out => ⟨?_, fun hr hw => ?_⟩⟩
          · rintro ⟨res, k1, k2⟩
            obtain ⟨l, rfl, k3⟩ := hf k1
            rw [hb] at k2
            rcases k2 with k2 | k2
            · exact absurd (k3.1 k2.1) ho
            · exact k2.2
          · obtain ⟨res, k1⟩ := hr g rfl
            obtain ⟨l, rfl, k3⟩ := hf k1
            exact ⟨_, k1, .inr ⟨fun k => ho (k3.1 k), by rw [hb]; exact hw⟩⟩
        · cases b4

theorem Agree.ran (h : Agree D0 D C T its vs db0 db) (hT : TablesOk D0 T db0) {n : String} {s : Stmt} {g : Option Core.Gate} {cols : List (String × SqlType)} {r : Rel}
    (h2 : s.conv D = .ok (cols, r)) (h3 : (vs.plan r).type? C [] = some (cols.map (·.2))) (hg : Node.gated D C vs ⟨n, false, s, g⟩ (cols.map (·.2)) = true) :
    (∃ s' cols' r', s'.conv D = .ok (cols', r') ∧ cols'.map (·.2) = cols.map (·.2) ∧ s'.asRead = s.asRead ∧ (vs.plan r').type? C [] = some (cols.map (·.2)) ∧
      Core.Delivery.pick ⟨cols.map (·.2), s.asRead, g⟩ db (vs.plan r) = vs.plan r' ∧ ∀ (w : World) (node : String) out,
        (Ran T (meaning D0 w node) its g s out → Written T (meaning D0 w node) its s' out) ∧
        (Readable T (meaning D0 w node) its g → Written T (meaning D0 w node) its s' out → Ran T (meaning D0 w node) its g s out)) ∨
    (Core.Delivery.pick ⟨cols.map (·.2), s.asRead, g⟩ db (vs.plan r) = .values (cols.map (·.2)) [] ∧ ∀ (w : World) (node : String) out,
        (Ran T (meaning D0 w node) its g s out → out = .ok []) ∧ (Readable T (meaning D0 w node) its g → out = .ok [] → Ran T (meaning D0 w node) its g s out)) :=
  match ran_ok (n := n) (w := fun i : World × String => i.1) (node := (·.2)) (S := fun i => seen T (meaning D0 i.1 i.2) its) (M := fun i => meaning D0 i.1 i.2) h.fits (fun i => h.tables_ok hT i.1 i.2) h2 h3 hg with
  | .inl ⟨s', cols', r', k1, k2, k3, k4, k5, k6⟩ => .inl ⟨s', cols', r', k1, k2, k3, k4, k5, fun w node => k6 (w, node)⟩
  | .inr ⟨k5, k6⟩ => .inr ⟨k5, fun w node => k6 (w, node)⟩

theorem varies_refl (E : RunWorld) : E.Varies E := ⟨rfl, fun s _ _ => ⟨s, rfl, rfl⟩⟩

theorem patch_run {n : String} (q : Rel) (ch : Choice) :
    q.run ((patch E' n w).at n) db ch n = q.run (⟨E'.env n, w.ext⟩ : World) db ch n :=
  run_local (E := patch E' n w) (E' := { E' with ext := w.ext }) rfl (fun s hs => by funext f a; simp [patch, hs]) q ch

/-- **What a node computes, whatever tables it reads that agree with the core**: its plan meets no error, and every result is one of the core. -/
theorem Agree.computes (h : Agree D0 D C T its vs db0 db) {n : String} (hw : (E.at n).Conforms D0.core.contracts) {d : Core.Delivery} {s : Stmt} {cols : List (String × SqlType)} {r : Rel}
    (k1 : s.conv D = .ok (cols, r)) (k2 : cols.map (·.2) = d.types) (k3 : s.asRead = d.asRead) (k4 : (vs.plan r).type? C [] = some d.types)
    (H : ∀ E', E.Varies E' → ∀ ch, ((vs.plan r).answer d (E'.at n) db ch n).errs = []) :
    r.DocClean (E.at n) (.over (E.at n) n vs db) n [] ∧ ∀ {S : Tables}, TablesOk D S (.over (E.at n) n vs db) → ∀ res, Stmt.Ev (meaning D (E.at n) n) S s res →
      ∃ t' : Table, res >>= s.written = .ok t' ∧ (∀ r ∈ t', r.Delivered d) ∧ ∃ w' ch, (E.at n).Varies w' ∧ ((vs.plan r).answer d w' db ch n).rows.Perm t' := by
  have key := answered (w := E.at n) (node := n) (q := vs.plan r) (d := d) (h.contracts ▸ hw) h.fits k4 fun w' hw' ch => by
    obtain ⟨hv1, hv2⟩ := varies_of hw'
    have := H _ hv1 ch
    rwa [hv2] at this
  have hd := Core.Rel.doc_inline (w := E.at n) (node := n) (vs := vs) (db := db) h.unread r
  refine ⟨(hd.2 []).2 key.1, fun hT res h6 => ?_⟩
  obtain ⟨t, rfl, h7, -⟩ := Stmt.sim k1 hT ((hd.2 []).2 key.1) h6
  exact key.2 t ((hd.1 [] t).1 h7) s ((Stmt.conv_types k1).trans k2) k3

/-- **After a node the rest is good on what it gave**, whatever the calls of the node answered. -/
theorem good_after {n : String} {d : Core.Delivery} {r : Rel} {t' : Table} {inv : Database → Prop} (rest : List Node) {cl' : Closure} {ns : List String} {ts : List SqlType} {C' : Core.Decls} (h5 : nodesConv (D.add n ns ts) C' vs rest = .ok cl') {w' : World}
    (H : Closure.Good (patch E' n w') vs ((n, .result r d) :: cl') db inv) (hE' : E.Varies E') (h8 : (E.at n).Varies w') {ch : Choice}
    (h9 : ((d.pick db (vs.plan r)).answer d w' db ch n).rows.Perm t') : Closure.Good E' vs cl' (db.set n t') inv := by
  have hday : E'.env n = w'.env := by rw [hE'.1]; exact h8.env.symm
  have hg := (Closure.good_table.1 H ch).2 _ (by
    have : (d.pick db (vs.plan r)).run ((patch E' n w').at n) db ch n = (d.pick db (vs.plan r)).run w' db ch n := by
      rw [patch_run, hday]
    simpa only [Rel.answer, this] using h9)
  refine good_local (E := patch E' n w') (E' := E') cl' (fun y hy => ⟨rfl, fun s hs => ?_⟩) hg
  have hn : y.1 ≠ n := by
    obtain ⟨i1, i2, -⟩ := nodesConv_names rest h5
    have : (y.1, y.2.isView) ∈ rest.map fun x => (x.name, x.isView) := i1 ▸ List.mem_map_of_mem hy
    obtain ⟨z, hz, e⟩ := List.mem_map.1 this
    rw [← (Prod.mk.inj e).1]
    exact (add_none (i2 z hz)).1
  funext f a; simp [patch, hs, hn]

/-- **A run of the nodes, as their trees say it, does not fail, and the core knows its result.** -/
theorem Nodes.sim (hT : TablesOk D0 T db0) (hE : E.Conforms D0.core.contracts) {inv : Database → Prop} :
    ∀ (nodes : List Node) {D : Decls} {C : Core.Decls} {its : List (String × Item)} {vs : Views} {db : Database} {cl : Closure} {res},
    Agree D0 D C T its vs db0 db → nodesConv D C vs nodes = .ok cl → (∀ E', E.Varies E' → Closure.Good E' vs cl db inv) →
    Nodes.Ev T (fun n => meaning D0 (E.at n) n) its nodes res →
    ∃ its' D' C' db', res = .ok its' ∧ Agree D0 D' C' T its' (Closure.views vs cl) db0 db' ∧ inv db'
  | [], _, _, _, _, _, _, _, hA, h, H, hv => by
    cases h; cases hv
    exact ⟨_, _, _, _, rfl, hA, Closure.good_nil.1 (H E (varies_refl E))⟩
  | ⟨n, v, st, g⟩ :: rest, D, C, its, vs, db, cl, res, hA, h, H, hv => by
    obtain ⟨h1, cols, r, cl', h2, h3, h4, hg, h⟩ := nodesConv_cons h
    rcases h with ⟨hx, h5, rfl⟩ | ⟨hx, h5, rfl⟩
    · cases hv with
      | view hv =>
        have := Nodes.sim hT hE rest (hA.view hT h2 h1 h4) h5 (fun E' hE' => Closure.good_view.1 (H E' hE')) hv
        exact this
      | table => cases hx
      | fail => cases hx
    · dsimp only at hx; subst hx
      let d : Core.Delivery := ⟨cols.map (·.2), st.asRead, g⟩
      have one : ∀ {out}, Ran T (meaning D0 (E.at n) n) its g st out →
          ∃ t' : Table, out = .ok t' ∧ (∀ r ∈ t', r.Delivered d) ∧
            ∃ w' ch, (E.at n).Varies w' ∧ ((d.pick db (vs.plan r)).answer d w' db ch n).rows.Perm t' := by
        intro out h0
        rcases hA.ran hT h2 h3 hg with ⟨s', cols', r', k1, k2, k3, k4, k5, k6⟩ | ⟨k5, k6⟩
        · obtain ⟨res0, h6, rfl⟩ := (k6 _ _ _).1 h0
          rw [show d.pick db (vs.plan r) = vs.plan r' from k5]
          rw [← meaning_externs hA.externs] at h6
          exact (hA.computes (hE n) (d := d) k1 k2 k3 k4 fun E' hv ch => by
            have := (Closure.good_table.1 (H _ hv) ch).1
            rwa [k5] at this).2 (by rw [meaning_externs hA.externs]; exact hA.tables_ok hT (E.at n) n) _ h6
        · refine ⟨[], (k6 _ _ _).1 h0, by simp, E.at n, .plain, ⟨rfl, fun s _ _ => ⟨s, rfl, rfl⟩⟩, ?_⟩
          rw [show d.pick db (vs.plan r) = _ from k5]; exact .refl _
      cases hv with
      | fail hw => obtain ⟨t', h6, -⟩ := one hw; cases h6
      | table hw hv =>
        obtain ⟨t', h6, h7, w', ch, h8, h9⟩ := one hw
        cases h6
        have := Nodes.sim (inv := inv) hT hE rest (hA.table h1 h7) h5 (fun E' hE' => good_after rest h5 (H _ (patch_varies hE' h8)) hE' h8 h9) hv
        exact this

/-! ## What the target holds -/

theorem Nodes.Ev.items {M : String → Meaning} : ∀ {nodes : List Node} {its its' : List (String × Item)}, Nodes.Ev T M its nodes (.ok its') →
    (∀ n ∉ nodes.map (·.name), its'.lookup n = its.lookup n) ∧ ((nodes.map (·.name)).Nodup → ∀ x ∈ nodes,
      if x.isView then its'.lookup x.name = some (.view x.stmt) else ∃ rows, its'.lookup x.name = some (.table rows))
  | [], _, _, h => by cases h; simp
  | x :: rest, its, its', h => by
    cases h with
    | view h =>
      obtain ⟨h1, h2⟩ := Nodes.Ev.items h
      refine ⟨fun n hn => ?_, fun hd y hy => ?_⟩
      · simp only [List.map_cons, List.mem_cons, not_or] at hn
        rw [h1 n hn.2, List.lookup_cons, beq_eq_false_iff_ne.2 hn.1]
      · simp only [List.map_cons, List.nodup_cons] at hd
        rcases List.mem_cons.1 hy with rfl | hy
        · simp [h1 _ hd.1]
        · exact h2 hd.2 y hy
    | table _ h =>
      obtain ⟨h1, h2⟩ := Nodes.Ev.items h
      refine ⟨fun n hn => ?_, fun hd y hy => ?_⟩
      · simp only [List.map_cons, List.mem_cons, not_or] at hn
        rw [h1 n hn.2, List.lookup_cons, beq_eq_false_iff_ne.2 hn.1]
      · simp only [List.map_cons, List.nodup_cons] at hd
        rcases List.mem_cons.1 hy with rfl | hy
        · simp [h1 _ hd.1]
        · exact h2 hd.2 y hy

theorem content_view {M : Meaning} {n : String} {r} {s : Stmt} : ∀ {its : List (String × Item)}, its.lookup n = some (.view s) →
    Content T M its n r → ∃ res, Raw T M its n res ∧ r = res >>= s.read.written
  | (m, i) :: its, hl, h => by
    unfold Content at h; unfold Raw
    by_cases e : n = m
    · subst e; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl; subst hl
      simpa [Written, Stmt.ev_read] using h
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hl
      rw [ite_eq_right e] at h; simp only [e, ↓reduceIte]
      exact content_view hl h

/-- Views alone change nothing. -/
theorem views_good : ∀ (cl : Closure) {vs : Views}, cl.all (·.2.isView) = true → Closure.Good E vs cl db (· = db)
  | [], _, _ => Closure.good_nil.2 rfl
  | (_, .view ..) :: rest, _, h => Closure.good_view.2 (views_good rest h)
  | (_, .result ..) :: _, _, h => by simp [Core.Node.isView] at h

/-- The plan of a view in a closure of views. -/
theorem nodesConv_view : ∀ (nodes : List Node) {D : Decls} {vs : Views} {cl : Closure}, nodesConv D C vs nodes = .ok cl →
    (∀ x ∈ nodes, x.isView = true) →
    (∀ n ∉ nodes.map (·.name), (Closure.views vs cl).lookup n = vs.lookup n) ∧
    ∀ x ∈ nodes, ∃ plan, (Closure.views vs cl).lookup x.name = some plan ∧ plan.type? C [] = some x.stmt.types ∧ cl.deliveryOf x.name = x.stmt.read.delivery
  | [], _, _, _, h, _ => by cases h; exact ⟨fun _ _ => rfl, nofun⟩
  | x :: rest, D, vs, cl, h, hv => by
    have hnd := (nodesConv_names _ h).2.2
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨h1, cols, r, cl', h2, h3, h4, hg, h⟩ := nodesConv_cons h
    rcases h with ⟨-, h5, rfl⟩ | ⟨hx, -⟩
    · obtain ⟨i1, i2⟩ := nodesConv_view rest h5 fun y hy => hv y (.tail _ hy)
      refine ⟨fun n hn => ?_, fun y hy => ?_⟩
      · simp only [List.map_cons, List.mem_cons, not_or] at hn
        exact (i1 n hn.2).trans (by rw [List.lookup_cons, beq_eq_false_iff_ne.2 hn.1])
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨_, (i1 _ hnd.1).trans (by simp), Stmt.conv_types h2 ▸ h3, by simp [Closure.deliveryOf, Core.Node.delivery, Stmt.delivery, Stmt.read, Stmt.types, ← Stmt.conv_types h2]⟩
        · obtain ⟨p, h6, h7, h8⟩ := i2 y hy
          have e : y.name ≠ x.name := fun e => hnd.1 (e ▸ List.mem_map_of_mem hy)
          exact ⟨p, h6, h7, by simpa [Closure.deliveryOf, List.lookup_cons, beq_eq_false_iff_ne.2 e] using h8⟩
    · simp [hv x (.head _)] at hx

/-- 題名: 変換した形式モデルで成り立つことは、解析器の木が表すパイプラインのどの実行でも成り立つ

**What is established for the converted pipeline holds for the pipeline of the trees.** Where every run of the
converted closure succeeds and satisfies `post`, in every world with the same possible answers, no run of
the pipeline that the resolved trees describe fails, and every content of the target it permits satisfies `post`.

意味: 変換が受け付けたパイプラインについて、形式モデルの上で検証が成立したなら（成功し、失敗せず、対象の行が `post` を満たすなら）、
変換の前の、解析器の木の意味（`Pipeline.Ev`）で許されるどの実行も、失敗せず、対象の行は `post` を満たす。

木の意味で許される実行が必ずあることは、`Pipeline.run` が示す。

変数:
* `D` — 変換が使う宣言
* `nodes` — 依存の順に並べた、ノードの解析木
* `target` — 対象のノードの名前
* `cl` — 変換した閉包
* `T`、`db` — 外部の入力テーブルの、木の側と形式モデルの側での内容
* `E` — 日付と、外部の処理の答え -/
theorem Pipeline.preserved {D : Decls} {nodes : List Node} {target : String} {cl : Closure} {T : Tables} {db : Database} {post : Table → Prop}
    (h : Pipeline.conv D nodes target = .ok cl) (hE : E.Conforms D.core.contracts) (hf : D.core.Fits db) (hT : TablesOk D T db)
    (H : ∀ E', E.Varies E' → Closure.Holds E' cl target db post) {res}
    (hv : Pipeline.Ev T (fun n => meaning D (E.at n) n) nodes target res) : ∃ t, res = .ok t ∧ post t := by
  have hA : Agree D D D.core T [] [] db db := {
    externs := ⟨rfl, rfl⟩, contracts := rfl, fits := hf
    known := fun n hn => by simpa [Decls.core] using hn
    views := nofun, old := fun _ _ => ⟨rfl, rfl, rfl⟩, new := fun _ hn => absurd rfl hn, tables := nofun }
  unfold Pipeline.conv at h
  split at h
  · rw [bind_ok] at h; obtain ⟨_, h, -⟩ := h; simp at h
  · rename_i x hx
    simp only [refuse_else] at h
    obtain ⟨hw, h⟩ := h
    have hmem := List.mem_of_find?_eq_some hx
    obtain rfl : x.name = target := by simpa using List.find?_some hx
    obtain ⟨n1, -, n3⟩ := nodesConv_names _ h
    cases hb : x.isView with
    | false =>
      have hm : (x.name, false) ∈ cl.map fun x => (x.1, x.2.isView) := by rw [n1, ← hb]; exact List.mem_map_of_mem hmem
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have g1 : cl.all (·.2.isView) = false := List.all_eq_false.2 ⟨y, hy, by simp [e2]⟩
      have g2 : Closure.hasTable cl x.name = true := List.any_eq_true.2 ⟨y, hy, by simp [e1, e2]⟩
      have g := fun res => Nodes.sim (D0 := D) (E := E) (res := res) hT hE nodes hA h fun E' hE' => (Closure.holds_table g1 g2).1 (H E' hE')
      cases hv with
      | fail hv => obtain ⟨_, _, _, _, e, _⟩ := g _ hv; cases e
      | content hv hc =>
        obtain ⟨its', D', C', db', e, a, t, ht, hp⟩ := g _ hv
        cases e
        have := (Nodes.Ev.items hv).2 n3 x hmem
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at this
        obtain ⟨rows, hr⟩ := this
        obtain rfl := content_table hr hc
        obtain rfl : rows = t := Option.some.inj ((a.tables _ _ hr).symm.trans ht)
        exact ⟨_, rfl, hp⟩
    | true =>
      have hall : ∀ y ∈ nodes, y.isView = true := by simpa [hb] using hw
      have g1 : cl.all (·.2.isView) = true := by
        refine List.all_eq_true.2 fun y hy => ?_
        have : (y.1, y.2.isView) ∈ nodes.map fun x => (x.name, x.isView) := n1 ▸ List.mem_map_of_mem hy
        obtain ⟨z, hz, e⟩ := List.mem_map.1 this
        rw [← (Prod.mk.inj e).2]; exact hall z hz
      obtain ⟨plan, h1, h2, h3⟩ := (nodesConv_view nodes h hall).2 x hmem
      have g := fun res => Nodes.sim (D0 := D) (E := E) (res := res) hT hE nodes hA h fun E' _ => views_good cl g1
      have H' := fun E' hE' => (Closure.holds_view g1 h1).1 (H E' hE')
      rw [h3] at H'
      cases hv with
      | fail hv => obtain ⟨_, _, _, _, e, _⟩ := g _ hv; cases e
      | content hv hc =>
        obtain ⟨its', D', C', db', e, a, rfl⟩ := g _ hv
        cases e
        have hi := (Nodes.Ev.items hv).2 n3 x hmem
        simp only [hb, ↓reduceIte] at hi
        obtain ⟨res0, h4, rfl⟩ := content_view hi hc
        have key := answered (w := E.at x.name) (node := x.name) (d := x.stmt.read.delivery) (hE x.name) hf h2 fun w' hw ch => by
          obtain ⟨hv1, hv2⟩ := varies_of hw
          have := (H' _ hv1 ch).1
          rwa [hv2] at this
        obtain ⟨_, ts, -, h5⟩ := a.new x.name (by simp [hi])
        obtain ⟨t, rfl, h6, -⟩ := h5 (E.at x.name) x.name [] (by simpa only [Source.over, h1, Option.getD_some] using key.1) _ h4
        obtain ⟨t', h7, -, w', ch, h8, h9⟩ := key.2 t (by simpa only [Source.over, h1, Option.getD_some] using h6) x.stmt.read rfl rfl
        obtain ⟨hv1, hv2⟩ := varies_of h8
        exact ⟨t', h7, (H' _ hv1 ch).2 t' (by rw [hv2]; exact h9)⟩

end Flowtract.GoogleSql.Tree
