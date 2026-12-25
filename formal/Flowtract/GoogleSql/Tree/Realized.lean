import Flowtract.GoogleSql.Tree.RealTree
import Flowtract.GoogleSql.Tree.Near
import Flowtract.GoogleSql.Tree.PipelineRun
import Flowtract.GoogleSql.Core.Written
import Flowtract.GoogleSql.Core.Cause

/-!
# Flowtract.GoogleSql.Tree.Realized — a success of the pipeline as written is one the trees permit

`Pipeline.preserved` goes from the trees to the core: nothing the trees permit is missing there. `Pipeline.realized`
goes back, for the run in which every condition stays where the query has it (`Closure.written`): the rows of
its success are rows a run of the trees gives, in the same world. So a counterexample confirmed on such a run is
one of the SQL as its trees say it, not an artefact of the conversion.

That a failure of that run is a failure the trees permit, too, is `Tree.Failed`.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World RunWorld Site Callee Args Row Source Database Err Value Table Each Rel Views Closure SqlType Choice Step Near)

variable {D D0 : Decls} {w : World} {node : String} {T : Tables} {x' : Site → Callee → Args → Except Err Table}

/-! ## One statement -/

/-- **A table of a success of a converted statement is a result its tree permits**, whatever the order of its rows. -/
theorem Stmt.real {G : Core.Reading} (hk : D.Known) (hG : G.width = D.core.width) (hT : TablesReal D T G) {s : Stmt} {cols : List (String × SqlType)} {r : Rel}
    (h : s.conv D = .ok (cols, r)) {ρo : Row} {t : Table} (hr : r.Runs w G node ρo t) :
    Stmt.Ev (meaning D w node) T s (.ok t) ∧ ∀ ρ ∈ t, ρ.length = (cols.map (·.2)).length := by
  replace h : (s.plain D.externs).convPlain D = .ok (cols, r) := Stmt.conv_ok h
  rw [Stmt.plain_ev]
  generalize s.plain D.externs = s at h ⊢
  simp only [Stmt.convPlain, bind_ok] at h
  obtain ⟨q, h1, ts, h3, ps, h2, h⟩ := h
  generalize hr' : (if ps = List.range q.cols.length then q.rel else Rel.project (ps.map .col) q.rel) = r' at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨u, h4, h5⟩ := select_runs hr'.symm hr
    obtain ⟨l, t', h6, h7, h8, -⟩ := Scan.real (x := .mk T []) (W := []) hk hG ⟨hT, trivial⟩ s.scan h1 .empty ρo u (Sees.empty _ _) h4
    have h6 := perm_of_order h6
    have hp := (h6.map _).trans (h5 fun ρ hρ => by simpa [slots] using Rows.length_mem h8 ρ (h6.mem_iff.2 hρ))
    have hv : l.mapM (Asn.vals · (s.output.map (·.2.id))) = some (t'.map (at_ w ρo ps)) :=
      mapM_some.2 (Each.map_right.1 (Each.mono (fun _ _ h => by
        have := vals_place (w := w) (ρo := ρo) h (cs := s.output.map (·.2)) (Each.map_left.1 (mapM_ok h2))
        rwa [List.map_map] at this) h8))
    refine ⟨.rows h7 hv hp.symm, fun ρ hρ => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 (hp.mem_iff.2 hρ)
    rw [at_length, List.length_map, List.length_zip, List.length_map, ← (mapM_ok h3).length, ← (mapM_ok h2).length]
    simp
  · simp at h

/-- What a query delivers without an error. -/
theorem delivers {d : Core.Den} {cols : Core.Delivery} (h : (d.deliver cols).ok = true) :
    d.ok = true ∧ (∀ r ∈ d.rows, Core.Row.give r cols ≠ none) ∧ (d.deliver cols).rows = d.rows.filterMap (Core.Row.give · cols) := by
  unfold Core.Den.deliver at h
  cases hk : d.ok with
  | false => simp [hk] at h
  | true =>
    simp only [hk, Bool.true_and, Bool.not_eq_true', List.any_eq_false, Option.isNone_iff_eq_none] at h
    exact ⟨rfl, h, rfl⟩

/-- **What a query delivers as written is what its statement delivers**, in any order of the rows. The answers to ill-typed calls do not matter. -/
theorem written_real_near {C : Core.Decls} {db : Database} {vs : Views} (hun : ∀ n p, vs.lookup n = some p → Core.workName ∉ p.tables) (hk : D.Known) (hc : C.width = D.core.width)
    (hT : TablesReal D T (C.runsOver ⟨w.env, x'⟩ node vs db)) (hw : w.Conforms C.contracts) (hx : Near C w x') (hf : C.Fits db) {s : Stmt}
    {cols : List (String × SqlType)} {r : Rel} (h : s.conv D = .ok (cols, r))
    (ht : (vs.plan r).type? C [] = some (cols.map (·.2))) {ch : Choice} (hok : ((vs.plan r).writtenAnswer ⟨cols.map (·.2), s.asRead, none⟩ w db ch node).ok = true)
    {rows : Table} (hp : rows.Perm ((vs.plan r).writtenAnswer ⟨cols.map (·.2), s.asRead, none⟩ w db ch node).rows) :
    (∃ t, Stmt.Ev (meaning D ⟨w.env, x'⟩ node) T s (.ok t) ∧ s.written t = .ok rows) ∧ ∀ r ∈ rows, r.Delivered ⟨cols.map (·.2), s.asRead, none⟩ := by
  obtain ⟨h1, h2, h3⟩ := delivers hok
  have ho : Row.Typed [] [] := by simp [Core.Row.Typed, Core.Datum.FieldsHaveType]
  have h4 := (Core.Rel.runs_inline hun r _ _).1 (Core.Rel.den_runs_near hw hx hf (vs.plan r) (s := (.top node)) ht ho rfl h1)
  have h5 := (Core.Rel.den_typed hw hf _ ht ch (.top node) (Core.cellsTyped_full.2 ho)).rows
  change r.Runs _ _ node [] ((vs.plan r).den w db ch (.top node) []).rows at h4
  change ∀ ρ ∈ ((vs.plan r).den w db ch (.top node) []).rows, _ at h5
  rw [show (vs.plan r).writtenAnswer ⟨cols.map (·.2), s.asRead, none⟩ w db ch node = ((vs.plan r).den w db ch (.top node) []).deliver ⟨cols.map (·.2), s.asRead, none⟩ from rfl, h3] at hp
  generalize ((vs.plan r).den w db ch (.top node) []).rows = t at h2 h4 h5 hp
  obtain ⟨t', h6, h7⟩ := perm_back (mapM_some.1 (mapM_filterMap h2)) hp.symm
  refine ⟨⟨t', (Stmt.real hk hc hT h (h4.perm _ _ _ h6.symm)).1, ?_⟩, fun r hr => ?_⟩
  · simp only [Stmt.written, Stmt.delivery, Stmt.conv_types h, mapM_some.2 h7]
  · obtain ⟨r0, h8, h9⟩ := List.mem_filterMap.1 (hp.mem_iff.1 hr)
    exact .of_give (h5 r0 h8) h9

theorem written_real {C : Core.Decls} {db : Database} {vs : Views} (hun : ∀ n p, vs.lookup n = some p → Core.workName ∉ p.tables) (hk : D.Known) (hc : C.width = D.core.width) (hT : TablesReal D T (C.runsOver w node vs db))
    (hw : w.Conforms C.contracts) (hf : C.Fits db) {s : Stmt} {cols : List (String × SqlType)} {r : Rel} (h : s.conv D = .ok (cols, r))
    (ht : (vs.plan r).type? C [] = some (cols.map (·.2))) {ch : Choice} (hok : ((vs.plan r).writtenAnswer ⟨cols.map (·.2), s.asRead, none⟩ w db ch node).ok = true)
    {rows : Table} (hp : rows.Perm ((vs.plan r).writtenAnswer ⟨cols.map (·.2), s.asRead, none⟩ w db ch node).rows) :
    (∃ t, Stmt.Ev (meaning D w node) T s (.ok t) ∧ s.written t = .ok rows) ∧ ∀ r ∈ rows, r.Delivered ⟨cols.map (·.2), s.asRead, none⟩ :=
  written_real_near (x' := w.ext) hun hk hc hT hw (fun _ _ _ _ _ => rfl) hf h ht hok hp

/-- Whether a statement is run on some paths only says nothing about how its rows are delivered. -/
theorem written_gate {q : Rel} {db : Database} {ch : Choice} {ts : List SqlType} {b : Bool} {g : Option Core.Gate} :
    q.writtenAnswer ⟨ts, b, g⟩ w db ch node = q.writtenAnswer ⟨ts, b, none⟩ w db ch node := by cases b <;> rfl

theorem delivered_gate {r : Row} {ts : List SqlType} {b : Bool} {g : Option Core.Gate} : r.Delivered ⟨ts, b, none⟩ ↔ r.Delivered ⟨ts, b, g⟩ := by cases b <;> rfl

/-! ## The names so far -/

theorem seen_same {M : Meaning} {n : String} {r} : ∀ {its : List (String × Item)}, its.lookup n = none → T n r → seen T M its n r
  | [], _, h => h
  | (m, i) :: its, hl, h => by
    by_cases e : n = m
    · subst e; simp at hl
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hl
      unfold seen; rw [ite_eq_right e]; exact seen_same hl h

theorem seen_raw {M : Meaning} {n : String} {r} : ∀ {its : List (String × Item)}, its.lookup n ≠ none → Raw T M its n r →
    seen T M its n (r.map (·.map store))
  | [], hl, _ => absurd rfl hl
  | (m, i) :: its, hl, h => by
    unfold Raw at h; unfold seen
    by_cases e : n = m
    · rw [ite_eq_left e]; simp only [e, ↓reduceIte] at h
      cases i with
      | table rows => cases h; rfl
      | view s => exact ⟨r, h, rfl⟩
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hl
      rw [ite_eq_right e]; simp only [e, ↓reduceIte] at h
      exact seen_raw hl h

theorem raw_content {M : Meaning} {n : String} {res} {s : Stmt} : ∀ {its : List (String × Item)}, its.lookup n = some (.view s) →
    Raw T M its n res → Content T M its n (res >>= s.read.written)
  | (m, i) :: its, hl, h => by
    unfold Raw at h; unfold Content
    by_cases e : n = m
    · subst e; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl; subst hl
      simp only [↓reduceIte] at h ⊢; exact ⟨res, Stmt.ev_read.2 h, rfl⟩
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hl
      rw [ite_eq_right e]; simp only [e, ↓reduceIte] at h
      exact raw_content hl h

theorem content_rows {M : Meaning} {n : String} {rows} : ∀ {its : List (String × Item)}, its.lookup n = some (.table rows) →
    Content T M its n (.ok rows)
  | (m, i) :: its, hl => by
    unfold Content
    by_cases e : n = m
    · subst e; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl; subst hl
      simp
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hl
      rw [ite_eq_right e]; exact content_rows hl

/-- Rows that were all written can be rearranged before the writing. -/
theorem mapM_perm {α β : Type} {f : α → Option β} {y y' : List β} (h : y.Perm y') : ∀ {x : List α}, x.mapM f = some y →
    ∃ x', x.Perm x' ∧ x'.mapM f = some y' := by
  induction h with
  | nil => exact fun h => ⟨_, .refl _, h⟩
  | cons b _ ih =>
    intro x h
    cases x with
    | nil => simp at h
    | cons a x =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, List.cons.injEq] at h
      obtain ⟨_, h1, _, h2, rfl, rfl⟩ := h
      obtain ⟨x', h3, h4⟩ := ih h2
      exact ⟨a :: x', h3.cons a, by simp [h1, h4]⟩
  | swap b c l =>
    intro x h
    match x, h with
    | [], h => simp at h
    | [_], h => simp [Option.bind_eq_some_iff] at h
    | a :: a' :: x, h =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, List.cons.injEq] at h
      obtain ⟨_, h1, _, ⟨_, h2, _, h3, rfl⟩, rfl, e⟩ := h
      cases e
      exact ⟨a' :: a :: x, .swap .., by simp [h1, h2, h3]⟩
  | trans _ _ ih1 ih2 =>
    intro x h
    obtain ⟨x1, h1, h2⟩ := ih1 h
    obtain ⟨x2, h3, h4⟩ := ih2 h2
    exact ⟨x2, h1.trans h3, h4⟩

/-- The order of the rows a view shows says nothing. -/
theorem content_perm {M : Meaning} {n : String} {s : Stmt} {t t' : List (List Value)} (hp : t.Perm t') : ∀ {its : List (String × Item)},
    its.lookup n = some (.view s) → Content T M its n (.ok t) → Content T M its n (.ok t')
  | (m, i) :: its, hl, h => by
    unfold Content at h ⊢
    by_cases e : n = m
    · subst e; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl; subst hl
      simp only [↓reduceIte] at h ⊢
      obtain ⟨res, h1, h2⟩ := h
      cases res with
      | error e => cases h2
      | ok u =>
        cases h1 with
        | rows a b c =>
          have h2 : u.mapM (Core.Row.give · s.read.delivery) = some t := by
            simp only [Bind.bind, Except.bind, Stmt.written] at h2
            split at h2 <;> simp_all
          obtain ⟨u', h3, h4⟩ := mapM_perm hp h2
          exact ⟨.ok u', .rows a b (h3.symm.trans c), by simp [Bind.bind, Except.bind, Stmt.written, h4]⟩
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hl
      rw [ite_eq_right e] at h ⊢; exact content_perm hp hl h

variable {C : Core.Decls} {its : List (String × Item)} {vs : Views} {db0 db : Database}

/-- 意味: 中核の側で名前を読んで得られるどのテーブルも、行の順を除いて、解析器の木の側でその名前に許される結果であること。 -/
def Shows (D0 : Decls) (C : Core.Decls) (T : Tables) (its : List (String × Item)) (vs : Views) (db : Database) (D : Decls) : Prop :=
  ∀ n, its.lookup n ≠ none → ∀ (w : World) (node : String) (ρo : Row) (t : Table), (C.runsOver w node vs db).gives n ρo t →
    ∃ t', t'.Perm t ∧ Raw T (meaning D0 w node) its n (.ok t') ∧ ∀ l, D.tables n = some l → ∀ ρ ∈ t', ρ.length = l.types.length

theorem Agree.tables_real (h : Agree D0 D C T its vs db0 db) (hs : Shows D0 C T its vs db D) (hT : TablesOk D0 T db0) (hR : TablesRun D0 T) (w : World)
    (node : String) : TablesReal D (seen T (meaning D0 w node) its) (C.runsOver w node vs db) := by
  intro n l hl ρo u hr
  cases hi : its.lookup n with
  | none =>
    obtain ⟨h1, h2, h3⟩ := h.old n hi
    simp only [Core.Decls.runsOver, h2, Option.getD_none, Core.Rel.Runs, Core.Decls.reading] at hr
    obtain ⟨u0, h4, h5⟩ := hr
    obtain ⟨res, h6, -⟩ := hR n l (h1 ▸ hl)
    obtain ⟨t, u1, rfl, h7, h8⟩ := hT n l (h1 ▸ hl) ρo ⟨u0, h3 ▸ h4⟩ res h6
    obtain rfl : u1 = u0 := Option.some.inj (h7.symm.trans (h3 ▸ h4))
    exact ⟨t, u1, h5, seen_same hi h6, h8⟩
  | some i =>
    have hi : its.lookup n ≠ none := by simp [hi]
    obtain ⟨ns, ts, h1, -⟩ := h.new n hi
    obtain ⟨t', h2, h3, h4⟩ := hs n hi w node ρo u hr
    refine ⟨_, t', h2, seen_raw hi h3, Each.map_left.1 (Each.same fun ρ hρ => ⟨h4 l hl ρ hρ, fun i p hp => ?_⟩)⟩
    have hi := h4 l hl ρ hρ
    cases h1.symm.trans hl
    simp only [whole, List.getElem?_map, Option.map_eq_some_iff, Option.some.injEq, exists_eq_right] at hp hi
    obtain ⟨hp1, hp2⟩ := List.getElem?_eq_some_iff.1 hp
    simp only [List.getElem_range, List.length_range] at hp1 hp2
    subst hp2
    exact ⟨ρ[i], List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)⟩

theorem Agree.shows_view (h : Agree D0 D C T its vs db0 db) (hs : Shows D0 C T its vs db D) (hT : TablesOk D0 T db0) (hR : TablesRun D0 T) (hk : D.Known)
    (hc : C.width = D.core.width) {n : String} {s : Stmt} {cols : List (String × SqlType)} {r : Rel} (h1 : s.conv D = .ok (cols, r)) :
    Shows D0 C T ((n, .view s) :: its) ((n, vs.plan r) :: vs) db (D.add n (cols.map (·.1)) (cols.map (·.2))) := by
  intro m hm w node ρo t ht
  by_cases e : m = n
  · subst e
    simp only [Core.Decls.runsOver, List.lookup_cons, beq_self_eq_true, Option.getD_some] at ht
    obtain ⟨h2, h3⟩ := Stmt.real hk hc (h.tables_real hs hT hR w node) h1 ((Core.Rel.runs_inline h.unread r ρo t).1 ht)
    rw [meaning_externs h.externs] at h2
    exact ⟨t, .refl _, by unfold Raw; simpa using h2, fun l hl => by simp only [Decls.add, ↓reduceIte, Option.some.injEq] at hl; subst hl; exact h3⟩
  · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hm
    simp only [Core.Decls.runsOver, List.lookup_cons, beq_eq_false_iff_ne.2 e] at ht
    obtain ⟨t', h2, h3, h4⟩ := hs m hm w node ρo t ht
    exact ⟨t', h2, by unfold Raw; rwa [ite_eq_right e], by simpa only [Decls.add, e, ↓reduceIte] using h4⟩

theorem leaveTable_width {C : Core.Decls} {n : String} {d : Core.Delivery} : (leaveTable C n d).width = C.width := by
  obtain ⟨ts, _ | _⟩ := d <;> rfl

theorem Agree.shows_table (h : Agree D0 D C T its vs db0 db) (hs : Shows D0 C T its vs db D) {n : String} {ns : List String} {d : Core.Delivery} {rows : Table}
    (hn : D.tables n = none) (hr : ∀ r ∈ rows, r.Delivered d) :
    Shows D0 (leaveTable C n d) T ((n, .table rows) :: its) vs (db.set n rows) (D.add n ns d.types) := by
  obtain ⟨f1, f2, f3⟩ := h.fresh hn
  intro m hm w node ρo t ht
  by_cases e : m = n
  · subst e
    simp only [Core.Decls.runsOver, f2, Option.getD_none, Core.Rel.Runs, Core.Decls.reading, Database.set, ↓reduceIte, Option.some.injEq] at ht
    obtain ⟨_, rfl, h2⟩ := ht
    exact ⟨rows, h2, by unfold Raw; simp, fun l hl ρ hρ => by
      simp only [Decls.add, ↓reduceIte, Option.some.injEq] at hl; subst hl
      simpa [Core.Row.full] using (Core.cellsTyped_full.2 (hr ρ hρ).typed).length⟩
  · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hm
    have same : (C.runsOver w node vs db).gives m ρo t := by
      refine (Core.Rel.runs_same (G := (leaveTable C n d).reading (db.set n rows)) (G' := C.reading db) leaveTable_width _ (fun k hk o t => ?_) ρo t).1 ht
      have hk : k ≠ n := by
        rintro rfl
        cases hv : vs.lookup m with
        | none => rw [hv] at hk; exact e (List.mem_singleton.1 hk).symm
        | some p => rw [hv] at hk; have := (h.views m p hv).2 _ hk; simp [f3] at this
      simp [Core.Decls.reading, Database.set, hk]
    obtain ⟨t', h2, h3, h4⟩ := hs m hm w node ρo t same
    exact ⟨t', h2, by unfold Raw; rwa [ite_eq_right e], by simpa only [Decls.add, e, ↓reduceIte] using h4⟩

/-- What the condition of a node reads is there. -/
theorem Agree.readable (h : Agree D0 D C T its vs db0 db) (hs : Shows D0 C T its vs db D) (hT : TablesOk D0 T db0) (hR : TablesRun D0 T) {w : World}
    {node : String} {x : Node} {ts : List SqlType} (hg : x.gated D C vs ts = true) : Readable T (meaning D0 w node) its x.gate := by
  rintro g hx
  simp only [Node.gated, hx, Option.all_some, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hg
  obtain ⟨⟨⟨⟨-, g1⟩, g2⟩, g3⟩, -⟩ := hg
  obtain ⟨lay, h4, -⟩ := Option.map_eq_some_iff.1 g3
  obtain ⟨rows, h10, -⟩ := h.fits _ _ g1
  obtain ⟨t, u, -, h5, -⟩ := h.tables_real hs hT hR w node _ lay h4 [] rows (by
    simp only [Core.Decls.runsOver, g2, Option.getD_none, Core.Rel.Runs, Core.Decls.reading]
    exact ⟨rows, h10, .refl _⟩)
  exact ⟨_, h5⟩

/-! ## The nodes one after the other -/

variable {E : RunWorld}

/-- **A success of the nodes as written is a run of the nodes as their trees say it.** -/
theorem Nodes.real (hT : TablesOk D0 T db0) (hR : TablesRun D0 T) (hE : E.Conforms D0.core.contracts) (hk : D0.Known) :
    ∀ (nodes : List Node) {D : Decls} {C : Core.Decls} {its : List (String × Item)} {vs : Views} {db : Database} {cl : Closure} {st : Nat → Step},
    Agree D0 D C T its vs db0 db → Shows D0 C T its vs db D → D.contracts = D0.contracts → nodesConv D C vs nodes = .ok cl →
    (Closure.writtenNodes E vs cl st db).ok = true →
    ∃ its' D' C', Nodes.Ev T (fun n => meaning D0 (E.at n) n) its nodes (.ok its') ∧
      Agree D0 D' C' T its' (Closure.views vs cl) db0 (Closure.writtenNodes E vs cl st db).db ∧
      Shows D0 C' T its' (Closure.views vs cl) (Closure.writtenNodes E vs cl st db).db D' ∧ C'.contracts = D0.contracts
  | [], _, _, _, _, _, _, _, hA, hs, _, h, _ => by
    cases h; exact ⟨_, _, _, .nil, hA, hs, hA.contracts⟩
  | ⟨n, v, st, g⟩ :: rest, D, C, its, vs, db, cl, ch, hA, hs, hc, h, hok => by
    obtain ⟨h1, cols, r, cl', h2, h3, h4, hg, h⟩ := nodesConv_cons h
    have hw : C.width = D.core.width := by
      have : C.contracts = D.core.contracts := hA.contracts.trans hc.symm
      funext f; unfold Core.Decls.width Core.Decls.contract?; rw [this]
    have hk' : D.Known := by
      obtain ⟨t, e, c, m⟩ := D
      obtain ⟨t', e', c', m'⟩ := D0
      obtain ⟨rfl, rfl⟩ := hA.externs
      cases hc; exact hk
    rcases h with ⟨hx, h5, rfl⟩ | ⟨hx, h5, rfl⟩ <;> dsimp only at hx <;> subst hx
    · obtain rfl := Node.gated_view hg
      obtain ⟨its', D', C', h6, h7⟩ := Nodes.real hT hR hE hk rest (hA.view hT h2 h1 h4) (hA.shows_view hs hT hR hk' hw h2) hc h5 hok
      exact ⟨its', D', C', .view h6, h7⟩
    · unfold Closure.writtenNodes at hok ⊢
      dsimp only at hok ⊢
      cases hd : ((Core.Delivery.pick ⟨cols.map (·.2), st.asRead, g⟩ db (vs.plan r)).writtenAnswer ⟨cols.map (·.2), st.asRead, g⟩ (E.at n) db (ch 0).choice n).ok with
      | false => simp [hd] at hok
      | true =>
        simp only [hd, ↓reduceIte] at hok ⊢
        have ⟨h6, h8⟩ : Ran T (meaning D0 (E.at n) n) its g st (.ok ((ch 0).stored.run
            ((Core.Delivery.pick ⟨cols.map (·.2), st.asRead, g⟩ db (vs.plan r)).writtenAnswer ⟨cols.map (·.2), st.asRead, g⟩ (E.at n) db (ch 0).choice n).rows)) ∧
            ∀ ρ ∈ (ch 0).stored.run
              ((Core.Delivery.pick ⟨cols.map (·.2), st.asRead, g⟩ db (vs.plan r)).writtenAnswer ⟨cols.map (·.2), st.asRead, g⟩ (E.at n) db (ch 0).choice n).rows,
              Core.Row.Delivered ρ ⟨cols.map (·.2), st.asRead, g⟩ := by
          have hb := hA.readable hs hT hR (w := E.at n) (node := n) hg
          have hp := (ch 0).stored.perm ((Core.Delivery.pick ⟨cols.map (·.2), st.asRead, g⟩ db (vs.plan r)).writtenAnswer ⟨cols.map (·.2), st.asRead, g⟩ (E.at n) db (ch 0).choice n).rows
          generalize (ch 0).stored.run _ = rows at hp ⊢
          rcases hA.ran hT h2 h3 hg with ⟨s', cols', r', k1, k2, k3, k4, k5, k6⟩ | ⟨k5, k6⟩
          · rw [k5, written_gate, ← k2, ← k3] at hd hp
            obtain ⟨⟨t, h6, h7⟩, h8⟩ := written_real hA.unread hk' hw (hA.tables_real hs hT hR (E.at n) n) (hA.contracts ▸ hE n) hA.fits k1 (k2 ▸ k4) hd hp
            rw [meaning_externs hA.externs] at h6
            exact ⟨(k6 _ _ _).2 hb ⟨_, h6, h7.symm⟩, fun ρ hρ => k2 ▸ k3 ▸ delivered_gate.1 (h8 ρ hρ)⟩
          · rw [k5] at hp
            obtain rfl := List.perm_nil.1 hp
            exact ⟨(k6 _ _ _).2 hb rfl, nofun⟩
        obtain ⟨its', D', C', h9, h10⟩ := Nodes.real hT hR hE hk rest (hA.table (ns := cols.map (·.1)) h1 h8) (hA.shows_table hs h1 h8) hc h5 hok
        exact ⟨its', D', C', .table h6 h9, h10⟩

theorem views_written : ∀ (cl : Closure) {vs : Views} {st : Nat → Step}, cl.all (·.2.isView) = true →
    Closure.writtenNodes E vs cl st db = ⟨db, true, []⟩
  | [], _, _, _ => rfl
  | (_, .view ..) :: rest, _, _, h => views_written rest h
  | (_, .result ..) :: _, _, _, h => by simp [Core.Node.isView] at h

/-- 題名: 書かれたとおりの実行が成功して対象に残す行は、解析器の木が表すパイプラインの実行でも得られる

**A success of the converted pipeline as written is a success of the pipeline of the trees**, in the same world and with
the same rows.

意味: 変換が受け付けたパイプラインについて、条件を書かれた位置のまま評価する実行（`Closure.written`）が成功したなら、変換の前の、解析器の木の
意味（`Pipeline.Ev`）でも、外部の処理の同じ答えの下で、同じ行が同じ順で対象に残る実行が許される。だから、この実行で確かめた反例の行は、
変換が作り出したものではない。

述べていないこと: 書かれたとおりの実行の失敗が、木の意味でも許される失敗であること。条件を早く評価した実行（`Closure.run`）の結果が、木の意味で許されること。

変数:
* `D` — 変換が使う宣言
* `nodes` — 依存の順に並べた、ノードの解析木
* `target` — 対象のノードの名前
* `cl` — 変換した閉包
* `T`、`db` — 外部の入力テーブルの、木の側と形式モデルの側での内容
* `E` — 日付と、外部の処理の答え
* `st` — エンジンの選択 -/
theorem Pipeline.realized {nodes : List Node} {target : String} {cl : Closure} (h : Pipeline.conv D nodes target = .ok cl) (hk : D.Known)
    (hE : E.Conforms D.core.contracts) (hf : D.core.Fits db) (hT : TablesOk D T db) (hR : TablesRun D T) (st : Nat → Step)
    (hok : (cl.written E target st db).ok = true) :
    Pipeline.Ev T (fun n => meaning D (E.at n) n) nodes target (.ok (cl.written E target st db).rows) := by
  have hA : Agree D D D.core T [] [] db db := {
    externs := ⟨rfl, rfl⟩, contracts := rfl, fits := hf
    known := fun n hn => by simpa [Decls.core] using hn
    views := nofun, old := fun _ _ => ⟨rfl, rfl, rfl⟩, new := fun _ hn => absurd rfl hn, tables := nofun }
  have hs : Shows D D.core T [] [] db D := fun _ hn => absurd rfl hn
  unfold Pipeline.conv at h
  split at h
  · rw [bind_ok] at h; obtain ⟨_, h, -⟩ := h; simp at h
  · rename_i x hx
    simp only [refuse_else] at h
    obtain ⟨hw, h⟩ := h
    have hmem := List.mem_of_find?_eq_some hx
    obtain rfl : x.name = target := by simpa using List.find?_some hx
    obtain ⟨n1, -, n3⟩ := nodesConv_names _ h
    unfold Closure.written at hok ⊢
    cases hb : x.isView with
    | false =>
      have hm : (x.name, false) ∈ cl.map fun x => (x.1, x.2.isView) := by rw [n1, ← hb]; exact List.mem_map_of_mem hmem
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have g1 : cl.all (·.2.isView) = false := List.all_eq_false.2 ⟨y, hy, by simp [e2]⟩
      have g2 : Closure.hasTable cl x.name = true := List.any_eq_true.2 ⟨y, hy, by simp [e1, e2]⟩
      simp only [g1, g2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hok' : (Closure.writtenNodes E [] cl st db).ok = true := by split at hok <;> first | exact hok | cases hok
      obtain ⟨its', D', C', h1, h2, -⟩ := Nodes.real hT hR hE hk nodes hA hs rfl h hok'
      have := (Nodes.Ev.items h1).2 n3 x hmem
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at this
      obtain ⟨rows, hr⟩ := this
      rw [h2.tables _ _ hr]
      exact .content h1 (content_rows hr)
    | true =>
      have hall : ∀ y ∈ nodes, y.isView = true := by simpa [hb] using hw
      have g1 : cl.all (·.2.isView) = true := by
        refine List.all_eq_true.2 fun y hy => ?_
        have : (y.1, y.2.isView) ∈ nodes.map fun x => (x.name, x.isView) := n1 ▸ List.mem_map_of_mem hy
        obtain ⟨z, hz, e⟩ := List.mem_map.1 this
        rw [← (Prod.mk.inj e).2]; exact hall z hz
      obtain ⟨plan, h1, h2, h3⟩ := (nodesConv_view nodes h hall).2 x hmem
      simp only [g1, ↓reduceIte, h1, h3] at hok ⊢
      have hd := views_written (E := E) (db := db) cl (vs := []) (st := st) g1
      obtain ⟨its', D', C', h4, h5, h6, h7⟩ := Nodes.real hT hR hE hk nodes hA hs rfl h (by rw [hd])
      rw [hd] at h5 h6
      have hi := (Nodes.Ev.items h4).2 n3 x hmem
      simp only [hb, ↓reduceIte] at hi
      obtain ⟨k1, k2, k3⟩ := delivers hok
      have ho : Row.Typed [] [] := by simp [Core.Row.Typed, Core.Datum.FieldsHaveType]
      have h8 := Core.Rel.den_runs (hE x.name) hf plan (s := (.top x.name)) h2 ho rfl k1
      change plan.Runs _ _ x.name [] (plan.den (E.at x.name) db (st 0).choice (.top x.name) []).rows at h8
      have hg : (C'.runsOver (E.at x.name) x.name (Closure.views [] cl) db).gives x.name [] (plan.den (E.at x.name) db (st 0).choice (.top x.name) []).rows := by
        simp only [Core.Decls.runsOver, h1, Option.getD_some]
        refine (Core.Rel.runs_same (G := D.core.reading db) (G' := C'.reading db) ?_ plan (fun _ _ _ _ => .rfl) _ _).1 h8
        funext f; simp only [Core.Decls.reading, Core.Decls.width, Core.Decls.contract?]; rw [h7]; rfl
      obtain ⟨t', h9, h10, -⟩ := h6 x.name (by simp [hi]) (E.at x.name) x.name [] _ hg
      have hp := ((st 0).stored.perm (plan.writtenAnswer x.stmt.read.delivery (E.at x.name) db (st 0).choice x.name).rows)
      rw [show plan.writtenAnswer x.stmt.read.delivery (E.at x.name) db (st 0).choice x.name =
        (plan.den (E.at x.name) db (st 0).choice (.top x.name) []).deliver x.stmt.read.delivery from rfl, k3] at hp
      have hw : t'.mapM (Core.Row.give · x.stmt.read.delivery) = some (t'.filterMap (Core.Row.give · x.stmt.read.delivery)) :=
        mapM_filterMap fun r hr => k2 r (h9.mem_iff.1 hr)
      have h11 := raw_content hi h10
      rw [show (Except.ok t' >>= x.stmt.read.written) = .ok (t'.filterMap (Core.Row.give · x.stmt.read.delivery)) by
        simp only [Bind.bind, Except.bind, Stmt.written, hw]] at h11
      exact .content h4 (content_perm ((h9.filterMap _).trans hp.symm) hi h11)

/-- **The target of a converted pipeline has a run**: it is a table of the closure, or a view of a closure of views. -/
theorem Pipeline.conv_target {nodes : List Node} {target : String} {cl : Closure} (h : Pipeline.conv D nodes target = .ok cl) :
    cl.HasTarget target := by
  unfold Pipeline.conv at h
  split at h
  · rw [bind_ok] at h; obtain ⟨_, h, -⟩ := h; simp at h
  · rename_i x hx'
    simp only [refuse_else] at h
    obtain ⟨hv, h⟩ := h
    have hmem := List.mem_of_find?_eq_some hx'
    obtain rfl : x.name = target := by simpa using List.find?_some hx'
    obtain ⟨n1, -, -⟩ := nodesConv_names _ h
    unfold Closure.HasTarget
    cases hb : x.isView with
    | false =>
      have hm : (x.name, false) ∈ cl.map fun x => (x.1, x.2.isView) := by rw [n1, ← hb]; exact List.mem_map_of_mem hmem
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have g1 : cl.all (·.2.isView) = false := List.all_eq_false.2 ⟨y, hy, by simp [e2]⟩
      simp only [g1, Bool.false_eq_true, ↓reduceIte]
      exact List.any_eq_true.2 ⟨y, hy, by simp [e1, e2]⟩
    | true =>
      have hall : ∀ y ∈ nodes, y.isView = true := by simpa [hb] using hv
      have g1 : cl.all (·.2.isView) = true := by
        refine List.all_eq_true.2 fun y hy => ?_
        have : (y.1, y.2.isView) ∈ nodes.map fun x => (x.name, x.isView) := n1 ▸ List.mem_map_of_mem hy
        obtain ⟨z, hz, e⟩ := List.mem_map.1 this
        rw [← (Prod.mk.inj e).2]; exact hall z hz
      obtain ⟨plan, h1, -⟩ := (nodesConv_view nodes h hall).2 x hmem
      simp only [g1, ↓reduceIte, h1, Option.isSome_some]

end Flowtract.GoogleSql.Tree
