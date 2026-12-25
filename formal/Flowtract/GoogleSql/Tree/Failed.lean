import Flowtract.GoogleSql.Tree.FailTree
import Flowtract.GoogleSql.Tree.Realized

/-!
# Flowtract.GoogleSql.Tree.Failed — a failure of the pipeline as written is one the trees permit

The other half of `Tree.Realized`. `Pipeline.fails`: when the evaluation in which every condition stays where the query has it
(`Closure.written`) ends without a result, a run of the trees may end with an error, on the same input. So a failure confirmed on such a
run refutes that the SQL, as its trees say it, always ends without an error.

Which error it is, is not said. The errors the core notes for such a run also contain those of evaluations an engine may make early,
on rows a condition drops, and the trees do not permit these.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World RunWorld Site Callee Args Row Source Database Err Value Table Each Rel Views Closure SqlType Choice Step Near)

variable {D D0 : Decls} {w : World} {node : String} {T : Tables} {x' : Site → Callee → Args → Except Err Table}

/-! ## One statement -/

theorem Stmt.fails {G : Core.Reading} {F : String → Row → Prop} (hw : Regular D w) (hG : G.width = D.core.width) (hT : TablesReal D T G) (hR : TablesRun D T)
    (hF : TablesFail D T F) {s : Stmt} {cols : List (String × SqlType)} {r : Rel} (h : s.conv D = .ok (cols, r)) {ρo : Row} (hr : r.Fails w G F node ρo) :
    ∃ e, Stmt.Ev (meaning D w node) T s (.error e) := by
  replace h : (s.plain D.externs).convPlain D = .ok (cols, r) := Stmt.conv_ok h
  simp only [fun res => Stmt.plain_ev (D := D) (w := w) (node := node) (tables := T) (s := s) (res := res)]
  generalize s.plain D.externs = s at h ⊢
  simp only [Stmt.convPlain, bind_ok] at h
  obtain ⟨q, h1, ts, h3, ps, h2, h⟩ := h
  generalize hr' : (if ps = List.range q.cols.length then q.rel else Rel.project (ps.map .col) q.rel) = r' at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨e, h4⟩ := Scan.fails (x := .mk T []) (W := []) hw.known hw hG ⟨hT, trivial⟩ ⟨hR, trivial⟩ ⟨hF, trivial⟩ s.scan h1 .empty ρo (Sees.empty _ _)
      (select_fails hr'.symm hr)
    exact ⟨e, .err h4⟩
  · simp at h

/-- What a query without a result to deliver has met: a place of its plan, or a row that cannot be written. -/
theorem undelivered {d : Core.Den} {cols : Core.Delivery} (h : (d.deliver cols).ok = false) : d.ok = false ∨ d.ok = true ∧ ∃ r ∈ d.rows, Core.Row.give r cols = none := by
  unfold Core.Den.deliver at h
  cases hk : d.ok with
  | false => exact .inl rfl
  | true =>
    simp only [hk, Bool.true_and, Bool.not_eq_false', List.any_eq_true, Option.isNone_iff_eq_none] at h
    exact .inr ⟨rfl, h⟩

/-- **A statement that fails as written**: its tree permits an error, of its evaluation or of the writing of its rows. -/
theorem written_fail {C : Core.Decls} {db : Database} {vs : Views} (hun : ∀ n p, vs.lookup n = some p → Core.workName ∉ p.tables) (hw' : Regular D ⟨w.env, x'⟩) (hc : C.width = D.core.width)
    (hT : TablesReal D T (C.runsOver ⟨w.env, x'⟩ node vs db)) (hR : TablesRun D T) (hF : TablesFail D T (C.failsOver ⟨w.env, x'⟩ node vs db))
    (hw : w.Conforms C.contracts) (hx : Near C w x') (hf : C.Fits db) {s : Stmt} {cols : List (String × SqlType)} {r : Rel} (h : s.conv D = .ok (cols, r))
    (ht : (vs.plan r).type? C [] = some (cols.map (·.2))) {ch : Choice} (hok : ((vs.plan r).writtenAnswer ⟨cols.map (·.2), s.asRead, none⟩ w db ch node).ok = false) :
    ∃ res e, Stmt.Ev (meaning D ⟨w.env, x'⟩ node) T s res ∧ .error e = res >>= s.written := by
  have ho : Row.Typed [] [] := by simp [Core.Row.Typed, Core.Datum.FieldsHaveType]
  rcases undelivered hok with h1 | ⟨h1, ρ, hρ, h2⟩
  · have h4 := (Core.Rel.fails_inline hun r _).1 (Core.Rel.den_fails hw hx hf (vs.plan r) (s := (.top node)) ht ho rfl h1)
    obtain ⟨e, h5⟩ := Stmt.fails hw' hc hT hR hF h h4
    exact ⟨_, e, h5, rfl⟩
  · have h4 := (Core.Rel.runs_inline hun r _ _).1 (Core.Rel.den_runs_near hw hx hf (vs.plan r) (s := (.top node)) ht ho rfl h1)
    refine ⟨_, .nullElement, (Stmt.real hw'.known hc hT h h4).1, ?_⟩
    change _ = s.written _
    unfold Stmt.written
    split
    · rename_i rows h3
      obtain ⟨_, _, h5⟩ := Each.of_mem (Each.flip (mapM_some.1 h3)) ρ hρ
      rw [Stmt.delivery, Stmt.conv_types h] at h5; exact nomatch h2.symm.trans h5
    · rfl

/-! ## The names so far -/

variable {C : Core.Decls} {its : List (String × Item)} {vs : Views} {db0 db : Database}

/-- 意味: 中核の側で名前を読んで失敗しうるなら、解析器の木の側でも、その名前にエラーが許されること。 -/
def ShowsFail (D0 : Decls) (C : Core.Decls) (T : Tables) (its : List (String × Item)) (vs : Views) (db : Database) : Prop :=
  ∀ n, its.lookup n ≠ none → ∀ (w : World) (node : String) (ρo : Row), Regular D0 w → C.failsOver w node vs db n ρo → ∃ e, Raw T (meaning D0 w node) its n (.error e)

/-- 意味: どの名前を読んでも、解析器の木の側に、結果かエラーがあること。 -/
def SeenRun (D0 : Decls) (T : Tables) (its : List (String × Item)) (D : Decls) : Prop :=
  ∀ (w : World) (node : String), Regular D0 w → TablesRun D (seen T (meaning D0 w node) its)

theorem Agree.tables_fail (h : Agree D0 D C T its vs db0 db) (hs : ShowsFail D0 C T its vs db) (hw : Regular D0 w) :
    TablesFail D (seen T (meaning D0 w node) its) (C.failsOver w node vs db) := by
  intro n l hl ρo hf
  cases hi : its.lookup n with
  | none =>
    simp only [Core.Decls.failsOver, (h.old n hi).2.1, Option.getD_none, Rel.Fails] at hf
  | some i =>
    have hi : its.lookup n ≠ none := by simp [hi]
    obtain ⟨e, h1⟩ := hs n hi w node ρo hw hf
    exact ⟨e, seen_raw hi h1⟩

theorem Agree.fails_view (h : Agree D0 D C T its vs db0 db) (hs : ShowsFail D0 C T its vs db) (hs' : Shows D0 C T its vs db D) (hT : TablesOk D0 T db0)
    (hR : TablesRun D0 T) (hS : SeenRun D0 T its D) (hk : ∀ w, Regular D0 w → Regular D w) (hc : C.width = D.core.width) {n : String} {s : Stmt}
    {cols : List (String × SqlType)} {r : Rel} (h1 : s.conv D = .ok (cols, r)) : ShowsFail D0 C T ((n, .view s) :: its) ((n, vs.plan r) :: vs) db := by
  intro m hm w node ρo hw hf
  by_cases e : m = n
  · subst e
    simp only [Core.Decls.failsOver, List.lookup_cons, beq_self_eq_true, Option.getD_some] at hf
    have hS := hS w node hw
    have hF := h.tables_fail (node := node) hs hw
    have hT := h.tables_real hs' hT hR w node
    rw [← meaning_externs h.externs] at hS hF hT
    obtain ⟨e, h2⟩ := Stmt.fails (hk w hw) hc hT hS hF h1 ((Core.Rel.fails_inline h.unread r ρo).1 hf)
    rw [meaning_externs h.externs] at h2
    exact ⟨e, by unfold Raw; simpa using h2⟩
  · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hm
    simp only [Core.Decls.failsOver, List.lookup_cons, beq_eq_false_iff_ne.2 e] at hf
    obtain ⟨e', h2⟩ := hs m hm w node ρo hw hf
    exact ⟨e', by unfold Raw; rwa [ite_eq_right e]⟩

theorem Agree.fails_table (h : Agree D0 D C T its vs db0 db) (hs : ShowsFail D0 C T its vs db) {n : String} {d : Core.Delivery} {rows : Table}
    (hn : D.tables n = none) : ShowsFail D0 (leaveTable C n d) T ((n, .table rows) :: its) vs (db.set n rows) := by
  obtain ⟨f1, f2, f3⟩ := h.fresh hn
  intro m hm w node ρo hw hf
  by_cases e : m = n
  · subst e
    simp only [Core.Decls.failsOver, f2, Option.getD_none, Rel.Fails] at hf
  · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hm
    have same : C.failsOver w node vs db m ρo := by
      refine (Core.Rel.fails_same (G := (leaveTable C n d).reading (db.set n rows)) (G' := C.reading db) leaveTable_width _ (fun k hk => ⟨fun o t => ?_, fun _ => .rfl⟩) ρo).1 hf
      have hk : k ≠ n := by
        rintro rfl
        cases hv : vs.lookup m with
        | none => rw [hv] at hk; exact e (List.mem_singleton.1 hk).symm
        | some p => rw [hv] at hk; have := (h.views m p hv).2 _ hk; simp [f3] at this
      simp [Core.Decls.reading, Database.set, hk]
    obtain ⟨e', h2⟩ := hs m hm w node ρo hw same
    exact ⟨e', by unfold Raw; rwa [ite_eq_right e]⟩

theorem SeenRun.view (h : SeenRun D0 T its D) (he : D.externs = D0.externs ∧ D.models = D0.models) (hk : ∀ w, Regular D0 w → Regular D w) {n : String} {s : Stmt}
    {cols : List (String × SqlType)} {r : Rel} (h1 : s.conv D = .ok (cols, r)) : SeenRun D0 T ((n, .view s) :: its) (D.add n (cols.map (·.1)) (cols.map (·.2))) :=
  fun w node hw => tables_add (h w node hw) (fun m e r h => by unfold seen; rwa [ite_eq_right e]) (by
    have hT := h w node hw
    rw [← meaning_externs he] at hT
    obtain ⟨res, h6, h7⟩ := Stmt.run (node := node) (hk w hw) hT h1
    rw [meaning_externs he] at h6
    exact ⟨res, by unfold seen; rw [ite_eq_left rfl]; exact ⟨res, h6, rfl⟩, h7⟩)

theorem SeenRun.table (h : SeenRun D0 T its D) {n : String} {ns : List String} {d : Core.Delivery} {rows : Table} (hr : ∀ r ∈ rows, r.Delivered d) :
    SeenRun D0 T ((n, .table rows) :: its) (D.add n ns d.types) :=
  fun w node hw => tables_add (h w node hw) (fun m e r h => by unfold seen; rwa [ite_eq_right e])
    ⟨.ok rows, by unfold seen; rw [ite_eq_left rfl]; rfl, by
      rintro _ ⟨⟩ r h; simpa [Core.Row.full] using (Core.cellsTyped_full.2 (hr r h).typed).length⟩

/-! ## The nodes one after the other -/

variable {E : RunWorld}

theorem widths_same (hA : Agree D0 D C T its vs db0 db) (hc : D.contracts = D0.contracts) : C.width = D.core.width := by
  have : C.contracts = D.core.contracts := hA.contracts.trans hc.symm
  funext f; unfold Core.Decls.width Core.Decls.contract?; rw [this]

theorem regular_same (hA : Agree D0 D C T its vs db0 db) (hc : D.contracts = D0.contracts) (w : World) (h : Regular D0 w) : Regular D w := by
  obtain ⟨t, e, c, m⟩ := D
  obtain ⟨t', e', c', m'⟩ := D0
  obtain ⟨rfl, rfl⟩ := hA.externs
  cases hc; exact ⟨h.known, h.width⟩

/-- **A failure of the nodes as written is a failure of the nodes as their trees say it.** -/
theorem Nodes.fails (hT : TablesOk D0 T db0) (hR : TablesRun D0 T) (hE : E.Conforms D0.core.contracts) (hx : ∀ n, Near D0.core (E.at n) x')
    (hw : ∀ n, Regular D0 ⟨(E.at n).env, x'⟩) :
    ∀ (nodes : List Node) {D : Decls} {C : Core.Decls} {its : List (String × Item)} {vs : Views} {db : Database} {cl : Closure} {st : Nat → Step},
    Agree D0 D C T its vs db0 db → Shows D0 C T its vs db D → ShowsFail D0 C T its vs db → SeenRun D0 T its D → D.contracts = D0.contracts →
    nodesConv D C vs nodes = .ok cl → (Closure.writtenNodes E vs cl st db).ok = false →
    ∃ e, Nodes.Ev T (fun n => meaning D0 ⟨(E.at n).env, x'⟩ n) its nodes (.error e)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, h, hok => by cases h; cases hok
  | ⟨n, v, st, g⟩ :: rest, D, C, its, vs, db, cl, ch, hA, hs, hs', hS, hc, h, hok => by
    obtain ⟨h1, cols, r, cl', h2, h3, h4, hg, h⟩ := nodesConv_cons h
    have hwd := widths_same hA hc
    have hreg := regular_same hA hc
    rcases h with ⟨hv, h5, rfl⟩ | ⟨hv, h5, rfl⟩ <;> dsimp only at hv <;> subst hv
    · obtain rfl := Node.gated_view hg
      obtain ⟨e, h6⟩ := Nodes.fails hT hR hE hx hw rest (hA.view hT h2 h1 h4) (hA.shows_view hs hT hR (hreg _ (hw n)).known hwd h2)
        (hA.fails_view hs' hs hT hR hS hreg hwd h2) (hS.view hA.externs hreg h2) hc h5 hok
      exact ⟨e, .view h6⟩
    · have hx' : Near C (E.at n) x' := fun c hm => hx n c (hA.contracts ▸ hm)
      have hTr := hA.tables_real hs hT hR ⟨(E.at n).env, x'⟩ n
      unfold Closure.writtenNodes at hok
      dsimp only at hok
      have hb := hA.readable hs hT hR (w := ⟨(E.at n).env, x'⟩) (node := n) hg
      cases hd : ((Core.Delivery.pick ⟨cols.map (·.2), st.asRead, g⟩ db (vs.plan r)).writtenAnswer ⟨cols.map (·.2), st.asRead, g⟩ (E.at n) db (ch 0).choice n).ok with
      | false =>
        have hSr := hS ⟨(E.at n).env, x'⟩ n (hw n)
        have hF := hA.tables_fail (node := n) hs' (hw n)
        rw [← meaning_externs hA.externs] at hTr hSr hF
        rcases hA.ran hT h2 h3 hg with ⟨s', cols', r', k1, k2, k3, k4, k5, k6⟩ | ⟨k5, k6⟩
        · rw [k5, written_gate, ← k2, ← k3] at hd
          obtain ⟨res, e, h6, h7⟩ := written_fail hA.unread (hreg _ (hw n)) hwd hTr hSr hF (hA.contracts ▸ hE n) hx' hA.fits k1 (k2 ▸ k4) hd
          rw [meaning_externs hA.externs] at h6
          exact ⟨e, .fail ((k6 _ _ _).2 hb ⟨res, h6, h7⟩)⟩
        · rw [k5, written_gate] at hd
          cases hs : st.asRead <;> rw [hs] at hd <;> cases hd
      | true =>
        simp only [hd, ↓reduceIte] at hok
        rw [← meaning_externs hA.externs] at hTr
        have ⟨h6, h8⟩ : Ran T (meaning D0 ⟨(E.at n).env, x'⟩ n) its g st (.ok ((ch 0).stored.run ((Core.Delivery.pick ⟨cols.map (·.2), st.asRead, g⟩ db (vs.plan r)).writtenAnswer ⟨cols.map (·.2), st.asRead, g⟩ (E.at n) db (ch 0).choice n).rows)) ∧
            ∀ ρ ∈ (ch 0).stored.run ((Core.Delivery.pick ⟨cols.map (·.2), st.asRead, g⟩ db (vs.plan r)).writtenAnswer ⟨cols.map (·.2), st.asRead, g⟩ (E.at n) db (ch 0).choice n).rows, Core.Row.Delivered ρ ⟨cols.map (·.2), st.asRead, g⟩ := by
          have hp := (ch 0).stored.perm ((Core.Delivery.pick ⟨cols.map (·.2), st.asRead, g⟩ db (vs.plan r)).writtenAnswer ⟨cols.map (·.2), st.asRead, g⟩ (E.at n) db (ch 0).choice n).rows
          generalize (ch 0).stored.run _ = rows at hp ⊢
          rcases hA.ran hT h2 h3 hg with ⟨s', cols', r', k1, k2, k3, k4, k5, k6⟩ | ⟨k5, k6⟩
          · rw [k5, written_gate, ← k2, ← k3] at hd hp
            obtain ⟨⟨t, h6, h7⟩, h8⟩ := written_real_near hA.unread (hreg _ (hw n)).known hwd hTr (hA.contracts ▸ hE n) hx' hA.fits k1 (k2 ▸ k4) hd hp
            rw [meaning_externs hA.externs] at h6
            exact ⟨(k6 _ _ _).2 hb ⟨_, h6, h7.symm⟩, fun ρ hρ => k2 ▸ k3 ▸ delivered_gate.1 (h8 ρ hρ)⟩
          · rw [k5] at hp
            obtain rfl := List.perm_nil.1 hp
            exact ⟨(k6 _ _ _).2 hb rfl, nofun⟩
        obtain ⟨e, h9⟩ := Nodes.fails hT hR hE hx hw rest (hA.table (ns := cols.map (·.1)) h1 h8) (hA.shows_table hs h1 h8) (hA.fails_table hs' h1)
          (hS.table h8) hc h5 hok
        exact ⟨e, .table h6 h9⟩

/-- Views alone: nothing runs, and what they show and where they fail is what their trees say. -/
theorem Nodes.views_fail (hT : TablesOk D0 T db0) (hR : TablesRun D0 T) (hk : D0.Known) (M : String → Meaning) :
    ∀ (nodes : List Node) {D : Decls} {C : Core.Decls} {its : List (String × Item)} {vs : Views} {cl : Closure}, (∀ x ∈ nodes, x.isView = true) →
    Agree D0 D C T its vs db0 db → Shows D0 C T its vs db D → ShowsFail D0 C T its vs db → SeenRun D0 T its D → D.contracts = D0.contracts →
    nodesConv D C vs nodes = .ok cl →
    ∃ its', Nodes.Ev T M its nodes (.ok its') ∧ ShowsFail D0 C T its' (Closure.views vs cl) db ∧
      ∃ D', Shows D0 C T its' (Closure.views vs cl) db D'
  | [], _, _, _, _, _, _, _, hs, hs', _, _, h => by cases h; exact ⟨_, .nil, hs', _, hs⟩
  | ⟨n, v, st, g⟩ :: rest, D, C, its, vs, cl, hv, hA, hs, hs', hS, hc, h => by
    obtain ⟨h1, cols, r, cl', h2, h3, h4, hg, h⟩ := nodesConv_cons h
    have hwd := widths_same hA hc
    have hreg := regular_same hA hc
    have hk' : D.Known := by
      obtain ⟨t, e, c, m⟩ := D
      obtain ⟨t', e', c', m'⟩ := D0
      obtain ⟨rfl, rfl⟩ := hA.externs
      cases hc; exact hk
    have := hv _ (.head _)
    rcases h with ⟨hv', h5, rfl⟩ | ⟨hv', h5, rfl⟩ <;> dsimp only at hv' this <;> subst hv'
    · obtain rfl := Node.gated_view hg
      obtain ⟨its', h6, h7⟩ := Nodes.views_fail hT hR hk M rest (fun x hx => hv x (.tail _ hx)) (hA.view hT h2 h1 h4) (hA.shows_view hs hT hR hk' hwd h2)
        (hA.fails_view hs' hs hT hR hS hreg hwd h2) (hS.view hA.externs hreg h2) hc h5
      exact ⟨its', .view h6, h7⟩
    · cases this

/-- 題名: 書かれたとおりの実行が失敗する入力では、解析器の木が表すパイプラインの実行にも、エラーが許される

**A failure of the converted pipeline as written is a failure the trees permit**, on the same input tables.

意味: 変換が受け付けたパイプラインについて、条件を書かれた位置のまま評価する実行（`Closure.written`）が失敗したなら、変換の前の、解析器の木の
意味（`Pipeline.Ev`）でも、同じ入力の下で、エラーになる実行が許される。だから、この実行で確かめた失敗の反例は、SQL 自身の意味でも、エラーなしに
終わるという保証を破る。

述べていないこと: 木の意味で許されるエラーが、書かれたとおりの実行で起きたものと同じ種類で、同じ場所にあること。条件を早く評価した実行
（`Closure.run`）だけで起きる失敗が、木の意味で許されること。

変数:
* `D` — 変換が使う宣言
* `nodes` — 依存の順に並べた、ノードの解析木
* `target` — 対象のノードの名前
* `cl` — 変換した閉包
* `T`、`db` — 外部の入力テーブルの、木の側と形式モデルの側での内容
* `E` — 日付と、外部の処理の答え
* `x'` — 型の合うどの呼び出しにも `E` と同じように答える、外部の処理。型の合わない呼び出しには、契約と列の数の違う答えを返さない
* `st` — エンジンの選択 -/
theorem Pipeline.fails {nodes : List Node} {target : String} {cl : Closure} (h : Pipeline.conv D nodes target = .ok cl)
    (hE : E.Conforms D.core.contracts) (hx : ∀ n, Near D.core (E.at n) x') (hw : ∀ n, Regular D ⟨(E.at n).env, x'⟩)
    (hf : D.core.Fits db) (hT : TablesOk D T db) (hR : TablesRun D T) (st : Nat → Step) (hok : (cl.written E target st db).ok = false) :
    ∃ e, Pipeline.Ev T (fun n => meaning D ⟨(E.at n).env, x'⟩ n) nodes target (.error e) := by
  have hA : Agree D D D.core T [] [] db db := {
    externs := ⟨rfl, rfl⟩, contracts := rfl, fits := hf
    known := fun n hn => by simpa [Decls.core] using hn
    views := nofun, old := fun _ _ => ⟨rfl, rfl, rfl⟩, new := fun _ hn => absurd rfl hn, tables := nofun }
  have hs : Shows D D.core T [] [] db D := fun _ hn => absurd rfl hn
  have hs' : ShowsFail D D.core T [] [] db := fun _ hn => absurd rfl hn
  have hS : SeenRun D T [] D := fun _ _ _ => hR
  unfold Pipeline.conv at h
  split at h
  · rw [bind_ok] at h; obtain ⟨_, h, -⟩ := h; simp at h
  · rename_i x hx'
    simp only [refuse_else] at h
    obtain ⟨hv, h⟩ := h
    have hmem := List.mem_of_find?_eq_some hx'
    obtain rfl : x.name = target := by simpa using List.find?_some hx'
    obtain ⟨n1, -, n3⟩ := nodesConv_names _ h
    unfold Closure.written at hok
    cases hb : x.isView with
    | false =>
      have hm : (x.name, false) ∈ cl.map fun x => (x.1, x.2.isView) := by rw [n1, ← hb]; exact List.mem_map_of_mem hmem
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have g1 : cl.all (·.2.isView) = false := List.all_eq_false.2 ⟨y, hy, by simp [e2]⟩
      have g2 : Closure.hasTable cl x.name = true := List.any_eq_true.2 ⟨y, hy, by simp [e1, e2]⟩
      simp only [g1, g2, Bool.false_eq_true, ↓reduceIte] at hok
      have hok' : (Closure.writtenNodes E [] cl st db).ok = false := by
        cases hk : (Closure.writtenNodes E [] cl st db).ok with
        | false => rfl
        | true =>
          obtain ⟨its', D', C', h1, h2, -⟩ := Nodes.real hT hR hE (hw "").known nodes hA hs rfl h hk
          have := (Nodes.Ev.items h1).2 n3 x hmem
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at this
          obtain ⟨rows, hr⟩ := this
          simp [h2.tables _ _ hr, hk] at hok
      obtain ⟨e, h1⟩ := Nodes.fails hT hR hE hx hw nodes hA hs hs' hS rfl h hok'
      exact ⟨e, .fail h1⟩
    | true =>
      have hall : ∀ y ∈ nodes, y.isView = true := by simpa [hb] using hv
      have g1 : cl.all (·.2.isView) = true := by
        refine List.all_eq_true.2 fun y hy => ?_
        have : (y.1, y.2.isView) ∈ nodes.map fun x => (x.name, x.isView) := n1 ▸ List.mem_map_of_mem hy
        obtain ⟨z, hz, e⟩ := List.mem_map.1 this
        rw [← (Prod.mk.inj e).2]; exact hall z hz
      obtain ⟨plan, h1, h2, h3⟩ := (nodesConv_view nodes h hall).2 x hmem
      simp only [g1, ↓reduceIte, h1, h3] at hok
      obtain ⟨its', h4, h5, D', h6⟩ := Nodes.views_fail (db := db) hT hR (hw "").known (fun n => meaning D ⟨(E.at n).env, x'⟩ n) nodes hall hA hs hs' hS rfl h
      have hi := (Nodes.Ev.items h4).2 n3 x hmem
      simp only [hb, ↓reduceIte] at hi
      have hne : its'.lookup x.name ≠ none := by simp [hi]
      have ho : Row.Typed [] [] := by simp [Core.Row.Typed, Core.Datum.FieldsHaveType]
      rcases undelivered hok with k1 | ⟨k1, ρ, hρ, k2⟩
      · have h8 := Core.Rel.den_fails (hE x.name) (hx x.name) hf plan (s := (.top x.name)) h2 ho rfl k1
        obtain ⟨e, h9⟩ := h5 x.name hne ⟨(E.at x.name).env, x'⟩ x.name [] (hw _) (by simpa only [Core.Decls.failsOver, h1, Option.getD_some] using h8)
        exact ⟨e, .content h4 (raw_content hi h9)⟩
      · have h8 := Core.Rel.den_runs_near (hE x.name) (hx x.name) hf plan (s := (.top x.name)) h2 ho rfl k1
        obtain ⟨t', h9, h10, -⟩ := h6 x.name hne ⟨(E.at x.name).env, x'⟩ x.name [] _ (by simpa only [Core.Decls.runsOver, h1, Option.getD_some] using h8)
        have h11 := raw_content hi h10
        refine ⟨.nullElement, .content h4 ?_⟩
        have : (Except.ok t' >>= x.stmt.read.written) = .error .nullElement := by
          change x.stmt.read.written t' = _
          unfold Stmt.written
          split
          · rename_i rows h12
            obtain ⟨_, _, h13⟩ := Each.of_mem (Each.flip (mapM_some.1 h12)) ρ (h9.mem_iff.2 hρ)
            exact nomatch k2.symm.trans h13
          · rfl
        rwa [this] at h11

end Flowtract.GoogleSql.Tree
