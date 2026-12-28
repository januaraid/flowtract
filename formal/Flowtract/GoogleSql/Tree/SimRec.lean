import Flowtract.GoogleSql.Tree.SimNode
import Flowtract.GoogleSql.Tree.View

/-!
# Flowtract.GoogleSql.Tree.SimRec — WITH RECURSIVE: the tree gives only what the plan permits

The recursive part is converted once, with the working table as a table of its own (`Decls.bind`). Every iteration evaluates it with
other rows under that name: `Ctx.bind` on the side of the tree, `Source.bind` on the side of the core.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Source Err Res Value Table Each Rel Contract)

variable {D : Decls} {w : World} {db : Source} {node : String} {x : Ctx} {O : Outer} {ts : List Core.SqlType}

theorem meaning_externs {D D0 : Decls} (h : D.externs = D0.externs ∧ D.models = D0.models) (w : World) (node : String) :
    meaning D w node = meaning D0 w node := by
  obtain ⟨t, e, c, m, n⟩ := D
  obtain ⟨t', e', c', m', n'⟩ := D0
  obtain ⟨rfl, rfl⟩ := h
  have hg : ∀ as, meaning.Given ⟨t, e, c, m, n⟩ as = meaning.Given ⟨t', e, c', m, n'⟩ as := by
    intro as
    induction as with
    | nil => rfl
    | cons a as ih => cases a <;> simp only [meaning.Given, ih] <;> rfl
  have ha : ∀ f sig rs as res, meaning.Answered ⟨t, e, c, m, n⟩ w node f sig rs as res = meaning.Answered ⟨t', e, c', m, n'⟩ w node f sig rs as res := by
    intro f sig rs as res
    simp only [meaning.Answered, hg]
    rfl
  simp only [meaning, ha]
  rfl

theorem meaning_bind : meaning (D.bind ts) w node = meaning D w node :=
  meaning_externs (D := D.bind ts) (D0 := D) ⟨rfl, rfl⟩ w node

theorem bind_tables {n : String} (h : n ≠ Core.workName) : (D.bind ts).tables n = D.tables n := by
  simp only [Decls.bind, ite_eq_right h]

theorem bind_work : (D.bind ts).tables Core.workName = some ⟨[], ts, (List.range ts.length).map some⟩ := by
  simp only [Decls.bind, ↓reduceIte]

theorem work_pos {n i p : Nat} (h : ((List.range n).map some)[i]? = some (some p)) : p = i ∧ i < n := by
  rw [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨j, h, e⟩ := h
  cases e
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.getElem_range] at h2
  exact ⟨h2.symm, by simpa using h1⟩

/-- 意味: 行のリストを、列の位置で読む表として見たもの。 -/
theorem work_rows {n : Nat} {pos : List (Option Nat)} (hp : pos = (List.range n).map some) {rows : Table} (h : ∀ v ∈ rows, v.length = n) :
    Each (fun (r : Stored) (ρ : Row) => ρ.length = n ∧ ∀ i p, pos[i]? = some (some p) → ∃ v, r i = some v ∧ ρ[p]? = some v)
      (rows.map fun v i => v[i]?) rows := by
  subst hp
  refine (Each.map_left (f := fun (v : Row) (i : Nat) => v[i]?)).1 (Each.same fun v hv => ?_)
  refine ⟨h v hv, fun i p hp => ?_⟩
  obtain ⟨rfl, hi⟩ := work_pos hp
  exact ⟨_, List.getElem?_eq_getElem (h v hv ▸ hi), List.getElem?_eq_getElem (h v hv ▸ hi)⟩

/-- **Inside the recursive part**: the tables and the queries of WITH outside of the recursion mean what they meant, and the working
table holds the rows of the last iteration. -/
theorem CtxOk.bind {W : Withs} (hx : CtxOk D w db node W x) (hW : ∀ e ∈ W, Core.workName ∉ e.2.rel.tables) {rows : Table}
    (hl : ∀ v ∈ rows, v.length = ts.length) : CtxOk (D.bind ts) w (db.bind rows) node W (x.bind rows) := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨fun n l hn ρo hc res hr => ?_, ?_⟩
  · by_cases e : n = Core.workName
    · subst e
      rw [bind_work] at hn; cases hn
      simp only [Ctx.bind, Ctx.tables, ↓reduceIte] at hr
      exact ⟨_, rows, hr, by simp only [Source.bind, ↓reduceIte]; exact .refl _, work_rows rfl hl⟩
    · rw [bind_tables e] at hn
      simp only [Source.bind, ite_eq_right e] at hc
      simp only [Ctx.bind, Ctx.tables, ite_eq_right e] at hr
      obtain ⟨t, u, h3, h4, h5⟩ := h1 n l hn ρo hc res hr
      exact ⟨t, u, h3, by simp only [Source.bind, ite_eq_right e]; exact h4, h5⟩
  · refine Each.mono_mem (l := W) (fun e he c h => ⟨h.1, h.2.1, fun o ρo res hO hc hv => ?_⟩) h2
    have ha : ∀ n ∈ e.2.rel.tables, db.AlikeAt (db.bind rows) n := fun n hn => Source.bind_alike fun h => hW e he (h ▸ hn)
    rw [meaning_bind] at hv
    obtain ⟨l, t, h3, h4, h5⟩ := h.2.2 o ρo res hO ((Core.Rel.docClean_alike _ ha ρo).2 hc) hv
    exact ⟨l, t, h3, (Core.Rel.doc_alike _ (fun n hn => (ha n hn).1) ρo t).1 h4, h5⟩

/-- What the conversion of a recursive query has checked. -/
theorem recursive_ok {W : Withs} {h : Head} {b st : List (Scan × List Col)} {P : Plan} (hc : (Scan.recursive h b st).conv D W O = .ok P) :
    D.inner = false ∧ (∀ e ∈ W, Core.workName ∉ e.2.rel.tables) ∧ distinctIds h.cols = true ∧ (∀ i ∈ b ++ st, (kept i.2).length = h.cols.length) ∧
    ∃ ts ps p qs q, ts.length = h.cols.length ∧ Inputs.conv D W O b = .ok ps ∧ unionAll ps = .ok p ∧ Inputs.conv (D.bind ts) W O st = .ok qs ∧
      unionAll qs = .ok q ∧ checked D O ⟨.recur false p q, h.cols⟩ = .ok P := by
  simp only [Scan.conv, bind_ok, refuse_else, bad_else] at hc
  obtain ⟨h1, h2, h3, _, h4, ts, h5, ps, h6, p, h7, qs, h8, q, h9, _, h10⟩ := hc
  refine ⟨by simpa using h1, fun e he hn => ?_, by simpa using h3, fun i hi => ?_, ts, ps, p, qs, q, (Each.length (mapM_ok h5)).symm, h6, h7, h8, h9, h10⟩
  · simp only [List.any_eq_true, not_exists, not_and, List.contains_iff_mem] at h2
    exact h2 e he hn
  · simp only [List.any_eq_true, not_exists, not_and] at h4
    simpa using h4 i hi

/-- 題名: 変換が受け付けた再帰の中では、自分自身への参照の上に、集約関数も窓関数も表関数も立たない

変数:
* `h`、`b`、`st` — 解析木の、再帰する問い合わせの列、基底、再帰の部分
* `P` — 変換した計画 -/
theorem recursive_plain {W : Withs} {h : Head} {b st : List (Scan × List Col)} {P : Plan} (hc : (Scan.recursive h b st).conv D W O = .ok P) :
    ∃ p q, checked D O ⟨.recur false p q, h.cols⟩ = .ok P ∧ q.foldsOver Core.workName = false := by
  simp only [Scan.conv, bind_ok, refuse_else, bad_else] at hc
  obtain ⟨-, -, -, -, -, _, -, _, -, p, -, _, -, q, -, h1, h2⟩ := hc
  exact ⟨p, q, h2, by simpa using h1⟩

/-- What the conversion of the name inside a recursion has checked. -/
theorem recursiveRef_ok {W : Withs} {h : Head} {P : Plan} (hc : (Scan.recursiveRef h).conv D W O = .ok P) :
    ∃ lay ps, D.tables Core.workName = some lay ∧ distinctIds h.cols = true ∧ h.cols.length = (h.at (List.range h.all.length)).length ∧
      h.all.length = lay.types.length ∧ Each (fun i p => lay.pos[i]? = some (some p)) (h.at (List.range h.all.length)) ps ∧
      checked D O ⟨if ps = List.range lay.types.length then .scan Core.workName else .project (ps.map .col) (.scan Core.workName), h.cols⟩ = .ok P := by
  simp only [Scan.conv, bind_ok, orRefuse_ok, bad_else] at hc
  obtain ⟨lay, h1, h2, h3, h4, ps, h5, h6⟩ := hc
  refine ⟨lay, ps, h1, by simpa using h2, by simpa using h3, by simpa using h4, Each.mono (fun i p h => ?_) (mapM_ok h5), h6⟩
  split at h
  · cases h; assumption
  · simp at h

theorem fresh_all {seen new : List Row} : Core.Den.fresh false seen new = new := rfl

/-- The iterations of the tree are iterations of the plan, and none of them fails where the plan meets no error. -/
theorem rounds_sim {q : Rel} {st : List (Scan × List Col)} {M : Meaning} {o : Asn} {ρo : Row} {base : Table} {n : Nat}
    (hs : ∀ (new : Table), (∀ v ∈ new, v.length = n) → q.DocClean w (db.bind new) node ρo → ∀ res, Inputs.Ev M (x.bind new) o st res →
      ∃ vs, res = .ok vs ∧ q.Doc w (db.bind new) node ρo vs ∧ ∀ v ∈ vs, v.length = n)
    (hc : ∀ i seen new, Core.Den.LoopAt false (fun x y => q.Doc w (db.bind x) node ρo y) i seen new 0 base base → new ≠ [] →
      i + 2 < Core.iterationLimit ∧ q.DocClean w (db.bind new) node ρo) :
    ∀ {f : Nat} {seen new : Table} {res}, Rounds.Ev M x o st f seen new res → ∀ {i : Nat}, i + f = Core.iterationLimit → (∀ v ∈ new, v.length = n) →
      (∀ v ∈ seen, v.length = n) → Core.Den.LoopAt false (fun x y => q.Doc w (db.bind x) node ρo y) i seen new 0 base base →
      ∃ r, res = .ok r ∧ Core.Den.Loop false (fun x y => q.Doc w (db.bind x) node ρo y) f seen new r ∧ ∀ v ∈ r, v.length = n := by
  intro f seen new res hv
  match hv with
  | .done =>
    intro _ _ _ hs _
    exact ⟨_, rfl, .done, hs⟩
  | .next hn h1 hr =>
    intro i hi hl hsl ha
    obtain ⟨_, e, h2, h3⟩ := hs _ hl (hc i _ _ ha hn).2 _ h1
    cases e
    obtain ⟨r, h4, h5, h6⟩ := rounds_sim hs hc hr (i := i + 1) (by omega) h3
      (fun v hv => (List.mem_append.1 hv).elim (hsl v) (h3 v)) (ha.snoc hn h2)
    exact ⟨r, h4, .next hn h2 h5, h6⟩
  | .err hn h1 =>
    intro i hi hl hsl ha
    obtain ⟨_, e, _⟩ := hs _ hl (hc i _ _ ha hn).2 _ h1
    cases e
  | .limit hn hf =>
    intro i hi _ _ ha
    have := (hc i _ _ ha hn).1
    omega

theorem recursive_node {h : Head} {b st : List (Scan × List Col)} {ps qs : List Rel} {p q : Rel} {P : Plan} (hd : distinctIds h.cols = true)
    (hb : ISim D x w db node O b ps)
    (hs : ∀ rows : Table, (∀ v ∈ rows, v.length = ts.length) → ISim (D.bind ts) (x.bind rows) w (db.bind rows) node O st qs)
    (hp : unionAll ps = .ok p) (hq : unionAll qs = .ok q) (hl : ∀ i ∈ b ++ st, (kept i.2).length = h.cols.length) (ht : ts.length = h.cols.length)
    (h2 : checked D O ⟨.recur false p q, h.cols⟩ = .ok P) : SSim (meaning D w node) x w db node O (.recursive h b st) P :=
  plain_node h2 fun {o ρo res} hO hc hv => by
    have base := fun {res} (hv : Inputs.Ev (meaning D w node) x o b res) => hb hO ((unionAll_doc (w := w) (db := db) (node := node) (ρo := ρo) hp).1 hc.1) hv
    have step : ∀ (new : Table), (∀ v ∈ new, v.length = ts.length) → q.DocClean w (db.bind new) node ρo → ∀ res,
        Inputs.Ev (meaning D w node) (x.bind new) o st res → ∃ vs, res = .ok vs ∧ q.Doc w (db.bind new) node ρo vs ∧ ∀ v ∈ vs, v.length = ts.length := by
      intro new hn hcq res hv
      have hu := unionAll_doc (w := w) (db := db.bind new) (node := node) (ρo := ρo) hq
      obtain ⟨us, e, h3, h4⟩ := hs new hn hO (hu.1 hcq) (by rw [meaning_bind]; exact hv)
      exact ⟨_, e, hu.2 h3, fun v hv => by obtain ⟨i, hi, e⟩ := h4 v hv; rw [e, hl i (List.mem_append_right _ hi), ht]⟩
    have first : ∀ {vs}, Inputs.Ev (meaning D w node) x o b (.ok vs) → p.Doc w db node ρo vs ∧ ∀ v ∈ vs, v.length = ts.length := by
      intro vs hv
      obtain ⟨us, e, h3, h4⟩ := base hv
      cases e
      exact ⟨(unionAll_doc hp).2 h3, fun v hv => by obtain ⟨i, hi, e⟩ := h4 v hv; rw [e, hl i (List.mem_append_left _ hi), ht]⟩
    cases hv with
    | recursive h3 h4 h5 =>
      obtain ⟨h6, h7⟩ := first h3
      obtain ⟨r, e, h8, h9⟩ := rounds_sim step (fun i seen new ha hn => hc.2 _ h6 i seen new ha hn) h4 (Nat.zero_add _) h7 h7 .here
      cases e
      exact ⟨_, rfl, meets_of hd ⟨_, h6, _, h8, .refl _⟩ (fun v hv => by rw [h9 v hv, ht]) h5⟩
    | recursiveBaseErr h3 => obtain ⟨_, e, _⟩ := base h3; cases e
    | recursiveErr h3 h4 =>
      obtain ⟨h6, h7⟩ := first h3
      obtain ⟨r, e, _⟩ := rounds_sim step (fun i seen new ha hn => hc.2 _ h6 i seen new ha hn) h4 (Nat.zero_add _) h7 h7 .here
      cases e
    | input hm => cases hm

/-- The name inside the recursive part is read like a table. -/
theorem ref_node {h : Head} {lay : Layout} {ps : List Nat} {P : Plan} (hT : TablesOk D x.tables db) (hl : D.tables Core.workName = some lay)
    (hn : distinctIds h.cols = true) (hlen : h.cols.length = (h.at (List.range h.all.length)).length)
    (hp : Each (fun i p => lay.pos[i]? = some (some p)) (h.at (List.range h.all.length)) ps)
    (h2 : checked D O ⟨if ps = List.range lay.types.length then .scan Core.workName else .project (ps.map .col) (.scan Core.workName), h.cols⟩ = .ok P) :
    SSim (meaning D w node) x w db node O (.recursiveRef h) P :=
  plain_node h2 fun _ hc hv => by
    cases hv with
    | recursiveRef hv => exact table_sim hT hl hlen hn hp rfl (by split at hc <;> first | exact hc | exact hc.1) hv
    | input hm => cases hm

end Flowtract.GoogleSql.Tree
