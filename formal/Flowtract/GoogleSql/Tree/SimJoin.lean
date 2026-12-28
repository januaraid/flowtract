import Flowtract.GoogleSql.Tree.SimWin
import Flowtract.GoogleSql.Tree.TablesSim

/-!
# Flowtract.GoogleSql.Tree.SimJoin — joins and table functions
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Source Err Res Value Table Each Rel Contract)

variable {D : Decls} {w : World} {db : Source} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots}

/-! ## Joins -/

/-- A row of a scan with the columns `cols`. -/
abbrev RowIs (cols : List Col) (r : Asn) (ρ : Row) : Prop := Reads (slots cols) r ρ ∧ r.Within cols


theorem Meets.rows {cols : List Col} {q : Rel} {l : List Asn} (h : Meets w db node ρo cols q l) : ∃ t, q.Doc w db node ρo t ∧ Each (RowIs cols) l t := by
  obtain ⟨t, h1, h2, h3⟩ := h
  exact ⟨t, h1, Each.mono (fun a b h => ⟨h.1, h3 a h.2⟩) (Each.with_mem_left h2)⟩

theorem of_nulls {c : ColId} : ∀ {ids : List ColId}, c ∈ ids → Asn.of ids (ids.map fun _ => none) c = some none
  | i :: ids, h => by
    simp only [List.map_cons, Asn.of]
    split
    · rfl
    · rename_i e; exact of_nulls ((List.mem_cons.1 h).resolve_left e)

theorem null_row {h : Head} : RowIs h.cols (nullRow h) (Core.nulls h.cols.length) := by
  refine ⟨⟨by simp [slots, Core.nulls], fun i c hc => ?_⟩, within_of⟩
  have hc := slots_get.1 hc
  have hi := (List.getElem?_eq_some_iff.1 hc).1
  unfold nullRow
  rw [of_nulls (show c.id ∈ h.ids from List.mem_map.2 ⟨c, List.mem_of_getElem? hc, rfl⟩)]
  simp [Core.nulls, hi]

theorem apart {p q : List Col} (h : ∀ a ∈ p.map (·.id), a ∉ q.map (·.id)) {r : Asn} (hr : r.Within q) : ∀ c, some c ∈ slots p → r c.id = none := fun c hc => by
  refine hr _ fun hq => ?_
  obtain ⟨c', h1, h2⟩ := List.mem_map.1 hc
  cases h2
  exact h _ (List.mem_map.2 ⟨_, h1, rfl⟩) hq

theorem reads_both {p q : List Col} (h : ∀ a ∈ p.map (·.id), a ∉ q.map (·.id)) {a b : Asn} {ρa ρb : Row} (ha : RowIs p a ρa) (hb : RowIs q b ρb) :
    Reads (slots (p ++ q)) (a.with b) (ρa ++ ρb) := by
  have := ha.1.with hb.1 (apart h hb.2)
  simpa [slots] using this

theorem reads_swapped {p q : List Col} (h : ∀ a ∈ q.map (·.id), a ∉ p.map (·.id)) {a b : Asn} {ρa ρb : Row} (ha : RowIs p a ρa) (hb : RowIs q b ρb) :
    Reads (slots (q ++ p)) (a.with b) (ρb ++ ρa) := by
  have := Reads.with_right ha.1 hb.1 (apart (fun a h1 h2 => h a h2 h1) hb.2)
  simpa [slots] using this

theorem all_hits {f : Row → Row → Bool} {ta tb : List Row} {i : Nat} {b : Row} (h : tb[i]? = some b) :
    ((ta.map fun a => tb.map (f a)).all fun bs => bs[i]? != some true) = ta.all fun a => !f a b := by
  rw [List.all_map]
  congr 1; funext a
  simp only [Function.comp, List.getElem?_map, h, Option.map_some]
  cases f a b <;> rfl

/-- INNER, LEFT and FULL JOIN. -/
theorem join_sim {k : String} {jk : Core.JoinKind} {hl hr : Head} {on : Option Expr} {e : Core.Expr} {p q : Rel} {ls rs : List Asn}
    (hk : (k = "INNER" ∧ jk = .inner) ∨ (k = "LEFT" ∧ jk = .left) ∨ (k = "FULL" ∧ jk = .full))
    (hn : ∀ a ∈ hl.cols.map (·.id), a ∉ hr.cols.map (·.id)) (hon : OnSim M x o w db node ρo (slots (hl.cols ++ hr.cols)) on e)
    (hc : (Rel.join jk hl.cols.length hr.cols.length e p q).DocClean w db node ρo)
    (h1 : Meets w db node ρo hl.cols p ls) (h2 : Meets w db node ρo hr.cols q rs) {res}
    (h : Pairs.Ev M x o on (k = "LEFT" ∨ k = "FULL") (nullRow hr) ls rs res) :
    ∃ ps hits, res = .ok (ps, hits) ∧ ∃ t, (Rel.join jk hl.cols.length hr.cols.length e p q).Doc w db node ρo t ∧
      Rows (slots (hl.cols ++ hr.cols)) (ps ++ if k = "RIGHT" ∨ k = "FULL" then
        (rs.zipIdx.filter fun b => hits.all fun bs => bs[b.2]? != some true).map fun b => (nullRow hl).with b.1 else []) t := by
  obtain ⟨ta, h3, h4⟩ := h1.rows
  obtain ⟨tb, h5, h6⟩ := h2.rows
  obtain ⟨l, rfl, h7⟩ := pairs_sim (A := RowIs hl.cols) (B := RowIs hr.cols) hon (J := (· ++ ·)) (fun _ _ _ _ ha hb => reads_both hn ha hb)
    (N := (· ++ Core.nulls hr.cols.length)) (fun _ _ ha => reads_both hn ha null_row) h6 h4 (fun a ha b hb => hc.2.2 ta tb h3 h5 a ha b hb) h
  refine ⟨_, _, rfl, _, ⟨ta, tb, h3, h5, .refl _⟩, ?_⟩
  unfold Core.joinRows
  have hw : jk.outerLeft = decide (k = "LEFT" ∨ k = "FULL") ∧ (jk.outerRight = true ↔ k = "RIGHT" ∨ k = "FULL") := by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine Each.append ?_ ?_
  · rw [hw.1]; exact h7
  · simp only [hw.2]
    split
    · refine unmatched_sim (B := RowIs hr.cols) (F := fun b => (nullRow hl).with b) (G := (Core.nulls hl.cols.length ++ ·))
        (fun _ _ hb => reads_both hn null_row hb) 0 h6 (g := fun i => (ta.map fun ρa => tb.map fun ρb => (valOf w.env ρo (ρa ++ ρb) e).isTrue).all fun bs => bs[i]? != some true) ?_
      intro i ρ hi
      rw [Nat.zero_add]
      exact all_hits (f := fun ρa ρb => (valOf w.env ρo (ρa ++ ρb) e).isTrue) hi
    · exact trivial

/-- RIGHT JOIN, written as LEFT JOIN of the other side. -/
theorem join_right_sim {hl hr : Head} {on : Option Expr} {e : Core.Expr} {p q : Rel} {ls rs : List Asn}
    (hn : ∀ a ∈ hr.cols.map (·.id), a ∉ hl.cols.map (·.id)) (hon : OnSim M x o w db node ρo (slots (hr.cols ++ hl.cols)) on e)
    (hc : (Rel.join .left hr.cols.length hl.cols.length e q p).DocClean w db node ρo)
    (h1 : Meets w db node ρo hl.cols p ls) (h2 : Meets w db node ρo hr.cols q rs) {res} {n : Asn}
    (h : Pairs.Ev M x o on false n ls rs res) :
    ∃ ps hits, res = .ok (ps, hits) ∧ ∃ t, (Rel.join .left hr.cols.length hl.cols.length e q p).Doc w db node ρo t ∧
      Rows (slots (hr.cols ++ hl.cols)) (ps ++ (rs.zipIdx.filter fun b => hits.all fun bs => bs[b.2]? != some true).map fun b => (nullRow hl).with b.1) t := by
  obtain ⟨ta, h3, h4⟩ := h1.rows
  obtain ⟨tb, h5, h6⟩ := h2.rows
  -- without partners nothing is added to a row of the left side, so any row does for `n`
  have hnone : Pairs.Ev M x o on false (nullRow hr) ls rs res := by
    clear hc h1 h2 h3 h4 h5 h6 hon
    generalize hk : false = k at h
    induction ls generalizing res with
    | nil => cases h with
      | nil => exact .nil
      | err hm => cases hm
    | cons a ls ih =>
      cases h with
      | cons h h' => subst hk; exact .cons h (ih h')
      | err hm h => exact .err hm h
  obtain ⟨l, rfl, h7⟩ := pairs_sim (A := RowIs hl.cols) (B := RowIs hr.cols) hon (J := fun a b => b ++ a) (fun _ _ _ _ ha hb => reads_swapped hn ha hb)
    (N := fun a => Core.nulls hr.cols.length ++ a) (fun _ _ ha => reads_swapped hn ha null_row) h6 h4
    (fun a ha b hb => hc.2.2 tb ta h5 h3 b hb a ha) hnone
  have h8 := Each.append h7 (unmatched_sim (B := RowIs hr.cols) (F := fun b => (nullRow hl).with b) (G := (· ++ Core.nulls hl.cols.length))
    (h := fun ρb => ta.all fun ρa => !(valOf w.env ρo (ρb ++ ρa) e).isTrue)
    (fun _ _ hb => reads_swapped hn null_row hb) 0 h6 (g := fun i => (ta.map fun ρa => tb.map fun ρb => (valOf w.env ρo (ρb ++ ρa) e).isTrue).all fun bs => bs[i]? != some true) (by
      intro i ρ hi
      rw [Nat.zero_add]
      exact all_hits (f := fun ρa ρb => (valOf w.env ρo (ρb ++ ρa) e).isTrue) hi))
  refine ⟨_, _, rfl, _, ⟨tb, ta, h5, h3, ?_⟩, h8⟩
  unfold Core.joinRows
  simp only [Core.JoinKind.outerRight, Bool.false_eq_true, ↓reduceIte, List.append_nil, Bool.and_false]
  exact (right_join (fun ρa ρb => (valOf w.env ρo (ρb ++ ρa) e).isTrue) (fun ρa ρb => ρb ++ ρa) (· ++ Core.nulls hl.cols.length) ta tb).symm

/-! ## Constants -/

mutual
/-- A constant has its value on every row. -/
theorem const_ev : ∀ {e : Expr} {v : Value}, constOf e = some v → ∀ {r res}, Expr.Ev M x o r e res → res = .ok v
  | .lit .., _, h, _, _, hv => by cases hv with | lit h' => rw [constOf, h'] at h; cases h; rfl
  | .makeStruct _ as, _, h, _, _, hv => by
    simp only [constOf, Option.map_eq_some_iff] at h
    obtain ⟨vs, h, rfl⟩ := h
    cases hv with
    | makeStruct hv => cases consts_ev h hv; rfl
    | makeErr hv => cases consts_ev h hv
  | .col .., _, h, _, _, _ | .call .., _, h, _, _, _ | .cast .., _, h, _, _, _ | .getField .., _, h, _, _, _ | .subquery .., _, h, _, _, _ | .withExpr .., _, h, _, _, _ => by simp [constOf] at h
theorem consts_ev : ∀ {as : List Expr} {vs : List Value}, constsOf as = some vs → ∀ {r res}, Exprs.Ev M x o r as res → res = .ok vs
  | [], _, h, _, _, hv => by
    cases h
    cases hv with
    | nil => rfl
    | err hm => cases hm
  | a :: as, _, h, r, res, hv => by
    simp only [constsOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨v, h1, vs, h2, rfl⟩ := h
    cases hv with
    | cons hv hv' => cases const_ev h1 hv; cases consts_ev h2 hv'; rfl
    | err hm hv =>
      cases hm with
      | head => cases const_ev h1 hv
      | tail _ hm => cases consts_ev h2 (.err hm hv)
end

/-! ## Table functions -/

theorem select_vals {t rows : Table} {is : List Nat} (h : t.mapM (fun r => is.mapM (r[·]?)) = some rows) : rows = t.map (at_ w ρo is) :=
  Each.eq_map (Each.mono (fun _ _ h => at_eq (mapM_some.1 h)) (mapM_some.1 h))

/-- A call of a table function with a contract: what the function answers in the tree is what the plan reads. -/
theorem tvf_sim {n : String} {k : Sig} {c : Contract} {vs : Row} {rs : List Kept} {nout m : Nat} {q r : Rel} {ags : List ArgVal} {us : List Table} {t0 : Table} {res : Except Err Table}
    (he : D.tvf? n k c.callee.model rs vs = some c) (hr : tvfRel c (givenOf vs) rs nout q m = some r) (hu : c.form.handed us = some t0) (hq : q.Doc w db node ρo t0) (hm : ∀ ρ ∈ t0, ρ.length = m) (hc : r.DocClean w db node ρo)
    (ha : meaning.Given D ags = some (vs, c.callee.model, us)) (hv : (meaning D w node).tvf n k rs ags res) :
    ∃ t, res = .ok t ∧ ((∀ v ∈ t, v.length = nout) → r.Doc w db node ρo t) := by
  replace hv := (tvf_answered he ha).1 hv
  obtain ⟨s, c', consts, us', rows, hs, h1, h2, ⟨t1, h0, hp0⟩, h3⟩ := hv
  have h2' := h2
  rw [ha, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h2'
  obtain ⟨rfl, hmo, e⟩ := h2'
  cases e
  rw [← hmo, he] at h1; cases h1
  rw [hu] at h0; cases h0
  replace hq := hq.perm _ _ _ hp0.symm
  replace hm : ∀ ρ ∈ rows, ρ.length = m := fun ρ hρ => hm ρ (hp0.mem_iff.1 hρ)
  clear hu hp0
  generalize rows = t0 at hq hm h3
  unfold tvfRel at hr
  split at hr
  · rename_i ti to hform
    split at hr
    · rename_i p is hp his
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hr
      obtain ⟨rfl, hr⟩ := hr
      have hs := select_doc (w := w) (db := db) (node := node) (ρo := ρo) hr.symm
      have hc := hs.1 hc
      simp only [hform] at h3
      obtain ⟨p', is', e1, e2, out, h4, h5⟩ := h3
      cases hp.symm.trans e1; cases his.symm.trans e2
      have h6 : ∃ ts : List Table, out = ts.map .ok := by
        have : ∀ a ∈ out, ∃ t, a = Except.ok t := fun a ha => by
          obtain ⟨ρ, h, s', h7, rfl⟩ := Each.of_mem h4 a ha
          exact hc.2 t0 hq ρ h s' h7
        clear h4 h5
        induction out with
        | nil => exact ⟨[], rfl⟩
        | cons a out ih =>
          obtain ⟨t, rfl⟩ := this a (.head _)
          obtain ⟨ts, rfl⟩ := ih fun a h => this a (.tail _ h)
          exact ⟨t :: ts, rfl⟩
      obtain ⟨ts, rfl⟩ := h6
      rcases h5 with ⟨e, h5, _⟩ | ⟨ts', h5, rfl⟩
      · obtain ⟨_, _, h⟩ := List.mem_map.1 h5; cases h
      · obtain rfl : ts = ts' := (List.map_inj_right fun _ _ h => Except.ok.inj h).1 h5
        refine ⟨_, rfl, fun hl => ?_⟩
        have hl' := rows_placed_length hl
        rw [rows_placing (w := w) (ρo := ρo) hm hl']
        refine hs.2 ⟨t0, hq, _, ?_, .refl _⟩ hl'
        replace h4 := Each.map_right.2 h4
        clear h5 hq ha hc h2 hs hm hl hl' hr
        induction t0 generalizing ts with
        | nil => cases ts with | nil => exact trivial | cons => exact h4.elim
        | cons ρ t0 ih =>
          match ts, h4 with
          | t :: ts, h4 =>
            obtain ⟨s', h7, h8⟩ := h4.1
            exact ⟨⟨t, ⟨s', h7, h8.symm⟩, rfl⟩, ih _ h4.2⟩
    · simp at hr
  · split at hr
    · rename_i hne _ ti to hform
      split at hr
      · cases hr
        obtain ⟨t, ht⟩ := hc.2 t0 hq s hs
        have h3 : res = (w.ext s c.callee ⟨givenOf vs, t0⟩).mapError fun _ => .external := by
          split at h3
          · rename_i e; exact absurd e (hne _ _)
          · exact h3.2
        rw [ht] at h3
        exact ⟨t, h3, fun _ => ⟨t0, hq, t, ⟨s, hs, ht⟩, .refl _⟩⟩
      · simp at hr
    · simp at hr

/-! ## Window functions, one after the other -/

theorem Each.all {α β γ : Type} [Inhabited γ] {R : γ → α → β → Prop} : ∀ {l : List α} {m : List β}, (∀ c, Each (R c) l m) → Each (fun a b => ∀ c, R c a b) l m
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨fun c => (h c).1, Each.all fun c => (h c).2⟩
  | [], _ :: _, h | _ :: _, [], h => (h default).elim

theorem mem_zip_rows {ρ : Row} : ∀ {p : List Row} {vs : List Value}, vs.length = p.length → ρ ∈ p →
    ∃ v, ρ ++ [v] ∈ List.zipWith (fun r v => r ++ [v]) p vs
  | a :: p, v :: vs, hl, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨v, .head _⟩
    · obtain ⟨v', h'⟩ := mem_zip_rows (Nat.succ.inj hl) h
      exact ⟨v', .tail _ h'⟩

/-- A window operator without errors gives every row of its input a value. -/
theorem window_next {part : List Core.Expr} {order : List (Core.Expr × Core.Dir)} {fn : Core.WinFn} {args : List Core.Expr} {q : Rel} {t : Table}
    (hc : (Rel.window part order fn args q).DocClean w db node ρo) (hq : q.Doc w db node ρo t) :
    ∃ t', (Rel.window part order fn args q).Doc w db node ρo t' ∧ ∀ ρ ∈ t, ∃ v, ρ ++ [v] ∈ t' := by
  obtain ⟨t', u, hu, out, h1, h2⟩ := doc_exists (w := w) (db := db) (node := node) (Rel.window part order fn args (.values [] t)) (o := ρo)
    ⟨trivial, fun u hu => hc.2 u (hq.perm _ _ _ hu)⟩
  refine ⟨t', ⟨u, hq.perm _ _ _ hu, out, h1, h2⟩, fun ρ hρ => ?_⟩
  obtain ⟨g, hg, hρ⟩ := List.mem_flatMap.1 ((Core.Den.groups_perm (key := Core.rowOf (Core.exprsOf w.env ρo.full part)) (rows := u)).mem_iff.2 (hu.mem_iff.1 hρ))
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hg
  obtain ⟨rs, h3, p, vs, h4, _, ⟨s, sh, _, h5⟩, rfl⟩ := Each.get h1 hi
  obtain ⟨v, hv⟩ := mem_zip_rows (vs := vs) (by rw [h5]; simp) (h4.mem_iff.2 hρ)
  exact ⟨v, h2.mem_iff.1 (List.mem_flatten.2 ⟨_, List.mem_of_getElem? h3, hv⟩)⟩

/-- The arguments of all window functions meet no error, each at the place where the plan reads them. -/
theorem wins_fine {O : Outer} : ∀ {ws : List WinSpec} {ass : List (List Core.Expr)} {cur cur' : Slots} {q q' : Rel} {t : Table},
    winsConv D O ws ass cur q = .ok (cur', q') → q.Doc w db node ρo t → q'.DocClean w db node ρo →
    ∀ ρ ∈ t, ∀ e ∈ ass.flatten, ∃ tail, Fine w.env ρo (ρ ++ tail) e
  | [], [], _, _, _, _, _, _, _, _, _, _, _, he => by simp at he
  | [], _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [winsConv, bad] at h
  | (_, _, _, .mk ..) :: _, [], _, _, _, _, _, h, _, _, _, _, _, _ => by simp [winsConv, bad] at h
  | (p, is, c, .mk f ty as d n fr) :: ws, es :: ass, _, _, _, _, t, h, hq, hc, ρ, hρ, e, he => by
    simp only [winsConv, bind_ok, bad_else] at h
    obtain ⟨part, _, order, _, ⟨fn, args⟩, h3, _, h⟩ := h
    have hcl := winsConv_clean h hc
    rcases List.mem_append.1 (List.flatten_cons ▸ he) with he | he
    · exact ⟨[], by simpa using winArgs_fine h3 (fun e he => (hcl.2 t hq).1 ρ hρ e (List.mem_append.2 (.inr he))) e he⟩
    · obtain ⟨t', h4, h5⟩ := window_next hcl hq
      obtain ⟨v, hv⟩ := h5 ρ hρ
      obtain ⟨tail, h6⟩ := wins_fine h h4 hc _ hv e he
      exact ⟨[v] ++ tail, by rw [← List.append_assoc]; exact h6⟩

theorem winsConv_fresh {O : Outer} : ∀ {ws : List WinSpec} {ass : List (List Core.Expr)} {cur cur' : Slots} {q q' : Rel},
    winsConv D O ws ass cur q = .ok (cur', q') → ∀ f ∈ ws, ∀ c', some c' ∈ cur → c'.id ≠ f.2.2.1.id
  | (p, is, c, .mk f ty as d n fr) :: ws, es :: ass, cur, _, _, _, h, g, hg, c', hc => by
    simp only [winsConv, bind_ok, bad_else] at h
    obtain ⟨_, _, _, _, _, _, h4, h⟩ := h
    rcases List.mem_cons.1 hg with rfl | hg
    · exact fun e => h4 (List.any_eq_true.2 ⟨_, hc, by simpa using e⟩)
    · exact winsConv_fresh h g hg c' (List.mem_append.2 (.inl hc))
  | _ :: _, [], _, _, _, _, h, _, _, _, _ => by simp [winsConv, bad] at h

/-- The window functions of a scan. -/
theorem analytic_sim {O : Outer} (hO : Sees O o ρo) {ws : List WinSpec} {ass : List (List Core.Expr)} {hs : List Hoist} {cur' : Slots} {q q' : Rel} {n : Nat} (hcn : n = cur.length)
    {l : List Asn} {t : Table} {res : Except Err (List Asn)}
    (L : LSim (meaning D w node) x o w db node ρo cur (ws.flatMap WinSpec.args) ass.flatten hs)
    (hl : Each (fun (f : WinSpec) es => es.length = f.args.length) ws ass)
    (hw : winsConv D O ws ass (cur ++ hs.map fun _ => none) (hoist hs n q) = .ok (cur', q'))
    (hc : q'.DocClean w db node ρo) (hq : q.Doc w db node ρo t) (hr : Rows cur l t) (hk : Wins.Ev (meaning D w node) x o ws l res) :
    ∃ k t', res = .ok k ∧ q'.Doc w db node ρo t' ∧ Rows cur' k t' := by
  obtain ⟨zs, rfl, h1, h2⟩ := wins_trace (cur := cur) hk fun f hf c' h => winsConv_fresh hw f hf c' (List.mem_append.2 (.inl h))
  obtain ⟨t', h3, h4⟩ := steps_tail L hcn hq (winsConv_clean hw hc) h1 hr
  rcases h2 with ⟨r, e, z, hz, h2⟩ | h2
  · obtain ⟨ρ, hρ, _, h5⟩ := Each.of_mem (Each.flip h4) z hz
    obtain ⟨a, ha, h6⟩ := Each.of_mem (Each.all h5) _ h2
    obtain ⟨tail, hf⟩ := wins_fine hw h3 hc ρ hρ a ha
    cases h6 tail _ _ rfl hf
  · exact wins_sim hO h2 hw hl h3 hc h4

end Flowtract.GoogleSql.Tree
