import Flowtract.GoogleSql.Tree.SimExpr

/-!
# Flowtract.GoogleSql.Tree.SimRows — from rows to tables

A derivation of the tree evaluates expressions on the rows of a scan, on some of them only when one
fails. `steps` carries all these outcomes to one documented table of the plan below the operator.
Then the scans that compute row by row: filter, project, unnest, join.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Source Err Res Value Table Each Rel)

variable {w : World} {db : Source} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots}

/-- 意味: 変換した走査 `P` の結果 `l` に対して、計画の表 `t` が行ごとに一致すること。 -/
abbrev Rows (cur : Slots) (l : List Asn) (t : Table) : Prop := Each (Reads cur) l t

/-- A row of the tree with what the tree has evaluated on it (perhaps on a row with more columns). -/
abbrev Traced := Asn × List Pick
/-- What is chosen is permitted, for whatever row of the plan reads as this one. -/
def Permitted (M : Meaning) (x : Ctx) (o : Asn) (cur : Slots) (as : List Expr) (z : Traced) : Prop :=
  ∀ ρ, Reads cur z.1 ρ → Each (Picked M x o cur ρ) as z.2

/-- The rows with what is computed on them, in the order of the rows. -/
theorem steps_kept {as : List Expr} {es : List Core.Expr} {hs : List Hoist} {q : Rel} (L : LSim M x o w db node ρo cur as es hs)
    {n : Nat} (hcn : n = cur.length) {t : Table} (hq : q.Doc w db node ρo t) (hc : (hoist hs n q).DocClean w db node ρo) {zs : List Traced}
    (hp : ∀ z ∈ zs, Permitted M x o cur as z) (hr : Rows cur (zs.map (·.1)) t) :
    ∃ t', (hoist hs n q).Doc w db node ρo t' ∧ Each (fun ρ ρ' => ∃ ext, ρ' = ρ ++ ext) t t' ∧
      Each (fun (z : Traced) ρ => Reads (cur ++ hs.map fun _ => none) z.1 ρ ∧ ∀ tail, Each (Got w ρo (ρ ++ tail)) es z.2) zs t' := by
  have hn : ∀ ρ ∈ t, ρ.length = n := fun ρ hρ => hcn ▸ (by obtain ⟨_, _, h⟩ := Each.of_mem hr _ hρ; exact h.1)
  have hcl := (hoist_clean hs n q hc).2 t hq hn
  suffices ∃ t', Each (Hoists w db node ρo hs) t t' ∧
      Each (fun (z : Traced) ρ => Reads (cur ++ hs.map fun _ => none) z.1 ρ ∧ ∀ tail, Each (Got w ρo (ρ ++ tail)) es z.2) zs t' by
    obtain ⟨t', h1, h2⟩ := this; exact ⟨t', hoist_doc hs n q hq hn h1, Each.mono (fun _ _ h => let ⟨e, h, _⟩ := Hoists.ext h; ⟨e, h⟩) h1, h2⟩
  clear hq hc hn
  induction zs generalizing t with
  | nil => cases t with | nil => exact ⟨[], trivial, trivial⟩ | cons => exact hr.elim
  | cons z zs ih =>
    match t, hr with
    | ρ :: t, hr =>
      obtain ⟨t', h1, h2⟩ := ih (fun z hz => hp z (.tail _ hz)) hr.2 fun ρ h => hcl ρ (.tail _ h)
      obtain ⟨ρ', h3, h4⟩ := L ρ (hcl ρ (.head _)) hr.1.1 _ (hp z (.head _) ρ hr.1)
      obtain ⟨e, rfl, he⟩ := h3.ext
      exact ⟨_ :: t', ⟨h3, h1⟩, ⟨hr.1.nones he, h4⟩, h2⟩

theorem steps_tail {as : List Expr} {es : List Core.Expr} {hs : List Hoist} {q : Rel} (L : LSim M x o w db node ρo cur as es hs)
    {n : Nat} (hcn : n = cur.length) {t : Table} (hq : q.Doc w db node ρo t) (hc : (hoist hs n q).DocClean w db node ρo) {zs : List Traced}
    (hp : ∀ z ∈ zs, Permitted M x o cur as z) (hr : Rows cur (zs.map (·.1)) t) :
    ∃ t', (hoist hs n q).Doc w db node ρo t' ∧
      Each (fun (z : Traced) ρ => Reads (cur ++ hs.map fun _ => none) z.1 ρ ∧ ∀ tail, Each (Got w ρo (ρ ++ tail)) es z.2) zs t' :=
  let ⟨t', h1, _, h2⟩ := steps_kept L hcn hq hc hp hr
  ⟨t', h1, h2⟩

theorem steps {as : List Expr} {es : List Core.Expr} {hs : List Hoist} {q : Rel} (L : LSim M x o w db node ρo cur as es hs)
    {n : Nat} (hcn : n = cur.length) {t : Table} (hq : q.Doc w db node ρo t) (hc : (hoist hs n q).DocClean w db node ρo) {zs : List Traced}
    (hp : ∀ z ∈ zs, Permitted M x o cur as z) (hr : Rows cur (zs.map (·.1)) t) :
    ∃ t', (hoist hs n q).Doc w db node ρo t' ∧
      Each (fun (z : Traced) ρ => Reads (cur ++ hs.map fun _ => none) z.1 ρ ∧ Each (Got w ρo ρ) es z.2) zs t' := by
  obtain ⟨t', h1, h2⟩ := steps_tail L hcn hq hc hp hr
  exact ⟨t', h1, Each.mono (fun _ _ h => ⟨h.1, by simpa using h.2 []⟩) h2⟩

/-! ## Traces -/

theorem permitted_none (as : List Expr) (r : Asn) : Permitted M x o cur as (r, as.map fun _ => none) := fun _ _ => unpicked_all as
theorem permitted_ok {as : List Expr} {r : Asn} {vs : List Value} (h : Exprs.Ev M x o r as (.ok vs)) :
    Permitted M x o cur as (r, vs.map fun v => some (r, .ok v)) := fun _ hr => picks_ok hr h
theorem permitted_err {as : List Expr} {r : Asn} {e : Err} (h : Exprs.Ev M x o r as (.error e)) :
    ∃ ps, some (r, .error e) ∈ ps ∧ Permitted M x o cur as (r, ps) := by
  obtain ⟨a, ha, hv⟩ := exprs_error h
  suffices ∀ as : List Expr, a ∈ as → ∃ ps : List Pick, some (r, .error e) ∈ ps ∧ ∀ ρ, Reads cur r ρ → Each (Picked M x o cur ρ) as ps from
    this as ha
  intro as ha
  induction ha with
  | head as => exact ⟨some (r, .error e) :: as.map fun _ => none, .head _, fun ρ hr => ⟨picked hr hv, unpicked_all as⟩⟩
  | tail b _ ih => obtain ⟨ps, h1, h2⟩ := ih; exact ⟨none :: ps, .tail _ h1, fun ρ hr => ⟨unpicked, h2 ρ hr⟩⟩

/-- A trace in which one row fails and nothing else is evaluated. -/
theorem trace_error {as : List Expr} {l : List Asn} {r : Asn} {e : Err} (hr : r ∈ l) (h : Exprs.Ev M x o r as (.error e)) :
    ∃ zs : List Traced, zs.map (·.1) = l ∧ (∀ z ∈ zs, Permitted M x o cur as z) ∧ ∃ z ∈ zs, some (r, .error e) ∈ z.2 := by
  obtain ⟨ps, h1, h2⟩ := permitted_err (cur := cur) h
  induction hr with
  | head l =>
    refine ⟨(r, ps) :: l.map fun a => (a, as.map fun _ => none), by simp [Function.comp_def], fun z hz => ?_, _, .head _, h1⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h2
    · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hz; exact permitted_none as a
  | tail b _ ih =>
    obtain ⟨zs, h3, h4, z, hz, h5⟩ := ih
    refine ⟨(b, as.map fun _ => none) :: zs, by simp [h3], fun z hz => ?_, z, .tail _ hz, h5⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact permitted_none as b
    · exact h4 z hz

theorem argRows_trace {as : List Expr} : ∀ {l : List Asn} {vs : List (List Value)}, ArgRows.Ev M x o as l (.ok vs) →
    ∃ zs : List Traced, zs.map (·.1) = l ∧ (∀ z ∈ zs, Permitted M x o cur as z) ∧
      Each (fun (z : Traced) v => z.2 = v.map fun v => some (z.1, .ok v)) zs vs
  | _, _, .nil => ⟨[], rfl, nofun, trivial⟩
  | _, _, .cons (r := r) (v := v) h h' => by
    obtain ⟨zs, h1, h2, h3⟩ := argRows_trace h'
    refine ⟨(r, v.map fun v => some (r, .ok v)) :: zs, by simp [h1], fun z hz => ?_, rfl, h3⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact permitted_ok h
    · exact h2 z hz

/-- No row fails where the plan meets no error. -/
theorem trace_absurd {es : List Core.Expr} {zs : List Traced} {t : Table} {r : Asn} {e : Err} {S : Traced → Row → Prop}
    (h : Each (fun (z : Traced) ρ => S z ρ ∧ Each (Got w ρo ρ) es z.2) zs t) (hz : ∃ z ∈ zs, some (r, .error e) ∈ z.2)
    (hf : ∀ ρ ∈ t, ∀ e ∈ es, Fine w.env ρo ρ e) : False := by
  obtain ⟨z, hz, he⟩ := hz
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hz
  obtain ⟨ρ, hρ, h1⟩ := Each.get h hi
  exact got_error h1.2 he (hf ρ (List.mem_of_getElem? hρ))

/-! ## Passing columns on -/

theorem reads_only {cols : List Col} {r : Asn} {ρ : Row} (hr : Reads (slots cols) r ρ) :
    Reads (slots cols) (Asn.only (cols.map (·.id)) r) ρ := by
  refine ⟨hr.1, fun i c hi => ?_⟩
  have : c.id ∈ cols.map (·.id) := by
    simp only [slots, List.getElem?_map, Option.map_eq_some_iff, Option.some.injEq] at hi
    obtain ⟨c', h1, rfl⟩ := hi
    exact List.mem_map.2 ⟨c', List.mem_of_getElem? h1, rfl⟩
  unfold Asn.only; rw [ite_eq_left this]; exact hr.2 i c hi

theorem within_only {cols : List Col} {r : Asn} : (Asn.only (cols.map (·.id)) r).Within cols := fun _ h => ite_eq_right h


/-- 意味: 走査の成功した結果 `l` に対応する、計画の書かれたとおりの評価のテーブルがあること。 -/
def Meets (w : World) (db : Source) (node : String) (ρo : Row) (cols : List Col) (q : Rel) (l : List Asn) : Prop :=
  ∃ t, q.Doc w db node ρo t ∧ Rows (slots cols) l t ∧ ∀ r ∈ l, r.Within cols

/-- The rows of a scan as it delivers them. -/
theorem delivered {h : Head} {q : Rel} {k l' : List Asn} {t : Table} (hq : q.Doc w db node ρo t) (hr : Rows (slots h.cols) k t)
    (hd : Delivered h k l') : Meets w db node ρo h.cols q l' := by
  have h1 : Rows (slots h.cols) (k.map (Asn.only h.ids)) t := Each.map_left.1 (Each.mono (fun _ _ => reads_only) hr)
  have h2 : ∀ r ∈ k.map (Asn.only h.ids), r.Within h.cols := fun r hr => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hr; exact within_only
  unfold Delivered at hd
  split at hd
  · subst hd; exact ⟨t, hq, h1, h2⟩
  · obtain ⟨t', h3, h4⟩ := Each.perm hd.symm h1
    exact ⟨t', Core.Rel.Doc.perm w db node hq h3, h4, fun r hr => h2 r (hd.mem_iff.1 hr)⟩

theorem slots_get {cols : List Col} {i : Nat} {c : Col} : (slots cols)[i]? = some (some c) ↔ cols[i]? = some c := by simp [slots]

theorem reads_place {cols : List Col} {is : List Nat} {r : Asn} {ρ : Row} (hr : Reads cur r ρ)
    (hp : Each (fun c i => place cur c = .ok i) cols is) : Reads (slots cols) r (Core.rowOf (Core.exprsOf w.env ρo.full (is.map .col)) ρ) := by
  refine ⟨by simp [Core.rowOf, Core.exprsOf, slots, Each.length hp], fun i c hi => ?_⟩
  rw [slots_get] at hi
  obtain ⟨j, hj, hp⟩ := Each.get hp hi
  obtain ⟨v, h1, h2⟩ := hr.place hp
  have := val_col (w := w) (ρo := ρo) h2 []
  simp only [List.append_nil, valOf] at this
  simp [Core.rowOf, Core.exprsOf, hj, h1, this]

theorem range_col {ρ : Row} : Core.rowOf (Core.exprsOf w.env ρo.full ((List.range ρ.length).map .col)) ρ = ρ := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < ρ.length
  · have := val_col (w := w) (ρo := ρo) (List.getElem?_eq_getElem hi) []
    simp only [List.append_nil, valOf] at this
    simp [Core.rowOf, Core.exprsOf, hi, this]
  · simp [Core.rowOf, Core.exprsOf, hi]

theorem pick_ok {cols : List Col} {q : Rel} {P : Plan} (h : pick cur cols q = .ok P) : P.cols = cols ∧
    ∃ is, Each (fun c i => place cur c = .ok i) cols is ∧ P.rel = if is = List.range cur.length then q else .project (is.map .col) q := by
  unfold pick at h
  simp only [bind_ok, Except.ok.injEq] at h
  obtain ⟨is, h1, rfl⟩ := h
  exact ⟨rfl, is, mapM_ok h1, rfl⟩

/-- `Reorder cur q cols q'`: `q'` passes on the columns `cols` of `q`, which has the columns `cur`. -/
theorem reorder {cols : List Col} {q q' : Rel} {is : List Nat} (hp : Each (fun c i => place cur c = .ok i) cols is)
    (he : q' = if is = List.range cur.length then q else .project (is.map .col) q) :
    (q'.DocClean w db node ρo → q.DocClean w db node ρo) ∧
    ∀ {l t}, q.Doc w db node ρo t → Rows cur l t → ∃ t', q'.Doc w db node ρo t' ∧ Rows (slots cols) l t' := by
  subst he
  split
  · rename_i e
    refine ⟨id, fun {l t} hq hr => ⟨t, hq, Each.mono (fun r ρ h => ?_) hr⟩⟩
    have := reads_place (w := w) (ρo := ρo) h hp
    rwa [e, ← h.1, range_col] at this
  · exact ⟨fun h => h.1, fun {l t} hq hr => ⟨_, ⟨t, hq, .refl _⟩, Each.map_right.1 (Each.mono (fun r ρ h => reads_place h hp) hr)⟩⟩

theorem picked_plan {cols : List Col} {q : Rel} {P : Plan} (h : pick cur cols q = .ok P) : P.cols = cols ∧
    (P.rel.DocClean w db node ρo → q.DocClean w db node ρo) ∧
    ∀ {l t}, q.Doc w db node ρo t → Rows cur l t → ∃ t', P.rel.Doc w db node ρo t' ∧ Rows (slots P.cols) l t' := by
  obtain ⟨h1, is, h2, h3⟩ := pick_ok h
  rw [h1]; exact ⟨rfl, reorder h2 h3⟩

theorem checked_ok {D : Decls} {O : Outer} {P P' : Plan} (h : checked D O P = .ok P') : P = P' := by
  unfold checked at h
  rw [bind_ok] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · cases h; rfl
  · simp at h

/-! ## WHERE -/

theorem ev_one {r : Asn} {a : Expr} {e : Err} (h : Expr.Ev M x o r a (.error e)) : Exprs.Ev M x o r [a] (.error e) := .err (.head _) h

/-- The rows that a condition keeps, once the plan has the values of the condition. -/
theorem keep_trace {p : Expr} : ∀ {l k : List Asn}, Keep.Ev M x o (some p) l (.ok k) →
    ∃ zs : List Traced, zs.map (·.1) = l ∧ (∀ z ∈ zs, ∀ cur, Permitted M x o cur [p] z) ∧
      ∀ {w : World} {ρo : Row} {e : Core.Expr} {S : Asn → Row → Prop} {t : Table},
        Each (fun (z : Traced) ρ => S z.1 ρ ∧ Each (Got w ρo ρ) [e] z.2) zs t → (∀ ρ ∈ t, Fine w.env ρo ρ e) →
        Each S k (t.filter fun ρ => (valOf w.env ρo ρ e).isTrue)
  | _, _, .nil => ⟨[], rfl, nofun, fun {w ρo e S t} h _ => by cases t with | nil => exact trivial | cons => exact h.elim⟩
  | _, _, .yes (r := r) h h' => by
    obtain ⟨zs, h1, h2, h3⟩ := keep_trace h'
    refine ⟨(r, [some (r, .ok (some (.bool true)))]) :: zs, by simp [h1], fun z hz => ?_, fun {w ρo e S t} hg hf => ?_⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact fun cur ρ hr => ⟨picked hr h, trivial⟩
      · exact h2 z hz
    · match t, hg with
      | ρ :: t, hg =>
        have hv := Except.ok.inj (hg.1.2.1 _ _ rfl (hf ρ (.head _)))
        rw [List.filter_cons_of_pos (by rw [← hv]; rfl)]
        exact ⟨hg.1.1, h3 hg.2 fun ρ h => hf ρ (.tail _ h)⟩
  | _, _, .no (r := r) (v := v) h hv h' => by
    obtain ⟨zs, h1, h2, h3⟩ := keep_trace h'
    refine ⟨(r, [some (r, .ok v)]) :: zs, by simp [h1], fun z hz => ?_, fun {w ρo e S t} hg hf => ?_⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact fun cur ρ hr => ⟨picked hr h, trivial⟩
      · exact h2 z hz
    · match t, hg with
      | ρ :: t, hg =>
        have hv' := Except.ok.inj (hg.1.2.1 _ _ rfl (hf ρ (.head _)))
        rw [List.filter_cons_of_neg (by rw [← hv']; exact fun h => hv (Core.Value.isTrue_iff.1 h))]
        exact h3 hg.2 fun ρ h => hf ρ (.tail _ h)

/-- A condition over rows whose expressions are prepared by `hoist`. -/
theorem filter_sim {p : Expr} {e : Core.Expr} {hs : List Hoist} {q : Rel} {n : Nat} (hcn : n = cur.length) {l : List Asn} {t : Table} {res : Except Err (List Asn)}
    (L : LSim M x o w db node ρo cur [p] [e] hs) (hc : (Rel.filter e (hoist hs n q)).DocClean w db node ρo)
    (hq : q.Doc w db node ρo t) (hr : Rows cur l t) (hk : Keep.Ev M x o (some p) l res) :
    ∃ k t', res = .ok k ∧ (Rel.filter e (hoist hs n q)).Doc w db node ρo t' ∧ Rows (cur ++ hs.map fun _ => none) k t' := by
  cases res with
  | error err =>
    cases hk with
    | err hm h =>
      obtain ⟨zs, h1, h2, h3⟩ := trace_error (cur := cur) hm (ev_one h)
      obtain ⟨t', h4, h5⟩ := steps L hcn hq hc.1 h2 (h1 ▸ hr)
      exact (trace_absurd h5 ⟨_, h3.choose_spec.1, h3.choose_spec.2⟩ fun ρ h e' he => by
        rw [List.mem_singleton.1 he]; exact hc.2 t' h4 ρ h).elim
  | ok k =>
    obtain ⟨zs, h1, h2, h3⟩ := keep_trace hk
    obtain ⟨t', h4, h5⟩ := steps L hcn hq hc.1 (fun z hz => h2 z hz cur) (h1 ▸ hr)
    exact ⟨k, _, rfl, ⟨t', h4, .refl _⟩, h3 h5 fun ρ h => hc.2 t' h4 ρ h⟩

/-! ## Columns with values -/

theorem of_none {c : ColId} : ∀ {ids : List ColId} {vs : List Value}, c ∉ ids → Asn.of ids vs c = none
  | [], _, _ | _ :: _, [], _ => rfl
  | i :: ids, v :: vs, h => by
    unfold Asn.of
    rw [ite_eq_right fun e : c = i => h (e ▸ List.mem_cons_self)]; exact of_none fun h' => h (.tail _ h')

theorem of_first {c : Col} : ∀ {cs : List Col} {vs : List Value} {i : Nat}, cs.findIdx? (·.id = c.id) = some i → cs.length = vs.length →
    Asn.of (cs.map (·.id)) vs c.id = vs[i]?
  | [], _, _, h, _ => by simp at h
  | a :: cs, v :: vs, i, h, hl => by
    simp only [List.map_cons, Asn.of]
    rw [List.findIdx?_cons] at h
    by_cases e : a.id = c.id
    · simp only [e, decide_true, ↓reduceIte, Option.some.injEq] at h; subst h; simp [e]
    · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨j, h, rfl⟩ := h
      rw [ite_eq_right fun h => e h.symm, of_first h (by simpa using hl)]; rfl

theorem findIdx_self {c : Col} : ∀ {cs : List Col} {i : Nat}, (cs.map (·.id)).Nodup → cs[i]? = some c → cs.findIdx? (·.id = c.id) = some i
  | a :: cs, 0, _, h => by simp at h; subst h; simp [List.findIdx?_cons]
  | a :: cs, i + 1, hn, h => by
    have hn := List.nodup_cons.1 hn
    have h' : cs[i]? = some c := by simpa using h
    have : a.id ≠ c.id := fun e => hn.1 (List.mem_map.2 ⟨c, List.mem_of_getElem? h', e.symm⟩)
    rw [List.findIdx?_cons, findIdx_self hn.2 h']; simp [this]

theorem separate_ids {p q : List Col} : separateIds p q = true ↔ ∀ a ∈ p.map (·.id), a ∉ q.map (·.id) := by simp only [separateIds, decide_eq_true_eq]

theorem distinct_nodup {cs : List Col} : distinctIds cs = true ↔ (cs.map (·.id)).Nodup := by simp [distinctIds]

theorem reads_of {cols : List Col} {vs : Row} (hn : (cols.map (·.id)).Nodup) (hl : cols.length = vs.length) :
    Reads (slots cols) (Asn.of (cols.map (·.id)) vs) vs :=
  ⟨by simp [slots, hl], fun i c hc => of_first (findIdx_self hn (slots_get.1 hc)) hl⟩

theorem within_of {cols : List Col} {vs : Row} : (Asn.of (cols.map (·.id)) vs).Within cols := fun _ h => of_none h

theorem Reads.with {a b : Asn} {ρa ρb : Row} {more : Slots} (ha : Reads cur a ρa) (hb : Reads more b ρb)
    (hd : ∀ c, some c ∈ cur → b c.id = none) : Reads (cur ++ more) (a.with b) (ρa ++ ρb) := by
  refine Reads.append ⟨ha.1, fun i c hc => ?_⟩ more hb.1 fun i c hc => ?_
  · simp only [Asn.with, hd c (List.mem_of_getElem? hc), Option.none_or]; exact ha.2 i c hc
  · have h1 := hb.2 i c hc
    have : i < ρb.length := hb.1 ▸ (List.getElem?_eq_some_iff.1 hc).1
    simp only [Asn.with, h1, List.getElem?_eq_getElem this, Option.some_or]

/-! ## SELECT -/

theorem computed_trace {cs : List (Col × Expr)} : ∀ {l k : List Asn}, Computed.Ev M x o cs l (.ok k) →
    ∃ zs : List Traced, zs.map (·.1) = l ∧ (∀ z ∈ zs, ∀ cur, Permitted M x o cur (cs.map (·.2)) z) ∧
      Each (fun (z : Traced) r' => ∃ vs : List Value, vs.length = cs.length ∧ z.2 = vs.map (fun v => some (z.1, .ok v)) ∧
        r' = z.1.with (.of (cs.map (·.1.id)) vs)) zs k
  | _, _, .nil => ⟨[], rfl, nofun, trivial⟩
  | _, _, .cons (r := r) (vs := vs) h h' => by
    obtain ⟨zs, h1, h2, h3⟩ := computed_trace h'
    refine ⟨(r, vs.map fun v => some (r, .ok v)) :: zs, by simp [h1], fun z hz => ?_, ⟨vs, ?_, rfl, rfl⟩, h3⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact fun cur => permitted_ok h
      · exact h2 z hz
    · have := Each.length (permitted_ok (cur := []) h [] ⟨rfl, fun i c h => by simp at h⟩)
      simpa using this.symm


theorem outExpr_ok {cs : List Col} {es : List Core.Expr} {c : Col} {e : Core.Expr} (h : outExpr cur cs es c = .ok e) :
    (∃ i : Nat, cs.findIdx? (·.id = c.id) = some i ∧ es[i]? = some e) ∨
      (cs.findIdx? (·.id = c.id) = none ∧ ∃ i, place cur c = .ok i ∧ e = .col i) := by
  unfold outExpr at h
  split at h
  · rename_i i hi
    split at h
    · rename_i e' he
      split at h
      · cases h; exact .inl ⟨i, hi, he⟩
      · simp at h
    · simp at h
  · rename_i hn
    simp only [bind_ok, Except.ok.injEq] at h
    obtain ⟨i, h1, rfl⟩ := h
    exact .inr ⟨hn, i, h1, rfl⟩

theorem project_sim {cs : List (Col × Expr)} {cols : List Col} {es out : List Core.Expr} {hs : List Hoist} {q : Rel} {n : Nat} (hcn : n = cur.length) {l : List Asn}
    {t : Table} {res : Except Err (List Asn)} (L : LSim M x o w db node ρo cur (cs.map (·.2)) es hs)
    (hn : ((cs.map (·.1)).map (·.id)).Nodup) (hall : ∀ c ∈ cs.map (·.1), c ∈ cols)
    (ho : Each (fun c e => outExpr cur (cs.map (·.1)) es c = .ok e) cols out)
    (hc : (Rel.project out (hoist hs n q)).DocClean w db node ρo)
    (hq : q.Doc w db node ρo t) (hr : Rows cur l t) (hk : Computed.Ev M x o cs l res) :
    ∃ k t', res = .ok k ∧ (Rel.project out (hoist hs n q)).Doc w db node ρo t' ∧ Rows (slots cols) k t' := by
  -- every computed column is passed on, so that the plan evaluates it as well
  have fine : ∀ {ρ : Row}, es.length = cs.length → (∀ e ∈ out, Fine w.env ρo ρ e) → ∀ e ∈ es, Fine w.env ρo ρ e := fun {ρ} hl h e he => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem he
    have hi' : i < (cs.map (·.1)).length := by rw [List.length_map, ← hl]; exact (List.getElem?_eq_some_iff.1 hi).1
    have hci := List.getElem?_eq_getElem hi'
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (hall _ (List.mem_of_getElem? hci))
    obtain ⟨e', he', h1⟩ := Each.get ho hj
    rcases outExpr_ok h1 with ⟨i', h2, h3⟩ | ⟨h2, _⟩
    · rw [findIdx_self hn hci] at h2; cases h2
      rw [hi] at h3; cases h3; exact h _ (List.mem_of_getElem? he')
    · rw [findIdx_self hn hci] at h2; cases h2
  have len : ∀ {zs : List Traced} {t' : Table} {S : Traced → Row → Prop}, (∀ z ∈ zs, z.2.length = cs.length) →
      Each (fun (z : Traced) ρ => S z ρ ∧ Each (Got w ρo ρ) es z.2) zs t' → t' ≠ [] → es.length = cs.length := by
    intro zs t' S h1 h2 h3
    match zs, t', h2 with
    | z :: zs, _ :: _, h2 => rw [Each.length h2.1.2]; exact h1 z (.head _)
    | [], [], _ => exact absurd rfl h3
  cases res with
  | error err =>
    cases hk with
    | err hm h =>
      obtain ⟨zs, h1, h2, z, hz, h3⟩ := trace_error (cur := cur) hm h
      obtain ⟨t', h4, h5⟩ := steps L hcn hq hc.1 h2 (h1 ▸ hr)
      refine (trace_absurd h5 ⟨z, hz, h3⟩ fun ρ h => fine (len ?_ h5 (List.ne_nil_of_mem h)) (hc.2 t' h4 ρ h)).elim
      intro z hz
      have hm : z.1 ∈ zs.map (·.1) := List.mem_map.2 ⟨z, hz, rfl⟩
      obtain ⟨i, hi⟩ := List.getElem?_of_mem (h1 ▸ hm)
      obtain ⟨ρ, _, h6⟩ := Each.get hr hi
      have := Each.length (h2 z hz ρ h6)
      simpa using this.symm
  | ok k =>
    obtain ⟨zs, h1, h2, h3⟩ := computed_trace hk
    obtain ⟨t', h4, h5⟩ := steps L hcn hq hc.1 (fun z hz => h2 z hz cur) (h1 ▸ hr)
    refine ⟨k, _, rfl, ⟨t', h4, .refl _⟩, Each.map_right.1 (Each.mono ?_ (Each.comp (Each.flip h3) (Each.with_mem h5)))⟩
    rintro r' ρ ⟨z, ⟨vs, hl, hz, rfl⟩, ⟨hr1, hg⟩, hm⟩
    have hf := fine (by rw [Each.length hg, hz, List.length_map, hl]) (hc.2 t' h4 ρ hm)
    rw [hz] at hg
    have hv := got_ok hg hf
    refine ⟨by simp [Core.rowOf, Core.exprsOf, slots, Each.length ho], fun i c hi => ?_⟩
    rw [slots_get] at hi
    obtain ⟨e, he, h6⟩ := Each.get ho hi
    simp only [Core.rowOf, Core.exprsOf, List.map_map, List.getElem?_map, he, Option.map_some, Function.comp]
    rcases outExpr_ok h6 with ⟨j, h7, h8⟩ | ⟨h7, j, h8, rfl⟩
    · have := of_first (vs := vs) h7 (by simp [hl])
      rw [List.map_map] at this
      simp only [Asn.with, Function.comp_def] at this ⊢
      rw [this, hv, List.getElem?_map, h8]; rfl
    · have hnone : Asn.of (cs.map (·.1.id)) vs c.id = none := of_none fun hm => by
        obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
        have := List.findIdx?_eq_none_iff.1 h7 y.1 (List.mem_map.2 ⟨y, hy, rfl⟩)
        simp [e] at this
      have hp := (hr1.2 j c (by
        have := place_ok h8
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1]; exact this))
      have hj : j < ρ.length := by
        rw [hr1.1, List.length_append]; exact Nat.lt_add_right _ (List.getElem?_eq_some_iff.1 (place_ok h8)).1
      have hx := val_col (w := w) (ρo := ρo) (List.getElem?_eq_getElem hj) []
      simp only [List.append_nil, valOf] at hx
      simp only [Asn.with, hnone, Option.none_or, hp, hx, List.getElem?_eq_getElem hj]

end Flowtract.GoogleSql.Tree
