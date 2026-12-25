import Flowtract.GoogleSql.Tree.SimRows

/-!
# Flowtract.GoogleSql.Tree.SimScan — tables, order, LIMIT, unions, arrays and joins
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Source Err Res Value Table Each Rel)

variable {w : World} {db : Source} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots}

/-! ## Columns by position -/

/-- The columns at the places `is` of a row. -/
def at_ (w : World) (ρo : Row) (is : List Nat) (ρ : Row) : Row := Core.rowOf (Core.exprsOf w.env ρo.full (is.map .col)) ρ

theorem at_length {is : List Nat} {ρ : Row} : (at_ w ρo is ρ).length = is.length := by simp [at_, Core.rowOf, Core.exprsOf]

theorem at_eq {is : List Nat} {ρ vs : Row} (h : Each (fun i v => ρ[i]? = some v) is vs) : at_ w ρo is ρ = vs := by
  induction is generalizing vs with
  | nil => cases vs with | nil => rfl | cons => exact h.elim
  | cons i is ih =>
    match vs, h with
    | v :: vs, h =>
      have := val_col (w := w) (ρo := ρo) h.1 []
      simp only [List.append_nil, valOf] at this
      have h2 := ih h.2
      simp only [at_, Core.rowOf, Core.exprsOf, List.map_cons, List.map_map] at h2 ⊢
      rw [h2, this]

theorem at_getD {is : List Nat} {ρ : Row} (h : ∀ i ∈ is, i < ρ.length) : at_ w ρo is ρ = is.map (ρ.getD · none) := by
  refine at_eq ?_
  induction is with
  | nil => exact trivial
  | cons i is ih =>
    have := h i (.head _)
    exact ⟨by simp [List.getD_eq_getElem?_getD, this], ih fun j hj => h j (.tail _ hj)⟩

/-- The columns of a row-by-row function, in the order its contract states. -/
theorem at_placing {p : Core.Placement} {ρ v : Row} {m k : Nat} (hm : ρ.length = m) (h : (ρ ++ v).length = m + k) :
    at_ w ρo (placing p m k) (ρ ++ v) = placed p ρ v := by
  have hk : v.length = k := by rw [List.length_append, hm] at h; exact Nat.add_left_cancel h
  subst hm hk
  cases p with
  | after => simpa [placing, placed, at_] using range_col (w := w) (ρo := ρo) (ρ := ρ ++ v)
  | before =>
    rw [at_getD fun i hi => by simp only [placing, List.mem_append, List.mem_map, List.mem_range] at hi; rw [List.length_append]; omega]
    simp only [placing, placed, List.map_append, List.map_map]
    congr 1
    · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp [List.getD_eq_getElem?_getD, h2]
    · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, h2]

/-- All rows of a row-by-row function: in the order of the contract, and as the core gives them. -/
theorem rows_placing {p : Core.Placement} {m k : Nat} : ∀ {u : Core.Table} {ts : List Core.Table}, (∀ ρ ∈ u, ρ.length = m) →
    (∀ v ∈ (List.zipWith (fun r t => t.map (r ++ ·)) u ts).flatten, v.length = m + k) →
    (List.zipWith (fun r t => t.map (placed p r)) u ts).flatten = (List.zipWith (fun r t => t.map (r ++ ·)) u ts).flatten.map (at_ w ρo (placing p m k))
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | ρ :: u, t :: ts, hu, hv => by
    simp only [List.zipWith_cons_cons, List.flatten_cons, List.mem_append, List.map_append] at hv ⊢
    rw [rows_placing (fun r h => hu r (.tail _ h)) fun v h => hv v (.inr h), List.map_map]
    congr 1
    refine List.map_congr_left fun v h => ?_
    exact (at_placing (hu ρ (.head _)) (hv _ (.inl (List.mem_map.2 ⟨v, h, rfl⟩)))).symm

theorem rows_placed_length {p : Core.Placement} {n : Nat} : ∀ {u : Core.Table} {ts : List Core.Table},
    (∀ v ∈ (List.zipWith (fun r t => t.map (placed p r)) u ts).flatten, v.length = n) →
    ∀ v ∈ (List.zipWith (fun r t => t.map (r ++ ·)) u ts).flatten, v.length = n
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | ρ :: u, t :: ts, hv => by
    simp only [List.zipWith_cons_cons, List.flatten_cons, List.mem_append] at hv ⊢
    rintro v (h | h)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      rw [← hv _ (.inl (List.mem_map.2 ⟨b, hb, rfl⟩))]
      cases p <;> simp [placed, Nat.add_comm]
    · exact rows_placed_length (fun v h => hv v (.inr h)) v h

theorem placing_length {p : Core.Placement} {m k : Nat} : (placing p m k).length = m + k := by
  cases p <;> simp [placing, Nat.add_comm]

/-- The plan that passes on the columns at `is` of `n`. -/
theorem select_doc {q q' : Rel} {is : List Nat} {n : Nat} (he : q' = if is = List.range n then q else .project (is.map .col) q) :
    (q'.DocClean w db node ρo → q.DocClean w db node ρo) ∧
    ∀ {t}, q.Doc w db node ρo t → (∀ ρ ∈ t, ρ.length = n) → q'.Doc w db node ρo (t.map (at_ w ρo is)) := by
  subst he
  split
  · rename_i e
    refine ⟨id, fun {t} hq hl => ?_⟩
    have : t.map (at_ w ρo is) = t := by
      conv => rhs; rw [← List.map_id t]
      refine List.map_congr_left fun ρ hρ => ?_
      rw [e, ← hl ρ hρ]; exact range_col
    rwa [this]
  · exact ⟨fun h => h.1, fun {t} hq _ => ⟨t, hq, .refl _⟩⟩

theorem vals_place {cs : List Col} {is : List Nat} {r : Asn} {ρ : Row} (hr : Reads cur r ρ)
    (hp : Each (fun c i => place cur c = .ok i) cs is) : r.vals (cs.map (·.id)) = some (at_ w ρo is ρ) := by
  unfold Asn.vals
  rw [mapM_some]
  induction cs generalizing is with
  | nil => cases is with | nil => trivial | cons => exact hp.elim
  | cons c cs ih =>
    match is, hp with
    | i :: is, hp =>
      obtain ⟨v, h1, h2⟩ := hr.place hp.1
      have := val_col (w := w) (ρo := ρo) h2 []
      simp only [List.append_nil, valOf] at this
      refine ⟨?_, ih hp.2⟩
      simp only [h1, this]

/-- The values of all columns of a scan are the row of the plan. -/
theorem vals_all {cols : List Col} {r : Asn} {ρ : Row} (hr : Reads (slots cols) r ρ) : r.vals (cols.map (·.id)) = some ρ := by
  unfold Asn.vals
  rw [mapM_some]
  obtain ⟨hl, hv⟩ := hr
  simp only [slots, List.length_map] at hl
  suffices ∀ (cols : List Col) (ρ : Row), ρ.length = cols.length → (∀ (i : Nat) (c : Col), cols[i]? = some c → r c.id = ρ[i]?) →
      Each (fun a b => r a = some b) (cols.map (·.id)) ρ from this cols ρ hl fun i c h => hv i c (slots_get.2 h)
  intro cols
  induction cols with
  | nil => intro ρ h _; cases ρ with | nil => trivial | cons => simp at h
  | cons c cols ih =>
    intro ρ h h'
    match ρ, h with
    | v :: ρ, h => exact ⟨by simpa using h' 0 c rfl, ih ρ (by simpa using h) fun i c' hc => by simpa using h' (i + 1) c' (by simpa using hc)⟩

theorem rows_of {cols : List Col} (hn : distinctIds cols = true) : ∀ {vs : List (List Value)}, (∀ v ∈ vs, v.length = cols.length) →
    Rows (slots cols) (vs.map (Asn.of (cols.map (·.id)))) vs
  | [], _ => trivial
  | v :: _, h => ⟨reads_of (distinct_nodup.1 hn) (h v (.head _)).symm, rows_of hn fun v hv => h v (.tail _ hv)⟩

/-- Rows made from lists of values, in any order. -/
theorem meets_of {cols : List Col} (hn : distinctIds cols = true) {q : Rel} {vs : Table} {l : List Asn} (hq : q.Doc w db node ρo vs)
    (hl : ∀ v ∈ vs, v.length = cols.length) (hp : l.Perm (vs.map (Asn.of (cols.map (·.id))))) : Meets w db node ρo cols q l := by
  obtain ⟨t', h1, h2⟩ := Each.perm hp.symm (rows_of hn hl)
  refine ⟨t', Core.Rel.Doc.perm w db node hq h1, h2, fun r hr => ?_⟩
  obtain ⟨v, _, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 hr)
  exact within_of

theorem perm_of_ite {α : Type} {l l' : List α} {b : Bool} (h : if b then l' = l else l'.Perm l) : l'.Perm l := by
  split at h
  · exact h ▸ .refl _
  · exact h

theorem Rows.length_mem {l : List Asn} {t : Table} (h : Rows cur l t) : ∀ ρ ∈ t, ρ.length = cur.length := fun ρ hρ => by
  obtain ⟨_, _, h⟩ := Each.of_mem h ρ hρ; exact h.1

theorem Each.join {α β γ : Type} {R : α → β → Prop} {S : α → γ → Prop} {Q : β → γ → Prop} : ∀ {l : List α} {m : List β} {n : List γ},
    Each R l m → Each S l n → (∀ a b c, R a b → S a c → Q b c) → Each Q m n
  | [], [], [], _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h, h', H => ⟨H _ _ _ h.1 h'.1, Each.join h.2 h'.2 H⟩


/-! ## Tables -/

/-- 意味: 解析器の木の側の表の内容 `T` と、中核の側の内容 `db` が、同じ表であること。値の意味を持たない型の列は、中核の側には無い。 -/
def TablesOk (D : Decls) (T : Tables) (db : Source) : Prop := ∀ n l, D.tables n = some l → ∀ ρo, db.clean n ρo → ∀ res, T n res →
  ∃ t u, res = .ok t ∧ db.gives n ρo u ∧ Each (fun (r : Stored) (ρ : Row) => ρ.length = l.types.length ∧
    ∀ i p, l.pos[i]? = some (some p) → ∃ v, r i = some v ∧ ρ[p]? = some v) t u

/-- 題名: モデルに入らない列だけを変えた内容も、中核の側の同じ内容に対応する

**A table that differs from another one only in columns without value semantics stands for the same table of the core.**

意味: 表の内容 `T` が中核の側の `db` に対応し、`T'` が、モデルに入る列では `T` と同じなら、`T'` も同じ `db` に対応する。許される
結果が変わらないことは、`Translate.unread_irrelevant` が述べる。 -/
theorem TablesOk.unmodelled {D : Decls} {T T' : Tables} (h : TablesOk D T db)
    (hd : ∀ n l, D.tables n = some l → ∀ res', T' n res' → ∃ res, T n res ∧ match res, res' with
      | .ok t, .ok t' => Each (fun (r r' : Stored) => ∀ i p, l.pos[i]? = some (some p) → r i = r' i) t t'
      | .error e, .error e' => e = e'
      | _, _ => False) : TablesOk D T' db := fun n l hl ρo hc res' hr' => by
  obtain ⟨res, hr, hs⟩ := hd n l hl res' hr'
  obtain ⟨t, u, rfl, h1, h2⟩ := h n l hl ρo hc res hr
  cases res' with
  | error e => exact hs.elim
  | ok t' =>
    refine ⟨t', u, rfl, h1, ?_⟩
    clear hr hr' h1
    induction t generalizing t' u with
    | nil => cases t' with
      | nil => exact h2
      | cons => exact hs.elim
    | cons r t ih => cases t' with
      | nil => exact hs.elim
      | cons r' t' => cases u with
        | nil => exact h2.elim
        | cons ρ u => exact ⟨⟨h2.1.1, fun i p hp => by rw [← hs.1 i p hp]; exact h2.1.2 i p hp⟩, ih u h2.2 t' hs.2⟩

theorem table_sim {D : Decls} {h : Head} {n a : String} {is ps : List Nat} {lay : Layout} {res : Except Err (List Asn)} {q : Rel}
    (hT : TablesOk D x.tables db) (hl : D.tables n = some lay) (hlen : h.cols.length = (h.at is).length) (hn : distinctIds h.cols = true)
    (hp : Each (fun i p => lay.pos[i]? = some (some p)) (h.at is) ps)
    (hq : q = if ps = List.range lay.types.length then .scan n else .project (ps.map .col) (.scan n))
    (hc : db.clean n ρo) (hv : Scan.Ev M x o (.table h n a is) res) : ∃ l, res = .ok l ∧ Meets w db node ρo h.cols q l := by
  cases hv with
  | tableErr h1 => obtain ⟨_, _, h4, _⟩ := hT n lay hl ρo hc _ h1; cases h4
  | table h1 h2 h3 =>
    obtain ⟨t, u, h4, h5, h6⟩ := hT n lay hl ρo hc _ h1
    cases h4
    refine ⟨_, rfl, ?_⟩
    have hu : ∀ ρ ∈ u, ρ.length = lay.types.length := fun ρ hρ => by
      obtain ⟨_, _, h⟩ := Each.of_mem h6 ρ hρ; exact h.1
    have hd := (select_doc (w := w) (db := db) (node := node) (ρo := ρo) hq).2 (t := u) ⟨u, h5, .refl _⟩ hu
    refine meets_of hn hd (fun v hv => ?_) ?_
    · obtain ⟨ρ, _, rfl⟩ := List.mem_map.1 hv; rw [at_length, hlen, Each.length hp]
    · refine h3.trans (.of_eq (congrArg _ (Each.eq_map (Each.join h6 (mapM_some.1 h2) fun r ρ v h8 h9 => ?_))))
      exact at_eq (Each.join hp (mapM_some.1 h9) fun i p v h10 h11 => by
        obtain ⟨v', h12, h13⟩ := h8.2 i p h10; rw [h11] at h12; cases h12; exact h13)
  | input hi => simp [Scan.inputs] at hi

/-- An outcome of a scan: a success, met by the plan. -/
def Ok (w : World) (db : Source) (node : String) (ρo : Row) (cols : List Col) (q : Rel) (res : Except Err (List Asn)) : Prop :=
  ∃ l, res = .ok l ∧ Meets w db node ρo cols q l

theorem not_ok {cols : List Col} {q : Rel} {e : Err} {P : Prop} (h : Ok w db node ρo cols q (.error e)) : P := by
  obtain ⟨_, h, _⟩ := h; cases h

/-- Rows of a plan, then the columns the scan passes on. -/
theorem pick_meets {h : Head} {q : Rel} {P : Plan} {k l' : List Asn} (hp : pick cur h.cols q = .ok P) (hk : ∃ t, q.Doc w db node ρo t ∧ Rows cur k t)
    (hd : Delivered h k l') : Meets w db node ρo h.cols P.rel l' := by
  obtain ⟨t, h1, h2⟩ := hk
  obtain ⟨h3, _, h4⟩ := picked_plan (w := w) (db := db) (node := node) (ρo := ρo) hp
  obtain ⟨t', h5, h6⟩ := h4 h1 h2
  rw [h3] at h6
  exact delivered h5 h6 hd

/-! ## Order -/

theorem col_val {O : Outer} {c : Col} {k : Bool} {e : Core.Expr} {r : Asn} {ρ : Row} (h : colExpr O cur c k = .ok e) (hO : Sees O o ρo)
    (hr : Reads cur r ρ) : (if k then o c.id else r c.id) = some (valOf w.env ρo ρ e) := by
  unfold colExpr at h
  cases k with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Except.ok.injEq] at h
    obtain ⟨i, h1, rfl⟩ := h
    obtain ⟨v, h2, h3⟩ := hr.place h1
    have := val_col (w := w) (ρo := ρo) h3 []
    simp only [List.append_nil] at this
    simp [h2, this]
  | true =>
    simp only [↓reduceIte] at h
    split at h
    · rename_i c' i hf
      split at h
      · rename_i e'; cases h; subst e'
        obtain ⟨v, h1, h2⟩ := hO _ _ (List.mem_of_find?_eq_some hf)
        simp only [↓reduceIte, h1, valOf, Core.Expr.eval, Core.cellAt_full h2]; rfl
      · simp at h
    · simp at h

theorem dirOf_ok {i : OrderItem} {d : Core.Dir} (h : dirOf i = .ok d) (a b : Value) : i.before a b = !Core.keyLe d b a := by
  have key : ∀ far : Bool, OrderItem.before.nullsFirst i = (far == i.descending) → i.before a b = !Core.keyLe ⟨i.descending, far⟩ b a := fun far hf => by
    have h1 : ∀ d : Core.Datum, Core.Value.le none (some d) = true := fun d => by cases d <;> simp [Core.Value.le, Core.Value.key]
    have h2 : ∀ d : Core.Datum, Core.Value.le (some d) none = false := fun d => by cases d <;> simp [Core.Value.le, Core.Value.key]
    cases a <;> cases b <;> simp only [OrderItem.before, Core.keyLe, hf, h1, h2] <;> cases i.descending <;> cases far <;> simp [Core.Value.le]
  unfold dirOf at h
  split at h
  · rename_i hn
    cases h
    refine key false ?_
    unfold OrderItem.before.nullsFirst
    rcases hn with h | h <;> cases hd : i.descending <;> simp [h]
  · split at h
    · rename_i hn; cases h
      refine key _ ?_
      unfold OrderItem.before.nullsFirst
      simp [hn]
    · split at h
      · rename_i hn; cases h
        refine key _ ?_
        unfold OrderItem.before.nullsFirst
        cases hd : i.descending <;> simp [hn]
      · simp at h

theorem before_keys {is : List OrderItem} {os : List (Core.Expr × Core.Dir)} {O : Outer} {a b : Asn} {ρa ρb : Row}
    (h : Each (fun (i : OrderItem) (e : Core.Expr × Core.Dir) => colExpr O cur i.col i.correlated = .ok e.1 ∧ dirOf i = .ok e.2) is os)
    (hO : Sees O o ρo) (ha : Reads cur a ρa) (hb : Reads cur b ρb) :
    Before o is b a ↔ Core.keysLe (os.map (·.2)) (Core.rowOf (Core.exprsOf w.env ρo.full (os.map (·.1))) ρa)
      (Core.rowOf (Core.exprsOf w.env ρo.full (os.map (·.1))) ρb) = false := by
  induction is generalizing os with
  | nil => cases os with | nil => simp [Before, Core.keysLe] | cons => exact h.elim
  | cons i is ih =>
    match os, h with
    | (e, d) :: os, h =>
      have h1 : Before.get o i a = some (valOf w.env ρo ρa e) := col_val h.1.1 hO ha
      have h2 : Before.get o i b = some (valOf w.env ρo ρb e) := col_val h.1.1 hO hb
      have h3 := ih h.2
      simp only [Core.rowOf, Core.exprsOf, List.map_map] at h3
      simp only [Before, h1, h2, Option.some.injEq, exists_and_left, exists_eq_left', dirOf_ok h.1.2, h3, Core.rowOf, Core.exprsOf,
        List.map_cons, List.map_map, Core.keysLe]
      change _ ↔ (Core.keyLe d (valOf w.env ρo ρa e) (valOf w.env ρo ρb e) && (!Core.keyLe d (valOf w.env ρo ρb e) (valOf w.env ρo ρa e) || _)) = false
      cases Core.keyLe d (valOf w.env ρo ρa e) (valOf w.env ρo ρb e) <;> cases Core.keyLe d (valOf w.env ρo ρb e) (valOf w.env ρo ρa e) <;> simp

theorem orderExprs_ok {O : Outer} {is : List OrderItem} {os : List (Core.Expr × Core.Dir)} (h : orderExprs O cur is = .ok os) :
    Each (fun (i : OrderItem) (e : Core.Expr × Core.Dir) => colExpr O cur i.col i.correlated = .ok e.1 ∧ dirOf i = .ok e.2) is os := by
  refine Each.mono (fun i e h => ?_) (mapM_ok h)
  simp only [bind_ok, Except.ok.injEq] at h
  obtain ⟨e', h1, d, h2, rfl⟩ := h
  exact ⟨h1, h2⟩

theorem Each.pairwise {α β : Type} {R : α → β → Prop} {S : α → α → Prop} {Q : β → β → Prop} (H : ∀ a b a' b', R a b → R a' b' → S a a' → Q b b') :
    ∀ {l : List α} {m : List β}, Each R l m → l.Pairwise S → m.Pairwise Q
  | [], [], _, _ => .nil
  | a :: l, b :: m, h, hp => by
    have hp := List.pairwise_cons.1 hp
    refine List.pairwise_cons.2 ⟨fun b' hb => ?_, Each.pairwise H h.2 hp.2⟩
    obtain ⟨a', ha, hr⟩ := Each.of_mem h.2 b' hb
    exact H _ _ _ _ h.1 hr (hp.1 a' ha)

/-- Rows put into an order are rows of the plan in the order of its keys. -/
theorem arranged {O : Outer} {is : List OrderItem} {os : List (Core.Expr × Core.Dir)} {l k : List Asn} {t : Table}
    (h : orderExprs O cur is = .ok os) (hO : Sees O o ρo) (hr : Rows cur l t) (ha : Arranged o is l k) :
    ∃ p : Table, p.Perm t ∧ Rows cur k p ∧ p.Pairwise (fun a b => Core.keysLe (os.map (·.2))
      (Core.rowOf (Core.exprsOf w.env ρo.full (os.map (·.1))) a) (Core.rowOf (Core.exprsOf w.env ρo.full (os.map (·.1))) b) = true) := by
  obtain ⟨p, h1, h2⟩ := Each.perm ha.1.symm hr
  refine ⟨p, h1.symm, h2, Each.pairwise (fun a ρa b ρb hra hrb hn => ?_) h2 ha.2⟩
  have := mt (before_keys (w := w) (orderExprs_ok h) hO hra hrb).2 hn
  simpa using this

theorem Each.take {α β : Type} {R : α → β → Prop} : ∀ (n : Nat) {l : List α} {m : List β}, Each R l m → Each R (l.take n) (m.take n)
  | 0, _, _, _ => by simp [Each]
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: _, _ :: _, h => ⟨h.1, Each.take n h.2⟩

theorem Each.drop {α β : Type} {R : α → β → Prop} : ∀ (n : Nat) {l : List α} {m : List β}, Each R l m → Each R (l.drop n) (m.drop n)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: _, _ :: _, h => Each.drop n h.2

theorem Each.cut {α β : Type} {R : α → β → Prop} (n : Core.Span) {l : List α} {m : List β} (h : Each R l m) : Each R (n.cut l) (n.cut m) :=
  Each.take _ (Each.drop _ h)

theorem limit_doc {os : List (Core.Expr × Core.Dir)} {n : Core.Span} {q : Rel} {t p : Table} (hq : q.Doc w db node ρo t) (hp : p.Perm t)
    (ho : p.Pairwise (fun a b => Core.keysLe (os.map (·.2))
      (Core.rowOf (Core.exprsOf w.env ρo.full (os.map (·.1))) a) (Core.rowOf (Core.exprsOf w.env ρo.full (os.map (·.1))) b) = true)) :
    (Rel.limit os n q).Doc w db node ρo (n.cut p) := ⟨t, hq, p, hp, ho, .refl _⟩

theorem countOf_ok {e : Expr} {n : Nat} {m : Option Nat} (h : countOf e = .ok n) (hc : CountOf (some e) m) : m = some n := by
  unfold countOf at h
  split at h
  · split at h
    · cases h; exact hc.2
    · simp at h
  · simp at h

/-- The numbers of LIMIT and OFFSET as the meaning reads them are those of the range. -/
theorem limitSpan_ok {c d : Option Expr} {s : Core.Span} {n m : Option Nat} (h : limitSpan c d = .ok s) (hc : CountOf c n) (hd : CountOf d m) :
    n = some s.count ∧ m.getD 0 = s.skip := by
  simp only [limitSpan, bind_ok, orRefuse_ok] at h
  obtain ⟨k, ⟨e, rfl, h1⟩, h⟩ := h
  cases countOf_ok h1 hc
  cases d with
  | none => cases h; cases hd; exact ⟨rfl, rfl⟩
  | some d =>
    obtain ⟨j, h2, h⟩ := bind_ok.1 h
    cases h; cases countOf_ok h2 hd; exact ⟨rfl, rfl⟩

theorem countOf_run {c : Expr} {n : Nat} (h : countOf c = .ok n) : CountOf (some c) (some n) := by
  unfold countOf at h
  split at h
  · split at h
    · cases h; exact ⟨‹_›, rfl⟩
    · simp at h
  · simp at h

theorem limitSpan_run {c d : Option Expr} {s : Core.Span} (h : limitSpan c d = .ok s) :
    CountOf c (some s.count) ∧ ∃ m, CountOf d m ∧ m.getD 0 = s.skip := by
  simp only [limitSpan, bind_ok, orRefuse_ok] at h
  obtain ⟨k, ⟨e, rfl, h1⟩, h⟩ := h
  cases d with
  | none => cases h; exact ⟨countOf_run h1, none, rfl, rfl⟩
  | some d =>
    obtain ⟨j, h2, h⟩ := bind_ok.1 h
    cases h; exact ⟨countOf_run h1, _, countOf_run h2, rfl⟩

/-! ## Unions -/

theorem unionAll_doc : ∀ {qs : List Rel} {q : Rel}, unionAll qs = .ok q → (q.DocClean w db node ρo → ∀ r ∈ qs, r.DocClean w db node ρo) ∧
    ∀ {ts}, Each (fun (r : Rel) t => r.Doc w db node ρo t) qs ts → q.Doc w db node ρo ts.flatten
  | [], _, h => by simp [unionAll] at h
  | [q], _, h => by
    simp only [unionAll, Except.ok.injEq] at h; subst h
    refine ⟨fun h r hr => by rw [List.mem_singleton.1 hr]; exact h, fun {ts} h => ?_⟩
    match ts, h with | [t], h => simpa using h.1
  | q :: q' :: qs, _, h => by
    simp only [unionAll, bind_ok, Except.ok.injEq] at h
    obtain ⟨q'', h1, rfl⟩ := h
    obtain ⟨h2, h3⟩ := unionAll_doc h1
    refine ⟨fun h r hr => ?_, fun {ts} h => ?_⟩
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact h.1
      · exact h2 h.2 r hr
    · match ts, h with | t :: ts, h => exact ⟨t, _, h.1, h3 h.2, .refl _⟩

theorem distinct_doc {q : Rel} {t ds : Table} (h : q.Doc w db node ρo t) (hn : ds.Nodup) (hm : ∀ v, v ∈ ds ↔ v ∈ t) :
    (Rel.distinct q).Doc w db node ρo ds :=
  ⟨t, h, (List.perm_ext_iff_of_nodup (Core.nodup_eraseDups _ _ (Nat.le_refl _)) hn).2 fun v => by rw [List.mem_eraseDups, hm]⟩

/-! ## An expression without a subquery or call -/

theorem ESim.plain {a : Expr} {e : Core.Expr} (h : ESim M x o w db node ρo cur a e []) {r : Asn} {ρ : Row} {res : Res} (hr : Reads cur r ρ)
    (hv : Expr.Ev M x o r a res) : Has w ρo ρ e res := by
  obtain ⟨ρ', h1, h2⟩ := h ρ trivial r res hr hv
  cases h1; simpa using h2 []

/-! ## Arrays -/

theorem keep_plain {p : Expr} {e : Core.Expr} (h : ESim M x o w db node ρo cur p e []) {l : List Asn} {t : Table} {res : Except Err (List Asn)}
    (hr : Rows cur l t) (hf : ∀ ρ ∈ t, Fine w.env ρo ρ e) (hk : Keep.Ev M x o (some p) l res) :
    ∃ k, res = .ok k ∧ Rows cur k (t.filter fun ρ => (valOf w.env ρo ρ e).isTrue) := by
  cases res with
  | error err =>
    cases hk with
    | err hm hv =>
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
      obtain ⟨ρ, h1, h2⟩ := Each.get hr hi
      cases h.plain h2 hv (hf ρ (List.mem_of_getElem? h1))
  | ok k =>
    refine ⟨k, rfl, ?_⟩
    generalize hp : some p = p' at hk
    generalize hq : Except.ok k = res at hk
    induction l generalizing t k res with
    | nil => cases hk with
      | all => cases hp
      | nil => cases hq; cases t with | nil => exact trivial | cons => exact hr.elim
      | err hm => cases hm
    | cons r l ih =>
      match t, hr with
      | ρ :: t, hr =>
        have hf' := fun ρ h => hf ρ (.tail _ h)
        cases hk with
        | all => cases hp
        | yes hv hk =>
          cases hq; cases hp
          rw [List.filter_cons_of_pos (by rw [← Except.ok.inj (h.plain hr.1 hv (hf ρ (.head _)))]; rfl)]
          exact ⟨hr.1, ih hr.2 hf' _ _ rfl hk⟩
        | no hv hn hk =>
          cases hq; cases hp
          rw [List.filter_cons_of_neg (by rw [← Except.ok.inj (h.plain hr.1 hv (hf ρ (.head _)))]; exact fun h => hn (Core.Value.isTrue_iff.1 h))]
          exact ih hr.2 hf' _ _ rfl hk
        | err => cases hq

/-- The element and its position, added to a row. -/
theorem element_reads {c : Col} {off : Option Col} {r : Asn} {ρ : Row} (hr : Reads cur r ρ) (hd : ∀ d, some d ∈ cur → d.id ∉ c.id :: (off.map (·.id)).toList)
    (hn : ∀ d, off = some d → d.id ≠ c.id) (v i : Value) :
    Reads (cur ++ [some c, off]) (r.with (.of (c.id :: (off.map (·.id)).toList) [v, i])) (ρ ++ [v, i]) := by
  refine hr.with ⟨rfl, fun j d hj => ?_⟩ fun d hd' => of_none (hd d hd')
  match j, hj with
  | 0, hj => cases hj; simp [Asn.of]
  | 1, hj =>
    have : off = some d := by simpa using hj
    subst this
    simp [Asn.of, hn d rfl]

theorem elements_rows {c : Col} {off : Option Col} {r : Asn} {ρ : Row} (hr : Reads cur r ρ)
    (hd : ∀ d, some d ∈ cur → d.id ∉ c.id :: (off.map (·.id)).toList) (hn : ∀ d, off = some d → d.id ≠ c.id) (v : Value) :
    Rows (cur ++ [some c, off]) ((elements v).zipIdx.map fun e => r.with (.of (c.id :: (off.map (·.id)).toList) [e.1, Value.int e.2]))
      ((Core.Den.elems v).map (ρ ++ ·)) := by
  have : (Core.Den.elems v).map (ρ ++ ·) = (elements v).zipIdx.map fun e => ρ ++ [e.1, Value.int e.2] := by
    unfold Core.Den.elems elements
    split
    · rw [List.map_map]; rfl
    · rename_i h
      split
      · rename_i xs; exact absurd rfl (h xs)
      · rfl
  rw [this]
  exact Each.of_map _ _ fun e _ => element_reads hr hd hn _ _

theorem Each.append {α β : Type} {R : α → β → Prop} : ∀ {l l' : List α} {m m' : List β}, Each R l m → Each R l' m' → Each R (l ++ l') (m ++ m')
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, h' => ⟨h.1, Each.append h.2 h'⟩

/-- A trace in which one row is evaluated. -/
theorem trace_at {as : List Expr} {l : List Asn} {r : Asn} {ps : List Pick} (hr : r ∈ l) (h : ∀ cur, Permitted M x o cur as (r, ps)) :
    ∃ zs : List Traced, zs.map (·.1) = l ∧ (∀ z ∈ zs, ∀ cur, Permitted M x o cur as z) ∧ (r, ps) ∈ zs := by
  induction hr with
  | head l =>
    refine ⟨(r, ps) :: l.map fun a => (a, as.map fun _ => none), by simp [Function.comp_def], fun z hz => ?_, .head _⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h
    · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hz; exact fun cur => permitted_none as a
  | tail b _ ih =>
    obtain ⟨zs, h3, h4, h5⟩ := ih
    refine ⟨(b, as.map fun _ => none) :: zs, by simp [h3], fun z hz => ?_, .tail _ h5⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact fun cur => permitted_none as b
    · exact h4 z hz

/-- What one row of an array scan gives. -/
def Expands (M : Meaning) (x : Ctx) (o : Asn) (cs : List ColId) (on : Option Expr) (out : Bool) (z : Traced) (part : List Asn) : Prop :=
  ∃ v kept, z.2 = [some (z.1, .ok v)] ∧
    Keep.Ev M x o on ((elements v).zipIdx.map fun e => z.1.with (.of cs [e.1, Value.int e.2])) (.ok kept) ∧
    part = if kept.isEmpty && out then [z.1.with (.of cs [none, none])] else kept

theorem unnest_trace {a : Expr} {cs : List ColId} {on : Option Expr} {out : Bool} : ∀ {l k : List Asn}, Unnest.Ev M x o a cs on out l (.ok k) →
    ∃ (zs : List Traced) (parts : List (List Asn)), zs.map (·.1) = l ∧ (∀ z ∈ zs, ∀ cur, Permitted M x o cur [a] z) ∧
      Each (Expands M x o cs on out) zs parts ∧ k = parts.flatten
  | _, _, .nil => ⟨[], [], rfl, nofun, trivial, rfl⟩
  | _, _, .cons (r := r) h h1 h' => by
    obtain ⟨zs, parts, h2, h3, h4, rfl⟩ := unnest_trace h'
    refine ⟨(r, [some (r, .ok _)]) :: zs, _ :: parts, by simp [h2], fun z hz => ?_, ⟨⟨_, _, rfl, h1, rfl⟩, h4⟩, rfl⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact fun cur ρ hr => ⟨picked hr h, trivial⟩
    · exact h3 z hz

/-- What one row gives in the plan. -/
def rowOut (w : World) (ρo : Row) (e : Core.Expr) (outer : Bool) (p : Option Core.Expr) (ρ : Row) : Table :=
  match p with
  | none => Core.Den.unnestRow (e.eval w.env ρo.full) outer ρ
  | some p => (Core.Den.unnestRow (e.eval w.env ρo.full) outer ρ).filter fun ρ => (valOf w.env ρo ρ p).isTrue

theorem array_sim {a : Expr} {e : Core.Expr} {hs : List Hoist} {q : Rel} {n : Nat} (hcn : n = cur.length) {l : List Asn} {t : Table} {res : Except Err (List Asn)}
    {c : Col} {off : Option Col} {on : Option Expr} {p : Option Core.Expr} {outer : Bool}
    (L : LSim M x o w db node ρo cur [a] [e] hs)
    (hd : ∀ d, some d ∈ cur → d.id ∉ c.id :: (off.map (·.id)).toList) (hn : ∀ d, off = some d → d.id ≠ c.id)
    (hon : (on = none ∧ p = none) ∨ ∃ on' p', on = some on' ∧ p = some p' ∧ outer = false ∧
      ESim M x o w db node ρo ((cur ++ hs.map fun _ => none) ++ [some c, off]) on' p' [])
    (hc : (arrayRel e outer (hoist hs n q) p).DocClean w db node ρo) (hq : q.Doc w db node ρo t) (hr : Rows cur l t)
    (hk : Unnest.Ev M x o a (c.id :: (off.map (·.id)).toList) on outer l res) :
    ∃ k t', res = .ok k ∧ (arrayRel e outer (hoist hs n q) p).Doc w db node ρo t' ∧ Rows ((cur ++ hs.map fun _ => none) ++ [some c, off]) k t' := by
  have hc1 : (Rel.unnest e outer (hoist hs n q)).DocClean w db node ρo := by
    cases p with
    | none => exact hc
    | some p => exact hc.1
  have hd' : ∀ d, some d ∈ cur ++ hs.map (fun _ => (none : Option Col)) → d.id ∉ c.id :: (off.map (·.id)).toList := fun d hm => by
    rcases List.mem_append.1 hm with h | h
    · exact hd d h
    · simp at h
  -- the rows of one row, with the condition
  have one : ∀ {t' : Table}, (hoist hs n q).Doc w db node ρo t' → ∀ {r : Asn} {ρ : Row}, ρ ∈ t' → Reads (cur ++ hs.map fun _ => none) r ρ →
      ∀ {v : Value}, valOf w.env ρo ρ e = v → ∀ {res'}, Keep.Ev M x o on ((elements v).zipIdx.map fun e =>
        r.with (.of (c.id :: (off.map (·.id)).toList) [e.1, Value.int e.2])) res' →
      ∃ kept, res' = .ok kept ∧ Rows ((cur ++ hs.map fun _ => none) ++ [some c, off])
        (if kept.isEmpty && outer then [r.with (.of (c.id :: (off.map (·.id)).toList) [none, none])] else kept)
        (rowOut w ρo e outer p ρ) := by
    intro t' ht r ρ hρ hrd v hv res' hk'
    unfold rowOut
    have hrows := elements_rows hrd hd' hn v
    have hu : Core.Den.unnestRow (e.eval w.env ρo.full) outer ρ = Core.Den.leftRows outer 2 ρ (Core.Den.elems v) := by
      unfold Core.Den.unnestRow; rw [← hv]
    rw [hu]
    rcases hon with ⟨rfl, rfl⟩ | ⟨on', p', rfl, rfl, rfl, hs'⟩
    · cases hk'
      refine ⟨_, rfl, ?_⟩
      have hl := Each.length hrows
      simp only [List.length_map] at hl
      unfold Core.Den.leftRows
      have hb : ((elements v).zipIdx.map fun e => r.with (.of (c.id :: (off.map (·.id)).toList) [e.1, Value.int e.2])).isEmpty =
          (Core.Den.elems v).isEmpty := by
        rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, List.length_map, hl]
      simp only [hb]
      split
      · exact ⟨element_reads hrd hd' hn _ _, trivial⟩
      · exact hrows
    · obtain ⟨kept, h1, h2⟩ := keep_plain hs' hrows (fun ρ' h => hc.2 _ ⟨t', ht, .refl _⟩ ρ' (List.mem_flatMap.2 ⟨ρ, hρ, by
        rw [hu]; unfold Core.Den.leftRows; simpa using h⟩)) hk'
      refine ⟨kept, h1, ?_⟩
      unfold Core.Den.leftRows
      simpa using h2
  have fine : ∀ {t' : Table}, (hoist hs n q).Doc w db node ρo t' → ∀ ρ ∈ t', Fine w.env ρo ρ e := fun ht ρ h => hc1.2 _ ht ρ h
  cases res with
  | error err =>
    cases hk with
    | err hm h =>
      obtain ⟨zs, h1, h2, z, hz, h3⟩ := trace_error (cur := cur) hm (ev_one h)
      obtain ⟨t', h4, h5⟩ := steps L hcn hq hc1.1 h2 (h1 ▸ hr)
      exact (trace_absurd h5 ⟨z, hz, h3⟩ fun ρ h e' he => by rw [List.mem_singleton.1 he]; exact fine h4 ρ h).elim
    | onErr hm h hk =>
      obtain ⟨zs, h1, h2, h3⟩ := trace_at (as := [a]) (ps := [some (_, .ok _)]) hm fun cur ρ hr => ⟨picked hr h, trivial⟩
      obtain ⟨t', h4, h5⟩ := steps L hcn hq hc1.1 (fun z hz => h2 z hz cur) (h1 ▸ hr)
      obtain ⟨i, hi⟩ := List.getElem?_of_mem h3
      obtain ⟨ρ, h6, h7, h8⟩ := Each.get h5 hi
      have hρ := List.mem_of_getElem? h6
      obtain ⟨_, h9, _⟩ := one h4 hρ h7 (Except.ok.inj (h8.1 _ _ rfl (fine h4 ρ hρ))).symm hk
      cases h9
  | ok k =>
    obtain ⟨zs, parts, h1, h2, h3, rfl⟩ := unnest_trace hk
    obtain ⟨t', h4, h5⟩ := steps L hcn hq hc1.1 (fun z hz => h2 z hz cur) (h1 ▸ hr)
    have h6 := Each.comp (Each.flip h3) (Each.with_mem h5)
    refine ⟨_, t'.flatMap (rowOut w ρo e outer p), rfl, ?_, ?_⟩
    · cases p with
      | none => exact ⟨t', h4, .refl _⟩
      | some p => exact ⟨_, ⟨t', h4, .refl _⟩, .of_eq (by rw [List.filter_flatMap]; rfl)⟩
    · clear h3 h5 h2 h1 hr hk hq
      have h7 : Each (fun (part : List Asn) ρ => Rows ((cur ++ hs.map fun _ => none) ++ [some c, off]) part (rowOut w ρo e outer p ρ)) parts t' := by
        refine Each.mono ?_ h6
        rintro part ρ ⟨z, ⟨v, kept, h8, h9, rfl⟩, ⟨h10, h11⟩, hρ⟩
        rw [h8] at h11
        obtain ⟨kept', h12, h13⟩ := one h4 hρ h10 (Except.ok.inj (h11.1 _ _ rfl (fine h4 ρ hρ))).symm h9
        cases h12; exact h13
      clear h6 h4
      induction t' generalizing parts with
      | nil => cases parts with | nil => exact trivial | cons => exact h7.elim
      | cons ρ t' ih =>
        match parts, h7 with
        | part :: parts, h7 => rw [List.flatten_cons, List.flatMap_cons]; exact Each.append h7.1 (ih _ h7.2)

/-! ## Joins -/

theorem Reads.with_right {a b : Asn} {ρa ρb : Row} {more : Slots} (ha : Reads more a ρa) (hb : Reads cur b ρb)
    (hd : ∀ c, some c ∈ more → b c.id = none) : Reads (cur ++ more) (a.with b) (ρb ++ ρa) := by
  refine Reads.append ⟨hb.1, fun i c hc => ?_⟩ more ha.1 fun i c hc => ?_
  · have h1 := hb.2 i c hc
    have : i < ρb.length := hb.1 ▸ (List.getElem?_eq_some_iff.1 hc).1
    simp only [Asn.with, h1, List.getElem?_eq_getElem this, Option.some_or]
  · simp only [Asn.with, hd c (List.mem_of_getElem? hc), Option.none_or]; exact ha.2 i c hc

/-- The condition of a join in the tree and in the plan. -/
def OnSim (M : Meaning) (x : Ctx) (o : Asn) (w : World) (db : Source) (node : String) (ρo : Row) (cur : Slots) (on : Option Expr) (e : Core.Expr) : Prop :=
  (on = none ∧ e = .lit .bool (Value.bool true)) ∨ ∃ p, on = some p ∧ ESim M x o w db node ρo cur p e []

section
variable {on : Option Expr} {e : Core.Expr} {J : Row → Row → Row} {A B : Asn → Row → Prop}
  (hon : OnSim M x o w db node ρo cur on e) (hJ : ∀ ⦃a ρa b ρb⦄, A a ρa → B b ρb → Reads cur (a.with b) (J ρa ρb))
include hon hJ

theorem oneach_sim {a : Asn} {ρa : Row} (ha : A a ρa) : ∀ {rs : List Asn} {tb : Table} {res}, Each B rs tb → (∀ ρb ∈ tb, Fine w.env ρo (J ρa ρb) e) →
    OnEach.Ev M x o on a rs res → res = .ok (tb.map fun ρb => (valOf w.env ρo (J ρa ρb) e).isTrue) := by
  intro rs tb res hb hf hk
  rcases hon with ⟨rfl, rfl⟩ | ⟨p, rfl, hs⟩
  · cases hk
    congr 1
    clear hf
    induction rs generalizing tb with
    | nil => cases tb with | nil => rfl | cons => exact hb.elim
    | cons r rs ih => match tb, hb with | ρ :: tb, hb => rw [List.map_cons, List.map_cons, ih hb.2]; rfl
  · induction rs generalizing tb res with
    | nil => cases hk with
      | nil => cases tb with | nil => rfl | cons => exact hb.elim
      | err hm => cases hm
    | cons r rs ih =>
      match tb, hb with
      | ρ :: tb, hb =>
        cases hk with
        | cons hv hk =>
          have := ih hb.2 (fun ρ h => hf ρ (.tail _ h)) hk
          cases this
          rw [List.map_cons, Except.ok.inj (hs.plain (hJ ha hb.1) hv (hf ρ (.head _)))]
          congr 2
          rw [Bool.eq_iff_iff, decide_eq_true_iff, Core.Value.isTrue_iff]
        | err hm hv =>
          obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
          obtain ⟨ρ', h1, h2⟩ := Each.get (l := r :: rs) (l' := ρ :: tb) hb hi
          cases hs.plain (hJ ha h2) hv (hf ρ' (List.mem_of_getElem? h1))

theorem pairs_sim {k : Bool} {n : Asn} {N : Row → Row} (hN : ∀ ⦃a ρa⦄, A a ρa → Reads cur (a.with n) (N ρa)) {rs : List Asn} {tb : Table}
    (hb : Each B rs tb) : ∀ {ls : List Asn} {ta : Table} {res}, Each A ls ta →
    (∀ ρa ∈ ta, ∀ ρb ∈ tb, Fine w.env ρo (J ρa ρb) e) → Pairs.Ev M x o on k n ls rs res →
    ∃ l, res = .ok (l, ta.map fun ρa => tb.map fun ρb => (valOf w.env ρo (J ρa ρb) e).isTrue) ∧
      Rows cur l (ta.flatMap fun ρa => let m := tb.filter fun ρb => (valOf w.env ρo (J ρa ρb) e).isTrue
        if m.isEmpty && k then [N ρa] else m.map (J ρa)) := by
  intro ls
  induction ls with
  | nil =>
    intro ta res ha _ hk
    cases ta with
    | cons => exact ha.elim
    | nil => cases hk with
      | nil => exact ⟨[], rfl, trivial⟩
      | err hm => cases hm
  | cons a ls ih =>
    intro ta res ha hf hk
    match ta, ha with
    | ρa :: ta, ha =>
      cases hk with
      | err hm hv =>
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
        obtain ⟨ρ', h1, h2⟩ := Each.get (l := a :: ls) (l' := ρa :: ta) ha hi
        cases oneach_sim (B := B) hon hJ h2 hb (hf ρ' (List.mem_of_getElem? h1)) hv
      | cons hv hk =>
        have h1 := oneach_sim (B := B) hon hJ ha.1 hb (hf ρa (.head _)) hv
        cases h1
        obtain ⟨l, h2, h3⟩ := ih ha.2 (fun ρ h => hf ρ (.tail _ h)) hk
        cases h2
        refine ⟨_, rfl, ?_⟩
        rw [List.flatMap_cons]
        refine Each.append ?_ h3
        have key : Rows cur (((rs.zip (tb.map fun ρb => (valOf w.env ρo (J ρa ρb) e).isTrue)).filter (·.2)).map fun b => a.with b.1)
            ((tb.filter fun ρb => (valOf w.env ρo (J ρa ρb) e).isTrue).map (J ρa)) := by
          clear hv hk ih h3 hf
          induction rs generalizing tb with
          | nil => cases tb with | nil => exact trivial | cons => exact hb.elim
          | cons r rs ih =>
            match tb, hb with
            | ρ :: tb, hb =>
              simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
              split
              · exact ⟨hJ ha.1 hb.1, ih hb.2⟩
              · exact ih hb.2
        have hany : (tb.map fun ρb => (valOf w.env ρo (J ρa ρb) e).isTrue).any id = !(tb.filter fun ρb => (valOf w.env ρo (J ρa ρb) e).isTrue).isEmpty := by
          rw [Bool.eq_iff_iff]; simp [List.filter_eq_nil_iff]
        simp only [hany]
        cases he : (tb.filter fun ρb => (valOf w.env ρo (J ρa ρb) e).isTrue).isEmpty
        · simpa [he] using key
        · cases k with
          | true => simpa [he] using ⟨hN ha.1, trivial⟩
          | false => rw [List.isEmpty_iff.1 he]; exact trivial
end

/-- The rows of the right side without a partner. -/
theorem unmatched_sim {B : Asn → Row → Prop} {F : Asn → Asn} {G : Row → Row} (hF : ∀ ⦃b ρb⦄, B b ρb → Reads cur (F b) (G ρb)) {g : Nat → Bool} {h : Row → Bool} :
    ∀ {rs : List Asn} {tb : Table} (n : Nat), Each B rs tb → (∀ (i : Nat) ρ, tb[i]? = some ρ → g (n + i) = h ρ) →
    Rows cur (((rs.zipIdx n).filter fun b => g b.2).map fun b => F b.1) ((tb.filter h).map G)
  | [], [], _, _, _ => trivial
  | r :: rs, ρ :: tb, n, hb, hg => by
    have h1 := hg 0 ρ rfl
    have ih := unmatched_sim hF (n + 1) hb.2 fun i ρ' h' => by have := hg (i + 1) ρ' (by simpa using h'); rw [Nat.add_assoc, Nat.add_comm 1 i]; exact this
    simp only [List.zipIdx_cons, List.filter_cons, Nat.add_zero] at h1 ⊢
    rw [h1]
    split
    · exact ⟨hF hb.1, ih⟩
    · exact ih

theorem flatMap_append_perm {α β : Type} (f g : α → List β) : ∀ l : List α, (l.flatMap fun a => f a ++ g a).Perm (l.flatMap f ++ l.flatMap g)
  | [] => .refl _
  | a :: l => by
    simp only [List.flatMap_cons, List.append_assoc]
    refine .append_left _ (((flatMap_append_perm f g l).append_left _).trans ?_)
    rw [← List.append_assoc, ← List.append_assoc]
    exact .append_right _ List.perm_append_comm

/-- RIGHT JOIN is LEFT JOIN with the sides exchanged. -/
theorem right_join {α β γ : Type} (p : α → β → Bool) (J : α → β → γ) (N : β → γ) (ta : List α) : ∀ tb : List β,
    ((ta.flatMap fun a => (tb.filter (p a)).map (J a)) ++ (tb.filter fun b => ta.all fun a => !p a b).map N).Perm
      (tb.flatMap fun b => if (ta.filter (p · b)).isEmpty && true then [N b] else (ta.filter (p · b)).map (J · b))
  | [] => by simp
  | b :: tb => by
    have h1 : (ta.flatMap fun a => ((b :: tb).filter (p a)).map (J a)) =
        ta.flatMap fun a => (if p a b then [J a b] else []) ++ (tb.filter (p a)).map (J a) := by
      congr 1; funext a; rw [List.filter_cons]; split <;> simp
    have h2 : ∀ ta : List α, (ta.flatMap fun a => if p a b then [J a b] else []) = (ta.filter (p · b)).map (J · b) := fun ta => by
      induction ta with
      | nil => rfl
      | cons a ta ih => rw [List.flatMap_cons, List.filter_cons, ih]; split <;> simp
    have h3 : (ta.all fun a => !p a b) = (ta.filter (p · b)).isEmpty := by
      rw [Bool.eq_iff_iff]; simp [List.filter_eq_nil_iff]
    have ih := right_join p J N ta tb
    rw [h1, List.flatMap_cons]
    refine ((flatMap_append_perm _ _ ta).append_right _).trans ?_
    rw [h2, List.filter_cons, h3]
    cases he : (ta.filter (p · b)).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, List.append_assoc]
      exact .append_left _ ih
    · rw [List.isEmpty_iff.1 he]
      simp only [↓reduceIte, Bool.true_and, List.map_nil, List.nil_append, List.map_cons, List.singleton_append]
      exact List.perm_middle.trans (ih.cons _)

end Flowtract.GoogleSql.Tree
