import Flowtract.GoogleSql.Tree.SimRows

/-!
# Flowtract.GoogleSql.Tree.SimScan — tables, order, LIMIT, unions, arrays and joins
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Database Err Res Value Table Each Rel)

variable {w : World} {db : Database} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots}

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
  suffices ∀ (cols : List Col) (ρ : Row), ρ.length = cols.length → (∀ i c, cols[i]? = some c → r c.id = ρ[i]?) →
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

theorem Rows.length_mem {l : List Asn} {t : Table} (h : Rows cur l t) : ∀ ρ ∈ t, ρ.length = cur.length := fun ρ hρ => by
  obtain ⟨_, _, h⟩ := Each.of_mem h ρ hρ; exact h.1

/-! ## Tables -/

/-- 意味: 解析器の木の側の表の内容 `T` と、中核の側の内容 `db` が、同じ表であること。値の意味を持たない型の列は、中核の側には無い。 -/
def TablesOk (D : Decls) (T : String → Option (List Stored)) (db : Database) : Prop := ∀ n l, D.tables n = some l →
  ∃ t u, T n = some t ∧ db n = some u ∧ Each (fun (r : Stored) (ρ : Row) => ρ.length = l.types.length ∧
    ∀ i p, l.pos[i]? = some (some p) → ∃ v, r i = some v ∧ ρ[p]? = some v) t u

theorem table_sim {D : Decls} {h : Head} {n a : String} {is ps : List Nat} {lay : Layout} {res : Except Err (List Asn)} {q : Rel}
    (hT : TablesOk D x.tables db) (hl : D.tables n = some lay) (hlen : h.cols.length = is.length) (hn : distinctIds h.cols = true)
    (hp : Each (fun i p => lay.pos[i]? = some (some p)) is ps)
    (hq : q = if ps = List.range lay.types.length then .scan n else .project (ps.map .col) (.scan n))
    (hv : Scan.Ev M x o (.table h n a is) res) : ∃ l, res = .ok l ∧ Meets w db node ρo h.cols q l := by
  cases hv with
  | table h1 h2 h3 =>
    obtain ⟨t, u, h4, h5, h6⟩ := hT n lay hl
    rw [h4] at h1; cases h1
    refine ⟨_, rfl, ?_⟩
    have hu : ∀ ρ ∈ u, ρ.length = lay.types.length := fun ρ hρ => by
      obtain ⟨_, _, h⟩ := Each.of_mem h6 ρ hρ; exact h.1
    have hd := (select_doc (w := w) (db := db) (node := node) (ρo := ρo) hq).2 (t := u) ⟨u, h5, .refl _⟩ hu
    refine meets_of hn hd (fun v hv => ?_) ?_
    · obtain ⟨ρ, _, rfl⟩ := List.mem_map.1 hv; rw [at_length, hlen, Each.length hp]
    · refine h3.trans (.of_eq (congrArg _ ?_))
      have h7 := mapM_some.1 h2
      clear h3 h2 h4 h5 hd hu hv
      induction t generalizing u with
      | nil => cases u with
        | nil => rename_i rows; cases rows with | nil => rfl | cons => exact h7.elim
        | cons => exact h6.elim
      | cons r t ih =>
        rename_i rows
        match u, rows, h6, h7 with
        | ρ :: u, v :: rows, h6, h7 =>
          rw [List.map_cons, ← ih _ h6.2 _ h7.2]
          congr 1
          refine (at_eq ?_).symm
          have h8 := mapM_some.1 h7.1
          have h9 := h6.1.2
          clear h7 h6 ih hlen
          induction is generalizing ps v with
          | nil => cases ps with
            | nil => cases v with | nil => trivial | cons => exact h8.elim
            | cons => exact hp.elim
          | cons i is ih =>
            match ps, v, hp, h8 with
            | p :: ps, v :: vs, hp, h8 =>
              refine ⟨?_, ?_⟩
              · obtain ⟨v', h10, h11⟩ := h9 i p hp.1; rw [h8.1] at h10; cases h10; exact h11
              · clear ih; rename_i a1 a2; sorry
  | input hi => simp [Scan.inputs] at hi

end Flowtract.GoogleSql.Tree
