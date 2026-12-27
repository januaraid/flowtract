import Flowtract.GoogleSql.Tree.Script.Simple

/-!
# Flowtract.GoogleSql.Tree.Script.Number — the rows of a table with numbers

The first query of a MERGE gives every row of the table a number, and the later ones read it back. The number tells the rows
apart, also equal ones.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)
open Build

variable {M : Meaning} {T : Tables} {t : Target} {x : Ctx} {o : Asn}

/-- 意味: 列の走査が渡す列の並び。最後に 1 列足した場合。 -/
theorem ids_snoc {cs : List Col} {c : Col} (h : c.type.sql?.isSome = true) : (hd (cs ++ [c])).ids = (hd cs).ids ++ [c.id] := by
  simp [Head.ids, Head.cols, kept, hd, h]

theorem ids_append {cs ds : List Col} : (hd (cs ++ ds)).ids = (hd cs).ids ++ (hd ds).ids := by
  simp [Head.ids, Head.cols, kept, hd]

/-! ## Reading a table back -/

/-- **A scan of a written table reads its rows**, in any order. `g`: the values of the columns the scan reads. -/
theorem stored_ok {h : Head} {n a : String} {is : List Nat} {R : List (List Value)} (hT : ∀ r, x.tables n r ↔ r = .ok (R.map store))
    {g : List Value → List Value} (hg : ∀ r ∈ R, (h.at is).mapM (store r) = some (g r)) {l : List Asn} :
    Scan.Ev M x o (.table h n a is) (.ok l) ↔ l.Perm (R.map fun r => .of h.ids (g r)) := by
  have h1 : (R.map store).mapM (fun r => (h.at is).mapM r) = some (R.map g) := (mapM_fun (f := store) hg).2 rfl
  constructor
  · intro h2
    cases h2 with
    | table h2 h3 h4 =>
      cases (hT _).1 h2
      rw [h1] at h3; cases h3
      simpa [Function.comp_def] using h4
  · intro h2
    exact .table ((hT _).2 rfl) h1 (by simpa [Function.comp_def] using h2)

theorem stored_err {h : Head} {n a : String} {is : List Nat} {R : List (List Value)} (hT : ∀ r, x.tables n r ↔ r = .ok (R.map store)) {e : Err} :
    ¬ Scan.Ev M x o (.table h n a is) (.error e) := by
  intro h
  cases h with
  | tableErr h => cases (hT _).1 h
  | input hm _ => simp [Scan.inputs] at hm

/-- All columns of a row. -/
theorem at_all {cs : List Col} (hk : AllKept cs) {b : Bool} {c : List String} : Head.at ⟨cs, b, c⟩ (List.range cs.length) = List.range cs.length := by
  have h : ∀ (cs : List Col) (is : List Nat), AllKept cs → is.length = cs.length → Head.at ⟨cs, b, c⟩ is = is := by
    intro cs is hk hl
    simp only [Head.at]
    rw [List.filter_eq_self.2 fun p hp => hk _ (List.of_mem_zip hp).1, List.map_snd_zip (by omega)]
  exact h cs _ hk (by simp)

theorem store_range : ∀ {r : List Value}, (List.range r.length).mapM (store r) = some r := by
  have h : ∀ (r pre : List Value), (List.range' pre.length r.length).mapM (store (pre ++ r)) = some r := by
    intro r
    induction r with
    | nil => intro _; rfl
    | cons a r ih =>
      intro pre
      have := ih (pre ++ [a])
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, List.append_assoc, List.cons_append, List.nil_append] at this
      simp only [List.length_cons, List.range'_succ, List.mapM_cons, this]
      simp [store]
  intro r
  simpa [List.range_eq_range'] using h r []

/-! ## The numbers -/

/-- A list with one key has at most one part. -/
theorem one_part {l : List Asn} {parts : List (List Asn)} (h : Partitioned .empty [] [] l parts) : (l = [] ∧ parts = []) ∨ ∃ p, parts = [p] ∧ p.Perm l ∧ p ≠ [] := by
  obtain ⟨h1, h2, h3⟩ := h
  match parts, h3 with
  | [], _ => exact .inl ⟨(List.Perm.nil_eq (by simpa using h1)).symm, rfl⟩
  | [p], _ => exact .inr ⟨p, rfl, by simpa using h1, (h2 p (by simp)).1⟩
  | p :: q :: ps, h3 =>
    exfalso
    have h4 := (List.pairwise_cons.1 h3).1 q (by simp)
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (h2 p (by simp)).1
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (h2 q (by simp)).1
    exact h4 a ha b hb rfl

theorem part_of {l : List Asn} (h : l ≠ []) : Partitioned .empty [] [] l [l] := by
  refine ⟨by simp, fun p hp => ?_, by simp⟩
  cases List.mem_singleton.1 hp
  refine ⟨h, fun _ _ _ _ => rfl, .refl _, ?_⟩
  exact List.pairwise_iff_getElem.2 fun _ _ _ _ _ h => h

theorem args_nil : ∀ {l : List Asn} {res}, ArgRows.Ev M x o [] l res ↔ res = .ok (l.map fun _ => [])
  | [], res => ⟨fun h => by cases h with | nil => rfl | err h _ => simp at h, fun h => h ▸ .nil⟩
  | a :: l, res => by
    constructor
    · intro h
      cases h with
      | cons h1 h2 => cases h1; cases args_nil.1 h2; rfl
      | err hm h1 => cases h1 with | err h _ => simp at h
    · rintro rfl; exact .cons .nil (args_nil.2 rfl)

/-- 意味: 番号 `i` を持つ行の値の並び。番号は 1 から。 -/
def Target.row (t : Target) (a : Asn × Nat) : List Value := t.val a.1 ++ [some (.int (a.2 + 1))]

theorem Target.Sound.row_length (_ : t.Sound) {a : Asn × Nat} (h : (a.1.vals t.ids).isSome = true) : (t.row a).length = t.cols.length + 1 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  have := vals_length hv
  simp only [Target.row, Target.val, hv, Option.getD_some, List.length_append, this]
  simp [Target.ids]

theorem zip_numbers {l : List Asn} {f : Asn → Value → Asn} :
    List.zipWith f l ((List.range l.length).map fun (i : Nat) => some (.int (i + 1))) = l.zipIdx.map fun a => f a.1 (some (.int (a.2 + 1))) := by
  apply List.ext_getElem? 
  intro i
  simp only [List.getElem?_zipWith, List.getElem?_map, List.getElem?_zipIdx]
  by_cases h : i < l.length
  · simp [h]
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- Without an order no row comes before another. -/
theorem precedes_nil {o : Asn} {p : List Asn} {i j : Nat} : ¬ Precedes o [] p i j := by
  rintro ⟨_, _, _, _, h⟩; simp [Before] at h

/-- Every row of a partition without an order has a place. -/
theorem spot_there {o : Asn} {p : List Asn} {vs : List (List Value)} (i : Nat) : ∃ s, SpotAt o [] p vs none i s := by
  have h0 : ∀ q : Nat → Prop, (∀ j, ¬ q j) → ∃ l, Lists l q := fun q h => ⟨[], .nil, fun j => by simp [h j]⟩
  have h1 : ∀ (q : Nat → Prop), ∀ n, ∃ l, Lists l (fun j => j < n ∧ q j) := fun q n => by
    classical
    exact ⟨(List.range n).filter q, List.pairwise_lt_range.filter _, fun j => by simp⟩
  obtain ⟨a, ha⟩ := h1 (fun j => Precedes o [] p j i) p.length
  obtain ⟨b, hb⟩ := h1 (fun j => ¬ Precedes o [] p i j) p.length
  obtain ⟨c, hc⟩ := h1 (fun j => j ≤ i ∧ (j = 0 ∨ Precedes o [] p (j - 1) j)) p.length
  exact ⟨⟨vs, i, a.length, b.length, c.length, []⟩, rfl, rfl, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩, rfl⟩

/-- `ROW_NUMBER()` over a whole partition: the numbers from 1, or the error of a number beyond INT64. -/
theorem rowNumber_ev (hP : Helpers M) {x : Ctx} {p : List Asn} {res} :
    Win.Ev M x .empty [] (.mk (fn "GoogleSQL:row_number") intT [] false "" none) p res ↔
      if Core.InInt64 p.length then res = .ok ((List.range p.length).map fun (i : Nat) => some (.int (i + 1))) else res = .error (.size .rowNumber) := by
  have hsp : ∀ {vs i s}, ArgRows.Ev M x .empty [] p (.ok vs) → SpotAt .empty [] p vs none i s → s.row = i ∧ (s.rows[s.row]?).getD [] = [] := by
    intro vs i s h1 h2
    have := args_nil.1 h1
    injection this with this
    refine ⟨h2.2.1, ?_⟩
    rw [h2.1, this]
    simp only [List.getElem?_map]
    cases p[s.row]? <;> rfl
  have hin : ∀ {i : Nat}, i < p.length → Core.InInt64 p.length → Core.InInt64 (i + 1 : Nat) := by
    intro i hi h; simp only [Core.InInt64, Core.int64Min, Core.int64Max] at h ⊢; omega
  constructor
  · intro h
    cases h with
    | whole _ h2 => exact absurd h2 (hP.rowWin _ _ _)
    | err h1 => cases args_nil.1 h1
    | place h1 h2 h3 h4 =>
      rename_i vs out g
      cases h2
      have key : ∀ (i : Nat) (v : Value), out[i]? = some v → Core.InInt64 (i + 1 : Nat) ∧ v = some (.int (i + 1 : Nat)) := fun i v hi => by
        obtain ⟨s, h5, h6⟩ := h4 i v hi
        obtain ⟨rfl, hc⟩ := hsp h1 h5
        have this := h6; rw [hP.rowNumber s _ hc] at this
        by_cases hn : Core.InInt64 (s.row + 1 : Nat)
        · rw [ite_eq_left hn] at this; injection this with this; exact ⟨hn, this⟩
        · rw [ite_eq_right hn] at this; cases this
      have hn : Core.InInt64 p.length := by
        rcases Nat.eq_zero_or_pos p.length with h0 | h0
        · rw [h0]; decide
        · have hl : p.length - 1 < out.length := by omega
          have := (key _ _ (List.getElem?_eq_getElem hl)).1
          rwa [show p.length - 1 + 1 = p.length by omega] at this
      rw [ite_eq_left hn]
      congr 1
      apply List.ext_getElem (by simp [h3])
      intro i h5 h6
      rw [(key _ _ (List.getElem?_eq_getElem h5)).2]
      simp
    | placeErr h1 h2 h3 h4 h5 =>
      cases h2
      obtain ⟨rfl, hc⟩ := hsp h1 h4
      rename_i s e
      have this := h5; rw [hP.rowNumber s _ hc] at this
      by_cases hn : Core.InInt64 (s.row + 1 : Nat)
      · rw [ite_eq_left hn] at this; cases this
      · rw [ite_eq_right hn] at this
        have hn' : ¬ Core.InInt64 p.length := fun h => hn (hin h3 h)
        rw [ite_eq_right hn']; injection this with this; rw [this]
  · intro h
    have hargs : ArgRows.Ev M x .empty [] p (.ok (p.map fun _ => [])) := args_nil.2 rfl
    split at h
    · rename_i hn
      subst h
      refine .place hargs rfl (by simp) fun i v hi => ?_
      obtain ⟨hl, hi⟩ := List.getElem?_eq_some_iff.1 hi
      simp only [List.length_map, List.length_range] at hl
      obtain ⟨s, hs⟩ := spot_there (o := .empty) (p := p) (vs := p.map fun _ => []) i
      obtain ⟨hr, hc⟩ := hsp hargs hs
      refine ⟨s, hs, (hP.rowNumber s _ hc).2 ?_⟩
      rw [hr, ite_eq_left (hin hl hn), ← hi]
      simp
    · rename_i hn
      subst h
      have h0 : 0 < p.length := Nat.pos_of_ne_zero fun h => hn (by rw [h]; decide)
      obtain ⟨s, hs⟩ := spot_there (o := .empty) (p := p) (vs := p.map fun _ => []) (p.length - 1)
      obtain ⟨hr, hc⟩ := hsp hargs hs
      refine .placeErr hargs rfl (by omega) hs ((hP.rowNumber s _ hc).2 ?_)
      rw [hr, show p.length - 1 + 1 = p.length by omega, ite_eq_right hn]

/-- **The first query of a MERGE**: the rows of the table with numbers from 1. -/
theorem number_ev (hP : Helpers M) (ht : t.Sound) {k : MergeCols} (hk : k.row.type = intT) (hr : k.row.id ∉ t.ids) :
    (∀ rows, Stmt.Ev M T (stmtOf (t.cols ++ [k.row]) (numberScan k t)) (.ok rows) ↔
      ∃ ts, Scan.Ev M (.mk T []) .empty t.scan (.ok ts) ∧ Core.InInt64 ts.length ∧ rows.Perm (ts.zipIdx.map t.row)) ∧
    ((∃ e, Stmt.Ev M T (stmtOf (t.cols ++ [k.row]) (numberScan k t)) (.error e)) ↔
      (∃ e, Scan.Ev M (.mk T []) .empty t.scan (.error e)) ∨ ∃ ts, Scan.Ev M (.mk T []) .empty t.scan (.ok ts) ∧ ¬ Core.InInt64 ts.length) := by
  let x : Ctx := .mk T []
  have hks : k.row.type.sql?.isSome = true := by rw [hk]; rfl
  have hids : (hd (t.cols ++ [k.row])).ids = t.ids ++ [k.row.id] := by rw [ids_snoc hks, ht.types.ids]; rfl
  have hka : AllKept (t.cols ++ [k.row]) := fun c hc => by
    rcases List.mem_append.1 hc with h | h
    · exact ht.types c h
    · cases List.mem_singleton.1 h; exact hks
  let w : Win := .mk (fn "GoogleSQL:row_number") intT [] false "" none
  have hfl : [WinGroup.mk none none [(k.row, w)]].flatMap WinGroup.flat = [([], [], k.row, w)] := rfl
  let num (a : Asn × Nat) : Asn := a.1.with (.of [k.row.id] [some (.int (a.2 + 1))])
  have hw : ∀ (p : List Asn) res, Win.Ev M x .empty [] (.mk (fn "GoogleSQL:row_number") intT [] false "" none) p res ↔
      if Core.InInt64 p.length then res = .ok ((List.range p.length).map fun (i : Nat) => some (.int (i + 1))) else res = .error (.size .rowNumber) :=
    fun p res => rowNumber_ev hP
  have hperm : ∀ {l p : List Asn}, Scan.Ev M x .empty t.scan (.ok l) → p.Perm l → Scan.Ev M x .empty t.scan (.ok p) := fun h hp => by
    cases h with
    | table h1 h2 h3 => exact .table h1 h2 (hp.trans h3)
  have hwins : ∀ l res, Wins.Ev M x .empty [([], [], k.row, w)] l res ↔
      ∃ p : List Asn, p.Perm l ∧ if Core.InInt64 p.length then res = .ok (p.zipIdx.map num) else res = .error (.size .rowNumber) := fun l res => by
    constructor
    · intro h
      have fin : ∀ {parts res}, Partitioned .empty [] [] l parts → Parts.Ev M x .empty [] (k.row, w) parts res →
          ∃ p : List Asn, p.Perm l ∧ if Core.InInt64 p.length then res = .ok (p.zipIdx.map num) else res = .error (.size .rowNumber) := by
        intro parts res h1 h2
        rcases one_part h1 with ⟨rfl, rfl⟩ | ⟨p, rfl, hp, _⟩
        · refine ⟨[], .refl _, ?_⟩
          cases h2 with
          | nil => rw [ite_eq_left (by decide)]; rfl
          | err h _ => simp at h
        · refine ⟨p, hp, ?_⟩
          cases h2 with
          | cons h3 h4 =>
            cases h4
            have h3 := (hw _ _).1 h3
            split at h3
            · cases h3; rename_i h; rw [ite_eq_left h, List.append_nil, zip_numbers]
            · cases h3
          | err h h3 =>
            cases List.mem_singleton.1 h
            have h3 := (hw _ _).1 h3
            split at h3
            · cases h3
            · cases h3; rename_i h; rw [ite_eq_right h]
      cases h with
      | cons h1 h2 h3 =>
        cases h3
        exact fin h1 h2
      | err h1 h2 => exact fin h1 h2
    · rintro ⟨p, hp, h⟩
      by_cases hp0 : p = []
      · subst hp0
        cases hp.nil_eq
        rw [ite_eq_left (by decide)] at h
        subst h
        exact .cons ⟨by simp, by simp, by simp⟩ .nil .nil
      · have h1 : Partitioned .empty [] [] l [p] := by obtain ⟨h1, h2⟩ := part_of hp0; exact ⟨h1.trans hp, h2⟩
        by_cases hi : Core.InInt64 p.length
        · rw [ite_eq_left hi] at h
          subst h
          refine .cons h1 (l' := p.zipIdx.map num) ?_ .nil
          have := Parts.Ev.cons (M := M) (x := x) (o := .empty) (is := []) (c := k.row) ((hw p _).2 (by rw [ite_eq_left hi])) .nil
          rwa [List.append_nil, zip_numbers] at this
        · rw [ite_eq_right hi] at h
          subst h
          exact .err h1 (.err (List.mem_singleton.2 rfl) ((hw p _).2 (by rw [ite_eq_right hi])))
  have hrow : ∀ {ts : List Asn}, Scan.Ev M x .empty t.scan (.ok ts) → ∀ a ∈ ts.zipIdx, ((num a).only (t.ids ++ [k.row.id])).vals (t.ids ++ [k.row.id]) = some (t.row a) := by
    intro ts h a ha
    rw [vals_same (only_same fun _ h => h), vals_append]
    have h1 : (num a).vals t.ids = some (t.val a.1) := by
      rw [vals_same (r' := a.1) fun i hi => with_other (by simp only [List.mem_singleton]; rintro rfl; exact hr hi)]
      exact ht.vals h (List.fst_mem_of_mem_zipIdx ha)
    rw [h1]
    simp [Asn.vals, num, Asn.with, Asn.of, Target.row]
  constructor
  · intro rows
    rw [stmt_ok]
    have hki : (t.cols ++ [k.row]).map (·.id) = t.ids ++ [k.row.id] := by simp [Target.ids]
    rw [hki]
    constructor
    · rintro ⟨us, ⟨l, h1, h2⟩, h3⟩
      cases h1 with
      | analytic h4 h5 h6 =>
        rw [hfl, hwins] at h5
        obtain ⟨p, hp, h5⟩ := h5
        split at h5
        · cases h5
          rename_i hi
          rw [delivered_hd, hids, List.map_map] at h6
          subst h6
          rw [mapM_fun (k := t.row) (hrow (hperm h4 hp))] at h2
          exact ⟨p, hperm h4 hp, hi, h2 ▸ h3⟩
        · cases h5
    · rintro ⟨ts, h1, h2, h3⟩
      refine ⟨_, ⟨_, .analytic h1 (k := ts.zipIdx.map num) (by rw [hfl, hwins]; exact ⟨ts, .refl _, by rw [ite_eq_left h2]⟩) (delivered_hd.2 rfl), ?_⟩, h3⟩
      rw [hids, List.map_map]
      exact (mapM_fun (k := t.row) (hrow h1)).2 rfl
  · simp only [stmt_err]
    constructor
    · rintro ⟨e, h⟩
      cases h with
      | analyticErr h1 h2 =>
        rw [hfl, hwins] at h2
        obtain ⟨p, hp, h2⟩ := h2
        split at h2
        · cases h2
        · rename_i hi; exact .inr ⟨p, hperm h1 hp, hi⟩
      | input hm h1 => cases List.mem_singleton.1 hm; exact .inl ⟨e, h1⟩
    · rintro (⟨e, h⟩ | ⟨ts, h1, h2⟩)
      · exact ⟨e, .input (List.mem_singleton.2 rfl) h⟩
      · exact ⟨_, .analyticErr h1 (by rw [hfl, hwins]; exact ⟨ts, .refl _, by rw [ite_eq_right h2]⟩)⟩

end Flowtract.GoogleSql.Tree
