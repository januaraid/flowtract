import Flowtract.GoogleSql.Tree.Script.Number

/-!
# Flowtract.GoogleSql.Tree.Script.Joined — the join of a MERGE

The rows of the FULL join in the translation stand, one by one, for the rows of the join in the meaning of MERGE (`join_ev`). Two
columns say on which sides a row has a partner.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)
open Build

variable {M : Meaning} {T : Tables} {t : Target} {x : Ctx} {o : Asn}

section Lists
variable {α β γ δ : Type}

theorem each_append {R : α → β → Prop} : ∀ {l l' : List α} {m m' : List β}, Each R l m → Each R l' m' → Each R (l ++ l') (m ++ m')
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, h' => ⟨h.1, each_append h.2 h'⟩

theorem each_flatMap {R : α → β → Prop} {f : γ → List α} {g : γ → List β} : ∀ {l : List γ}, (∀ c ∈ l, Each R (f c) (g c)) → Each R (l.flatMap f) (l.flatMap g)
  | [], _ => trivial
  | c :: l, h => by
    simp only [List.flatMap_cons]
    exact each_append (h c List.mem_cons_self) (each_flatMap fun c hc => h c (List.mem_cons_of_mem _ hc))

theorem each_maps {R : α → β → Prop} {f : γ → α} {g : γ → β} : ∀ {l : List γ}, (∀ c ∈ l, R (f c) (g c)) → Each R (l.map f) (l.map g)
  | [], _ => trivial
  | c :: _, h => ⟨h c List.mem_cons_self, each_maps fun c hc => h c (List.mem_cons_of_mem _ hc)⟩

end Lists

/-! ## The pairs -/

theorem pairs_ok {on : Expr} {n : Asn} {rs : List Asn} : ∀ {ls : List Asn} {ps : List Asn} {hits : List (List Bool)},
    Pairs.Ev M x o (some on) true n ls rs (.ok (ps, hits)) ↔ Each (fun a bs => OnEach.Ev M x o (some on) a rs (.ok bs)) ls hits ∧
      ps = (ls.zip hits).flatMap fun a => if a.2.any id then ((rs.zip a.2).filter (·.2)).map fun b => a.1.with b.1 else [a.1.with n]
  | [], ps, hits => by
    constructor
    · intro h; cases h; exact ⟨trivial, rfl⟩
    · rintro ⟨h, rfl⟩
      cases hits with
      | nil => exact .nil
      | cons => exact h.elim
  | a :: ls, ps, hits => by
    constructor
    · intro h
      cases h with
      | cons h1 h2 => obtain ⟨h3, rfl⟩ := pairs_ok.1 h2; exact ⟨⟨h1, h3⟩, by simp⟩
    · rintro ⟨h, rfl⟩
      cases hits with
      | nil => exact h.elim
      | cons bs hits => simpa using Pairs.Ev.cons h.1 (pairs_ok.2 ⟨h.2, rfl⟩)

theorem pairs_err {on : Expr} {n : Asn} {rs ls : List Asn} {e : Err} :
    Pairs.Ev M x o (some on) true n ls rs (.error e) ↔ ∃ a ∈ ls, OnEach.Ev M x o (some on) a rs (.error e) :=
  ⟨fun h => by cases h with | err h1 h2 => exact ⟨_, h1, h2⟩, fun ⟨_, h1, h2⟩ => .err h1 h2⟩

theorem onEach_iff {on : Expr} {a a' : Asn} {f : Asn → Asn} : ∀ {ss : List Asn} {res}, (∀ b ∈ ss, Asn.Same on.reads (a'.with (f b)) (a.with b)) →
    (OnEach.Ev M x o (some on) a' (ss.map f) res ↔ OnEach.Ev M x o (some on) a ss res) := by
  intro ss res h
  cases res with
  | ok bs =>
    induction ss generalizing bs with
    | nil => constructor <;> intro h <;> cases h <;> exact .nil
    | cons b ss ih =>
      have ih := fun bs => ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) bs
      have hb := fun res => Expr.ev_on (M := M) (x := x) (o := o) (res := res) (h b List.mem_cons_self)
      constructor
      · intro h; cases h with | cons h1 h2 => exact .cons ((hb _).1 h1) ((ih _).1 h2)
      · intro h; cases h with | cons h1 h2 => exact .cons ((hb _).2 h1) ((ih _).2 h2)
  | error e =>
    constructor
    · intro h1
      generalize hl : ss.map f = l at h1
      cases h1 with
      | err h1 h2 => subst hl; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h1; exact .err hb ((Expr.ev_on (h b hb)).1 h2)
    · intro h1
      cases h1 with
      | err h1 h2 => exact .err (List.mem_map_of_mem h1) ((Expr.ev_on (h _ h1)).2 h2)

/-! ## The columns -/

theorem of_only {is : List ColId} {vs : List Value} {i : ColId} (h : i ∉ is) : Asn.of is vs i = none := of_absent h

theorem nullRow_mem {h : Head} {i : ColId} (hi : i ∈ h.ids) : nullRow h i = some none := by
  unfold nullRow
  generalize h.ids = is at hi
  induction is with
  | nil => cases hi
  | cons j is ih =>
    simp only [List.map_cons, Asn.of]
    split
    · rfl
    · rename_i hij; exact ih ((List.mem_cons.1 hi).resolve_left hij)

theorem nullRow_not {h : Head} {i : ColId} (hi : i ∉ h.ids) : nullRow h i = none := of_absent hi

/-- What is known of the columns the translation of a MERGE adds.

意味: MERGE の翻訳が使う列の番号について分かっていること。テーブルとソースの列の番号は `b` より小さく、互いに重ならない。 -/
structure Apart3 (t : Target) (s : Scan) (b : ColId) : Prop where
  table : ∀ i ∈ t.ids, i < b
  source : ∀ c ∈ s.head.all, c.id < b
  apart : ∀ i ∈ s.head.ids, i ∉ t.ids

theorem head_mem {h : Head} {i : ColId} (hi : i ∈ h.ids) : ∃ c ∈ h.all, c.id = i := by
  obtain ⟨c, h1, h2⟩ := List.mem_map.1 hi
  exact ⟨c, (List.mem_filter.1 h1).1, h2⟩

variable {s : Scan} {b : ColId}

/-- 意味: 結合の左側の行。テーブルの行に、番号と、テーブルに行があるという印を付けたもの。 -/
def leftRow (k : MergeCols) (t : Target) (a : Asn × Nat) : Asn :=
  ((Asn.of (t.ids ++ [k.row.id]) (t.row a)).with (.of [k.inTable.id] [some (.bool true)])).only (t.ids ++ [k.row.id] ++ [k.inTable.id])

/-- 意味: 結合の右側の行。ソースの行に、ソースに行があるという印を付けたもの。 -/
def rightRow (k : MergeCols) (s : Scan) (r : Asn) : Asn := (r.with (.of [k.inSource.id] [some (.bool true)])).only (s.head.ids ++ [k.inSource.id])

/-- 意味: 結合の右側の、ソースの行の中の位置。結合の条件の値の並びから決まる、結合の結果。 -/
def joinRows (k : MergeCols) (t : Target) (s : Scan) (qs : List (Asn × Nat)) (ss : List Asn) (hits : List (List Bool)) : List Asn :=
  let hl := (t.ids ++ [k.row.id] ++ [k.inTable.id])
  let hr := (s.head.ids ++ [k.inSource.id])
  (((qs.zip hits).flatMap fun a =>
    if a.2.any id then ((ss.zip a.2).filter (·.2)).map fun b => (leftRow k t a.1).with (rightRow k s b.1)
    else [(leftRow k t a.1).with (.of hr (hr.map fun _ => none))]) ++
  (ss.zipIdx.filter fun b => hits.all fun bs => bs[b.2]? != some true).map fun b => (Asn.of hl (hl.map fun _ => none)).with (rightRow k s b.1)).map
    (Asn.only (hl ++ hr))

/-- **A row of the join in the translation stands for one in the meaning.**

意味: 翻訳の結合の行 `r` が、MERGE の意味での結合の行 `j` に当たること。文の列の値が同じで、番号の列が `j` の番号を、2 つの印の列が、
どちらの側に行があるかを表す。 -/
structure Stands (k : MergeCols) (t : Target) (s : Scan) (j : Joined Nat) (r : Asn) : Prop where
  same : Asn.Same (t.ids ++ s.head.ids) r j.row
  row : r k.row.id = some (j.target.map fun i => .int (i + 1))
  inTable : r k.inTable.id = some (if j.side = .source then none else some (.bool true))
  inSource : r k.inSource.id = some (if j.side = .target then none else some (.bool true))

/-- 意味: テーブルの行として、文の列だけに値を持つこと。 -/
def Target.Has (t : Target) (r : Asn) : Prop := ∃ v, r.vals t.ids = some v ∧ r = .of t.ids v

theorem Target.Has.val {r : Asn} (h : t.Has r) : r = .of t.ids (t.val r) := by
  obtain ⟨v, h1, h2⟩ := h
  rw [Target.val, h1]; exact h2

theorem Target.Has.length {r : Asn} (h : t.Has r) : (t.val r).length = t.ids.length := by
  obtain ⟨v, h1, h2⟩ := h
  rw [Target.val, h1]; exact vals_length h1

theorem of_snoc : ∀ {is : List ColId} {vs : List Value} {i j : ColId} {v : Value}, vs.length = is.length →
    Asn.of (is ++ [j]) (vs ++ [v]) i = if i ∈ is then Asn.of is vs i else if i = j then some v else none
  | [], [], i, j, v, _ => by simp [Asn.of, Asn.empty]
  | a :: is, u :: vs, i, j, v, h => by
    simp only [List.cons_append, Asn.of, List.mem_cons]
    by_cases hi : i = a
    · simp [hi]
    · simp only [hi, ite_false, false_or]; exact of_snoc (by simpa using h)

section
variable (hd3 : Apart3 t s b)
include hd3

theorem leftRow_at {a : Asn × Nat} (ha : t.Has a.1) (i : ColId) : leftRow (mergeCols b t) t a i =
    if i ∈ t.ids then a.1 i else if i = b then some (some (.int (a.2 + 1))) else if i = b + 1 then some (some (.bool true)) else none := by
  have hl : (t.val a.1).length = t.ids.length := ha.length
  have h1 : b ∉ t.ids := fun h => Nat.lt_irrefl _ (hd3.table _ h)
  have h2 : b + 1 ∉ t.ids := fun h => Nat.not_succ_le_self b (Nat.le_of_lt (hd3.table _ h))
  simp only [leftRow, Asn.only, Asn.with, mergeCols, new, Target.row, of_snoc hl, ← ha.val, Asn.of, List.mem_append, List.mem_singleton]
  by_cases h3 : i ∈ t.ids
  · have h4 : i ≠ b + 1 := fun h => h2 (h ▸ h3)
    simp [h3, h4, Asn.empty]
  · by_cases h4 : i = b
    · subst h4; simp [h3, Asn.empty]
    · by_cases h5 : i = b + 1
      · subst h5; simp [h3]
      · simp [h3, h4, h5]

theorem rightRow_at {r : Asn} (i : ColId) : rightRow (mergeCols b t) s r i =
    if i ∈ s.head.ids then r i else if i = b + 2 then some (some (.bool true)) else none := by
  simp only [rightRow, Asn.only, Asn.with, mergeCols, new, Asn.of, List.mem_append, List.mem_singleton]
  by_cases h3 : i ∈ s.head.ids
  · have h4 : i ≠ b + 2 := fun h => by
      obtain ⟨c, h5, h6⟩ := head_mem h3
      have := hd3.source c h5
      rw [h6, h] at this
      exact absurd this (Nat.not_lt.2 (Nat.le_add_right _ _))
    simp [h3, h4, Asn.empty]
  · by_cases h4 : i = b + 2
    · subst h4; simp [h3]
    · simp [h3, h4]

theorem join_same {a : Asn × Nat} (ha : t.Has a.1) {r : Asn} (hr : ∀ i ∉ s.head.ids, r i = none) :
    Asn.Same (t.ids ++ s.head.ids) ((leftRow (mergeCols b t) t a).with (rightRow (mergeCols b t) s r)) (a.1.with r) := by
  intro i hi
  simp only [Asn.with, leftRow_at hd3 ha, rightRow_at hd3]
  rcases List.mem_append.1 hi with h | h
  · have h1 : i ∉ s.head.ids := fun h' => hd3.apart i h' h
    have h2 : i ≠ b + 2 := fun e => absurd (hd3.table i h) (by rw [e]; exact Nat.not_lt.2 (Nat.le_add_right _ _))
    simp [h, h1, h2, hr i h1]
  · have h1 := hd3.apart i h
    have h3 : a.1 i = none := by rw [ha.val]; exact of_absent h1
    obtain ⟨c, h5, h6⟩ := head_mem h
    have h7 := hd3.source c h5
    rw [h6] at h7
    have h8 : i ≠ b := Nat.ne_of_lt h7
    have h9 : i ≠ b + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt h7)
    simp [h, h1, h3, h8, h9]

/-- **The rows of the join correspond one by one.** -/
theorem joinRows_stand {qs : List (Asn × Nat)} (hq : ∀ q ∈ qs, t.Has q.1) {ss : List Asn} (hs : ∀ r ∈ ss, ∀ i ∉ s.head.ids, r i = none) {hits : List (List Bool)}
    (ht : t.scan.head.ids = t.ids) : Each (Stands (mergeCols b t) t s) (joined t.scan.head s.head qs ss hits) (joinRows (mergeCols b t) t s qs ss hits) := by
  have hin : ∀ i, i ∈ t.ids ++ s.head.ids ∨ i = b ∨ i = b + 1 ∨ i = b + 2 → i ∈ (t.ids ++ [(mergeCols b t).row.id] ++ [(mergeCols b t).inTable.id]) ++ (s.head.ids ++ [(mergeCols b t).inSource.id]) := by
    intro i h
    simp only [mergeCols, new, List.mem_append, List.mem_singleton] at h ⊢
    grind
  have lt2 : ∀ {i j : Nat}, i ∈ t.ids → i ≠ b + j := fun h e => absurd (hd3.table _ h) (by rw [e]; exact Nat.not_lt.2 (Nat.le_add_right _ _))
  have lt3 : ∀ {i j : Nat}, i ∈ s.head.ids → i ≠ b + j := fun h e => by
    obtain ⟨c, h5, h6⟩ := head_mem h
    exact absurd (hd3.source c h5) (by rw [h6, e]; exact Nat.not_lt.2 (Nat.le_add_right _ _))
  have nb : ∀ j : Nat, b + j ∉ t.ids ∧ b + j ∉ s.head.ids := fun j => ⟨fun h => lt2 h rfl, fun h => lt3 h rfl⟩
  have nb0 : b ∉ t.ids ∧ b ∉ s.head.ids := nb 0
  have ne : b ≠ b + 1 ∧ b ≠ b + 2 ∧ b + 1 ≠ b ∧ b + 1 ≠ b + 2 ∧ b + 2 ≠ b ∧ b + 2 ≠ b + 1 := by
    have h : ∀ c : Nat, c ≠ c + 1 ∧ c ≠ c + 2 ∧ c + 1 ≠ c ∧ c + 1 ≠ c + 2 ∧ c + 2 ≠ c ∧ c + 2 ≠ c + 1 := by omega
    exact h b
  have hrow : (mergeCols b t).row.id = b := rfl
  have hT : (mergeCols b t).inTable.id = b + 1 := rfl
  have hS : (mergeCols b t).inSource.id = b + 2 := rfl
  have only : ∀ {r : Asn} {i}, (i ∈ t.ids ++ s.head.ids ∨ i = b ∨ i = b + 1 ∨ i = b + 2) →
      r.only ((t.ids ++ [(mergeCols b t).row.id] ++ [(mergeCols b t).inTable.id]) ++ (s.head.ids ++ [(mergeCols b t).inSource.id])) i = r i := fun h => only_of (hin _ h)
  have nul : ∀ {is : List ColId} {i : ColId}, Asn.of is (is.map fun _ => none) i = if i ∈ is then some none else none := fun {is i} => by
    induction is with
    | nil => rfl
    | cons j is ih => simp only [List.map_cons, Asn.of, ih, List.mem_cons]; split <;> simp_all
  unfold joinRows joined
  rw [List.map_append, List.map_flatMap]
  refine each_append (each_flatMap fun a ha => ?_) ?_
  · have h1 := hq a.1 (List.of_mem_zip ha).1
    split
    · rw [List.map_map]
      refine each_maps fun r hr => ?_
      have h2 := hs r.1 (List.of_mem_zip (List.mem_filter.1 hr).1).1
      have h3 := join_same hd3 h1 h2
      refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
      · exact (only (.inl hi)).trans (h3 i hi)
      · refine (only (.inr (.inl hrow))).trans ?_
        simp [Asn.with, leftRow_at hd3 h1, rightRow_at hd3, hrow, nb0]
      · refine (only (.inr (.inr (.inl hT)))).trans ?_
        simp [Asn.with, leftRow_at hd3 h1, rightRow_at hd3, hT, nb]
      · refine (only (.inr (.inr (.inr hS)))).trans ?_
        simp [Asn.with, rightRow_at hd3, hS, nb]
    · refine each_one ⟨fun i hi => ?_, ?_, ?_, ?_⟩
      · refine (only (.inl hi)).trans ?_
        simp only [Asn.with, leftRow_at hd3 h1, nul, List.mem_append, List.mem_singleton]
        rcases List.mem_append.1 hi with h | h
        · have h4 : i ∉ s.head.ids := fun h' => hd3.apart i h' h
          simp [h, h4, nullRow_not h4, hS, lt2 h]
        · simp [h, nullRow_mem h]
      · refine (only (.inr (.inl hrow))).trans ?_
        simp only [Asn.with, nul]; simp [leftRow_at hd3 h1, hrow, nb0, hS]
      · refine (only (.inr (.inr (.inl hT)))).trans ?_
        simp only [Asn.with, nul]; simp [leftRow_at hd3 h1, hT, hS, nb]
      · refine (only (.inr (.inr (.inr hS)))).trans ?_
        simp only [Asn.with, nul]; simp
  · rw [List.map_map]
    refine each_maps fun r hr => ?_
    have h2 := hs r.1 (List.fst_mem_of_mem_zipIdx (List.mem_filter.1 hr).1)
    refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
    · refine (only (.inl hi)).trans ?_
      simp only [Asn.with, rightRow_at hd3, nul, List.mem_append, List.mem_singleton]
      rcases List.mem_append.1 hi with h | h
      · have h4 : i ∉ s.head.ids := fun h' => hd3.apart i h' h
        have h5 : nullRow t.scan.head i = some none := nullRow_mem (ht ▸ h)
        simp [h, h4, h5, h2 i h4, lt2 h]
      · have h4 := hd3.apart i h
        have h5 : nullRow t.scan.head i = none := nullRow_not (ht ▸ h4)
        have h6 : i ≠ b := lt3 (j := 0) h
        simp [h, h4, h5, hrow, hT, lt3 h, h6]
    · refine (only (.inr (.inl hrow))).trans ?_
      simp only [Asn.with, nul]; simp [rightRow_at hd3, hrow, nb0]
    · refine (only (.inr (.inr (.inl hT)))).trans ?_
      simp only [Asn.with, nul]; simp [rightRow_at hd3, hT, nb]
    · refine (only (.inr (.inr (.inr hS)))).trans ?_
      simp [Asn.with, rightRow_at hd3, hS, nb]

end

/-! ## The join -/

theorem Source.support {s : Scan} {ss : List Asn} (h : Source M x s ss) : ∀ r ∈ ss, ∀ i ∉ s.head.ids, r i = none := by
  obtain ⟨l, _, rfl⟩ := h
  intro r hr i hi
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 hr
  exact ite_eq_right hi

/-- 意味: 結合の左側の走査の結果。`R` は、番号を付けたテーブルの行。 -/
theorem left_ok (ht : t.Sound) {old : String} {ts : List (Asn × Nat)} (hts : ∀ q ∈ ts, t.Has q.1) {R : List (List Value)} (hR : R.Perm (ts.map t.row))
    (hT : ∀ r, x.tables old r ↔ r = .ok (R.map store)) {l : List Asn} :
    Scan.Ev M x .empty ((oldRows (mergeCols b t) t old).plus [((mergeCols b t).inTable, yes)]) (.ok l) ↔ ∃ qs : List (Asn × Nat), qs.Perm ts ∧ l = qs.map (leftRow (mergeCols b t) t) := by
  let k := mergeCols b t
  have hka : AllKept (t.cols ++ [k.row]) := fun c hc => by
    rcases List.mem_append.1 hc with h | h
    · exact ht.types c h
    · cases List.mem_singleton.1 h; rfl
  have hids : Head.ids ⟨t.cols ++ [k.row], false, false⟩ = t.ids ++ [k.row.id] := (ids_snoc (c := k.row) rfl).trans (by rw [ht.types.ids]; rfl)
  have hlen : (t.cols ++ [k.row]).length = t.cols.length + 1 := by simp
  have hold : ∀ l, Scan.Ev M x .empty (oldRows k t old) (.ok l) ↔ ∃ qs : List (Asn × Nat), qs.Perm ts ∧ l = qs.map fun q => .of (t.ids ++ [k.row.id]) (t.row q) := fun l => by
    unfold oldRows
    rw [← hlen, stored_ok (g := id) hT fun r hr => by
      rw [at_all hka, hlen]
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (hR.mem_iff.1 hr)
      rw [← ht.row_length (a := q) (by obtain ⟨v, h, _⟩ := hts q hq; simp [h])]
      exact store_range, hids]
    constructor
    · intro h
      obtain ⟨qs, h1, h2⟩ := shuffle_map (ps := ts) (f := fun q => .of (t.ids ++ [k.row.id]) (id (t.row q))) (h.trans ((hR.map _).trans (by rw [List.map_map]; exact .refl _)))
      exact ⟨qs, h1, h2⟩
    · rintro ⟨qs, h1, rfl⟩
      refine List.Perm.trans ?_ (hR.map _).symm
      rw [List.map_map]
      exact h1.map _
  have hhead : (hd ((oldRows k t old).head.all ++ [k.inTable])).ids = t.ids ++ [k.row.id] ++ [k.inTable.id] := by
    rw [ids_snoc (c := k.inTable) rfl]; exact congrArg (· ++ [k.inTable.id]) hids
  show Scan.Ev M x .empty (Scan.plus (oldRows k t old) [(k.inTable, yes)]) _ ↔ _
  simp only [plus_ok, hold, hhead]
  have hy : ∀ r res, Expr.Ev M x .empty r yes res ↔ res = .ok (some (.bool true)) := fun r => is_yes
  constructor
  · rintro ⟨_, ⟨qs, h1, rfl⟩, ps, h2, h3, rfl⟩
    refine ⟨qs, h1, ?_⟩
    have h4 : ps = qs.map fun q => (.of (t.ids ++ [k.row.id]) (t.row q), some (.bool true)) := by
      have h5 : ps = (ps.map (·.1)).map fun a => (a, some (.bool true)) := by
        rw [List.map_map]
        refine (List.map_id _).symm.trans (List.map_congr_left fun p hp => ?_)
        have := (hy _ _).1 (h3 p hp)
        simp only [Except.ok.injEq] at this
        simp [← this]
      rw [h5, h2, List.map_map]; rfl
    rw [h4, List.map_map]; rfl
  · rintro ⟨qs, h1, rfl⟩
    exact ⟨_, ⟨qs, h1, rfl⟩, qs.map fun q => (.of (t.ids ++ [k.row.id]) (t.row q), some (.bool true)), by simp [Function.comp_def],
      by simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hy, implies_true], by rw [List.map_map]; rfl⟩

theorem left_err {old : String} {R : List (List Value)} (hT : ∀ r, x.tables old r ↔ r = .ok (R.map store)) {e : Err} :
    ¬ Scan.Ev M x .empty ((oldRows (mergeCols b t) t old).plus [((mergeCols b t).inTable, yes)]) (.error e) := by
  rw [plus_err]
  rintro (h | ⟨_, _, r, _, h⟩)
  · exact stored_err hT h
  · cases (is_yes _).1 h

theorem right_ok {l : List Asn} : Scan.Ev M x .empty (s.plus [((mergeCols b t).inSource, yes)]) (.ok l) ↔
    ∃ ss, Source M x s ss ∧ l = ss.map (rightRow (mergeCols b t) s) := by
  let k := mergeCols b t
  have hhead : (hd (s.head.all ++ [k.inSource])).ids = s.head.ids ++ [k.inSource.id] := ids_snoc (c := k.inSource) rfl
  have hy : ∀ r res, Expr.Ev M x .empty r yes res ↔ res = .ok (some (.bool true)) := fun r => is_yes
  have hr : ∀ r : Asn, rightRow k s (r.only s.head.ids) = rightRow k s r := fun r => by
    funext i
    simp only [rightRow, Asn.only, Asn.with, List.mem_append]
    by_cases h : i ∈ s.head.ids
    · simp [h]
    · by_cases h1 : i ∈ [k.inSource.id]
      · cases List.mem_singleton.1 h1; simp [Asn.of]
      · simp [h, h1]
  show Scan.Ev M x .empty (Scan.plus s [(k.inSource, yes)]) _ ↔ _
  simp only [plus_ok, hhead]
  constructor
  · rintro ⟨l, h1, ps, rfl, h3, rfl⟩
    refine ⟨_, ⟨_, h1, rfl⟩, ?_⟩
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    have := (hy _ _).1 (h3 p hp)
    simp only [Except.ok.injEq] at this
    simp only [Function.comp, this]
    exact (hr p.1).symm
  · rintro ⟨_, ⟨l, h1, rfl⟩, rfl⟩
    refine ⟨l, h1, l.map fun r => (r, some (.bool true)), by simp [Function.comp_def],
      by simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hy, implies_true], ?_⟩
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun r _ => hr r

theorem right_err {e : Err} : Scan.Ev M x .empty (s.plus [((mergeCols b t).inSource, yes)]) (.error e) ↔ Scan.Ev M x .empty s (.error e) := by
  rw [plus_err]
  refine or_iff_left ?_
  rintro ⟨_, _, r, _, h⟩
  cases (is_yes _).1 h

/-- 意味: 条件の値の並び `hits` が、行ごとに許されるものであること。 -/
def Hits (M : Meaning) (x : Ctx) (on : Expr) (qs : List (Asn × Nat)) (ss : List Asn) (hits : List (List Bool)) : Prop :=
  Each (fun r bs => OnEach.Ev M x .empty (some on) r ss (.ok bs)) (qs.map (·.1)) hits

/-- **The join of the translation has the rows of the join of the MERGE, and its errors.** -/
theorem join_ev (hd3 : Apart3 t s b) (ht : t.Sound) {old : String} {ts : List (Asn × Nat)} (hts : ∀ q ∈ ts, t.Has q.1) {R : List (List Value)}
    (hR : R.Perm (ts.map t.row)) (hT : ∀ r, x.tables old r ↔ r = .ok (R.map store)) {on : Expr} (hon : ∀ i ∈ on.reads, i ∈ t.ids ++ s.head.ids) :
    (∀ l, Scan.Ev M x .empty (joinScan (mergeCols b t) t old s on) (.ok l) ↔ ∃ qs ss hits, qs.Perm ts ∧ Source M x s ss ∧ Hits M x on qs ss hits ∧
      l = joinRows (mergeCols b t) t s qs ss hits) ∧
    ∀ e, Scan.Ev M x .empty (joinScan (mergeCols b t) t old s on) (.error e) ↔ Scan.Ev M x .empty s (.error e) ∨
      ∃ ss, Source M x s ss ∧ ∃ q ∈ ts, OnEach.Ev M x .empty (some on) q.1 ss (.error e) := by
  let k := mergeCols b t
  let L := (oldRows k t old).plus [(k.inTable, yes)]
  let S := s.plus [(k.inSource, yes)]
  have hl : L.head.ids = t.ids ++ [k.row.id] ++ [k.inTable.id] := (ids_snoc (c := k.inTable) rfl).trans
    (congrArg (· ++ [k.inTable.id]) ((ids_snoc (c := k.row) rfl).trans (by rw [ht.types.ids]; rfl)))
  have hr : S.head.ids = s.head.ids ++ [k.inSource.id] := ids_snoc (c := k.inSource) rfl
  have hh : (hd (L.head.all ++ S.head.all)).ids = (t.ids ++ [k.row.id] ++ [k.inTable.id]) ++ (s.head.ids ++ [k.inSource.id]) := by
    rw [ids_append]; exact congr (congrArg _ hl) hr
  have hL : ∀ l, Scan.Ev M x .empty L (.ok l) ↔ _ := fun l => left_ok (b := b) (M := M) ht hts hR hT
  have hS : ∀ l, Scan.Ev M x .empty S (.ok l) ↔ _ := fun l => right_ok (b := b) (t := t)
  have hone : ∀ {ss}, Source M x s ss → ∀ q ∈ ts, ∀ res, OnEach.Ev M x .empty (some on) (leftRow k t q) (ss.map (rightRow k s)) res ↔
      OnEach.Ev M x .empty (some on) q.1 ss res := fun h q hq res => onEach_iff fun r hr => (join_same hd3 (hts q hq) (h.support r hr)).sub hon
  have hpairs : ∀ {ss qs hits}, Source M x s ss → qs.Perm ts → (Each (fun a bs => OnEach.Ev M x .empty (some on) a (ss.map (rightRow k s)) (.ok bs)) (qs.map (leftRow k t)) hits ↔
      Hits M x on qs ss hits) := fun h hq => by
    unfold Hits
    rw [each_map_left, each_map_left]
    exact ⟨each_imp fun q hm _ _ => (hone h q (hq.mem_iff.1 hm) _).1, each_imp fun q hm _ _ => (hone h q (hq.mem_iff.1 hm) _).2⟩
  have hrows : ∀ (qs : List (Asn × Nat)) (ss : List Asn) (hits : List (List Bool)),
      ((((qs.map (leftRow k t)).zip hits).flatMap fun a => if a.2.any id then (((ss.map (rightRow k s)).zip a.2).filter (·.2)).map fun b => a.1.with b.1
        else [a.1.with (nullRow S.head)]) ++ (((ss.map (rightRow k s)).zipIdx.filter fun b => hits.all fun bs => bs[b.2]? != some true).map
          fun b => (nullRow L.head).with b.1)).map (Asn.only (hd (L.head.all ++ S.head.all)).ids) = joinRows k t s qs ss hits := fun qs ss hits => by
    have h1 : ∀ bs : List Bool, ((ss.map (rightRow k s)).zip bs).filter (·.2) = ((ss.zip bs).filter (·.2)).map fun p => (rightRow k s p.1, p.2) := fun bs => by
      rw [List.zip_map_left, List.filter_map]; rfl
    have h2 : (ss.map (rightRow k s)).zipIdx = ss.zipIdx.map fun p => (rightRow k s p.1, p.2) := by rw [List.zipIdx_map]; rfl
    unfold joinRows nullRow
    rw [hh, hl, hr, h2, List.zip_map_left, List.flatMap_map, List.filter_map, List.map_map]
    simp only [h1, List.map_map]
    rfl
  constructor
  · intro l
    constructor
    · intro h
      have h' : ∃ ls rs ps hits, Scan.Ev M x .empty L (.ok ls) ∧ Scan.Ev M x .empty S (.ok rs) ∧ Pairs.Ev M x .empty (some on) true (nullRow S.head) ls rs (.ok (ps, hits)) ∧
          l = (ps ++ (rs.zipIdx.filter fun b => hits.all fun bs => bs[b.2]? != some true).map fun b => (nullRow L.head).with b.1).map (Asn.only (hd (L.head.all ++ S.head.all)).ids) := by
        generalize hj : joinScan (mergeCols b t) t old s on = j at h
        cases h with
        | join h1 h2 h3 h4 h5 =>
          cases hj
          exact ⟨_, _, _, _, h2, h3, by simpa using h4, by simpa using delivered_hd.1 h5⟩
        | _ => cases hj
      obtain ⟨ls, rs, ps, hits, h1, h2, h3, rfl⟩ := h'
      obtain ⟨qs, hq, rfl⟩ := (hL _).1 h1
      obtain ⟨ss, hs, rfl⟩ := (hS _).1 h2
      obtain ⟨h4, rfl⟩ := pairs_ok.1 h3
      exact ⟨qs, ss, hits, hq, hs, (hpairs hs hq).1 h4, hrows qs ss hits⟩
    · rintro ⟨qs, ss, hits, hq, hs, hh', rfl⟩
      rw [← hrows]
      refine .join (by simp) ((hL _).2 ⟨qs, hq, rfl⟩) ((hS _).2 ⟨ss, hs, rfl⟩) (by simpa using pairs_ok.2 ⟨(hpairs hs hq).2 hh', rfl⟩) (delivered_hd.2 (by simp; rfl))
  · intro e
    constructor
    · intro h
      have h' : Scan.Ev M x .empty L (.error e) ∨ Scan.Ev M x .empty S (.error e) ∨ ∃ ls rs, Scan.Ev M x .empty L (.ok ls) ∧ Scan.Ev M x .empty S (.ok rs) ∧
          Pairs.Ev M x .empty (some on) true (nullRow S.head) ls rs (.error e) := by
        generalize hj : joinScan (mergeCols b t) t old s on = j at h
        cases h with
        | joinErr h2 h3 h4 => cases hj; exact .inr (.inr ⟨_, _, h2, h3, by simpa using h4⟩)
        | input hm h1 =>
          cases hj
          rcases List.mem_cons.1 hm with h2 | h2
          · subst h2; exact .inl h1
          · cases List.mem_singleton.1 h2; exact .inr (.inl h1)
        | _ => cases hj
      rcases h' with h1 | h1 | ⟨ls, rs, h1, h2, h3⟩
      · exact absurd h1 (left_err hT)
      · exact .inl (right_err.1 h1)
      · obtain ⟨qs, hq, rfl⟩ := (hL _).1 h1
        obtain ⟨ss, hs, rfl⟩ := (hS _).1 h2
        obtain ⟨a, ha, h4⟩ := pairs_err.1 h3
        obtain ⟨q, hq', rfl⟩ := List.mem_map.1 ha
        have := hq.mem_iff.1 hq'
        exact .inr ⟨ss, hs, q, this, (hone hs q this _).1 h4⟩
    · rintro (h | ⟨ss, hs, q, hq, h⟩)
      · exact .input (i := S) (by simp [joinScan, Scan.inputs, S, k]) (right_err.2 h)
      · exact .joinErr ((hL _).2 ⟨ts, .refl _, rfl⟩) ((hS _).2 ⟨ss, hs, rfl⟩) (by simpa using pairs_err.2 ⟨_, List.mem_map_of_mem hq, (hone hs q hq _).2 h⟩)

end Flowtract.GoogleSql.Tree
