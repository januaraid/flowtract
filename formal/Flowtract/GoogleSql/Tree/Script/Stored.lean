import Flowtract.GoogleSql.Tree.Script.Last

/-!
# Flowtract.GoogleSql.Tree.Script.Stored — rows on their way through a stored table

What writing a list of rows does to it (`writeAll`), and the rows of the join of a MERGE under other labels (`joined_map`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each Row SqlType Datum)

/-- 意味: 行の並びを、列の型が `ts` のテーブルに書き込んだもの。書き込めない行があれば「なし」。 -/
def writeAll (ts : List SqlType) (rows : List (List Value)) : Option (List (List Value)) := rows.mapM (Row.write · ts)

section
variable {α β δ : Type} {f : α → Option β}

theorem mapM_perm {l l' : List α} (h : l'.Perm l) {m : List β} (hm : l'.mapM f = some m) : ∃ m', l.mapM f = some m' ∧ m.Perm m' := by
  have h1 := each_mapM.1 hm
  rw [← List.map_id l'] at h1
  obtain ⟨qs, h2, h3, rfl⟩ := each_pairs.1 h1
  rw [List.map_id] at h1
  subst h2
  obtain ⟨qs', h4, rfl⟩ := perm_map h.symm
  refine ⟨qs'.map (·.2), each_mapM.2 (each_maps (f := fun q => q.1) fun q hq => h3 q (h4.mem_iff.1 hq)), (h4.map _).symm⟩

theorem mapM_none {l : List α} : l.mapM f = none ↔ ∃ a ∈ l, f a = none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.mapM_cons]
    cases h : f a with
    | none => simp [h]
    | some b =>
      cases h1 : l.mapM f with
      | none => simpa [h, h1] using ih.1 h1
      | some m =>
        simp only [h1, reduceCtorEq, false_iff] at ih
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, reduceCtorEq, false_iff]
        rintro ⟨c, hc, h2⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · rw [h] at h2; cases h2
        · exact ih ⟨c, hc, h2⟩

/-- 意味: 並べ替えてから 1 つずつ変えることと、変えてから並べ替えることは同じである。 -/
theorem perm_mapM {l : List α} {m : List β} : (∃ l' : List α, l'.Perm l ∧ l'.mapM f = some m) ↔ ∃ m', l.mapM f = some m' ∧ m.Perm m' := by
  constructor
  · rintro ⟨l', h1, h2⟩; exact mapM_perm h1 h2
  · rintro ⟨m', h1, h2⟩
    have h3 := each_mapM.1 h1
    rw [← List.map_id l] at h3
    obtain ⟨qs, h4, h5, rfl⟩ := each_pairs.1 h3
    subst h4
    obtain ⟨qs', h6, rfl⟩ := perm_map h2
    exact ⟨qs'.map (·.1), h6.map _, each_mapM.2 (each_maps fun q hq => h5 q (h6.mem_iff.1 hq))⟩

theorem mapM_append' {l m : List α} {n : List β} : (l ++ m).mapM f = some n ↔ ∃ a b, l.mapM f = some a ∧ m.mapM f = some b ∧ n = a ++ b := by
  rw [List.mapM_append]
  cases l.mapM f <;> cases m.mapM f <;> simp [eq_comm]

theorem mapM_id {f : α → Option α} {l : List α} (h : ∀ a ∈ l, f a = some a) : l.mapM f = some l := by
  rw [each_mapM]
  have := each_maps (R := fun a b => f a = some b) (f := id) (g := id) h
  simpa using this

end

/-! ## Writing a row -/

theorem write_append : ∀ {a b : Row} {ts us : List SqlType}, a.length = ts.length →
    Row.write (a ++ b) (ts ++ us) = (Row.write a ts).bind fun a' => (Row.write b us).map (a' ++ ·)
  | [], b, [], us, _ => by
    show _ = Option.bind (Datum.writeFields [] []) _
    unfold Datum.writeFields
    show Row.write b us = (Row.write b us).map _
    cases Row.write b us <;> rfl
  | none :: a, b, t :: ts, us, h => by
    have ih := write_append (a := a) (b := b) (ts := ts) (us := us) (by simpa using h)
    unfold Row.write at ih ⊢
    rw [List.cons_append, List.cons_append, Datum.writeFields, ih, Datum.writeFields]
    cases Datum.writeFields a ts <;> cases Datum.writeFields b us <;> simp
  | some d :: a, b, t :: ts, us, h => by
    have ih := write_append (a := a) (b := b) (ts := ts) (us := us) (by simpa using h)
    unfold Row.write at ih ⊢
    rw [List.cons_append, List.cons_append, Datum.writeFields, ih, Datum.writeFields]
    cases d.write t <;> cases Datum.writeFields a ts <;> cases Datum.writeFields b us <;> simp

theorem write_int {i : Option Int} {v : Row} {ts : List SqlType} : Row.write (i.map Datum.int :: v) (.int64 :: ts) = (Row.write v ts).map (i.map Datum.int :: ·) := by
  unfold Row.write
  cases i with
  | none => rw [Option.map_none, Datum.writeFields]; rfl
  | some i =>
    rw [Option.map_some, Datum.writeFields]
    have : (Datum.int i).write .int64 = some (.int i) := by unfold Datum.write; rfl
    rw [this]; cases Datum.writeFields v ts <;> rfl

theorem write_nulls : ∀ {n : Nat} {ts : List SqlType}, ∃ v, Row.write (List.replicate n none) ts = some v
  | 0, _ => ⟨[], by unfold Row.write; rw [List.replicate_zero, Datum.writeFields]⟩
  | n + 1, [] => ⟨_, by unfold Row.write; rw [List.replicate_succ, Datum.writeFields]⟩
  | n + 1, t :: ts => by
    obtain ⟨v, h⟩ := write_nulls (n := n) (ts := ts)
    unfold Row.write at h ⊢
    exact ⟨_, by rw [List.replicate_succ, Datum.writeFields, h]; rfl⟩

theorem write_length : ∀ {a a' : Row} {ts : List SqlType}, Row.write a ts = some a' → a'.length = a.length
  | [], a', ts, h => by unfold Row.write at h; rw [Datum.writeFields] at h; cases h; rfl
  | none :: a, a', [], h => by unfold Row.write at h; rw [Datum.writeFields] at h; cases h; rfl
  | some _ :: a, a', [], h => by unfold Row.write at h; rw [Datum.writeFields] at h; cases h; rfl
  | none :: a, a', t :: ts, h => by
    unfold Row.write at h; rw [Datum.writeFields] at h
    obtain ⟨b, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [write_length (ts := ts) h1]
  | some d :: a, a', t :: ts, h => by
    unfold Row.write at h; rw [Datum.writeFields] at h
    split at h
    · rename_i h1; cases h; simp [write_length (ts := ts) h1]
    · cases h

/-! ## The join under other labels -/

section
variable {ι κ : Type}

/-- 意味: 結合の結果の行の、番号だけを変えたもの。 -/
def Joined.relabel (f : ι → κ) (j : Joined ι) : Joined κ := ⟨j.target.map f, j.side, j.row⟩

theorem joined_map (f : ι → κ) (t s : Head) (ts : List (Asn × ι)) (ss : List Asn) (hits : List (List Bool)) :
    joined t s (ts.map fun a => (a.1, f a.2)) ss hits = (joined t s ts ss hits).map (·.relabel f) := by
  unfold joined
  rw [List.map_append]
  congr 1
  · rw [List.map_flatMap, List.zip_map_left, List.flatMap_map]
    congr 1
    funext a
    show (if a.2.any id = true then _ else _) = List.map _ (if a.2.any id = true then _ else _)
    by_cases h : a.2.any id = true
    · rw [ite_eq_left h, ite_eq_left h, List.map_map]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  · simp [Joined.relabel, Function.comp_def]

theorem joined_label {t s : Head} {ts : List (Asn × ι)} {ss : List Asn} {hits : List (List Bool)} {j : Joined ι} (hj : j ∈ joined t s ts ss hits)
    {i : ι} (h : j.target = some i) : ∃ a ∈ ts, a.2 = i := by
  unfold joined at hj
  rcases List.mem_append.1 hj with hj | hj
  · obtain ⟨a, h1, h2⟩ := List.mem_flatMap.1 hj
    refine ⟨a.1, (List.of_mem_zip h1).1, ?_⟩
    split at h2
    · obtain ⟨b, _, rfl⟩ := List.mem_map.1 h2; exact Option.some.inj h
    · cases List.mem_singleton.1 h2; exact Option.some.inj h
  · obtain ⟨b, _, rfl⟩ := List.mem_map.1 hj; cases h

end

end Flowtract.GoogleSql.Tree
