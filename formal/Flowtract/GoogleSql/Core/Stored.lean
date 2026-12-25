import Flowtract.GoogleSql.Core.Value

/-!
# Flowtract.GoogleSql.Core.Stored — what happens to a row when a statement delivers it

Inside a statement an array may be NULL and may have NULL elements. The result of a statement
is written to a table or returned, and there three rules of BigQuery apply, at every depth:

* an array with a NULL element is a **run-time error**;
* a NULL array becomes an **empty array**.

A third rule is not modelled: by the page "Data types" a FLOAT64 -0.0 cannot be stored in a table. BigQuery was seen to store 0.0, also
inside an array and a STRUCT, and not to fail (CREATE TABLE AS SELECT, INSERT). Here -0.0 stays as it is. So the rows of the
model and the stored ones can differ in signs of zeros, and a zero computed from them can have the other sign too. Therefore no value that
depends on the sign of a zero argument by more than the sign of a zero is settled: `NumberFact.ieeeAt`, `NumberFact.atan2At`, `writeFloat`,
`scalarJsonString`, FORMAT. **Rule for a new function**: its known values and its facts must hold for a zero of either sign. What this does not cover is in the trust statements (`Translate.trustStatements`): an
unsettled function, and an external one with the clause `Contract.same`, has one value for one argument in a run, and Lean's `=` tells the zeros apart.

`Row.write` is this one rule: the row that arrives, or `none` for the error. It needs the types,
because a NULL does not say that it is an array. `Core.Closure` applies it to the result of
every table node and of a target that is a view, and to nothing else.
-/

namespace Flowtract.GoogleSql.Core

/-- The comparison is that of IEEE 754, for which the two zeros are equal and NaN equals nothing.

意味: FLOAT64 の値を保存した結果。`-0` は `0` になり、ほかの値は変わらない。 -/
def plusZero (x : Float.Model) : Float.Model := if x.beq (.ofInt 0) = true then .ofInt 0 else x

theorem plusZero_again (x : Float.Model) : plusZero (plusZero x) = plusZero x := by
  have z : plusZero (.ofInt 0) = .ofInt 0 := by unfold plusZero; exact ite_self _
  by_cases h : x.beq (.ofInt 0) = true
  · have e : plusZero x = .ofInt 0 := ite_eq_left h
    exact (congrArg plusZero e).trans (z.trans e.symm)
  · have e : plusZero x = x := ite_eq_right h
    exact congrArg plusZero e

/-- What a NULL of the type is after it was written. -/
def SqlType.writtenNull : SqlType → Value
  | .array _ => some (.arr [])
  | _ => none

mutual
/-- 意味: 値を書き込んだ結果。NULL の要素を持つ配列があれば、書き込めない（`none`）。FLOAT64 の `-0` は `0` になる。 -/
def Datum.write : Datum → SqlType → Option Datum
  | .float x, .float64 => some (.float (plusZero x))
  | .arr xs, .array t => (Datum.writeElems xs t).map .arr
  | .struct xs, .struct fs => (Datum.writeFields xs (fs.map (·.2))).map .struct
  | d, _ => some d
def Datum.writeElems : List (Option Datum) → SqlType → Option (List (Option Datum))
  | [], _ => some []
  | none :: _, _ => none
  | some d :: xs, t => match d.write t, Datum.writeElems xs t with
    | some d', some xs' => some (some d' :: xs')
    | _, _ => none
def Datum.writeFields : List (Option Datum) → List SqlType → Option (List (Option Datum))
  | [], _ => some []
  | x :: xs, [] => some (x :: xs)
  | none :: xs, t :: ts => (Datum.writeFields xs ts).map (t.writtenNull :: ·)
  | some d :: xs, t :: ts => match d.write t, Datum.writeFields xs ts with
    | some d', some xs' => some (some d' :: xs')
    | _, _ => none
end

/-- **The row that arrives**, or `none` for a run-time error.

意味: 問い合わせの結果の 1 行を、列の型が `ts` のテーブルに書き込んだ（または返した）ときの行。NULL の配列は空の配列に
なる。NULL の要素を持つ配列があれば、実行時エラーである（`none`）。FLOAT64 の `-0` は `0` になる。STRUCT や配列の中の値にも、同じように当てはまる。 -/
def Row.write (r : Row) (ts : List SqlType) : Option Row := Datum.writeFields r ts

mutual
/-- 意味: 書き込んでも値が変わらず、書き込みで失敗しない型。配列も FLOAT64 も含まない型である。 -/
def SqlType.storedAsIs : SqlType → Bool
  | .array _ | .float64 => false
  | .struct fs => SqlType.allStoredAsIs fs
  | _ => true
def SqlType.allStoredAsIs : List (String × SqlType) → Bool
  | [] => true
  | (_, t) :: fs => t.storedAsIs && SqlType.allStoredAsIs fs
end

mutual
/-- 意味: BigQuery にある型であること。`ARRAY` の要素に `ARRAY` を直接置くことはできない（`STRUCT` をはさめば置ける）。

例: `ARRAY<INT64>` と `ARRAY<STRUCT<xs ARRAY<INT64>>>` は在り、`ARRAY<ARRAY<INT64>>` は無い。 -/
def SqlType.exists : SqlType → Bool
  | .array (.array _) => false
  | .array t => t.exists
  | .struct fs => SqlType.allExist fs
  | _ => true
def SqlType.allExist : List (String × SqlType) → Bool
  | [] => true
  | (_, t) :: fs => t.exists && SqlType.allExist fs
end

theorem SqlType.allStoredAsIs_all : ∀ fs : List (String × SqlType),
    SqlType.allStoredAsIs fs = (fs.map (·.2)).all SqlType.storedAsIs
  | [] => rfl
  | (_, t) :: fs => by unfold SqlType.allStoredAsIs; rw [SqlType.allStoredAsIs_all fs]; rfl

mutual
theorem Datum.write_asIs : ∀ (d : Datum) (t : SqlType), t.storedAsIs = true → d.write t = some d
  | .arr xs, t, h => by cases t <;> first | rfl | cases h
  | .struct xs, t, h => by
    cases t <;> try rfl
    rename_i fs
    unfold SqlType.storedAsIs at h
    rw [SqlType.allStoredAsIs_all] at h
    unfold Datum.write
    rw [Datum.writeFields_asIs xs _ h]; rfl
  | .float _, t, h => by
    cases t
    case float64 => cases h
    all_goals rfl
  | .bool _, t, _ | .int _, t, _ | .str _, t, _ | .date _, t, _ | .timestamp _, t, _ | .json _, t, _
  | .numeric _, t, _ | .bignumeric _, t, _ | .bytes _, t, _ | .time _, t, _ | .datetime _, t, _ | .interval .., t, _ | .geography _, t, _ | .range .., t, _ => by
    cases t <;> rfl
theorem Datum.writeFields_asIs : ∀ (xs : List (Option Datum)) (ts : List SqlType), ts.all SqlType.storedAsIs = true →
    Datum.writeFields xs ts = some xs
  | [], _, _ => by unfold Datum.writeFields; rfl
  | none :: xs, [], _ => by unfold Datum.writeFields; rfl
  | some _ :: xs, [], _ => by unfold Datum.writeFields; rfl
  | none :: xs, t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    unfold Datum.writeFields
    rw [Datum.writeFields_asIs xs ts h.2]
    cases t <;> first | rfl | exact absurd h.1 (by simp [SqlType.storedAsIs])
  | some d :: xs, t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    unfold Datum.writeFields
    rw [Datum.write_asIs d t h.1, Datum.writeFields_asIs xs ts h.2]
end

/-- An array without a NULL element is stored as it is, if its elements are. -/
theorem Datum.write_array {t : SqlType} (ht : t.storedAsIs = true) {xs : List (Option Datum)} (h : none ∉ xs) :
    (Datum.arr xs).write (.array t) = some (.arr xs) := by
  have : ∀ xs : List (Option Datum), none ∉ xs → Datum.writeElems xs t = some xs := by
    intro xs
    induction xs with
    | nil => intro _; unfold Datum.writeElems; rfl
    | cons x xs ih =>
      intro h
      simp only [List.mem_cons, not_or] at h
      match x with
      | none => exact absurd rfl h.1
      | some d => unfold Datum.writeElems; rw [Datum.write_asIs d t ht, ih h.2]
  unfold Datum.write
  rw [this xs h]; rfl

/-- Without an array and without a FLOAT64 in the types nothing changes and nothing fails. -/
theorem Row.write_asIs {ts : List SqlType} (h : ts.all SqlType.storedAsIs = true) (r : Row) : r.write ts = some r :=
  Datum.writeFields_asIs r ts h

/-- A FLOAT64 can always be stored. -/
theorem Datum.write_float64 (d : Datum) : ∃ d', d.write .float64 = some d' := by
  cases d <;> exact ⟨_, rfl⟩

/-- **An array of FLOAT64 without a NULL element can be stored.** Its elements may change (-0.0 becomes 0.0). -/
theorem Datum.write_floats {xs : List (Option Datum)} (h : none ∉ xs) : ∃ ys, (Datum.arr xs).write (.array .float64) = some (.arr ys) := by
  have : ∀ xs : List (Option Datum), none ∉ xs → ∃ ys, Datum.writeElems xs .float64 = some ys := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨[], by unfold Datum.writeElems; rfl⟩
    | cons x xs ih =>
      intro h
      simp only [List.mem_cons, not_or] at h
      match x with
      | none => exact absurd rfl h.1
      | some d =>
        obtain ⟨d', hd⟩ := Datum.write_float64 d
        obtain ⟨ys, hy⟩ := ih h.2
        exact ⟨some d' :: ys, by unfold Datum.writeElems; rw [hd, hy]⟩
  obtain ⟨ys, hy⟩ := this xs h
  exact ⟨ys, by unfold Datum.write; rw [hy]; rfl⟩

/-- A first column that is stored as it is keeps its value. -/
theorem Row.write_cons_asIs {v : Value} {t : SqlType} {r r' : Row} {ts : List SqlType} (ht : t.storedAsIs = true) (h : Row.write r ts = some r') :
    Row.write (v :: r) (t :: ts) = some (v :: r') := by
  unfold Row.write at h ⊢
  cases v with
  | none => unfold Datum.writeFields; rw [h]; cases t <;> first | rfl | cases ht
  | some d => unfold Datum.writeFields; rw [Datum.write_asIs d t ht, h]

/-- A first column of type FLOAT64 can be stored, whatever its value is. -/
theorem Row.write_cons_float {v : Value} {r r' : Row} {ts : List SqlType} (h : Row.write r ts = some r') :
    ∃ v', Row.write (v :: r) (.float64 :: ts) = some (v' :: r') := by
  unfold Row.write at h ⊢
  cases v with
  | none => exact ⟨none, by unfold Datum.writeFields; rw [h]; rfl⟩
  | some d =>
    obtain ⟨d', hd⟩ := Datum.write_float64 d
    exact ⟨some d', by unfold Datum.writeFields; rw [hd, h]⟩

/-- **What storing does not change can be read from the rows before it.** `f` is what is read, for example a column. -/
theorem Row.written_map {β : Type} {ts : List SqlType} {f : Row → β} : ∀ {l : List Row},
    (∀ r ∈ l, ∃ r', Row.write r ts = some r' ∧ f r' = f r) → (l.filterMap (·.write ts)).map f = l.map f
  | [], _ => rfl
  | r :: l, h => by
    obtain ⟨r', h1, h2⟩ := h r List.mem_cons_self
    simp only [List.filterMap_cons, List.map_cons, h1, h2, Row.written_map (l := l) (f := f) fun x hx => h x (List.mem_cons_of_mem _ hx)]

mutual
theorem Datum.write_again : ∀ (d d' : Datum) (t : SqlType), d.write t = some d' → d'.write t = some d'
  | .arr xs, d', t, h => by
    cases t <;> try (cases h; rfl)
    rename_i t
    unfold Datum.write at h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold Datum.write
    rw [Datum.writeElems_again xs ys t hy]; rfl
  | .struct xs, d', t, h => by
    cases t <;> try (cases h; rfl)
    rename_i fs
    unfold Datum.write at h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold Datum.write
    rw [Datum.writeFields_again xs ys _ hy]; rfl
  | .float x, d', t, h => by
    cases t
    case float64 => cases h; exact congrArg (fun y => some (Datum.float y)) (plusZero_again x)
    all_goals cases h; rfl
  | .bool _, d', t, h | .int _, d', t, h | .str _, d', t, h | .date _, d', t, h
  | .timestamp _, d', t, h | .json _, d', t, h
  | .numeric _, d', t, h | .bignumeric _, d', t, h | .bytes _, d', t, h | .time _, d', t, h | .datetime _, d', t, h | .interval .., d', t, h | .geography _, d', t, h | .range .., d', t, h => by cases t <;> cases h <;> rfl
theorem Datum.writeElems_again : ∀ (xs ys : List (Option Datum)) (t : SqlType), Datum.writeElems xs t = some ys →
    Datum.writeElems ys t = some ys
  | [], ys, t, h => by unfold Datum.writeElems at h; cases h; unfold Datum.writeElems; rfl
  | none :: _, ys, t, h => by unfold Datum.writeElems at h; cases h
  | some d :: xs, ys, t, h => by
    unfold Datum.writeElems at h
    split at h
    · rename_i d' xs' h1 h2
      cases h
      unfold Datum.writeElems
      rw [Datum.write_again d d' t h1, Datum.writeElems_again xs xs' t h2]
    · cases h
theorem Datum.writeFields_again : ∀ (xs ys : List (Option Datum)) (ts : List SqlType), Datum.writeFields xs ts = some ys →
    Datum.writeFields ys ts = some ys
  | [], ys, ts, h => by unfold Datum.writeFields at h; cases h; unfold Datum.writeFields; rfl
  | none :: xs, ys, [], h => by unfold Datum.writeFields at h; cases h; unfold Datum.writeFields; rfl
  | some _ :: xs, ys, [], h => by unfold Datum.writeFields at h; cases h; unfold Datum.writeFields; rfl
  | none :: xs, ys, t :: ts, h => by
    unfold Datum.writeFields at h
    obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    have := Datum.writeFields_again xs zs ts hz
    cases t <;> simp [Datum.writeFields, SqlType.writtenNull, this, Datum.write, Datum.writeElems]
  | some d :: xs, ys, t :: ts, h => by
    unfold Datum.writeFields at h
    split at h
    · rename_i d' xs' h1 h2
      cases h
      unfold Datum.writeFields
      rw [Datum.write_again d d' t h1, Datum.writeFields_again xs xs' ts h2]
    · cases h
end

/-- **A row that was written once stays as it is**: it has no NULL array, no NULL element and no -0.0.

**書き込まれた行には、NULL の配列も、NULL の要素を持つ配列も、FLOAT64 の `-0` も無い。** もう一度書き込んでも変わらない。 -/
theorem Row.write_again {r r' : Row} {ts : List SqlType} (h : r.write ts = some r') : r'.write ts = some r' :=
  Datum.writeFields_again r r' ts h

mutual
theorem Datum.write_typed : ∀ (d d' : Datum) (t : SqlType), d.HasType t → d.write t = some d' → d'.HasType t
  | .arr xs, d', t, ht, h => by
    cases t <;> try (cases h; exact ht)
    rename_i t
    unfold Datum.write at h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold Datum.HasType at ht ⊢
    obtain ⟨h1, h2⟩ := Datum.writeElems_typed xs ys t ht.2 hy
    exact ⟨h1 ▸ ht.1, h2⟩
  | .struct xs, d', t, ht, h => by
    cases t <;> try (cases h; exact ht)
    rename_i fs
    unfold Datum.write at h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold Datum.HasType at ht ⊢
    exact Datum.writeFields_typed xs ys _ ht hy
  | .bool _, d', t, ht, h | .int _, d', t, ht, h | .float _, d', t, ht, h | .str _, d', t, ht, h | .date _, d', t, ht, h
  | .timestamp _, d', t, ht, h | .json _, d', t, ht, h
  | .numeric _, d', t, ht, h | .bignumeric _, d', t, ht, h | .bytes _, d', t, ht, h | .time _, d', t, ht, h | .datetime _, d', t, ht, h | .interval .., d', t, ht, h | .geography _, d', t, ht, h | .range .., d', t, ht, h => by cases t <;> cases h <;> exact ht
theorem Datum.writeElems_typed : ∀ (xs ys : List (Option Datum)) (t : SqlType), Datum.AllHaveType xs t →
    Datum.writeElems xs t = some ys → ys.length = xs.length ∧ Datum.AllHaveType ys t
  | [], ys, t, _, h => by unfold Datum.writeElems at h; cases h; exact ⟨rfl, trivial⟩
  | none :: _, ys, t, _, h => by unfold Datum.writeElems at h; cases h
  | some d :: xs, ys, t, ht, h => by
    unfold Datum.writeElems at h
    split at h
    · rename_i d' xs' h1 h2
      cases h
      obtain ⟨h3, h4⟩ := Datum.writeElems_typed xs xs' t ht.2 h2
      exact ⟨by simp [h3], Datum.write_typed d d' t ht.1 h1, h4⟩
    · cases h
theorem Datum.writeFields_typed : ∀ (xs ys : List (Option Datum)) (ts : List SqlType), Datum.FieldsHaveType xs ts →
    Datum.writeFields xs ts = some ys → Datum.FieldsHaveType ys ts
  | [], ys, ts, ht, h => by unfold Datum.writeFields at h; cases h; exact ht
  | none :: xs, ys, [], ht, _ => ht.elim
  | some _ :: xs, ys, [], ht, _ => ht.elim
  | none :: xs, ys, t :: ts, ht, h => by
    unfold Datum.writeFields at h
    obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨?_, Datum.writeFields_typed xs zs ts ht.2 hz⟩
    cases t <;> first | trivial | exact ⟨by constructor <;> decide, trivial⟩
  | some d :: xs, ys, t :: ts, ht, h => by
    unfold Datum.writeFields at h
    split at h
    · rename_i d' xs' h1 h2
      cases h
      exact ⟨Datum.write_typed d d' t ht.1 h1, Datum.writeFields_typed xs xs' ts ht.2 h2⟩
    · cases h
end

theorem Row.write_typed {r r' : Row} {ts : List SqlType} (ht : r.Typed ts) (h : r.write ts = some r') : r'.Typed ts :=
  Datum.writeFields_typed r r' ts ht h

/-- **A row a table can hold.** BigQuery stores no NULL array, no array with a NULL element and no FLOAT64 -0.0,
at any depth: such a row is one that writing (`Row.write`) leaves as it is.

意味: 列の型が `ts` のテーブルに入っていることのできる行。どの値も列の型を持ち、NULL の配列も、NULL の要素を持つ配列も、FLOAT64 の `-0` も、
どの深さにも無い（書き込んでも変わらない行である）。 -/
structure Row.Stored (r : Row) (ts : List SqlType) : Prop where
  typed : r.Typed ts
  asIs : r.write ts = some r

instance {r : Row} {ts : List SqlType} : Decidable (r.Stored ts) :=
  decidable_of_iff (r.Typed ts ∧ r.write ts = some r) ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Without an array and a FLOAT64 in the types, the types are all there is to say. -/
theorem Row.stored_asIs {ts : List SqlType} (h : ts.all SqlType.storedAsIs = true) {r : Row} : r.Stored ts ↔ r.Typed ts :=
  ⟨(·.typed), fun ht => ⟨ht, r.write_asIs h⟩⟩

/-- 題名: テーブルに書き込まれた行は、テーブルに入っていることのできる行である -/
theorem Row.Stored.of_write {r r' : Row} {ts : List SqlType} (ht : r.Typed ts) (h : r.write ts = some r') : r'.Stored ts :=
  ⟨r.write_typed ht h, r.write_again h⟩

theorem Datum.writeElems_some : ∀ {xs ys : List (Option Datum)} {t : SqlType}, Datum.writeElems xs t = some ys → none ∉ xs
  | [], _, _, _ => nofun
  | none :: _, _, _, h => by unfold Datum.writeElems at h; cases h
  | some d :: xs, ys, t, h => by
    unfold Datum.writeElems at h
    split at h
    · rename_i h2
      simpa using Datum.writeElems_some h2
    · cases h

theorem Datum.writeFields_at : ∀ {xs ys : List (Option Datum)} {ts : List SqlType} {i : Nat} {t : SqlType} {v : Value},
    Datum.writeFields xs ts = some ys → ts[i]? = some t → xs[i]? = some v →
    ys[i]? = some (match v with | none => t.writtenNull | some d => d.write t) ∧ ∀ d, v = some d → d.write t ≠ none
  | [], _, _, _, _, _, _, _, hv => by simp at hv
  | _ :: _, _, [], _, _, _, _, ht, _ => by simp at ht
  | none :: xs, ys, u :: ts, i, t, v, h, ht, hv => by
    unfold Datum.writeFields at h
    obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ht hv ⊢; subst ht hv; exact ⟨rfl, nofun⟩
    | succ i => exact Datum.writeFields_at (i := i) hz (by simpa using ht) (by simpa using hv)
  | some d :: xs, ys, u :: ts, i, t, v, h, ht, hv => by
    unfold Datum.writeFields at h
    split at h
    · rename_i d' xs' h1 h2
      cases h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ht hv ⊢; subst ht hv
        exact ⟨h1.symm, fun e he => by cases he; simp [h1]⟩
      | succ i => exact Datum.writeFields_at (i := i) h2 (by simpa using ht) (by simpa using hv)
    · cases h

/-- 題名: 入力テーブルの配列の列には、NULL でなく、NULL の要素も無い配列がある

**An array column of a row of a table is an array, and has no NULL element.** For proofs that
read a repeated column of an input table.

変数:
* `i` — 列の位置。例: 2
* `t` — 要素の型。例: INT64 -/
theorem Row.Stored.array {r : Row} {ts : List SqlType} (h : r.Stored ts) {i : Nat} {t : SqlType}
    (ht : ts[i]? = some (.array t)) : ∃ xs, r[i]? = some (some (.arr xs)) ∧ none ∉ xs := by
  obtain ⟨v, hv, hty⟩ := h.typed.get ht
  obtain ⟨h1, h2⟩ := Datum.writeFields_at h.asIs ht hv
  rw [hv] at h1 ⊢
  cases v with
  | none => simp [SqlType.writtenNull] at h1
  | some d =>
    have hd := hty d rfl
    cases d with
    | arr xs =>
      refine ⟨xs, rfl, ?_⟩
      have := h2 _ rfl
      unfold Datum.write at this
      cases hw : Datum.writeElems xs t with
      | none => simp [hw] at this
      | some ys => exact Datum.writeElems_some hw
    | _ => exact hd.elim

end Flowtract.GoogleSql.Core
