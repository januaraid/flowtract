import Flowtract.GoogleSql.Core.Stored

/-!
# Flowtract.GoogleSql.Core.Signed — a value with or without the signs of its zeros

BigQuery writes a FLOAT64 -0.0 as `-0` or as `0` in TO_JSON_STRING, depending on the way the argument was computed (observed: `-0` for constant expressions and variables, `0` for
values of rows). So the text is no function of the argument. The reader gives the call an argument that may have lost its signs (`Tree.Signed`), and the text stays a function.

`Datum.unsigned` leaves everything else as it is, also NULL arrays and NULL elements: it is not what a statement does to a value it stores (`Datum.write`).
-/

namespace Flowtract.GoogleSql.Core

mutual
/-- 意味: 型が FLOAT64 か、要素やフィールドの中に FLOAT64 を含む型であること。 -/
def SqlType.holdsFloat : SqlType → Bool
  | .float64 => true
  | .array t => t.holdsFloat
  | .struct fs => SqlType.anyHoldsFloat fs
  | _ => false
/-- 意味: フィールドのどれかの型が、FLOAT64 を含むこと。 -/
def SqlType.anyHoldsFloat : List (String × SqlType) → Bool
  | [] => false
  | (_, t) :: fs => t.holdsFloat || SqlType.anyHoldsFloat fs
end

mutual
/-- 意味: 値の中の FLOAT64 の `-0` を、配列の要素と STRUCT のフィールドの中のものも含めて、どれも `0` にした値。ほかは変わらない。 -/
def Datum.unsigned : Datum → Datum
  | .float x => .float (plusZero x)
  | .arr xs => .arr (Datum.allUnsigned xs)
  | .struct xs => .struct (Datum.allUnsigned xs)
  | d => d
/-- 意味: 並びのどの値も `unsigned` にしたもの。NULL は NULL のまま。 -/
def Datum.allUnsigned : List (Option Datum) → List (Option Datum)
  | [] => []
  | none :: xs => none :: Datum.allUnsigned xs
  | some d :: xs => some d.unsigned :: Datum.allUnsigned xs
end

/-- 意味: 値の中の FLOAT64 の `-0` を、どれも `0` にした値。NULL は NULL のまま。 -/
def Value.unsigned (v : Value) : Value := v.map Datum.unsigned

/-- FLOAT64 -0.0. -/
def minusZero : Float.Model := (Float.Model.ofInt 0).neg

theorem Datum.allUnsigned_length : ∀ xs : List (Option Datum), (Datum.allUnsigned xs).length = xs.length
  | [] => rfl
  | none :: xs | some _ :: xs => congrArg (· + 1) (Datum.allUnsigned_length xs)

mutual
theorem Datum.unsigned_typed : ∀ (d : Datum) (t : SqlType), d.HasType t → d.unsigned.HasType t
  | .arr xs, t, h => by
    cases t <;> try (exact h.elim)
    exact ⟨by rw [Datum.allUnsigned_length]; exact h.1, Datum.allUnsigned_typed xs _ h.2⟩
  | .struct xs, t, h => by
    cases t <;> try (exact h.elim)
    exact Datum.allUnsigned_fields xs _ h
  | .float x, t, h => by cases t <;> first | trivial | exact h.elim
  | .bool _, _, h | .int _, _, h | .str _, _, h | .date _, _, h | .timestamp _, _, h | .json _, _, h | .numeric _, _, h | .bignumeric _, _, h
  | .bytes _, _, h | .time _, _, h | .datetime _, _, h | .interval .., _, h | .geography _, _, h | .range .., _, h => h
theorem Datum.allUnsigned_typed : ∀ (xs : List (Option Datum)) (t : SqlType), Datum.AllHaveType xs t → Datum.AllHaveType (Datum.allUnsigned xs) t
  | [], _, _ => trivial
  | none :: xs, t, h => ⟨trivial, Datum.allUnsigned_typed xs t h.2⟩
  | some d :: xs, t, h => ⟨Datum.unsigned_typed d t h.1, Datum.allUnsigned_typed xs t h.2⟩
theorem Datum.allUnsigned_fields : ∀ (xs : List (Option Datum)) (ts : List SqlType), Datum.FieldsHaveType xs ts →
    Datum.FieldsHaveType (Datum.allUnsigned xs) ts
  | [], _, h => h
  | none :: _, [], h | some _ :: _, [], h => h.elim
  | none :: xs, _ :: ts, h => ⟨trivial, Datum.allUnsigned_fields xs ts h.2⟩
  | some d :: xs, t :: ts, h => ⟨Datum.unsigned_typed d t h.1, Datum.allUnsigned_fields xs ts h.2⟩
end

mutual
/-- A value of a type without FLOAT64 has no sign to lose. -/
theorem Datum.unsigned_none : ∀ (d : Datum) (t : SqlType), d.HasType t → t.holdsFloat = false → d.unsigned = d
  | .arr xs, t, h, ht => by
    cases t <;> try (exact h.elim)
    exact congrArg Datum.arr (Datum.allUnsigned_none xs _ h.2 ht)
  | .struct xs, t, h, ht => by
    cases t <;> try (exact h.elim)
    exact congrArg Datum.struct (Datum.allUnsigned_fieldsNone xs _ h ht)
  | .float x, t, h, ht => by cases t <;> first | exact h.elim | cases ht
  | .bool _, _, _, _ | .int _, _, _, _ | .str _, _, _, _ | .date _, _, _, _ | .timestamp _, _, _, _ | .json _, _, _, _ | .numeric _, _, _, _ | .bignumeric _, _, _, _
  | .bytes _, _, _, _ | .time _, _, _, _ | .datetime _, _, _, _ | .interval .., _, _, _ | .geography _, _, _, _ | .range .., _, _, _ => rfl
theorem Datum.allUnsigned_none : ∀ (xs : List (Option Datum)) (t : SqlType), Datum.AllHaveType xs t → t.holdsFloat = false → Datum.allUnsigned xs = xs
  | [], _, _, _ => rfl
  | none :: xs, t, h, ht => congrArg (none :: ·) (Datum.allUnsigned_none xs t h.2 ht)
  | some d :: xs, t, h, ht => by
    show some d.unsigned :: Datum.allUnsigned xs = _
    rw [Datum.unsigned_none d t h.1 ht, Datum.allUnsigned_none xs t h.2 ht]
theorem Datum.allUnsigned_fieldsNone : ∀ (xs : List (Option Datum)) (fs : List (String × SqlType)), Datum.FieldsHaveType xs (fs.map (·.2)) →
    SqlType.anyHoldsFloat fs = false → Datum.allUnsigned xs = xs
  | [], _, _, _ => rfl
  | none :: _, [], h, _ | some _ :: _, [], h, _ => h.elim
  | none :: xs, (_, t) :: fs, h, ht => by
    unfold SqlType.anyHoldsFloat at ht
    exact congrArg (none :: ·) (Datum.allUnsigned_fieldsNone xs fs h.2 (Bool.or_eq_false_iff.1 ht).2)
  | some d :: xs, (_, t) :: fs, h, ht => by
    unfold SqlType.anyHoldsFloat at ht
    have ht := Bool.or_eq_false_iff.1 ht
    show some d.unsigned :: Datum.allUnsigned xs = _
    rw [Datum.unsigned_none d t h.1 ht.1, Datum.allUnsigned_fieldsNone xs fs h.2 ht.2]
end

end Flowtract.GoogleSql.Core
