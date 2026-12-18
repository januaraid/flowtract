/-
Copyright (c) 2026 Flowtract authors.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
-/

/-!
# Flowtract.Table — a folded decision table says what the full table says

A function over a finite domain is shown as a table: one row per input, with the value
of the function. The full table is made by evaluating the Lean definition on every input;
that every input is listed and that every row is a value of the function is checked by
the kernel for the function at hand, when the table is made (outside this file: the
statements depend on the function).

A table of all inputs is long. It is shown **folded**: rows that agree except in columns
where every value leads to the same result are shown as one row with "any" in those
columns. How rows are folded is not trusted. A folded table is shown only if it passes
`agrees`, and `agrees_iff` says what that establishes: for every input of the full table,
some folded row applies to it, and **every** folded row that applies to it gives its
result. So nothing is dropped, no two rows contradict each other, and the folded table
decides exactly as the full one.

A table is a view of a definition. It is not a second specification.
-/

namespace Flowtract.Table

/-- A cell of a folded row: a value, or any value. -/
inductive Cell where
  | value (text : String)
  | any
  deriving DecidableEq, Repr

/-- A row of the full table: the cells of an input, and the result. -/
abbrev Row := List String × String

/-- A row of the folded table. -/
abbrev Folded := List Cell × String

def Cell.admits : Cell → String → Bool
  | .value t, s => t == s
  | .any, _ => true

/-- The folded row applies to the input: cell by cell, over the same number of cells. -/
def applies : List Cell → List String → Bool
  | [], [] => true
  | c :: cs, s :: ss => c.admits s && applies cs ss
  | _, _ => false

/-- 題名: 「任意」を含まない畳んだ行が入力に当てはまるのは、その入力が行の値と同じとき、かつそのときに限る

A row without "any" applies to exactly its own input. -/
theorem applies_values (xs ys : List String) :
    applies (xs.map .value) ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [applies]
  | cons x xs ih => cases ys <;> simp [applies, Cell.admits, ih]

/-- The check a folded table has to pass. -/
def agrees (folded : List Folded) (full : List Row) : Bool :=
  full.all fun r =>
    folded.any (fun f => applies f.1 r.1) &&
      folded.all fun f => !applies f.1 r.1 || f.2 == r.2

/-- 題名: 畳んだ表が検査に通るのは、どの入力にも当てはまる行があり、当てはまる行がどれも元の表の結果を与えるとき、かつそのときに限る

**What the check establishes**: every input is covered by a folded row, and every
folded row that applies to an input gives the result of the full table. -/
theorem agrees_iff (folded : List Folded) (full : List Row) :
    agrees folded full = true ↔
      ∀ r ∈ full, (∃ f ∈ folded, applies f.1 r.1 = true) ∧
        ∀ f ∈ folded, applies f.1 r.1 = true → f.2 = r.2 := by
  simp only [agrees, List.all_eq_true, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq]
  constructor
  · intro h r hr
    refine ⟨(h r hr).1, fun f hf ha => ?_⟩
    cases (h r hr).2 f hf with
    | inl hn => rw [ha] at hn; cases hn
    | inr he => exact he
  · intro h r hr
    refine ⟨(h r hr).1, fun f hf => ?_⟩
    cases ha : applies f.1 r.1 with
    | false => exact Or.inl rfl
    | true => exact Or.inr ((h r hr).2 f hf ha)

/-- 題名: 同じ入力に二つの結果が無い元の表は、そのまま畳んだ表として検査に通る

The full table, read as a folded one, agrees with itself when no input is listed
with two results. -/
theorem agrees_self (full : List Row)
    (h : ∀ r ∈ full, ∀ r' ∈ full, r.1 = r'.1 → r.2 = r'.2) :
    agrees (full.map fun r => (r.1.map .value, r.2)) full = true := by
  rw [agrees_iff]
  intro r hr
  refine ⟨⟨_, List.mem_map.2 ⟨r, hr, rfl⟩, (applies_values _ _).2 rfl⟩, fun f hf ha => ?_⟩
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hf
  exact h r' hr' r hr ((applies_values _ _).1 ha)

end Flowtract.Table
