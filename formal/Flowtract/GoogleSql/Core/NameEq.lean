/-!
# Flowtract.GoogleSql.Core.NameEq — equality of names, cheap for the kernel

A certificate asks the kernel whether the names of a pipeline are distinct and which table a name means. The kernel compares two
strings byte by byte, anew for every pair; names of one project share a long beginning, so 150 tables took 11 seconds and
3 gigabytes. `nameCode` writes a name as one number. The kernel computes it once per name and compares numbers directly.

`nameEq` decides the same proposition as Lean's own instance; compiled code uses Lean's own (`nameEq_run`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 名前のバイト列を、1 つの数として読んだもの。違う名前の数は違う。 -/
def nameCode (s : String) : Nat := s.toByteArray.data.toList.foldl (fun a b => a * 256 + b.toNat) 1

theorem code_snoc (l : List UInt8) (b : UInt8) (k : Nat) :
    (l ++ [b]).foldl (fun a b => a * 256 + b.toNat) k = l.foldl (fun a b => a * 256 + b.toNat) k * 256 + b.toNat := by
  simp [List.foldl_append]

theorem code_pos : ∀ (l : List UInt8) (k : Nat), 0 < k → 0 < l.foldl (fun a b => a * 256 + b.toNat) k
  | [], _, h => h
  | b :: l, k, h => code_pos l (k * 256 + b.toNat) (by omega)

/-- With the same start, the number determines the bytes; read from the end. -/
theorem code_inj : ∀ (l m : List UInt8), l.foldl (fun a b => a * 256 + b.toNat) 1 = m.foldl (fun a b => a * 256 + b.toNat) 1 → l.reverse = m.reverse := by
  have key : ∀ (l m : List UInt8), l.reverse.foldl (fun a b => a * 256 + b.toNat) 1 = m.reverse.foldl (fun a b => a * 256 + b.toNat) 1 → l = m := by
    intro l
    induction l with
    | nil =>
      intro m h
      cases m with
      | nil => rfl
      | cons b m =>
        rw [List.reverse_cons, code_snoc] at h
        have := code_pos m.reverse 1 (by decide)
        simp only [List.reverse_nil, List.foldl_nil] at h
        omega
    | cons a l ih =>
      intro m h
      cases m with
      | nil =>
        rw [List.reverse_cons, code_snoc] at h
        have := code_pos l.reverse 1 (by decide)
        simp only [List.reverse_nil, List.foldl_nil] at h
        omega
      | cons b m =>
        rw [List.reverse_cons, List.reverse_cons, code_snoc, code_snoc] at h
        have ha := a.toNat_lt
        have hb := b.toNat_lt
        rw [ih m (by omega), UInt8.toNat_inj.1 (show a.toNat = b.toNat by omega)]
  intro l m h
  exact key _ _ (by simpa using h)

theorem nameCode_inj {a b : String} (h : nameCode a = nameCode b) : a = b := by
  have h := List.reverse_inj.1 (code_inj _ _ h)
  exact String.toByteArray_inj.1 (ByteArray.ext (Array.toList_inj.1 h))

/-- 意味: 2 つの名前が同じかどうかの判定。名前の数を比べる。 -/
def nameEq (a b : String) : Decidable (a = b) :=
  if h : Nat.beq (nameCode a) (nameCode b) = true then .isTrue (nameCode_inj (Nat.eq_of_beq_eq_true h))
  else .isFalse fun e => h (e ▸ Nat.beq_refl _)

/-- 題名: 名前を数で比べる判定は、文字列を比べる判定と同じである -/
@[csimp] theorem nameEq_run : @nameEq = @instDecidableEqString := by funext a b; exact Subsingleton.elim _ _

/-- Both decisions give the same truth value. -/
theorem decide_nameEq (a b : String) : @decide (a = b) (nameEq a b) = decide (a = b) :=
  congrArg (fun i => @decide (a = b) i) (Subsingleton.elim _ _)

end Flowtract.GoogleSql.Core
