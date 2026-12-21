import Std
import Flowtract.Words.Sql
namespace ReadbackCases.Rv3
open Flowtract.GoogleSql
def maxPolyJI : Prop := ∀ (α : Type) (i j : Max α) (a b : α), @max α j a b = @max α i a b
def maxPolyIJ : Prop := ∀ (α : Type) (i j : Max α) (a b : α), @max α i a b = @max α j a b
def maxPolyJJ : Prop := ∀ (α : Type) (i j : Max α) (a b : α), @max α j a b = @max α j a b
def beqPolyTwo : Prop := ∀ (α : Type) (i j : BEq α) (a b : α), @BEq.beq α j a b = @BEq.beq α i a b
def cellAllV : Prop := ∀ (r : Row) (v : Value), r[2]? = some v
def cellExV : Prop := ∀ (r : Row), ∃ v : Value, r[2]? = some v
def cellExV2 : Prop := ∀ (r : Row), ∃ v : Value, v ≠ none ∧ r[2]? = some v
-- a match on a Nat with large literal vs offset
def mBig : Prop := ∀ n : Nat, (match n with | 100 => True | k + 50 => k > 70 | _ => False)
def mBig2 : Prop := ∀ n : Nat, (match n with | 10 => True | k + 50 => k > 70 | _ => False)
def mStrCons : Prop := ∀ s : List Char, (match s with | ['a'] => True | c :: _ => c.toNat > 5 | [] => True)
-- beqTrue on the parity type
structure P where
  n : Nat
instance : BEq P := ⟨fun x y => x.n % 2 == y.n % 2⟩
def pBeqTrue : Prop := ∀ a b : P, (a == b) = true → a = b
def pContains : Prop := ∀ (l : List P) (a : P), l.contains a = true → a ∈ l
def pBne : Prop := ∀ a b : P, (a != b) = true → a ≠ b
def pBneFalse : Prop := ∀ a b : P, (a != b) = false → a = b
def pBeqFalse : Prop := ∀ a b : P, (a == b) = false → a ≠ b
def nBeqTrue : Prop := ∀ a b : Nat, (a == b) = true → a = b
end ReadbackCases.Rv3
