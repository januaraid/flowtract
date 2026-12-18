/-! The second independent review of the check of readings: parts in Lean's notation that
could hide something (numeral types, implicit arguments, coercions, universe levels, names).
Constructed propositions, not a specification. -/
def xg : Nat := 3
namespace ReadbackCases.RevC2
def «g。» (p : Prop) : Prop := p
def «f。» (n : Nat) : Prop := n = n
structure W where v : Nat
@[coe] def W.of (n : Nat) : W := ⟨n⟩
@[coe] def W.of2 (n : Nat) : W := ⟨n + 1⟩
-- numeral types
def numNat : Prop := «g。» ((0 : Nat) = 0)
def numInt : Prop := «g。» ((0 : Int) = 0)
-- implicit arguments
def nilNat : Prop := «g。» (([] : List Nat) = [])
def nilInt : Prop := «g。» (([] : List Int) = [])
-- coercion functions
def coeA : Prop := ∀ n : Nat, «g。» (W.of n = W.mk 0)
def coeB : Prop := ∀ n : Nat, «g。» (W.of2 n = W.mk 0)
-- coercion target types
def castInt : Prop := ∀ n : Nat, «g。» ((n : Int) = 0)
def castW : Prop := ∀ n : Nat, «g。» (W.of n = W.of 0)
-- universe levels
def univ1 : Prop := «g。» (Nonempty PUnit.{1})
def univ2 : Prop := «g。» (Nonempty PUnit.{2})
-- a bound variable with the name of a global constant
def shadowG : Prop := ∀ xg : Nat, «f。» (xg + _root_.xg)
def shadowB : Prop := ∀ xg : Nat, «f。» (xg + xg)
-- two bound variables of the same name
def twoSame : Prop := ∀ a : Nat, ∀ a : Nat, «f。» a
def twoSameOuter : Prop := ∀ a : Nat, ∀ _b : Nat, «f。» a
end ReadbackCases.RevC2
