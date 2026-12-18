/-! The second independent review of the check of readings: parts in Lean's notation whose
text could hide a type (numerals, the range of ∃, the types of `fun` and `let`, structures).
Constructed propositions, not a specification. -/
namespace ReadbackCases.RevC3
def «g。» (p : Prop) : Prop := p
structure V where v : Int
structure U where v : Nat
-- truth values differ, texts may agree
def subN : Prop := «g。» ((5 : Nat) - 8 = 0)
def subI : Prop := «g。» ((5 : Int) - 8 = 0)
def exN : Prop := «g。» (∃ x : Nat, x + 1 = 0)
def exI : Prop := «g。» (∃ x : Int, x + 1 = 0)
def funN : Prop := «g。» ((fun x : Nat => x - 1) 0 = 0)
def funI : Prop := «g。» ((fun x : Int => x - 1) 0 = 0)
def letNat : Prop := «g。» (let k : Nat := 0; k - 1 = k)
def letInt : Prop := «g。» (let k : Int := 0; k - 1 = k)
def bndN : Prop := ∀ n : Nat, «g。» (n - n = 0 ∧ (2:Nat) - 3 = 0)
def bndI : Prop := ∀ n : Nat, «g。» (n - n = 0 ∧ (2:Int) - 3 = 0)
def strV : Prop := «g。» (({ v := 0 } : V) = { v := 0 })
def strU : Prop := «g。» (({ v := 0 } : U) = { v := 0 })
end ReadbackCases.RevC3
