import Std
namespace ReadbackCases.Rv4
def divInline : Prop := ∀ a b : Int, @HDiv.hDiv Int Int Int (@instHDiv Int ⟨Int.tdiv⟩) a b ≥ 0
def modInline : Prop := ∀ a b : Int, @HMod.hMod Int Int Int (@instHMod Int ⟨Int.tmod⟩) a b ≥ 0
section
local instance (priority := high) localDiv : Div Int := ⟨Int.tdiv⟩
def divLocalAttr : Prop := ∀ a b : Int, a / b ≥ 0
end
instance (priority := high) globalMod : Mod Int := ⟨Int.tmod⟩
def modGlobal : Prop := ∀ a b : Int, a % b ≥ 0
instance (priority := high) globalBEq : BEq Nat := ⟨fun x y => x % 2 == y % 2⟩
def beqGlobal : Prop := ∀ a b : Nat, (a == b) = (b == a)
def countGlobal : Prop := ∀ (l : List Nat) (a : Nat), l.count a ≤ 1
instance (priority := high) globalLT : LT Nat := ⟨fun x y => y < x⟩
def ltGlobal : Prop := ∀ a b : Nat, a < b → a ≠ b
end ReadbackCases.Rv4
