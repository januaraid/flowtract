import Std
namespace ReadbackCases.Rv5
def modInline2 : Prop := ∀ a : Int, @HMod.hMod Int Int Int (@instHMod Int ⟨Int.tmod⟩) a 2 ≥ 0
def modStd2 : Prop := ∀ a : Int, a % 2 ≥ 0
def ltInline : Prop := ∀ a b : Nat, @LT.lt Nat ⟨fun x y => y < x⟩ a b → a > b
def addInline : Prop := ∀ a b : Nat, @HAdd.hAdd Nat Nat Nat (@instHAdd Nat ⟨Nat.mul⟩) a b = a + b
def leInline : Prop := ∀ a b : Int, @LE.le Int ⟨fun x y => y ≤ x⟩ a b → a ≥ b
def mulInline : Prop := ∀ a : Nat, @HMul.hMul Nat Nat Nat (@instHMul Nat ⟨Nat.add⟩) a 2 = a * 2
abbrev myMod : Mod Int := ⟨Int.tmod⟩
def modAbbrev : Prop := ∀ a : Int, @HMod.hMod Int Int Int (@instHMod Int myMod) a 2 ≥ 0
end ReadbackCases.Rv5
