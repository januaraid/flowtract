/-! The second independent review of the check of readings: the other private definition, and
a variable of the text with the name of a variable inside a part. Constructed propositions. -/
namespace ReadbackCases.RevC4
private def «h。» (n : Nat) : Prop := 0 ≤ n
def usesB : Prop := ∀ n : Nat, «h。» n
def «g。» (p : Prop) : Prop := p
-- the variable of the text and a variable inside the part have the same name
def captA : Prop := ∀ x : Nat, «g。» (∃ y : Nat, y = x)
def captB : Prop := ∀ x : Nat, «g。» (∃ y : Nat, y = y)
end ReadbackCases.RevC4
