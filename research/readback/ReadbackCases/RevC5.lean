/-! The second independent review of the check of readings: the variables of a branch of a
case distinction. Constructed propositions, not a specification. -/
namespace ReadbackCases.RevC5
def «f。» (n : Nat) : Prop := n = n
def isPos : Nat → Prop
  | 0 => False
  | k + 1 => «f。» k
def mt : Prop := ∀ n : Nat, (match n with | 0 => True | k + 1 => «f。» k)
def mt2 : Prop := ∀ n m : Nat, (match n with | 0 => True | n + 1 => «f。» (n + m))
end ReadbackCases.RevC5
