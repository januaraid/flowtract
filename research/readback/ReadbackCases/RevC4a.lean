/-! The second independent review of the check of readings: two private definitions of the
same name in two modules. Constructed propositions, not a specification. -/
namespace ReadbackCases.RevC4
private def «h。» (n : Nat) : Prop := 0 < n
def usesA : Prop := ∀ n : Nat, «h。» n
end ReadbackCases.RevC4
