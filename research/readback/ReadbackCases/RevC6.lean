/-! The third independent review of the check of readings: two different constants whose names
`Name.toString` writes alike (`a.«b✝»` and `«a.b✝»` both print as `a.b✝`). The copy that the
check compares writes every component of a name, so the two are different constants there.
Constructed propositions, not a specification. -/
namespace ReadbackCases.RevC6
def a.«b✝» : Nat := 0
def «a.b✝» : Nat := 1
def pA : Prop := a.«b✝» = 0
def pB : Prop := «a.b✝» = 0
def qA : Prop := ∀ n : Nat, n + a.«b✝» = n
def qB : Prop := ∀ n : Nat, n + «a.b✝» = n
end ReadbackCases.RevC6
