/-! A private constant: its name is the same as the one of `ReadbackCases.PrivA`. -/
namespace ReadbackCases.Priv
private def hidden (n : Nat) : Prop := 0 ≤ n
def usesB : Prop := ∀ n, hidden n
end ReadbackCases.Priv
