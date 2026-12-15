/-! A private constant: its name is the same as the one of `ReadbackCases.PrivB`. -/
namespace ReadbackCases.Priv
private def hidden (n : Nat) : Prop := 0 < n
def usesA : Prop := ∀ n, hidden n
end ReadbackCases.Priv
