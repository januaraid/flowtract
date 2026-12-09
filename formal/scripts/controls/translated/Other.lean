import Flowtract.Verdict

/-! Control fixture (scratch only): a second translation artifact. -/
namespace Translated.Other

def answer : Nat := 42

/-- Helper used by `Translated.Classify.implKernel` (translation closure spans two modules). -/
def kc : Flowtract.Observation → Bool
  | .proof sm ok _ _ _ => sm && ok
  | _ => false

end Translated.Other
