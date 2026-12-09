import Flowtract.Obligations
import Translated.Other

/-! Control fixture (scratch only): stand-in for a translation artifact (Aeneas output). -/
namespace Translated.Classify

open Flowtract

def implClassify : Observation → Verdict
  | .toolFailure => .error
  | .unsupported => .unsupported
  | .timeout => .unknown
  | .exhausted => .unknown
  | .counterexample v => if v then .refuted else .error
  | .proof sm ok w aS uS =>
    if sm = false then .error
    else if ok = false then .error
    else if aS = .contradictory ∨ uS = .contradictory then .invalidAssumptions
    else if w = true then (if aS = .witnessed then .proved else .unknown)
    else if aS = .witnessed ∧ uS = .witnessed then .conditional
    else .unknown

theorem implClassify_ok : Flowtract.Obligations.Stmt.VERDICT_001 implClassify := by
  intro o
  cases o <;> rfl

/-- An "implementation" that is the reference itself (rejected). -/
def implBad : Observation → Verdict := classify

theorem implBad_ok : Flowtract.Obligations.Stmt.VERDICT_001 implBad := fun _ => rfl

theorem unrelatedProof : True := trivial

theorem otherStmt : Flowtract.Obligations.Stmt.VERDICT_004 kernelChecked := fun _ => rfl

def implKernel (o : Observation) : Bool := Translated.Other.kc o

theorem implKernel_ok : Flowtract.Obligations.Stmt.VERDICT_004 implKernel := by
  intro o
  cases o <;> rfl

end Translated.Classify
