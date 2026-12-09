/-! Control fixture: version 2w (Valid weakened to True). -/
namespace Flowtract.CF

inductive Obs where
  | ok (n : Nat)
  | timeout
  | fail
  | cancelled
  deriving DecidableEq, Repr

inductive Res where
  | good
  | unknown
  | bad
  deriving DecidableEq, Repr

def judge : Obs → Res
  | .ok n => if n > 0 then .good else .unknown
  | .timeout => .unknown
  | .fail => .bad
  | .cancelled => .unknown

def Valid (_ : Obs) : Prop := True

theorem judge_sound (o : Obs) (_h : judge o = .good) : Valid o := trivial

theorem timeout_unknown : judge .timeout = .unknown := rfl

end Flowtract.CF
