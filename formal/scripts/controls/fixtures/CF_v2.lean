/-! Control fixture: version 2 (conservative extension: new observation `cancelled`). -/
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

def Valid (o : Obs) : Prop := ∃ n, o = .ok n ∧ n > 0

theorem judge_sound (o : Obs) (h : judge o = .good) : Valid o := by
  cases o with
  | ok n =>
    by_cases hn : n > 0
    · exact ⟨n, rfl, hn⟩
    · simp [judge, hn] at h
  | timeout => simp [judge] at h
  | fail => simp [judge] at h
  | cancelled => simp [judge] at h

theorem timeout_unknown : judge .timeout = .unknown := rfl

end Flowtract.CF
