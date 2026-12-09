/-! Control fixture: UNFAITHFUL frozen copy of version 1 under `Flowtract.V06` (only the changed
constants; the unchanged `Res` is referenced, not copied). -/
namespace Flowtract.V06.CF

open Flowtract.CF (Res)

inductive Obs where
  | ok (n : Nat)
  | timeout
  | fail
  deriving DecidableEq, Repr

def judge : Obs → Res
  | .ok n => if n > 0 then .good else .unknown
  | .timeout => .unknown
  | .fail => .unknown

def Valid (o : Obs) : Prop := ∃ n, o = .ok n ∧ n > 0

theorem judge_sound (o : Obs) (h : judge o = .good) : Valid o := by
  cases o with
  | ok n =>
    by_cases hn : n > 0
    · exact ⟨n, rfl, hn⟩
    · simp [judge, hn] at h
  | timeout => simp [judge] at h
  | fail => simp [judge] at h

theorem timeout_unknown : judge .timeout = .unknown := rfl

end Flowtract.V06.CF
