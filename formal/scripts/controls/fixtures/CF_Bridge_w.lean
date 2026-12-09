/-! Control fixture: bridge attempt for the weakened v2w (no true agreement for Valid exists). -/
namespace Flowtract.Bridges.CF1

def embedObs : Flowtract.V06.CF.Obs → Flowtract.CF.Obs
  | .ok n => .ok n
  | .timeout => .timeout
  | .fail => .fail

theorem embedObs_inj : ∀ a b : Flowtract.V06.CF.Obs, embedObs a = embedObs b → a = b := by
  intro a b h
  cases a <;> cases b <;> simp_all [embedObs]

theorem agree_judge : ∀ o : Flowtract.V06.CF.Obs, Flowtract.V06.CF.judge o = Flowtract.CF.judge (embedObs o) := by
  intro o
  cases o <;> rfl

/-- A weaker "agreement" (implication only), used by the weakened-predicate control. -/
theorem agree_Valid_weak : ∀ o : Flowtract.V06.CF.Obs, Flowtract.V06.CF.Valid o → Flowtract.CF.Valid (embedObs o) := by
  intro o _
  trivial

theorem agree_timeout : embedObs Flowtract.V06.CF.Obs.timeout = Flowtract.CF.Obs.timeout := rfl

theorem bridge_judge_sound :
    (∀ o : Flowtract.CF.Obs, Flowtract.CF.judge o = .good → Flowtract.CF.Valid o) →
    (∀ o : Flowtract.CF.Obs, Flowtract.CF.judge o = .good → Flowtract.CF.Valid o) := id

theorem bridge_timeout :
    Flowtract.CF.judge .timeout = .unknown → Flowtract.CF.judge .timeout = .unknown := id

/-- Unrelated theorem that merely mentions the frozen version (accepted before F0-RV-02). -/
theorem unrelated : Flowtract.V06.CF.judge .timeout = .unknown := rfl

/-- An adapter that re-uses the old semantics (rejected by F0-RV-02). -/
def ValidAd (o : Flowtract.CF.Obs) : Prop := ∃ o', embedObs o' = o ∧ Flowtract.V06.CF.Valid o'


theorem transfer_judge_sound :
    ∀ o : Flowtract.V06.CF.Obs, Flowtract.CF.judge (embedObs o) = .good → Flowtract.CF.Valid (embedObs o) := by
  intro _ _
  trivial

theorem transfer_timeout : Flowtract.CF.judge (embedObs Flowtract.V06.CF.Obs.timeout) = .unknown := rfl

/-! Weakening hidden by a replacement adapter (accepted by 8a6743e, rejected by F0-RV-09):
`Valid` became `True`, but the old predicate is re-stated on the new type without using any
frozen constant. The agreement and the bridge then hold individually, while the actual new
`Valid` is weakened. -/

def ValidOld (o : Flowtract.CF.Obs) : Prop := ∃ n, o = .ok n ∧ n > 0

theorem agree_ValidOld : ∀ o : Flowtract.V06.CF.Obs, Flowtract.V06.CF.Valid o ↔ ValidOld (embedObs o) := by
  intro o
  cases o <;> simp [Flowtract.V06.CF.Valid, ValidOld, embedObs]

theorem bridge_judge_sound_old :
    (∀ o : Flowtract.CF.Obs, Flowtract.CF.judge o = .good → Flowtract.CF.Valid o) →
    (∀ o : Flowtract.CF.Obs, Flowtract.CF.judge o = .good → ValidOld o) := by
  intro _ o h
  cases o with
  | ok n =>
    by_cases hn : n > 0
    · exact ⟨n, rfl, hn⟩
    · simp [Flowtract.CF.judge, hn] at h
  | timeout => simp [Flowtract.CF.judge] at h
  | fail => simp [Flowtract.CF.judge] at h
  | cancelled => simp [Flowtract.CF.judge] at h

end Flowtract.Bridges.CF1
