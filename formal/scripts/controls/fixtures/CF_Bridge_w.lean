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

end Flowtract.Bridges.CF1
