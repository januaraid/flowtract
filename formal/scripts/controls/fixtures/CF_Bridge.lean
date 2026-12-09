/-! Control fixture: embedding, injectivity, agreement and bridge theorems for v1 → v2. -/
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

theorem agree_Valid : ∀ o : Flowtract.V06.CF.Obs, Flowtract.V06.CF.Valid o ↔ Flowtract.CF.Valid (embedObs o) := by
  intro o
  cases o <;> simp [Flowtract.V06.CF.Valid, Flowtract.CF.Valid, embedObs]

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
  intro o h
  exact (agree_Valid o).1 (Flowtract.V06.CF.judge_sound o ((agree_judge o).trans h))

theorem transfer_timeout : Flowtract.CF.judge (embedObs Flowtract.V06.CF.Obs.timeout) = .unknown := rfl

/-! A second, also injective, embedding that identifies the old `timeout` with the new
`cancelled`. Every proof below holds on its own; combined with records using `embedObs` the
identification of the old fragment is inconsistent (rejected, F0-RV-09). -/

def embedObs2 : Flowtract.V06.CF.Obs → Flowtract.CF.Obs
  | .ok n => .ok n
  | .timeout => .cancelled
  | .fail => .fail

theorem embedObs2_inj : ∀ a b : Flowtract.V06.CF.Obs, embedObs2 a = embedObs2 b → a = b := by
  intro a b h
  cases a <;> cases b <;> simp_all [embedObs2]

theorem agree_judge2 : ∀ o : Flowtract.V06.CF.Obs, Flowtract.V06.CF.judge o = Flowtract.CF.judge (embedObs2 o) := by
  intro o
  cases o <;> rfl

theorem agree_Valid2 : ∀ o : Flowtract.V06.CF.Obs, Flowtract.V06.CF.Valid o ↔ Flowtract.CF.Valid (embedObs2 o) := by
  intro o
  cases o <;> simp [Flowtract.V06.CF.Valid, Flowtract.CF.Valid, embedObs2]

theorem transfer2_judge_sound :
    ∀ o : Flowtract.V06.CF.Obs, Flowtract.CF.judge (embedObs2 o) = .good → Flowtract.CF.Valid (embedObs2 o) := by
  intro o h
  exact (agree_Valid2 o).1 (Flowtract.V06.CF.judge_sound o ((agree_judge2 o).trans h))

/-- A transfer statement over the frozen definitions (wrong: it says nothing about the new ones). -/
theorem transfer_wrong :
    ∀ o : Flowtract.V06.CF.Obs, Flowtract.V06.CF.judge o = .good → Flowtract.V06.CF.Valid o :=
  Flowtract.V06.CF.judge_sound

end Flowtract.Bridges.CF1
