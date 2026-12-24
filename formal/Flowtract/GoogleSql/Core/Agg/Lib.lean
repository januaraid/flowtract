import Flowtract.GoogleSql.Core.Agg.Open

/-!
# Flowtract.GoogleSql.Core.Agg.Lib — the aggregate functions of the official documentation

`AggLib` names them; `AggLib.entry` gives each its definition (`Core.Agg.Exact`, `Core.Agg.Open`) and `AggLib.ok` the proof
that it is what the rest of the model needs. A function is added here with one constructor, one line in each definition
below and its entry. The functions the rest of the model speaks about (`COUNT`, `SUM` of INT64, `MIN`, …) are constructors
of `Core.AggFn`.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 集約関数の一覧。`exact` の付くものと並べ替え・連結の関数は値を定めてあり、`open` の付くものは、文書から分かることだけを定めてある。 -/
inductive AggLib where
  | countIf
  | exactSum (t : SqlType)
  | exactAvg (t : SqlType)
  | bits (o : BitOp)
  | extreme (max : Bool) (t : SqlType)
  | concat
  | join (bytes : Bool)
  | openSum
  | openAvg
  | openAvgInterval
  | stat (s : Stat)
  | pairStat (s : PairStat)
  | approxCount
  | approxQuantiles (t : SqlType)
  | approxTopCount (t : SqlType)
  | approxTopSum (t w : SqlType)
  | sketch (s : Sketch)
  deriving DecidableEq

def AggLib.entry : AggLib → AggEntry
  | .countIf => countIfEntry
  | .exactSum t => sumEntry t
  | .exactAvg t => avgEntry t
  | .bits o => bitEntry o
  | .extreme m t => extremeEntry m t
  | .concat => concatEntry
  | .join b => joinEntry b
  | .openSum => sumFloat.entry
  | .openAvg => avgFloat.entry
  | .openAvgInterval => avgInterval.entry
  | .stat s => (statAgg s).entry
  | .pairStat s => (pairAgg s).entry
  | .approxCount => Core.approxCount.entry
  | .approxQuantiles t => (Core.approxQuantiles t).entry
  | .approxTopCount t => (Core.approxTopCount t).entry
  | .approxTopSum t w => (Core.approxTopSum t w).entry
  | .sketch s => s.agg.entry

theorem AggLib.ok : ∀ f : AggLib, f.entry.Ok
  | .countIf => countIfEntry_ok
  | .exactSum t => sumEntry_ok t
  | .exactAvg t => avgEntry_ok t
  | .bits o => bitEntry_ok o
  | .extreme m t => extremeEntry_ok m t
  | .concat => concatEntry_ok
  | .join b => joinEntry_ok b
  | .openSum => sumFloat_ok.entry
  | .openAvg => avgFloat_ok.entry
  | .openAvgInterval => avgInterval_ok.entry
  | .stat s => (statAgg_ok s).entry
  | .pairStat s => (pairAgg_ok s).entry
  | .approxCount => approxCount_ok.entry
  | .approxQuantiles t => (approxQuantiles_ok t).entry
  | .approxTopCount t => (approxTopCount_ok t).entry
  | .approxTopSum t w => (approxTopSum_ok t w).entry
  | .sketch s => s.agg_ok.entry

/-- What tells a function from the others: numbers and types. -/
def AggLib.code : AggLib → List Nat × List SqlType
  | .exactSum t => ([0], [t])
  | .exactAvg t => ([1], [t])
  | .bits o => ([2, o.ctorIdx], [])
  | .extreme m t => ([3, m.toNat], [t])
  | .concat => ([4], [])
  | .join b => ([5, b.toNat], [])
  | .openSum => ([6], [])
  | .openAvg => ([7], [])
  | .openAvgInterval => ([8], [])
  | .stat s => ([9, s.ctorIdx], [])
  | .pairStat s => ([10, s.ctorIdx], [])
  | .approxCount => ([11], [])
  | .approxQuantiles t => ([12], [t])
  | .approxTopCount t => ([13], [t])
  | .approxTopSum t w => ([14], [t, w])
  | .sketch s => ([15, s.ctorIdx], [])
  | .countIf => ([16], [])

theorem AggLib.code_inj {f g : AggLib} (h : f.code = g.code) : f = g := by
  have bool : ∀ a b : Bool, a.toNat = b.toNat → a = b := by decide
  have bit : ∀ a b : BitOp, a.ctorIdx = b.ctorIdx → a = b := fun a b => by cases a <;> cases b <;> simp [BitOp.ctorIdx]
  have stat : ∀ a b : Stat, a.ctorIdx = b.ctorIdx → a = b := fun a b => by cases a <;> cases b <;> simp [Stat.ctorIdx]
  have pair : ∀ a b : PairStat, a.ctorIdx = b.ctorIdx → a = b := fun a b => by cases a <;> cases b <;> simp [PairStat.ctorIdx]
  have sketch : ∀ a b : Sketch, a.ctorIdx = b.ctorIdx → a = b := fun a b => by cases a <;> cases b <;> simp [Sketch.ctorIdx]
  cases f <;> cases g <;> simp [AggLib.code] at h
  all_goals first
    | rfl
    | (cases h; rfl)
    | (rw [bit _ _ h])
    | (rw [stat _ _ h])
    | (rw [pair _ _ h])
    | (rw [sketch _ _ h])
    | (rw [bool _ _ h])
    | (rw [bool _ _ h.1, h.2])
    | (rw [h.1, h.2])

end Flowtract.GoogleSql.Core
