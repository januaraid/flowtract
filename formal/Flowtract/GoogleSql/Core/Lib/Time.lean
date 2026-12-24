import Flowtract.GoogleSql.Core.Lib.Family

/-!
# Flowtract.GoogleSql.Core.Lib.Time — functions on DATE, TIME, DATETIME, TIMESTAMP and INTERVAL
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 日付と時刻の関数。 -/
inductive TimeFn where
  | timestampMicros
  deriving DecidableEq, Repr

namespace TimeFn

def sig : TimeFn → List SqlType → Option SqlType
  | .timestampMicros, [.timestamp] => some .int64
  | _, _ => none

def app : TimeFn → List Value → Except Err Value
  | .timestampMicros => strict1 fun
    | .timestamp t => .ok (some (.int t))
    | _ => .error .typeMismatch

def text : TimeFn → String
  | .timestampMicros => "UNIX_MICROS"

theorem fine {f : TimeFn} {ts : List SqlType} {u : SqlType} {vs : List Value} (hs : f.sig ts = some u) (ht : Row.Typed vs ts) :
    Fine (f.app vs) u := by
  unfold sig at hs
  split at hs <;> cases hs
  all_goals
    obtain ⟨a, rfl, ha⟩ := typed_one ht
    rcases ha.cases with rfl | ⟨x, rfl, hx⟩
    · exact ⟨_, rfl, Value.null_hasType _⟩
    · cases x <;> simp only [Datum.HasType] at hx
      exact ⟨_, rfl, hasType_some.2 (by simp only [Datum.HasType, InInt64, int64Min, int64Max, timestampMin, timestampMax, dateMin, dateMax] at *; omega)⟩

theorem size {f : TimeFn} {vs : List Value} {k : SizeKind} : f.app vs ≠ .error (.size k) := by
  intro h
  cases f <;> simp only [app, strict1] at h <;> (repeat' split at h) <;> cases h

end TimeFn

instance : Family TimeFn where
  sig := TimeFn.sig
  forms _ := [[.timestamp]]
  app := TimeFn.app
  total _ := true
  text := TimeFn.text
  code f := [f.ctorIdx]
  ctor
    | .timestampMicros => .mk "timestampMicros" []
  forms_all hs _ := by
    unfold TimeFn.sig at hs
    split at hs <;> cases hs <;> simp
  code_inj {f g} h := by cases f <;> cases g <;> first | rfl | (revert h; decide)
  typed hs ht h := by obtain ⟨v, h1, h2⟩ := TimeFn.fine hs ht; rw [h1] at h; cases h; exact h2
  totals hs ht _ := by obtain ⟨v, h, _⟩ := TimeFn.fine hs ht; exact ⟨v, h⟩
  proper hs ht h := by obtain ⟨v, h1, _⟩ := TimeFn.fine hs ht; rw [h1] at h; cases h
  size h := absurd h TimeFn.size
  statics hs ht _ h := by obtain ⟨v, h1, _⟩ := TimeFn.fine hs ht; rw [h1] at h; cases h

end Flowtract.GoogleSql.Core
