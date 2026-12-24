import Flowtract.GoogleSql.Core.Lib.Family

/-!
# Flowtract.GoogleSql.Core.Lib.Cast — conversions between types
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 型の変換。 -/
inductive CastFn where
  | boolToInt
  deriving DecidableEq, Repr

namespace CastFn

def sig : CastFn → List SqlType → Option SqlType
  | .boolToInt, [.bool] => some .int64
  | _, _ => none

def app : CastFn → List Value → Except Err Value
  | .boolToInt => strict1 fun
    | .bool b => .ok (some (.int (if b then 1 else 0)))
    | _ => .error .typeMismatch

def text : CastFn → String
  | .boolToInt => "a cast of BOOL to INT64"

theorem fine {f : CastFn} {ts : List SqlType} {u : SqlType} {vs : List Value} (hs : f.sig ts = some u) (ht : Row.Typed vs ts) :
    Fine (f.app vs) u := by
  unfold sig at hs
  split at hs <;> cases hs
  all_goals
    obtain ⟨a, rfl, ha⟩ := typed_one ht
    rcases ha.cases with rfl | ⟨x, rfl, hx⟩
    · exact ⟨_, rfl, Value.null_hasType _⟩
    · cases x <;> simp only [Datum.HasType] at hx
      refine ⟨_, rfl, hasType_some.2 ?_⟩
      split <;> simp only [Datum.HasType] <;> decide

theorem size {f : CastFn} {vs : List Value} {k : SizeKind} : f.app vs ≠ .error (.size k) := by
  intro h
  cases f <;> simp only [app, strict1] at h <;> (repeat' split at h) <;> cases h

end CastFn

instance : Family CastFn where
  sig := CastFn.sig
  forms _ := [[.bool]]
  app := CastFn.app
  total _ := true
  text := CastFn.text
  code f := [f.ctorIdx]
  ctor
    | .boolToInt => .mk "boolToInt" []
  forms_all hs _ := by
    unfold CastFn.sig at hs
    split at hs <;> cases hs <;> simp
  code_inj {f g} h := by cases f <;> cases g <;> first | rfl | (revert h; decide)
  typed hs ht h := by obtain ⟨v, h1, h2⟩ := CastFn.fine hs ht; rw [h1] at h; cases h; exact h2
  totals hs ht _ := by obtain ⟨v, h, _⟩ := CastFn.fine hs ht; exact ⟨v, h⟩
  proper hs ht h := by obtain ⟨v, h1, _⟩ := CastFn.fine hs ht; rw [h1] at h; cases h
  size h := absurd h CastFn.size
  statics hs ht _ h := by obtain ⟨v, h1, _⟩ := CastFn.fine hs ht; rw [h1] at h; cases h

end Flowtract.GoogleSql.Core
