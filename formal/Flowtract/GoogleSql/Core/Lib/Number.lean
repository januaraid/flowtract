import Flowtract.GoogleSql.Core.Lib.Family

/-!
# Flowtract.GoogleSql.Core.Lib.Number — functions on INT64, NUMERIC, BIGNUMERIC and FLOAT64
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 数の関数。 -/
inductive NumberFn where
  | signInt
  deriving DecidableEq, Repr

namespace NumberFn

def sig : NumberFn → List SqlType → Option SqlType
  | .signInt, [.int64] => some .int64
  | _, _ => none

def app : NumberFn → List Value → Except Err Value
  | .signInt => strict1 fun
    | .int i => .ok (some (.int i.sign))
    | _ => .error .typeMismatch

def text : NumberFn → String
  | .signInt => "SIGN"

theorem fine {f : NumberFn} {ts : List SqlType} {u : SqlType} {vs : List Value} (hs : f.sig ts = some u) (ht : Row.Typed vs ts) :
    Fine (f.app vs) u := by
  unfold sig at hs
  split at hs <;> cases hs
  all_goals
    obtain ⟨a, rfl, ha⟩ := typed_one ht
    rcases ha.cases with rfl | ⟨x, rfl, hx⟩
    · exact ⟨_, rfl, Value.null_hasType _⟩
    · cases x <;> simp only [Datum.HasType] at hx
      refine ⟨_, rfl, hasType_some.2 ?_⟩
      rename_i i
      rcases Int.sign_trichotomy i with h | h | h <;> simp only [Datum.HasType, h] <;> decide

theorem size {f : NumberFn} {vs : List Value} {k : SizeKind} : f.app vs ≠ .error (.size k) := by
  intro h
  cases f <;> simp only [app, strict1] at h <;> (repeat' split at h) <;> cases h

end NumberFn

instance : Family NumberFn where
  sig := NumberFn.sig
  forms _ := [[.int64]]
  app := NumberFn.app
  total _ := true
  text := NumberFn.text
  code f := [f.ctorIdx]
  ctor
    | .signInt => .mk "signInt" []
  forms_all hs _ := by
    unfold NumberFn.sig at hs
    split at hs <;> cases hs <;> simp
  code_inj {f g} h := by cases f <;> cases g <;> first | rfl | (revert h; decide)
  typed hs ht h := by obtain ⟨v, h1, h2⟩ := NumberFn.fine hs ht; rw [h1] at h; cases h; exact h2
  totals hs ht _ := by obtain ⟨v, h, _⟩ := NumberFn.fine hs ht; exact ⟨v, h⟩
  proper hs ht h := by obtain ⟨v, h1, _⟩ := NumberFn.fine hs ht; rw [h1] at h; cases h
  size h := absurd h NumberFn.size
  statics hs ht _ h := by obtain ⟨v, h1, _⟩ := NumberFn.fine hs ht; rw [h1] at h; cases h

end Flowtract.GoogleSql.Core
