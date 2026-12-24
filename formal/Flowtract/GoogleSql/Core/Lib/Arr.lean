import Flowtract.GoogleSql.Core.Lib.Family

/-!
# Flowtract.GoogleSql.Core.Lib.Arr — functions on ARRAY
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 配列の関数。 -/
inductive ArrFn where
  | reverse
  deriving DecidableEq, Repr

namespace ArrFn

def sig : ArrFn → List SqlType → Option SqlType
  | .reverse, [.array t] => some (.array t)
  | _, _ => none

def app : ArrFn → List Value → Except Err Value
  | .reverse => strict1 fun
    | .arr xs => .ok (some (.arr xs.reverse))
    | _ => .error .typeMismatch

def text : ArrFn → String
  | .reverse => "ARRAY_REVERSE"

theorem fine {f : ArrFn} {ts : List SqlType} {u : SqlType} {vs : List Value} (hs : f.sig ts = some u) (ht : Row.Typed vs ts) :
    Fine (f.app vs) u := by
  unfold sig at hs
  split at hs <;> cases hs
  all_goals
    obtain ⟨a, rfl, ha⟩ := typed_one ht
    rcases ha.cases with rfl | ⟨x, rfl, hx⟩
    · exact ⟨_, rfl, Value.null_hasType _⟩
    · cases x <;> simp only [Datum.HasType] at hx
      exact ⟨_, rfl, hasType_some.2 ⟨by simpa using hx.1, allHaveType_iff.2 fun v hv => allHaveType_iff.1 hx.2 v (List.mem_reverse.1 hv)⟩⟩

theorem size {f : ArrFn} {vs : List Value} {k : SizeKind} : f.app vs ≠ .error (.size k) := by
  intro h
  cases f <;> simp only [app, strict1] at h <;> (repeat' split at h) <;> cases h

end ArrFn

instance : Family ArrFn where
  sig := ArrFn.sig
  forms _ := plainTypes.map fun t => [.array t]
  app := ArrFn.app
  total _ := true
  text := ArrFn.text
  code f := [f.ctorIdx]
  ctor
    | .reverse => .mk "reverse" []
  forms_all hs h := by
    unfold ArrFn.sig at hs
    split at hs <;> cases hs
    have := h _ (.head _)
    simp only [listedTypes, List.mem_append, List.mem_map] at this ⊢
    rcases this with h | ⟨t, ht, e⟩
    · simp [plainTypes] at h
    · cases e; exact ⟨_, ht, rfl⟩
  code_inj {f g} h := by cases f <;> cases g <;> first | rfl | (revert h; decide)
  typed hs ht h := by obtain ⟨v, h1, h2⟩ := ArrFn.fine hs ht; rw [h1] at h; cases h; exact h2
  totals hs ht _ := by obtain ⟨v, h, _⟩ := ArrFn.fine hs ht; exact ⟨v, h⟩
  proper hs ht h := by obtain ⟨v, h1, _⟩ := ArrFn.fine hs ht; rw [h1] at h; cases h
  size h := absurd h ArrFn.size
  statics hs ht _ h := by obtain ⟨v, h1, _⟩ := ArrFn.fine hs ht; rw [h1] at h; cases h

end Flowtract.GoogleSql.Core
