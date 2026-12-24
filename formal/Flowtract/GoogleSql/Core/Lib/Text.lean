import Flowtract.GoogleSql.Core.Lib.Family

/-!
# Flowtract.GoogleSql.Core.Lib.Text — functions on STRING

A STRING is a list of characters; positions and lengths count characters, not bytes.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 文字列の関数。 -/
inductive TextFn where
  | startsWith
  | endsWith
  deriving DecidableEq, Repr

namespace TextFn

def sig : TextFn → List SqlType → Option SqlType
  | .startsWith, [.string, .string] | .endsWith, [.string, .string] => some .bool
  | _, _ => none

def app : TextFn → List Value → Except Err Value
  | .startsWith => strict2 fun
    | .str s, .str p => .ok (some (.bool (p.toList.isPrefixOf s.toList)))
    | _, _ => .error .typeMismatch
  | .endsWith => strict2 fun
    | .str s, .str p => .ok (some (.bool (p.toList.isSuffixOf s.toList)))
    | _, _ => .error .typeMismatch

def text : TextFn → String
  | .startsWith => "STARTS_WITH"
  | .endsWith => "ENDS_WITH"

theorem fine {f : TextFn} {ts : List SqlType} {u : SqlType} {vs : List Value} (hs : f.sig ts = some u) (ht : Row.Typed vs ts) :
    Fine (f.app vs) u := by
  unfold sig at hs
  split at hs <;> cases hs
  all_goals
    obtain ⟨a, b, rfl, ha, hb⟩ := typed_two ht
    rcases ha.cases with rfl | ⟨x, rfl, hx⟩ <;> rcases hb.cases with rfl | ⟨y, rfl, hy⟩
    · exact ⟨_, rfl, Value.null_hasType _⟩
    · exact ⟨_, rfl, Value.null_hasType _⟩
    · exact ⟨_, rfl, Value.null_hasType _⟩
    · cases x <;> simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy
      exact ⟨_, rfl, hasType_some.2 trivial⟩

theorem size {f : TextFn} {vs : List Value} {k : SizeKind} : f.app vs ≠ .error (.size k) := by
  intro h
  cases f <;> simp only [app, strict2] at h <;> (repeat' split at h) <;> cases h

end TextFn

instance : Family TextFn where
  sig := TextFn.sig
  forms _ := [[.string, .string]]
  app := TextFn.app
  total _ := true
  text := TextFn.text
  code f := [f.ctorIdx]
  ctor
    | .startsWith => .mk "startsWith" []
    | .endsWith => .mk "endsWith" []
  forms_all hs _ := by
    unfold TextFn.sig at hs
    split at hs <;> cases hs <;> simp
  code_inj {f g} h := by cases f <;> cases g <;> first | rfl | (revert h; decide)
  typed hs ht h := by obtain ⟨v, h1, h2⟩ := TextFn.fine hs ht; rw [h1] at h; cases h; exact h2
  totals hs ht _ := by obtain ⟨v, h, _⟩ := TextFn.fine hs ht; exact ⟨v, h⟩
  proper hs ht h := by obtain ⟨v, h1, _⟩ := TextFn.fine hs ht; rw [h1] at h; cases h
  size h := absurd h TextFn.size
  statics hs ht _ h := by obtain ⟨v, h1, _⟩ := TextFn.fine hs ht; rw [h1] at h; cases h

end Flowtract.GoogleSql.Core
