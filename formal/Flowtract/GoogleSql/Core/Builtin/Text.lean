import Flowtract.GoogleSql.Core.Builtin

/-!
# Flowtract.GoogleSql.Core.Builtin.Text — functions on texts that need tables Flowtract does not have
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: Unicode の表や正規表現の照合など、値を定めきっていない文字列の関数。 -/
inductive TextFact where
  | upper
  | lower
  deriving DecidableEq, Repr

namespace TextFact

def isAscii (s : String) : Bool := s.toList.all fun c => decide (c.toNat < 128)

/-- The value on a text of ASCII characters. -/
def ascii (f : Char → Char) : List Value → Option (Except Err Value)
  | [some (.str s)] => if isAscii s then some (.ok (some (.str (String.ofList (s.toList.map f))))) else none
  | _ => none

/-- One STRING in, one STRING out, never a failure, NULL only for NULL. -/
def textToText (text : String) (known : List Value → Option (Except Err Value)) : Entry where
  text := text
  sig ts := if ts = [.string] then some .string else none
  forms := [[.string]]
  ret _ := .string
  known := known
  total := true

theorem textToText_ok {text : String} {f : Char → Char} : (textToText text (ascii f)).Ok where
  forms h _ := by simp only [textToText, Option.ite_none_right_eq_some] at h; simp [textToText, h.1]
  ret h _ _ := by simp only [textToText, Option.ite_none_right_eq_some] at h; simpa [textToText] using h.2
  known _ _ h := by
    simp only [textToText, ascii] at h
    split at h
    · split at h <;> cases h
      exact ⟨fun _ => by simp, trivial, rfl⟩
    · cases h
  knownError h := by
    simp only [textToText, ascii] at h
    (repeat' split at h) <;> cases h
  sample _ _ _ := ⟨SqlType.someValue_hasType .string, rfl⟩

def entry : TextFact → Entry
  | .upper => textToText "UPPER" (ascii Char.toUpper)
  | .lower => textToText "LOWER" (ascii Char.toLower)

end TextFact

instance : Partly TextFact where
  entry := TextFact.entry
  code f := [f.ctorIdx]
  ctor
    | .upper => .mk "upper" []
    | .lower => .mk "lower" []
  all := [.upper, .lower]
  code_inj {f g} h := by cases f <;> cases g <;> first | rfl | (revert h; decide)
  ok f := by cases f <;> exact TextFact.textToText_ok

end Flowtract.GoogleSql.Core
