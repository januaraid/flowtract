import Std
import Flowtract.Words.Sql
import Flowtract.Verify

/-! Contrast cases of the independent review of the product readings (overlapping `match`
branches, `==` of a type whose comparison is not equality, a position of a row against NULL,
division by zero, …). Constructed propositions, most of them false; none is proved. Pairs of
them are in `cases/must-differ.txt`. -/

namespace ReadbackCases.Rev
open Flowtract.GoogleSql

-- integer division and remainder by zero
def modNonneg : Prop := ∀ a b : Int, 0 ≤ a % b
def modZero : Prop := ∀ a : Int, a % 0 = a
def divZeroRem : Prop := ∀ a b : Int, a - b * (a / b) = a % b

-- a BEq that is not equality
structure T where
  n : Nat
deriving Repr
instance : BEq T := ⟨fun x y => x.n % 2 == y.n % 2⟩
def countT : Prop := ∀ (l : List T) (a : T), l.count a ≤ 1
def beqT : Prop := ∀ (a b : T), (a == b) = true → a.n = b.n
def beqBoolT : Prop := ∀ (a b : T), (a == b) = (a.n == b.n)
def containsT : Prop := ∀ (l : List T) (a : T), l.contains a = true → a ∈ l
def eraseDupsT : Prop := ∀ (l : List T), l.eraseDups.length = l.length
-- the same with the lawful structural equality on Nat
def countN : Prop := ∀ (l : List Nat) (a : Nat), l.count a ≤ 1

-- a custom order as a global instance
structure U where
  n : Nat
instance : LT U := ⟨fun x y => y.n < x.n⟩
def ltU : Prop := ∀ a b : U, a < b → a.n < b.n

-- Bool and Prop
def boolCoe : Prop := ∀ b : Bool, b
def propAll : Prop := ∀ p : Prop, p
def decideEq : Prop := ∀ a b : Nat, decide (a = b) = (a == b)

-- type noun as a variable name next to the same type in another type
def nounClash : Prop := ∀ v : Value, ∀ l : List Value, v ∈ l
def nounTwo : Prop := ∀ v : Value, v ≠ none → ∃ w : Value, w = v
def nounFun : Prop := ∀ v : Value, ∀ f : Value → Prop, f v

-- overlapping match patterns
def matchOver : Prop := ∀ n : Nat, (match n with | 0 => n = 0 | _ => n ≠ 1)
def matchOver2 : Prop := ∀ a b : Nat, (match a, b with | 0, _ => a = b | _, 0 => b = a + 1 | _, _ => True)
def matchOver2' : Prop := ∀ a b : Nat, (match a, b with | _, 0 => b = a + 1 | 0, _ => a = b | _, _ => True)

-- option of option and NULL
def optOptNone : Prop := ∀ o : Option Value, o = none
def optOptNull : Prop := ∀ o : Option Value, o = some none
def valIsNone : Prop := ∀ v : Value, v = none
def valNotSome : Prop := ∀ (v : Value) (d : Datum), v ≠ some d

-- greater-than with literals
def gtZero : Prop := ∀ a : Nat, a > 0
def posZero : Prop := ∀ a : Nat, 0 < a
def geZero : Prop := ∀ a : Int, a ≥ 0
def leZero : Prop := ∀ a : Int, 0 ≤ a

-- scopes: quantifier inside premise vs over whole
def scopeA : Prop := ∀ (p q : Nat → Prop), (∃ x, p x) → ∀ y, q y
def scopeB : Prop := ∀ (p q : Nat → Prop), ∀ x, p x → ∀ y, q y
def scopeC : Prop := ∀ (p : Nat → Nat → Prop), ∀ x, ∃ y, p x y
def scopeD : Prop := ∀ (p : Nat → Nat → Prop), ∃ y, ∀ x, p x y

-- sub vs truncated sub through a cast
def castSub : Prop := ∀ a b : Nat, ((a - b : Nat) : Int) = (a : Int) - (b : Int)

-- exists over a list membership
def exIn : Prop := ∀ (l : List Nat), ∃ x ∈ l, x = 0
def allIn : Prop := ∀ (l : List Nat), ∀ x ∈ l, x = 0

-- iff vs implication in each direction
def iffA : Prop := ∀ (a b : Prop), a ↔ b
def impAB : Prop := ∀ (a b : Prop), a → b
def impBA : Prop := ∀ (a b : Prop), b → a

-- nested negations
def notNot : Prop := ∀ (a : Prop), ¬ ¬ a
def notOnly : Prop := ∀ (a : Prop), a

-- conjunction premise vs nested premise
def premAnd : Prop := ∀ (a b c : Prop), a ∧ b → c
def premOr : Prop := ∀ (a b c : Prop), a ∨ b → c

-- an implication whose conclusion is an existence
def exPrem : Prop := ∀ (p : Nat → Prop), (∃ x, p x) → False
def noneEx : Prop := ∀ (p : Nat → Prop), ¬ ∃ x, p x

-- division of naturals vs integers after a cast
def divCast : Prop := ∀ a b : Nat, ((a / b : Nat) : Int) = (a : Int) / (b : Int)

-- goals
def succNoRd (m : Flowtract.Verify.Model) (rd : Flowtract.ReqDef) : Prop :=
  Flowtract.Verify.successGoal m rd []

-- strings and chars
def strEq : Prop := ∀ s : String, s = "は0に等しい"
def strApp : Prop := ∀ s t : String, s ++ t = t ++ s

-- the list position (Option of Option)
def posNone : Prop := ∀ (r : Row), r[2]? = none
def posNull : Prop := ∀ (r : Row), r[2]? = some none
def posValNone : Prop := ∀ (r : Row), r[2]?.isNone = true

-- prod nesting
def prodL : Prop := ∀ (x : (Nat × Nat) × Nat), x.1.1 = 0
def prodR : Prop := ∀ (x : Nat × (Nat × Nat)), x.1 = 0

end ReadbackCases.Rev

namespace ReadbackCases.Rev2
def mOpt : Prop := ∀ o : Option Nat, (match o with | some 0 => True | some x => x > 5 | none => True)
def mPair : Prop := ∀ p : Nat × Nat, (match p with | (0, 0) => True | (a, b) => a + b > 5)
def mList : Prop := ∀ l : List Nat, (match l with | [0] => True | x :: _ => x > 5 | [] => True)
def mNat : Prop := ∀ n : Nat, (match n with | 0 => True | 1 => True | k + 1 => k > 5)
end ReadbackCases.Rev2

namespace ReadbackCases.Rev3
def vWild : Prop := ∀ n : Nat, (match n with | 0 => 1 | _ => 2) ≤ 2
def cWild : Prop := ∀ n : Nat, n ≤ 3 ∧ (match n with | 0 => True | _ => n > 0)
end ReadbackCases.Rev3

namespace ReadbackCases.Rev4
open Flowtract.GoogleSql
def cellNe : Prop := ∀ (r : Row), r[2]? ≠ none
def cellSome : Prop := ∀ (r : Row), r[2]?.isSome = true
def cellNoneEq : Prop := ∀ (r : Row) (i : Nat), i < r.length → r[i]? ≠ none
def cellNotNullP : Prop := ∀ (r : Row), r[2]? ≠ some none
def bindNull : Prop := ∀ (r : Row), (r[2]?).bind id = none
end ReadbackCases.Rev4
