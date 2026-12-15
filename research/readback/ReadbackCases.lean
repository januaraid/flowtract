import Std

/-!
# Constructed propositions that test the reading

Not a specification and not part of any requirement: propositions built so that two of
them differ in one thing a reader must be able to see (the type of a subtraction, a lookup
by key against a position, the scope of a negation, …). Most of them are false; none is
proved, and none needs to be. `cases/must-differ.txt` lists the pairs whose readings must
differ in every form; `run.sh` fails if a listed pair reads the same.

A finite list of cases: that the listed pairs read differently says nothing about pairs
that are not listed.
-/

namespace ReadbackCases

/-! ## Numbers: natural numbers against integers -/

def subNatLit : Prop := (5 : Nat) - 8 = 0
def subIntLit : Prop := (5 : Int) - 8 = 0
def subNat : Prop := ∀ (m n : Nat), m - n + n = m
def subInt : Prop := ∀ (m n : Int), m - n + n = m
def divNat : Prop := ∀ (m : Nat), m / 0 = 0
def divInt : Prop := ∀ (m : Int), m / 0 = 0
def modNat : Prop := ∀ (m : Nat), m % 0 = m
def modInt : Prop := ∀ (m : Int), m % 0 = m
def litOrderNat : Prop := (2 : Nat) < 3
def litOrderInt : Prop := (2 : Int) < 3
def litEqNat : Prop := (2 : Nat) + 2 = 4
def litEqInt : Prop := (2 : Int) + 2 = 4
def groupLeft : Prop := ∀ (a b c : Nat), a - b + c = 0
def groupRight : Prop := ∀ (a b c : Nat), a - (b + c) = 0
def subChainLeft : Prop := ∀ (a b c : Nat), a - b - c = 0
def subChainRight : Prop := ∀ (a b c : Nat), a - (b - c) = 0
def castAfter : Prop := ∀ (n : Nat) (i : Int), (n : Int) - 1 < i
def castBefore : Prop := ∀ (n : Nat) (i : Int), ((n - 1 : Nat) : Int) < i
def lengthMinus : Prop := ∀ (l : List Nat), l.length - 1 < l.length

/-- A function whose result type is an argument that is not written. -/
def pick {α : Type} [Inhabited α] (_n : Nat) : α := default
def hiddenNat : Prop := (pick 1 : Nat) = pick 2
def hiddenInt : Prop := (pick 1 : Int) = pick 2

/-! ## A position in a list against a key of a map -/

def atList : Prop := ∀ (l : List Int), l[1]? = some 7
def atArray : Prop := ∀ (l : Array Int), l[1]? = some 7
def atMap : Prop := ∀ (m : Std.HashMap Nat Int), m[1]? = some 7
def atMapText : Prop := ∀ (m : Std.HashMap String Int) (k : String), m[k]? = none
def atTree : Prop := ∀ (m : Std.TreeMap Nat Int), m[1]? = some 7

/-! ## Premises with a named proof -/

def namedProof : Prop := ∀ (f : (n : Nat) → n ≠ 0 → Nat), ∀ n (h : n ≠ 0), f n h = 1
def namedProofLater : Prop :=
  ∀ (f : (n : Nat) → n ≠ 0 → Nat), ∀ n, 0 < n → ∀ (h : n ≠ 0) (m : Nat), m < n → f n h = m
def plainPremise : Prop := ∀ (g : Nat → Nat), ∀ n, n ≠ 0 → g n = 1

/-! ## Scope of connectives and quantifiers -/

def notBoth : Prop := ∀ (a b : Prop), ¬ (a ∧ b)
def notFirst : Prop := ∀ (a b : Prop), ¬ a ∧ b
def notEither : Prop := ∀ (a b : Prop), ¬ (a ∨ b)
def notEach : Prop := ∀ (a b : Prop), ¬ a ∧ ¬ b
def existsImp : Prop := ∀ (p q : Nat → Prop), ∃ x, p x → q x
def existsAnd : Prop := ∀ (p q : Nat → Prop), ∃ x, p x ∧ q x
def forallImp : Prop := ∀ (p q : Nat → Prop), ∀ x, p x → q x
def forallAnd : Prop := ∀ (p q : Nat → Prop), ∀ x, p x ∧ q x
def impLeft : Prop := ∀ (a b c : Prop), (a → b) → c
def impRight : Prop := ∀ (a b c : Prop), a → b → c
def andOrLeft : Prop := ∀ (a b c : Prop), (a ∧ b) ∨ c
def andOrRight : Prop := ∀ (a b c : Prop), a ∧ (b ∨ c)
def eachHasOne : Prop := ∀ (r : Nat → Nat → Prop), ∀ x, ∃ y, r x y
def oneForAll : Prop := ∀ (r : Nat → Nat → Prop), ∃ y, ∀ x, r x y
def allThenQ : Prop := ∀ (p : Nat → Prop) (q : Prop), (∀ x, p x) → q
def eachThenQ : Prop := ∀ (p : Nat → Prop) (q : Prop), ∀ x, p x → q
def someAndQ : Prop := ∀ (p : Nat → Prop) (q : Prop), (∃ x, p x) ∧ q
def noneExists : Prop := ∀ (p : Nat → Prop), ¬ ∃ x, p x
def notAll : Prop := ∀ (p : Nat → Prop), ¬ ∀ x, p x
def allNot : Prop := ∀ (p : Nat → Prop), ∀ x, ¬ p x
def memberImp : Prop := ∀ (l : List Nat) (p : Nat → Prop), ∃ x, x ∈ l → p x
def memberAnd : Prop := ∀ (l : List Nat) (p : Nat → Prop), ∃ x ∈ l, p x
def eachMember : Prop := ∀ (l : List Nat) (p : Nat → Prop), ∀ x ∈ l, p x
def eachIsMember : Prop := ∀ (l : List Nat) (p : Nat → Prop), ∀ x, x ∈ l ∧ p x
def overEmpty : Prop := ∀ (p : Nat → Prop), ∀ x ∈ ([] : List Nat), p x
def inlineOr : Prop := ∀ (f : Prop → Nat) (a b : Prop), f (a ∨ b) = 0
def inlineAnd : Prop := ∀ (f : Prop → Nat) (a b : Prop), f (a ∧ b) = 0
def inlineNotBoth : Prop := ∀ (f : Prop → Nat) (a b : Prop), f (¬ (a ∧ b)) = 0
def inlineNotFirst : Prop := ∀ (f : Prop → Nat) (a b : Prop), f (¬ a ∧ b) = 0
def inlineNamed : Prop := ∀ (f : Prop → Nat) (g : (n : Nat) → n ≠ 0 → Nat), f (∀ n (h : n ≠ 0), g n h = 1) = 0

/-! ## Order and equality -/

def positive : Prop := ∀ x : Int, 0 < x
def notNegative : Prop := ∀ x : Int, 0 ≤ x
def notEqual : Prop := ∀ (a b : Nat), a ≠ b
def notLess : Prop := ∀ (a b : Nat), ¬ a < b
def lessEq : Prop := ∀ (a b : Nat), b ≤ a

/-! ## Option, Bool, lists -/

def isValue : Prop := ∀ (o : Option Nat) (v : Nat), o = some v
def isNotValue : Prop := ∀ (o : Option Nat) (v : Nat), o ≠ some v
def isNothing : Prop := ∀ (o : Option Nat), o = none
def hasValue : Prop := ∀ (o : Option Nat), o.isSome
def nestedValue : Prop := ∀ (o : Option (Option Nat)) (v : Nat), o = some (some v)
def nestedNothing : Prop := ∀ (o : Option (Option Nat)), o = some none
def boolTrue : Prop := ∀ (b : Bool), b
def boolFalse : Prop := ∀ (b : Bool), b = false
def boolNot : Prop := ∀ (b : Bool), (!b) = true
def boolGroupLeft : Prop := ∀ (a b c : Bool), (a && b || c) = true
def boolGroupRight : Prop := ∀ (a b c : Bool), (a && (b || c)) = true
def countAtMost : Prop := ∀ (l m : List Nat), ∀ x, l.count x ≤ m.count x
def countAtLeast : Prop := ∀ (l m : List Nat), ∀ x, m.count x ≤ l.count x
def countText : Prop := ∀ (l : List String) (x : String), l.count x ≤ 1
def countNat : Prop := ∀ (l : List Nat) (x : Nat), l.count x ≤ 1
def takeAll : Prop := ∀ (l : List Nat), l.take 3 = l
def noRepeat : Prop := ∀ (l : List Nat), l.Nodup
def anyBig : Prop := ∀ (l : List Nat), l.any (fun x => decide (2 < x)) = true
def allBig : Prop := ∀ (l : List Nat), l.all (fun x => decide (2 < x)) = true
def firstLess : Prop := ∀ (p : Nat × Nat), p.1 < p.2
def secondLess : Prop := ∀ (p : Nat × Nat), p.2 < p.1
def joinText : Prop := ∀ (a b : String), a ++ b = b ++ a
def joinList : Prop := ∀ (a b : List Nat), a ++ b = b ++ a
def sameText : Prop := ∀ (a b : String), (a == b) = true

/-! ## Arguments that are not written (second review)

A value or an instance that the written arguments do not fix must be said, and two
constants with the same last name must be told apart by the reading itself. -/

def hiddenValue {n : Nat} (x : Nat) : Nat := n + x
def hiddenOne : Prop := @hiddenValue 1 5 = @hiddenValue 2 5
def hiddenSame : Prop := @hiddenValue 1 5 = @hiddenValue 1 5
def hiddenInOrder : Prop := ∀ (a b : Nat), @hiddenValue a b = @hiddenValue b b

def revMax : Max Nat := ⟨fun a b => if a ≤ b then a else b⟩
def maxDefault : Prop := ∀ (a b : Nat), max a b = a
def maxOther : Prop := ∀ (a b : Nat), @max Nat revMax a b = a

def looseEq : BEq Nat := ⟨fun _ _ => true⟩
def containsDefault : Prop := ∀ (l : List Nat), l.contains 3 = true
def containsOther : Prop := ∀ (l : List Nat), @List.contains Nat looseEq l 3 = true
def eraseDefault : Prop := ∀ (l : List Nat), l.erase 3 = l
def eraseOther : Prop := ∀ (l : List Nat), @List.erase Nat looseEq l 3 = l

namespace A
def ok (n : Nat) : Prop := 0 < n
structure R where
  amount : Int
end A
namespace B
def ok (n : Nat) : Prop := 0 ≤ n
structure R where
  amount : Int
end B
def okA : Prop := ∀ n, A.ok n
def okB : Prop := ∀ n, B.ok n
def amountA : Prop := ∀ r : A.R, 0 < r.amount
def amountB : Prop := ∀ r : B.R, 0 < r.amount

/-! ## Literals and relations between relations (second review) -/

def quoteOne : Prop := ∀ (s : String), s = "a\" は \"b" ∨ s = "c"
def quoteTwo : Prop := ∀ (s : String), s = "a" ∨ s = "b\" は \"c"
def lineBreak : Prop := ∀ (s : String), s = "x\n　・y は 0 に等しい。"
def noLineBreak : Prop := ∀ (s : String), s = "x"
def relLeft : Prop := ∀ (a b : Nat) (c : Prop), ((a = b) = c)
def relRight : Prop := ∀ (a : Prop) (b c : Nat), (a = (b = c))
def relBoolLeft : Prop := ∀ (a b c : Bool), ((a = b) = (c = true))
def relBoolRight : Prop := ∀ (a b c : Bool), (a = decide (b = c)) = True
def letterA : Prop := ∀ (c : Char), c = 'a'
def letterB : Prop := ∀ (c : Char), c = 'b'
def minusSeven : Prop := ∀ (i : Int), i = -7
def plusSeven : Prop := ∀ (i : Int), i = 7
def atOrFail : Prop := ∀ (l : List Nat), l[1]! = 7
def keyOrFail : Prop := ∀ (m : Std.HashMap Nat Nat), m[1]! = 7

/-! ## Parts no rule reads -/

def byCases : Prop := ∀ (o : Option Nat), match o with | some v => 0 < v | none => True
def withLet : Prop := ∀ (a : Nat), let b := a + 1; a < b
def chosen : Prop := ∀ (a : Nat), 0 < (if a = 0 then 1 else a)

end ReadbackCases
