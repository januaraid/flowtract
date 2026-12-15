import Std

/-!
Constructed propositions for the fourth independent review: pairs of different propositions
that an earlier version read alike, and pairs of different terms with the same meaning
that are allowed to read alike. The pairs that must differ are listed in
`cases/must-differ.txt`.
-/

namespace ReadbackCases.Fourth

/-! ## Phrases that do not show a term the reading has to say something about -/

class Stock (α : Type) where
  base : α
instance : Stock Nat := ⟨0⟩
instance : Stock Bool := ⟨true⟩
def firstOf {α : Type} [Stock α] (_l : List α) : Option α := some Stock.base
def someNat : Prop := firstOf ([] : List Nat) = some default
def someBool : Prop := firstOf ([] : List Bool) = some default
def defaultNat : Prop := (default : Option Nat) = some default
def defaultBool : Prop := (default : Option Bool) = some default
def headNat : Prop := ([] : List Nat).head? = some default
def headBool : Prop := ([] : List Bool).head? = some default
def noneNat : Prop := firstOf ([] : List Nat) = none
def noneBool : Prop := firstOf ([] : List Bool) = none
/-- Two equations: the table form gives them as rows. -/
def rowsNat : Prop := some default = firstOf ([] : List Nat) ∧ some default = firstOf ([] : List Nat)
def rowsBool : Prop := some default = firstOf ([] : List Bool) ∧ some default = firstOf ([] : List Bool)
def padded {α : Type} [Inhabited α] (l : List Nat) : List Nat := l
def memNat : Prop := ∀ x ∈ @padded Nat _ [1], x = 0
def memBool : Prop := ∀ x ∈ @padded Bool _ [1], x = 0
def exMemNat : Prop := ∃ x ∈ @padded Nat _ [1], x = 0
def exMemBool : Prop := ∃ x ∈ @padded Bool _ [1], x = 0
def everything : Membership Nat (List Nat) := ⟨fun _ _ => True⟩
def memStd : Prop := ∀ (l : List Nat), ∀ x ∈ l, x = 0
def memOther : Prop := ∀ (l : List Nat), ∀ x, @Membership.mem Nat (List Nat) everything l x → x = 0
def exMemStd : Prop := ∃ (l : List Nat), ∃ x ∈ l, x = 0
def exMemOther : Prop := ∃ (l : List Nat), ∃ x, @Membership.mem Nat (List Nat) everything l x ∧ x = 0
def revMax : Max Nat := ⟨fun a b => if a ≤ b then a else b⟩
def someMaxStd : Prop := ∀ (o : Option Nat) (a b : Nat), o = some (max a b)
def someMaxRev : Prop := ∀ (o : Option Nat) (a b : Nat), o = some (@max Nat revMax a b)
def given {n : Nat} : Option Nat := some n
def someGivenOne : Prop := ∀ o : Option Nat, o = some 1 ∧ @given 1 = some 1
def someGivenTwo : Prop := ∀ o : Option Nat, o = some 1 ∧ @given 2 = some 1

/-! ## The type of a `let` -/

def wide {α : Type} [OfNat α 3] [Sub α] [BEq α] [OfNat α 0] (x : α) : Bool := x - 3 == 0
def letNat : Prop := let x : Nat := 2; wide x = true
def letInt : Prop := let x : Int := 2; wide x = true
def letSelfNat : Prop := let x : Nat := 5; x = x
def letSelfInt : Prop := let x : Int := 5; x = x
def letListNat : Prop := let x : List Nat := []; x.length = 0
def letListBool : Prop := let x : List Bool := []; x.length = 0
def letFinOne : Prop := ∀ a : Nat, let b : Fin (a + 1) := 0; b.val = 0
def letFinTwo : Prop := ∀ a : Nat, let b : Fin (a + 2) := 0; b.val = 0
/-- A type that is `Nat` by a definition that is not unfolded: the type of the `let` is not
recovered from its value and has to be said. -/
def Amount : Type := Nat
def letAmount : Prop := let x : Amount := (2 : Nat); x = x
def letNatural : Prop := let x : Nat := (2 : Nat); x = x

/-! ## A variable and a constant with the same short name -/

namespace Lib
def f (n : Nat) : Nat := n + 1
end Lib
def Holds (p : Prop) : Prop := p
def exVarLeft : Prop := Holds (∃ f : Nat → Nat, f 1 = Lib.f 2 ∧ f 2 = 0)
def exVarRight : Prop := Holds (∃ f : Nat → Nat, Lib.f 1 = f 2 ∧ f 2 = 0)
def allVarLeft : Prop := Holds (∀ f : Nat → Nat, f 1 = Lib.f 2)
def allVarRight : Prop := Holds (∀ f : Nat → Nat, Lib.f 1 = f 2)
def premVarLeft : Prop := ∀ (_h : ∀ f : Nat → Nat, f 1 = Lib.f 2), True
def premVarRight : Prop := ∀ (_h : ∀ f : Nat → Nat, Lib.f 1 = f 2), True
def letVarLeft : Prop := (let f := fun (n : Nat) => n; f 1 = Lib.f 2)
def letVarRight : Prop := (let f := fun (n : Nat) => n; Lib.f 1 = f 2)
def applied (k : (Nat → Nat) → Prop) : Prop := k id
def lamVarLeft : Prop := applied (fun f => f 1 = Lib.f 2)
def lamVarRight : Prop := applied (fun f => Lib.f 1 = f 2)
def Fits (n : Nat) : Prop := ∀ f : Nat → Nat, f n = Lib.f n
def FitsOther (n : Nat) : Prop := ∀ f : Nat → Nat, Lib.f n = f n
def unfoldedVarLeft : Prop := ∀ f : Nat, Fits f
def unfoldedVarRight : Prop := ∀ f : Nat, FitsOther f
namespace Rec
structure R where
  amount : Nat
end Rec
def typeVarLeft : Prop := Holds (∀ (R : Type) (x : R), x = x) ∧ ∀ y : Rec.R, y.amount = 0
def typeVarRight : Prop := Holds (∀ (R : Type) (x : Rec.R), x = x) ∧ ∀ y : Rec.R, y.amount = 0

/-! ## A variable named like a word of a fixed phrase -/

def wordTrueVar : Prop := ∀ (true : Bool), true = Bool.true
def wordTrueConst : Prop := ∀ (true : Bool), Bool.true = Bool.true
def wordBoolVars : Prop := ∀ (true false : Bool), (true && false) = Bool.false
def wordBoolConsts : Prop := ∀ (true false : Bool), (Bool.true && Bool.false) = false
def wordNullVar : Prop := ∀ (NULL : Option Nat), NULL = NULL
def wordNullOther : Prop := ∀ (NULL : Option Nat), NULL = none

/-! ## The escape sign, and characters that cannot be seen -/

def «q。» : Prop := True
def «q\u{3002}» : Prop := False
def escapedSign : Prop := «q。»
def writtenEscape : Prop := «q\u{3002}»
structure Slots where
  «v。» : Nat
  «v\u{3002}» : Nat
def fieldSign : Prop := ∀ s : Slots, s.«v。» = 0
def fieldEscape : Prop := ∀ s : Slots, s.«v\u{3002}» = 0
def «a​b» (n : Nat) : Prop := n = 0
def «a​​b» (n : Nat) : Prop := n = 1
def unseenOne : Prop := ∀ n, «a​b» n
def unseenTwo : Prop := ∀ n, «a​​b» n
def «x‮y» : Nat := 0
def «xy» : Nat := 1
def turned : Prop := «x‮y» = 0
def notTurned : Prop := «xy» = 0
def spaceOther : Prop := ∀ («a b» : Nat), «a b» = 0
def spacePlain : Prop := ∀ («a b» : Nat), «a b» = 0
def textUnseen : Prop := "a‮b" = "a​b"
def textSeen : Prop := "ab" = "ab"

/-! ## Aliases in the one-line form -/

def shift {n : Nat} (a b : Nat) : Nat := a + b + n
def aliasOne : Prop := ∀ (a b : Nat), @shift 1 a b = @shift 1 a b
def aliasTwo : Prop := ∀ (a b : Nat), @shift 2 a b = @shift 2 a b
def aliasSumLeft : Prop := ∀ (a b c : Nat), shift (n := 1) (a + c) b = shift (n := 1) (a + c) b
def aliasSumRight : Prop := ∀ (a b c : Nat), shift (n := 1) (a + b) c = shift (n := 1) (a + b) c

/-! ## Different terms with the same meaning: allowed to read alike

`x > 0` is `0 < x` by a reducible definition, and an abbreviation is its body. The reading
does not tell these apart, and the check for equal texts excepts them. -/

def flippedLt : Prop := ∀ x : Nat, 0 < x
def flippedGt : Prop := ∀ x : Nat, x > 0
def flippedLe : Prop := ∀ x : Nat, 0 ≤ x
def flippedGe : Prop := ∀ x : Nat, x ≥ 0
abbrev two : Nat := 2
abbrev deux : Nat := 2
def stepped {n : Nat} (x : Fin (n + 1)) : Nat := x.val + n
def steppedTwo : Prop := ∀ x : Fin (two + 1), @stepped two x = 0
def steppedDeux : Prop := ∀ x : Fin (two + 1), @stepped deux x = 0
def steppedLit : Prop := ∀ x : Fin (two + 1), @stepped 2 x = 0

end ReadbackCases.Fourth
