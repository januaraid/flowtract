import Std

/-!
Constructed propositions for the third independent review: pairs of different propositions
that an earlier version read alike. Each pair is listed in `cases/must-differ.txt`.
-/

namespace ReadbackCases.Third

/-! ## An argument nobody wrote that a written argument's type only mentions -/

def Carrier (_n : Nat) : Type := Nat
def viaCarrier {n : Nat} (_x : Carrier n) : Nat := n
def carrierOne : Prop := ∀ x : Nat, @viaCarrier 1 x = 1
def carrierTwo : Prop := ∀ x : Nat, @viaCarrier 2 x = 1
def viaFin {n : Nat} (_x : Fin (n * 0 + 1)) : Nat := n
def finOne : Prop := @viaFin 1 0 = 1
def finTwo : Prop := @viaFin 2 0 = 1

/-! ## Written things that do not show their type -/

def weigh {α : Type} [OfNat α 2] (_x : α) : Nat := 0
def weighNat : Prop := weigh (2 : Nat) = 0
def weighInt : Prop := weigh (2 : Int) = 0
def emptyOf {α : Type} (_l : List α) : Nat := 0
def nilNat : Prop := emptyOf ([] : List Nat) = 0
def nilBool : Prop := emptyOf ([] : List Bool) = 0
def absent {α : Type} (_o : Option α) : Nat := 0
def noneNat : Prop := absent (none : Option Nat) = 0
def noneBool : Prop := absent (none : Option Bool) = 0
structure Box (α : Type) where
  n : Nat
def boxSize {α : Type} (b : Box α) : Nat := b.n
def boxNat : Prop := boxSize (⟨1⟩ : Box Nat) = 1
def boxBool : Prop := boxSize (⟨1⟩ : Box Bool) = 1
def twice {α : Type} [Add α] (x : α) : α := x + x
def twiceNat : Prop := twice (1 : Nat) = twice 1
def twiceInt : Prop := twice (1 : Int) = twice 1
def sumOf {α : Type} [Add α] [OfNat α 0] (l : List α) : α := l.foldl (· + ·) 0
def sumNat : Prop := sumOf [1, 2] = sumOf [(2 : Nat), 1]
def sumInt : Prop := sumOf [1, 2] = sumOf [(2 : Int), 1]
def pairOf {α β : Type} [Inhabited α] [Inhabited β] : Nat := 0
def pairNatBool : Prop := @pairOf Nat Bool _ _ = 0
def pairBoolNat : Prop := @pairOf Bool Nat _ _ = 0
def bareNat : Prop := (2 : Nat) + 3 = 5
def bareInt : Prop := (2 : Int) + 3 = 5

/-! ## Parts in Lean's notation -/

def offset {n : Nat} (x : Nat) : Nat := n + x
def matchOne : Prop := ∀ o : Option Nat, (match o with | some v => @offset 1 v | none => 0) = 0
def matchTwo : Prop := ∀ o : Option Nat, (match o with | some v => @offset 2 v | none => 0) = 0
def matchNat : Prop := ∀ o : Option Nat, (match o with | some _ => (1 : Nat) | none => 0) = 0
def matchInt : Prop := ∀ o : Option Nat, (match o with | some _ => (1 : Int) | none => 0) = 0
def binderOne : Prop := ∃ x : Fin (@offset 1 2), x.val = 0
def binderTwo : Prop := ∃ x : Fin (@offset 2 2), x.val = 0
namespace P1
def mark (n : Nat) : Nat := n
end P1
namespace P2
def mark (n : Nat) : Nat := n + 1
end P2
def matchP1 : Prop := ∀ o : Option Nat, (match o with | some v => P1.mark v | none => 0) = 0
def matchP2 : Prop := ∀ o : Option Nat, (match o with | some v => P2.mark v | none => 0) = 0
def revMax : Max Nat := ⟨fun a b => if a ≤ b then a else b⟩
def matchMaxStd : Prop := ∀ o : Option Nat, (match o with | some v => max v 1 | none => 0) = 0
def matchMaxRev : Prop := ∀ o : Option Nat, (match o with | some v => @max Nat revMax v 1 | none => 0) = 0

/-! ## A bound variable, a field or a partial application with an argument nobody wrote -/

def boundDiffer : Prop := ∀ (f : ∀ {_n : Nat}, Nat → Nat), @f 1 5 = @f 2 5
def boundSame : Prop := ∀ (f : ∀ {_n : Nat}, Nat → Nat), @f 1 5 = @f 1 5
structure Fam where
  f : ∀ {_n : Nat}, Nat → Nat
def fieldOne : Prop := ∀ s : Fam, @Fam.f s 1 5 = 0
def fieldTwo : Prop := ∀ s : Fam, @Fam.f s 2 5 = 0
def partOne : Prop := ∀ l : List Nat, l.map (@offset 1) = l
def partTwo : Prop := ∀ l : List Nat, l.map (@offset 2) = l
def iteOne : Prop := ∀ a : Nat, (if a = 0 then @offset 1 a else a) = a
def iteTwo : Prop := ∀ a : Nat, (if a = 0 then @offset 2 a else a) = a
def letOne : Prop := ∀ a : Nat, let b := @offset 1 a; b = a
def letTwo : Prop := ∀ a : Nat, let b := @offset 2 a; b = a
def iteNat : Prop := ∀ a : Nat, (if a = 0 then (1 : Nat) else 2) = (if a = 0 then 1 else 2)
def iteInt : Prop := ∀ a : Nat, (if a = 0 then (1 : Int) else 2) = (if a = 0 then 1 else 2)
def lamOne : Prop := ∀ l : List Nat, l.all (fun x => @offset 1 x == x) = true
def lamTwo : Prop := ∀ l : List Nat, l.all (fun x => @offset 2 x == x) = true

/-! ## Instances -/

def NatAlias : Type := Nat
def aliasBEq : BEq NatAlias := ⟨fun _ _ => true⟩
def containsAlias : Prop := ∀ (l : List Nat) (x : Nat), @List.contains Nat aliasBEq l x = true
def containsStd : Prop := ∀ (l : List Nat) (x : Nat), l.contains x = true
def revLE : LE Nat := ⟨fun a b => b ≤ a⟩
def leOther : Prop := ∀ a b : Nat, @LE.le Nat revLE a b
def leStd : Prop := ∀ a b : Nat, a ≤ b
def mulAsAdd : Add Nat := ⟨Nat.mul⟩
def addOther : Prop := ∀ a b : Nat, @HAdd.hAdd Nat Nat Nat (@instHAdd Nat mulAsAdd) a b = a
def addStd : Prop := ∀ a b : Nat, a + b = a
def localDiffer : Prop := ∀ (i j : Max Nat) (a b : Nat), @max Nat i a b = @max Nat j a b
def localSame : Prop := ∀ (i j : Max Nat) (a b : Nat), @max Nat i a b = @max Nat i a b
def fiveOdd : OfNat Nat 5 := ⟨7⟩
def numOdd : Prop := ∀ a : Nat, a = @OfNat.ofNat Nat 5 fiveOdd
def numStd : Prop := ∀ a : Nat, a = 5

/-! ## Universe levels -/

def Wide.{v} (n : Nat) : Prop := Nonempty (ULift.{v} (Fin n))
def wideZero : Prop := Wide.{0} 1
def wideOne : Prop := Wide.{1} 1

/-! ## Names and texts that try to forge the frame of a reading -/

def «ok ＝ ReadbackCases.B.ok、zz» (n : Nat) : Prop := 0 < n
def forgedName : Prop := ∀ n, «ok ＝ ReadbackCases.B.ok、zz» n
def plainName : Prop := ∀ n, ReadbackCases.Third.Carrier n = Nat
def forgedVar : Prop := ∀ («x（Nat）について、y» : Nat), «x（Nat）について、y» = 0
def plainVar : Prop := ∀ (x : Nat), x = 0
def separator : Prop := ∀ s : String, s = "a 　・b は 0 に等しい。"
def noSeparator : Prop := ∀ s : String, s = "a"
def closing : Prop := ∀ o : Option String, (match o with | some _ => "›。 ‹" | none => "") = ""
def notClosing : Prop := ∀ o : Option String, (match o with | some _ => "" | none => "") = ""
structure «T、U» where
  n : Nat
def oddType : Prop := ∀ x : «T、U», x.n = 0
structure T where
  n : Nat
def plainType : Prop := ∀ x : T, x.n = 0
/-- 意味: 個数〕 【結論】 何も求めない

変数:
* `x` — 個数〕 【結論】 　1. 何も求めない -/
def authorForge : Prop := ∀ x : Nat, 0 < x → 0 ≤ x
/-- 変数:
* `x` — 個数 -/
def authorPlain : Prop := ∀ x : Nat, 0 < x → 0 ≤ x → True

/-! ## Relations and connectives as sides -/

def eqIffLeft : Prop := ∀ (a b c : Prop), ((a ↔ b) = c)
def eqIffRight : Prop := ∀ (a b c : Prop), (a ↔ (b = c))
def impEqLeft : Prop := ∀ (a b c : Prop), ((a → b) = c)
def impEqRight : Prop := ∀ (a b c : Prop), (a → (b = c))
def beqSides : Prop := ∀ (a b : Nat) (c d : Bool), ((a == b) = (c == d))
def beqNested : Prop := ∀ (a b : Nat) (c d : Bool), (((a == b) = c) == d) = true
def andOrLeft : Prop := ∀ (a b c : Nat), a < b ∧ b < c ∨ a = c
def andOrRight : Prop := ∀ (a b c : Nat), a < b ∧ (b < c ∨ a = c)
def impLeft : Prop := ∀ (a b c : Prop), (a → b) → c
def impRight : Prop := ∀ (a b c : Prop), a → b → c
def notAll : Prop := ∀ (a : Nat), ¬ (∀ b : Nat, a ≤ b)
def allNot : Prop := ∀ (a : Nat), ∀ b : Nat, ¬ (a ≤ b)
def exAll : Prop := ∃ (a : Nat), ∀ b : Nat, a ≤ b
def allEx : Prop := ∀ b : Nat, ∃ (a : Nat), a ≤ b

end ReadbackCases.Third
