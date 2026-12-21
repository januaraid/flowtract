import Std
import Flowtract.Words.Sql
import Flowtract.Verify

/-! Re-review cases (reviewer's own; not committed). -/

namespace ReadbackCases.Rv2
open Flowtract.GoogleSql

/-! ## match variants -/
-- nested, inner overlapping
def mNested : Prop := ∀ a b : Nat, (match a with | 0 => (match b with | 0 => True | _ => b > 5) | _ => a > 7)
-- nested, inner non-overlapping, outer overlapping
def mNested2 : Prop := ∀ a b : Nat, (match a with | 3 => (match b with | 0 => True | k + 1 => k > 5) | _ => a > 7)
-- disjoint literals with successor
def mDisj : Prop := ∀ n : Nat, (match n with | 0 => True | k + 1 => k > 5)
def mDisj2 : Prop := ∀ n : Nat, (match n with | 0 => True | 1 => n = 1 | k + 2 => k > 5)
-- string patterns
def mStr : Prop := ∀ s : String, (match s with | "a" => True | "b" => False | _ => s.length > 5)
-- char patterns
def mChar : Prop := ∀ c : Char, (match c with | 'a' => True | _ => c.toNat > 5)
-- int patterns
def mInt : Prop := ∀ i : Int, (match i with | -1 => True | _ => i > 5)
def mIntDisj : Prop := ∀ i : Int, (match i with | Int.ofNat k => k > 5 | Int.negSucc k => k > 6)
-- later, more specific, not redundant
def mLater : Prop := ∀ a b : Nat, (match a, b with | 0, _ => True | _, 0 => a > 5 | 1, 1 => False | _, _ => a + b > 9)
-- if let
def mIfLet : Prop := ∀ o : Option Nat, (if let some x := o then x > 5 else True)
def mIfLet0 : Prop := ∀ o : Option Nat, (if let some 0 := o then True else o ≠ none)
-- match h :
def mH : Prop := ∀ n : Nat, (match h : n with | 0 => True | k + 1 => k < n)
def mH2 : Prop := ∀ n : Nat, (match h : n with | 0 => True | _ => n ≠ 0)
-- dependent discriminant
def mDep : Prop := ∀ (n : Nat) (h : n > 0), (match n, h with | 1, _ => True | k + 2, _ => k > 5)
def mDep2 : Prop := ∀ (n : Nat) (v : Fin (n + 1)), (match n, v with | 0, _ => True | _, ⟨0, _⟩ => False | _, ⟨k + 1, _⟩ => k > 5)
-- value position
def vOver : Prop := ∀ n : Nat, (match n with | 3 => 1 | _ => 2) = 2
def vDisj : Prop := ∀ n : Nat, (match n with | 0 => 1 | _ + 1 => 2) = 2
def vOpt : Prop := ∀ o : Option Nat, (match o with | some 0 => 0 | some x => x | none => 7) > 0
-- bool
def mBool : Prop := ∀ b c : Bool, (match b, c with | true, _ => True | _, true => False | false, false => True)
-- list patterns overlapping by length
def mList2 : Prop := ∀ l : List Nat, (match l with | [] => True | [x] => x > 1 | x :: y :: _ => x > y)
def mList3 : Prop := ∀ l : List Nat, (match l with | [x, y] => x > y | _ :: _ => False | [] => True)
-- match on a structure with a field literal
structure S where
  a : Nat
  b : Bool
def mStruct : Prop := ∀ s : S, (match s with | ⟨0, _⟩ => True | ⟨_, true⟩ => s.a > 5 | ⟨_, false⟩ => False)

/-! ## BEq variants -/
structure T where
  n : Nat
deriving DecidableEq
-- derived DecidableEq gives the lawful BEq
def beqDer : Prop := ∀ a b : T, (a == b) = true → a = b
-- a structure with a derived BEq (structural, but no LawfulBEq instance)
structure V where
  n : Nat
deriving BEq
def beqDerBEq : Prop := ∀ a b : V, (a == b) = (a.n == b.n)
-- a custom instance on Nat given inline
def beqInline : Prop := ∀ a b : Nat, @BEq.beq Nat ⟨fun x y => x % 2 == y % 2⟩ a b = true
def countInline : Prop := ∀ (l : List Nat) (a : Nat), @List.count Nat ⟨fun x y => x % 2 == y % 2⟩ a l ≤ 1
-- a local instance argument
def beqLocal : Prop := ∀ (i : BEq Nat) (a b : Nat), @BEq.beq Nat i a b = true → a = b
def countLocal : Prop := ∀ (i : BEq Nat) (l : List Nat) (a : Nat), @List.count Nat i a l ≤ 1
-- a local instance with a local lawful instance
def beqLocalLawful : Prop := ∀ (i : BEq Nat) (_ : @LawfulBEq Nat i) (a b : Nat), @BEq.beq Nat i a b = true → a = b
-- a polymorphic one
def beqPoly : Prop := ∀ (α : Type) [BEq α] (a b : α), (a == b) = true → a = b
def beqPolyLawful : Prop := ∀ (α : Type) [BEq α] [LawfulBEq α] (a b : α), (a == b) = true → a = b
-- Float (not lawful)
def beqFloat : Prop := ∀ a : Float, (a == a) = true
-- Value of the SQL model
def beqValue : Prop := ∀ a b : Value, (a == b) = true → a = b
def countRow : Prop := ∀ (t : List Row) (r : Row), t.count r ≤ 1
-- elem / List.elem / erase / lookup
def elemT : Prop := ∀ (l : List Nat) (a : Nat), l.elem a = true
def eraseN : Prop := ∀ (l : List Nat) (a : Nat), (l.erase a).length < l.length
def lookupN : Prop := ∀ (l : List (Nat × Nat)) (a : Nat), l.lookup a ≠ none
def bneLocal : Prop := ∀ (i : BEq Nat) (a b : Nat), @bne Nat i a b = true → a ≠ b
def containsLocal : Prop := ∀ (i : BEq Nat) (l : List Nat) (a : Nat), @List.contains Nat i l a = true → a ∈ l

/-! ## positions -/
def idxBang : Prop := ∀ (r : Row), r[2]! ≠ none
def idxSome : Prop := ∀ (r : Row), (r[2]?).isSome = true
def idxGetQ : Prop := ∀ (r : Row), (r.toArray)[2]? ≠ none
def idxGetD : Prop := ∀ (r : Row), r.getD 2 none ≠ none
def idxProof : Prop := ∀ (r : Row) (h : 2 < r.length), r[2] ≠ none
def idxOptIsSome : Prop := ∀ (r : Row), Option.isSome (r[2]?) = true
def idxNatList : Prop := ∀ (l : List Nat), l[2]? ≠ none
def idxNatListIsSome : Prop := ∀ (l : List Nat), l[2]?.isSome = true
def idxValSome : Prop := ∀ (r : Row), ∃ v, r[2]? = some v
def idxGetBang : Prop := ∀ (r : Row), r[2]?.get! ≠ none
def idxValNe : Prop := ∀ (r : Row), r[2]? ≠ some none
def idxValIsNone : Prop := ∀ (r : Row), r[2]?.isNone = true

/-! ## division -/
def divLit : Prop := ∀ a : Int, a / 0 = 0
def divVar : Prop := ∀ a b : Int, b * (a / b) ≤ a
def ediv : Prop := ∀ a b : Int, Int.ediv a b = a / b
def tdiv : Prop := ∀ a b : Int, Int.tdiv a b ≥ 0
def fdiv : Prop := ∀ a b : Int, Int.fdiv a b ≥ 0
def tmod : Prop := ∀ a b : Int, Int.tmod a b ≥ 0
def emod : Prop := ∀ a b : Int, Int.emod a b ≥ 0
def fmod : Prop := ∀ a b : Int, Int.fmod a b ≥ 0
def natDivF : Prop := ∀ a b : Nat, Nat.div a b = a / b
def modU8 : Prop := ∀ a b : UInt8, a % b < b
def modFin : Prop := ∀ a b : Fin 5, a % b < b
def divFin : Prop := ∀ a b : Fin 5, a / b ≤ a
def modNegLit : Prop := ∀ a : Int, a % (-3) ≥ 0
def divNegLit : Prop := ∀ a : Int, a / (-3) ≤ 0
def modPos : Prop := ∀ a b : Int, b ≠ 0 → 0 ≤ a % b
def modNat : Prop := ∀ a b : Nat, a % b < b
def divNatEq : Prop := ∀ a b : Nat, a / b * b = a

end ReadbackCases.Rv2
