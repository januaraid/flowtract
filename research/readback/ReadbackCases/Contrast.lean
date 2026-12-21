import Std
import Flowtract.Words.Sql
import Flowtract.Core.Outcome

/-!
# Contrast cases for the readings of the product

Constructed propositions, read by the product generator with the words of the product
(the import of `Flowtract.Words.Sql` loads them for all cases of this project).
`cases/must-differ.txt` lists the pairs with different meanings. `G` and `G2` are the cases
of the independent review of the phrases (docs/readback-phrase-review.md); `P` adds cases
for hidden arguments, shadowed names, orders of quantifiers and structures.
-/

namespace ReadbackCases.G
open Flowtract.GoogleSql

-- 1 negation over a quantifier / implication / disjunction
def n1a : Prop := ∀ (p : Nat → Prop), ¬ ∀ x, p x
def n1b : Prop := ∀ (p : Nat → Prop), ∀ x, ¬ p x
def n2a : Prop := ∀ (a b : Prop), ¬ (a → b)
def n2b : Prop := ∀ (a b : Prop), a → ¬ b
def n3a : Prop := ∀ (a b : Prop), ¬ (a ∨ b)
def n3b : Prop := ∀ (a b : Prop), ¬ (a ∧ b)
def n4a : Prop := ∀ (a b c : Prop), ¬ (a ∧ b ∧ c)
def n4b : Prop := ∀ (a b c : Prop), ¬ a ∧ ¬ b ∧ ¬ c
-- 2 polarity of "nothing is asked"
def e1a : Prop := ∀ (l : List Nat) (p : Nat → Prop) (q : Prop), (∀ x ∈ l, p x) → q
def e1b : Prop := ∀ (l : List Nat) (p : Nat → Prop) (q : Prop), ∀ x ∈ l, p x → q
def e2a : Prop := ∀ (l : List Nat) (p : Nat → Prop), ¬ ∀ x ∈ l, p x
def e2b : Prop := ∀ (l : List Nat) (p : Nat → Prop), ∃ x ∈ l, ¬ p x
-- 3 SQL values under negation
def v1a : Prop := ∀ (v : Value), v ≠ Value.int 3
def v1b : Prop := ∀ (v : Value), ∃ n, v = Value.int n ∧ n ≠ 3
def v2a : Prop := ∀ (v : Value) (d : Datum), v ≠ some d
def v2b : Prop := ∀ (v : Value), v ≠ none
def v3a : Prop := ∀ (o : Option Nat), o ≠ some 3
def v3b : Prop := ∀ (o : Option Nat), ∃ n, o = some n ∧ n ≠ 3
def v4a : Prop := ∀ (v : Value), ¬ ∃ n, v = Value.int n ∧ 0 < n
def v4b : Prop := ∀ (v : Value), ∃ n, v = Value.int n ∧ ¬ 0 < n
-- 4 NULL against "no value at this place"
def o1a : Prop := ∀ (r : List Value), r[2]? = none
def o1b : Prop := ∀ (r : List Value), r[2]? = some none
def o2a : Prop := ∀ (r : List Datum), r[2]? = none
def o2b : Prop := ∀ (r : List Datum) (d : Datum), r[2]? = some d
def o3 : Prop := ∀ (r : List Value), r[2]? = some Value.null
-- 5 not a standard operation?
def i1a : Prop := ∀ (a b : Nat), @HAdd.hAdd Nat Nat Nat ⟨Nat.add⟩ a b = 0
def i1b : Prop := ∀ (a b : Nat), a + b = 0
def i1c : Prop := ∀ (a b : Nat), @HAdd.hAdd Nat Nat Nat ⟨fun x _ => x⟩ a b = 0
def i2a : Prop := ∀ (a b : List Nat), @HAppend.hAppend (List Nat) (List Nat) (List Nat) ⟨fun x _ => x⟩ a b = a
def i2b : Prop := ∀ (a b : List Nat), a ++ b = a
def i3a : Prop := ∀ (a b : String), @HAppend.hAppend String String String ⟨fun x _ => x⟩ a b = a
def i3b : Prop := ∀ (a b : String), a ++ b = a
def i4 : Prop := ∀ (a b : Array Nat), a ++ b = a
-- 6 numbers of other types
def f1 : Prop := (7 : Fin 5) = 2
def f2 : Prop := (300 : UInt8) = 44
def f3 : Prop := (3 : Fin 5) - 4 = 4
def f4 : Prop := (7 : Rat) / 2 = 3
-- 7 Nat / Int
def d1n : Prop := ∀ (a b : Nat), a / b = 0
def d1i : Prop := ∀ (a b : Int), a / b = 0
def d2n : Prop := ∀ (a b : Nat), a % b = 0
def d2i : Prop := ∀ (a b : Int), a % b = 0
def d3 : Prop := (-7 : Int) / 2 = -4
def d4 : Prop := (-7 : Int) % 2 = 1
def d5 : Prop := ∀ (a b : Int), Int.tdiv a b = 0
def s1 : Prop := ∀ (a b c : Nat), a - b + c = 0
def s2 : Prop := ∀ (a b c : Nat), a - b - c = 0
def s3 : Prop := ∀ (a b : Int), -a - b = - -7
def s4 : Prop := ∀ (a b c : Nat), a * b % c = 0
def s5 : Prop := ∀ (a b c : Nat), a * (b % c) = 0
structure R where
  amount : Int
def s6 : Prop := ∀ (r : R), - r.amount = 3
def c1 : Prop := ∀ (i : Int), i.toNat = 0
-- 8 one line
def l1 : Prop := ∀ (f : Prop → Nat) (a b : Nat), f (¬ a = b) = 0
def l2 : Prop := ∀ (f : Prop → Nat) (b : Bool), f (¬ b ≠ true) = 0
def l3 : Prop := ∀ (f : Prop → Nat) (p : Nat → Prop), f (¬ ∀ x, p x) = 0
def l4 : Prop := ∀ (f : Prop → Nat) (a b c : Prop), f (a → b → c) = 0
def l5 : Prop := ∀ (f : Prop → Nat) (a b c : Prop), f ((a → b) → c) = 0
def l6 : Prop := ∀ (f : Prop → Nat) (a b c : Nat), f (a = b ↔ b = c) = 0
def l7 : Prop := ∀ (f : Prop → Nat) (a b c : Nat), f (a ≤ b ∨ b < c ∨ c = a) = 0
def l8 : Prop := ∀ (f : Prop → Nat) (p : Nat → Prop), f (∃ x, p x) = 0
def l9 : Prop := ∀ (a b : Nat), 0 < (if a = b then 1 else 2)
def l10 : Prop := ∀ (a b : Nat), decide (a < b) = true
def l11 : Prop := ∀ (a b : Nat), decide (a < b) ≠ true
def l12 : Prop := ∀ (f : Prop → Nat), f True = f False
-- 9 order and necessary / sufficient
def q1 : Prop := ∀ (x : Int), 0 < x
def q2 : Prop := ∀ (x : Int), 0 ≤ x
def q3 : Prop := ∀ (x : Int), ¬ x ≤ 0
def q4 : Prop := ∀ (x : Int), x < 0
def q5 : Prop := ∀ (x : Int), x ≤ 0
def q6 : Prop := ∀ (a b : String), a < b
def q7 : Prop := ∀ (a b : String), a ≤ b
def q8 : Prop := ∀ (x : Int), 0 > x
def q9 : Prop := ∀ (x : Int), 0 ≥ x
def m1 : Prop := ∀ (a b : Prop), a → b
def m2 : Prop := ∀ (a b : Prop), b → a
def m3 : Prop := ∀ (a b : Prop), a ↔ b
def m4 : Prop := ∀ (a b c : Prop), a → b → c
def m5 : Prop := ∀ (a b c : Prop), (a → b) → c
-- 10 lists and sets
def t1 : Prop := ∀ (s t : List Nat), s ⊆ t
def t2 : Prop := ∀ (m : Std.HashSet Nat) (x : Nat), x ∈ m
instance : HasSubset String := ⟨fun a b => a.length ≤ b.length⟩
def t3 : Prop := ∀ (s t : String), s ⊆ t
def t4 : Prop := ∀ (l : List Nat) (x y : Nat), x < l.count y
def t5 : Prop := ∀ (l : List Nat) (x y : Nat), l.count x ≤ l.count y
def t6 : Prop := ∀ (l : List Nat) (p : Nat → Bool), l.filter p = []
def t7 : Prop := ∀ (l : List Nat), l.any (fun x => 2 == x) = true
def t8 : Prop := ∀ (l : List Nat), l.all (fun x => 2 == x) = true
def t9 : Prop := ∀ (l m : List Nat) (x : Nat), x ∈ l.map (fun y => y + 1) ++ m
def t10 : Prop := ∀ (l m : List Nat), l.Perm m
def t11 : Prop := ∀ (l : List Nat), l.Nodup
def t12 : Prop := ∀ (l : List Nat) (n : Nat), l.take (n + 1) = l
def t13 : Prop := ∀ (p : (Nat × Nat) × Nat), p.1.2 = p.2
def t14 : Prop := ∀ (x : Nat) (l : List Nat), (x :: l).length = 0
def t15 : Prop := ∀ (b c : Bool), (!b && (b || c)) = true
def t16 : Prop := ∀ (a b : String), (a != b) = true
def t17 : Prop := ∀ (m : Std.HashMap Nat Nat), m[1]? = some 1
def t18 : Prop := ∀ (r : R), r = { amount := 3 }
def t19 : Prop := ∀ (u : Unit), u = ()
def t20 : Prop := ∀ (o : Option Nat), o.isSome = true ∧ o.isNone = false
def t21 : Prop := ∃ (x y : Nat), x < y
def t22 : Prop := ∃ (x : Nat), ∀ y, x ≤ y
def t23 : Prop := ∀ (y : Nat), ∃ x, x ≤ y
-- NULL words
def z1a : Prop := ∀ (v : Option Value), v = some none
def z1b : Prop := ∀ (v : Option Value), v = some Value.null
def z2 : Prop := ∀ (v : Value) (d : Datum), v = some d
def u1 : Prop := ∀ (o : Flowtract.Outcome Nat), o ≠ .failure ∧ o ≠ .divergence ∧ o = .success 1
def u2 : Prop := ∀ (n : Nat), (n : Int) - 1 < 0
end ReadbackCases.G

namespace ReadbackCases.G2
open Flowtract.GoogleSql
abbrev Amt := Nat
abbrev Amts := List Nat
def a1 : Prop := ∀ (x y : Amt), x - y = 0
def a2 : Prop := ∀ (x y : Nat), x - y = 0
def a3 : Prop := ∀ (x y : Amt), x + y = y
def a4 : Prop := ∀ (x y : Amts), x ++ y = y
def a5 : Prop := ∀ (x y : List Nat), x ++ y = y
def a6 : Prop := ∀ (x y : Amt), x < y
def a7 : Prop := ∀ (x : Amt), x = 3
-- vacuous range
def b1 : Prop := ∀ (p : Nat → Prop), ¬ ∀ x ∈ ([] : List Nat), p x
def b2 : Prop := ∀ (p : Nat → Prop) (q : Prop), (∀ x ∈ ([] : List Nat), p x) → q
-- "a row exists" against "all rows"
def b3 : Prop := ∀ (p q : Nat → Prop), ∃ x, p x → q x
def b4 : Prop := ∀ (p q : Nat → Prop), ∃ x, p x ∧ q x
-- necessary / sufficient
def b5 : Prop := ∀ (l : List Nat) (p : Nat → Prop) (x : Nat), x ∈ l → p x
def b6 : Prop := ∀ (l : List Nat) (p : Nat → Prop) (x : Nat), p x → x ∈ l
def b7 : Prop := ∀ (l : List Nat) (p : Nat → Prop) (x : Nat), x ∈ l ↔ p x
-- negation in one line
def c1 : Prop := ∀ (f : Prop → Nat) (a b : Prop), f (¬ (a ∧ b)) = 0
def c2 : Prop := ∀ (f : Prop → Nat) (a b : Prop), f (¬ a ∧ b) = 0
def c3 : Prop := ∀ (f : Prop → Nat) (a b : Prop), f (¬ (a ∨ b)) = 0
def c4 : Prop := ∀ (f : Prop → Nat) (p : Nat → Prop), f (∀ x, ¬ p x) = 0
def c5 : Prop := ∀ (f : Prop → Nat) (p : Nat → Prop), f (¬ ∃ x, p x) = 0
def c6 : Prop := ∀ (f : Prop → Nat) (l : List Nat) (p : Nat → Prop), f (∀ x ∈ l, p x) = 0
-- counting, erased duplicates
def lax : BEq Nat := ⟨fun _ _ => true⟩
def d1 : Prop := ∀ (l : List Nat) (x : Nat), l.count x = 0
def d2 : Prop := ∀ (l : List Nat) (x : Nat), @List.count Nat lax x l = 0
def d3 : Prop := ∀ (a b : Nat), (@BEq.beq Nat lax a b) = true
def d4 : Prop := ∀ (a b : Nat), (a == b) = true
def d5 : Prop := ∀ (a b : Nat), a = b
-- named premise, structure, let, hidden argument, True/False
def e1 : Prop := ∀ (g : (n : Nat) → n ≠ 0 → Nat), ∀ n (h : n ≠ 0), g n h = 1
def e2 : Prop := ∀ (f : Prop → Nat) (g : (n : Nat) → n ≠ 0 → Nat), f (∀ n (h : n ≠ 0), g n h = 1) = 0
def e3 : Prop := ∀ (a : Nat), let b := a + 1; a < b
def e4 : Prop := ∀ (a : Prop), a ∨ True
def e5 : Prop := ∀ (a : Prop), a → False
def e6 : Prop := ∀ (a : Prop), ¬ a
def e7 : Prop := (none : Option Nat) = none
def e8 : Prop := ([] : List Nat) = []
def e9 : Prop := (List.nil : List (List Nat)) ≠ [[]]
def h {α : Type} [Inhabited α] (_ : Nat) : α := default
def e10 : Prop := (h 1 : Nat) = h 2
def e11 : Prop := ∀ (x : Nat) (m : Std.TreeMap Nat Nat), m[x]? = some 1
universe u
def e12 : Prop := Nonempty (PLift.{1} Nat)
def e13 : Prop := ∀ (v : Value), v = Value.bool true ∨ v = Value.null
def e14 : Prop := ∀ (d : Datum), d = .int 3 ∨ d = .bool false
def e15 : Prop := ∀ (v : Value), v ≠ Value.bool true
def e16 : Prop := ∀ (b : Bool), b ≠ false
def e17 : Prop := ∀ (b : Bool), ¬ b = true
def e18 : Prop := ∀ (o : Option Nat), o ≠ none
def e19 : Prop := ∀ (o : Option (Option Nat)), o = some none
def e20 : Prop := ∀ (x y z : Nat), x ≤ y ∧ y ≤ z
end ReadbackCases.G2

namespace ReadbackCases.P
open Flowtract.GoogleSql
-- shadowed names: the inner x, and the outer one
def shadowInner : Prop := ∀ x : Nat, ∃ y : Nat, ∀ x : Nat, x ≤ y
def shadowOuter : Prop := ∀ x : Nat, ∃ y : Nat, ∀ _ : Nat, x ≤ y
def shadowHyp : Prop := ∀ (x : Nat) (_ : x = 0), ∀ x : Nat, x = 0
def shadowHyp' : Prop := ∀ (x : Nat) (_ : x = 0), ∀ _ : Nat, x = 0
def shadowLet : Prop := ∀ x : Nat, let x := x + 1; x = 0
def shadowLet' : Prop := ∀ x : Nat, let _y := x + 1; x = 0
-- an argument that is not written
def pick {n : Nat} (m : Nat) : Nat := n + m
def hiddenOne : Prop := ∀ m : Nat, pick (n := 1) m = 0
def hiddenTwo : Prop := ∀ m : Nat, pick (n := 2) m = 0
-- orders of quantifiers, three deep
def order1 : Prop := ∀ a : Nat, ∃ b : Nat, ∀ c : Nat, a + b ≤ c
def order2 : Prop := ∃ b : Nat, ∀ a : Nat, ∀ c : Nat, a + b ≤ c
def order3 : Prop := ∀ a : Nat, ∀ c : Nat, ∃ b : Nat, a + b ≤ c
-- one amount for all rows, or one for each
def perRow : Prop := ∀ (t : Table), ∀ r ∈ t, ∃ n, r[0]? = some (Value.int n)
def forTable : Prop := ∀ (t : Table), ∃ n, ∀ r ∈ t, r[0]? = some (Value.int n)
-- NULL, not positive, not present
def notPositive : Prop := ∀ (v : Value), ¬ ∃ n, v = Value.int n ∧ 0 < n
def presentNotPositive : Prop := ∀ (v : Value), ∃ n, v = Value.int n ∧ n ≤ 0
def isNull : Prop := ∀ (v : Value), v = Value.null
def notZero : Prop := ∀ (r : Row), r[1]? ≠ some (Value.int 0)
def notNull : Prop := ∀ (r : Row), r[1]? ≠ some Value.null
def nullAt : Prop := ∀ (r : Row), r[1]? = some Value.null
def absentAt : Prop := ∀ (r : Row), r[1]? = none
-- changes of a structure, and cases
structure S where
  a : Nat
  b : Nat
def setA : Prop := ∀ s : S, { s with a := 1 } = s
def setB : Prop := ∀ s : S, { s with b := 1 } = s
def caseSome : Prop := ∀ o : Option Nat, match o with | some n => n = 0 | none => True
def caseNone : Prop := ∀ o : Option Nat, match o with | some _ => True | none => False
def caseOrder : Prop := ∀ a b : Nat, match a, b with | 0, _ => True | _, 0 => False | _, _ => a = b
def caseOrder' : Prop := ∀ a b : Nat, match a, b with | _, 0 => False | 0, _ => True | _, _ => a = b
-- the parts of a premise
def premNested : Prop := ∀ (l : List Nat) (q : Prop), (∀ x ∈ l, x = 0 → q) → q
def premFlat : Prop := ∀ (l : List Nat) (q : Prop), (∀ x ∈ l, x = 0) → q → q
def onlyIf : Prop := ∀ (r : Row) (t : Table), r ∈ t → r.length = 3
def ifOnly : Prop := ∀ (r : Row) (t : Table), r.length = 3 → r ∈ t
def iffBoth : Prop := ∀ (r : Row) (t : Table), r ∈ t ↔ r.length = 3
end ReadbackCases.P
