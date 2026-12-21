import Flowtract.Spec
import Flowtract.Verify
import Flowtract.Reading.Vocabulary

/-! Constructed propositions for the names of columns and for values that are stated and named
(`Generator/Reading/Columns.lean`, `reading_intro`). Two tables have the same column names at
other positions; one name is declared twice with another order; one has a column the value model
leaves out. Constructed propositions, not a specification. -/
namespace ReadbackCases.Columns

open Flowtract Flowtract.GoogleSql

def inputs : List Schema.Table := [
  { table := "t.a", columns := [{ name := "id", type := .int64 }, { name := "at", type := .timestamp }, { name := "amount", type := .int64 }] },
  { table := "t.b", columns := [{ name := "amount", type := .int64 }, { name := "id", type := .int64 }] },
  { table := "t.twice", columns := [{ name := "id", type := .int64 }, { name := "amount", type := .int64 }] }]
/-- The same table name with another order: no name of `t.twice` is used. -/
def other : Schema.Table := { table := "t.twice", columns := [{ name := "amount", type := .int64 }, { name := "id", type := .int64 }] }

-- the same position of two tables, and two positions that bear one name
def a1 : Prop := ∀ db : Database, ∀ t, db "t.a" = some t → ∀ r ∈ t, r[1]? ≠ some none
def b1 : Prop := ∀ db : Database, ∀ t, db "t.b" = some t → ∀ r ∈ t, r[1]? ≠ some none
def a0 : Prop := ∀ db : Database, ∀ t, db "t.a" = some t → ∀ r ∈ t, r[0]? ≠ some none
def b0 : Prop := ∀ db : Database, ∀ t, db "t.b" = some t → ∀ r ∈ t, r[0]? ≠ some none
-- no declared column there; a table whose declarations disagree; a table nobody declares
def a2 : Prop := ∀ db : Database, ∀ t, db "t.a" = some t → ∀ r ∈ t, r[2]? ≠ some none
def twice0 : Prop := ∀ db : Database, ∀ t, db "t.twice" = some t → ∀ r ∈ t, r[0]? ≠ some none
def twice1 : Prop := ∀ db : Database, ∀ t, db "t.twice" = some t → ∀ r ∈ t, r[1]? ≠ some none
-- a row of two tables at once: no name is used
def both0 : Prop := ∀ db : Database, ∀ t u, db "t.a" = some t → db "t.b" = some u → ∀ r, r ∈ t → r ∈ u → r[0]? ≠ some none
def both1 : Prop := ∀ db : Database, ∀ t u, db "t.a" = some t → db "t.b" = some u → ∀ r, r ∈ t → r ∈ u → r[1]? ≠ some none
-- what one alternative says of a table does not count in the other
def orLeak0 : Prop := ∀ (db : Database) (t : Table) (r : Row), r ∈ t → db "t.a" = some t ∨ r[0]? = some none
def orLeak1 : Prop := ∀ (db : Database) (t : Table) (r : Row), r ∈ t → db "t.a" = some t ∨ r[1]? = some none
-- the content of a database computed from another one is of no declared table
def emptied (db : Database) : Database := fun n => if n = "t.a" then some [] else db n
def computed0 : Prop := ∀ db : Database, ∀ t, emptied db "t.a" = some t → ∀ r ∈ t, r[0]? ≠ some none
-- two row variables, each of a table of its own; a name nobody declares; a variable that is none
def twoRows (a b : Row) : Prop := a[1]? = b[1]?
def twoRowsSwapped (a b : Row) : Prop := a[1]? = b[1]?
reading_rows twoRows : a => "t.a", b => "t.b"
reading_rows twoRowsSwapped : a => "t.b", b => "t.a"
def rowsUnknown (a : Row) : Prop := a[1]? = none
reading_rows rowsUnknown : z => "t.a"
-- functions over the rows
def keyA : Prop := ∀ db : Database, ∀ t, db "t.a" = some t → (t.map fun r => r[0]?).Nodup
def keyB : Prop := ∀ db : Database, ∀ t, db "t.b" = some t → (t.map fun r => r[0]?).Nodup
def keyTwo : Prop := ∀ db : Database, ∀ t, db "t.a" = some t → (t.map fun r => (r[0]?, r[1]?)).Nodup
def keyTwoSwapped : Prop := ∀ db : Database, ∀ t, db "t.a" = some t → (t.map fun r => (r[1]?, r[0]?)).Nodup

-- a value that is there and named: the order, what it is said of, a negation, a second value
def v1 (r : Row) : Prop := ∃ n : Int, r[0]? = some (Value.int n) ∧ 0 < n
def v1swapped (r : Row) : Prop := ∃ n : Int, 0 < n ∧ r[0]? = some (Value.int n)
def v1bool (r : Row) : Prop := ∃ b : Bool, r[0]? = some (Value.bool b) ∧ b = true
def v2 (r : Row) : Prop := ∃ n : Int, r[0]? = some (Value.int n) ∧ ∃ m : Int, r[1]? = some (Value.int m) ∧ n < m
def v2other (r : Row) : Prop := ∃ n : Int, r[0]? = some (Value.int n) ∧ ∃ m : Int, r[1]? = some (Value.int m) ∧ m < n
def vNot (r : Row) : Prop := ¬ ∃ n : Int, r[0]? = some (Value.int n) ∧ 0 < n
def vNotIn (r : Row) : Prop := ∃ n : Int, r[0]? = some (Value.int n) ∧ ¬ 0 < n
def vPremise (r : Row) (p : Prop) : Prop := (∃ n : Int, r[0]? = some (Value.int n) ∧ 0 < n) → p
def vConclusion (r : Row) (p : Prop) : Prop := p → ∃ n : Int, r[0]? = some (Value.int n) ∧ 0 < n
def vSelf (f : Row → Option Nat) (r : Nat → Row) : Prop := ∃ n : Nat, f (r n) = some n ∧ 0 < n
def vOr (r : Row) (p : Prop) : Prop := p ∨ ∃ n : Int, r[0]? = some (Value.int n) ∧ 0 < n
def vAnd (r : Row) (p : Prop) : Prop := (∃ n : Int, r[0]? = some (Value.int n) ∧ 0 < n) ∧ p
def vAndIn (r : Row) (p : Prop) : Prop := ∃ n : Int, r[0]? = some (Value.int n) ∧ 0 < n ∧ p

-- the names a requirement statement states for its final table; two columns of one type exchanged;
-- two statements about one table that disagree: no name is used
def out1 : ReqDef := { target := "t.out1", columns := [⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩], post := fun _ t => ∀ r ∈ t, r[0]? ≠ some none }
def out2 : ReqDef := { target := "t.out2", columns := [⟨"customer_id", .int64⟩, ⟨"order_id", .int64⟩], post := fun _ t => ∀ r ∈ t, r[0]? ≠ some none }
def out3 : ReqDef := { target := "t.out3", columns := [⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩], post := fun _ t => ∀ r ∈ t, r[0]? ≠ some none }
def out3other : ReqDef := { target := "t.out3", columns := [⟨"customer_id", .int64⟩, ⟨"order_id", .int64⟩], post := fun _ t => ∀ r ∈ t, r[0]? ≠ some none }

-- premises about tables, for `Generator.Premises`
def premKey : AssumptionDef := { tables := ["t.a"], pred := fun db => ∃ t, db "t.a" = some t ∧ (t.map fun r => (r[0]?, r[1]?)).Nodup }
def premRef : AssumptionDef := { tables := ["t.a", "t.b"], pred := fun db => ∃ t u, db "t.a" = some t ∧ db "t.b" = some u ∧
  ∀ r ∈ t, ∃ s ∈ u, s[1]? = r[0]? }
def premWhole : AssumptionDef := { tables := ["t.a"], pred := fun db => ∃ t, db "t.a" = some t ∧ t.Nodup }
def premCount : AssumptionDef := { tables := ["t.a"], pred := fun db => ∃ t, db "t.a" = some t ∧ t.length ≤ 10 }
def premOpen : AssumptionDef := { tables := ["t.a"], pred := fun db => ∀ n, db n = none }

end ReadbackCases.Columns

/-! What holds otherwise: the last branch of a case distinction that is read in order. -/
namespace ReadbackCases.Columns
def oth (a b : Option Nat) : Bool := match a, b with | some x, some 0 => x == 1 | _, _ => false
def othTrue (a b : Option Nat) : Bool := match a, b with | some x, some 0 => x == 1 | _, _ => true
def othUses (a b : Option Nat) : Bool := match a, b with | some x, some 0 => x == 1 | _, y => y.isNone
def othProp (a : Option Nat) (p q : Prop) : Prop := match a with | some 0 => p | _ => q
def othPropSwapped (a : Option Nat) (p q : Prop) : Prop := match a with | some 0 => q | _ => p
def othThree (a : Nat) (p q r : Prop) : Prop := match a with | 0 => p | 1 => q | _ => r
def othThreeOrder (a : Nat) (p q r : Prop) : Prop := match a with | 1 => q | 0 => p | _ => r
end ReadbackCases.Columns

/-! A number on one side of a comparison: which side, which order, strict or not. -/
namespace ReadbackCases.Columns
def numLe (x : Int) : Prop := 100 ≤ x
def leNum (x : Int) : Prop := x ≤ 100
def geNum (x : Int) : Prop := x ≥ 100
def numGe (x : Int) : Prop := 100 ≥ x
def numLt (x : Int) : Prop := 100 < x
def ltNum (x : Int) : Prop := x < 100
def gtNum (x : Int) : Prop := x > 100
def zeroLe (x : Int) : Prop := 0 ≤ x
def zeroLt (x : Int) : Prop := 0 < x
def negLe (x : Int) : Prop := -100 ≤ x
def natLe (x : Nat) : Prop := 100 ≤ x
def numNum : Prop := (100 : Int) ≤ 200
def numNumSwapped : Prop := (200 : Int) ≤ 100
def numSum (x y : Int) : Prop := 100 ≤ x + y
end ReadbackCases.Columns

/-! A database computed from another one has no declared columns; a statement whose column names
cannot be read leaves its table with positions, for every statement about it. -/
namespace ReadbackCases.Columns
open Flowtract Flowtract.GoogleSql
def swapDb (db : Database) : Database := fun n => (db n).map (·.map List.reverse)
def dbLet : Prop := ∀ db : Database, let d := swapDb db; ∀ t, d "t.out1" = some t → ∀ r ∈ t, r[1]? ≠ some none
def dbHave : Prop := ∀ db : Database, have d := swapDb db; ∀ t, d "t.out1" = some t → ∀ r ∈ t, r[1]? ≠ some none
def dbEq : Prop := ∀ db d : Database, d = swapDb db → ∀ t, d "t.out1" = some t → ∀ r ∈ t, r[1]? ≠ some none
def dbEqInside : Prop := ∀ db d : Database, (d = swapDb db ∧ db "t.out1" ≠ none) → ∀ t, d "t.out1" = some t → ∀ r ∈ t, r[1]? ≠ some none
def dbEqLater : Prop := ∀ db d : Database, ∀ t, d "t.out1" = some t → ∀ r ∈ t, r[1]? ≠ some none → d = swapDb db → False
def dbPlain : Prop := ∀ d : Database, ∀ t, d "t.out1" = some t → ∀ r ∈ t, r[1]? ≠ some none
def computedName (s : String) : String := s ++ "x"
def out4 : ReqDef := { target := "t.out4", columns := [⟨computedName "a", .int64⟩, ⟨"b", .int64⟩], post := fun _ t => ∀ r ∈ t, r[0]? ≠ some none }
def out4other : ReqDef := { target := "t.out4", columns := [⟨"b", .int64⟩, ⟨"a", .int64⟩], post := fun _ t => ∀ r ∈ t, r[0]? ≠ some none }
end ReadbackCases.Columns
