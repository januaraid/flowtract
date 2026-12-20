import Flowtract.Spec
import Generator.Premises

/-!
Which columns a premise reads (`Generator.Premises.dependsOn`): the estimate may name too many
columns and never too few. The expected answers stand beside the premises; a difference fails the
build of this module. Constructed premises, and a finite number of them: no proof.
-/
namespace ReadbackCases.Premises
open Flowtract Flowtract.Sql Lean Meta

/-- A premise about the table `t.a`, if it is there. -/
def on (p : Table → Prop) : AssumptionDef := { tables := ["t.a"], pred := fun db => ∀ t, db "t.a" = some t → p t }

def pick (rows : List Row) : Option Row := rows.find? fun r => r[1]? == some none
def amount (r : Row) : Option Value := r[2]?

-- a row that is found: whether column 0 of it is 1 depends on columns 0 and 1, and the row stands for all of them
def found : AssumptionDef := on fun t => ∀ r, t.find? (fun r => r[1]? == some none) = some r → r[0]? = some (Value.int 1)
def foundByOwn : AssumptionDef := on fun t => ∀ r, pick t = some r → r[0]? = some (Value.int 1)
def first : AssumptionDef := on fun t => ∀ r, t.head? = some r → r[0]? = some (Value.int 1)
def last : AssumptionDef := on fun t => ∀ r, t.getLast? = some r → r[0]? = some (Value.int 1)
def nth : AssumptionDef := on fun t => ∀ r, t[3]? = some r → r[0]? = some (Value.int 1)
def folded : AssumptionDef := on fun t => t.foldl (fun n r => if r[1]? == some none then n + 1 else n) 0 ≤ 5
-- another order of the same rows
def reversed : AssumptionDef := on fun t => ∀ r ∈ t.reverse, r[0]? = some (Value.int 1)
def compared : AssumptionDef := on fun t => ∀ r ∈ t, r = [Value.int 1, none]
def noRepeat : AssumptionDef := on fun t => t.Nodup
def kept : AssumptionDef := on fun t => (t.filter fun r => r[1]? == some none).Nodup
def byIndex : AssumptionDef := on fun t => ∀ r ∈ t, ∀ i : Nat, r[i]? ≠ some none
def byMatch : AssumptionDef := on fun t => ∀ r ∈ t, match r with | a :: _ => a ≠ none | [] => True
def passedOn : AssumptionDef := on fun t => (t.map id).length ≤ 5
-- the forms that count for less
def key : AssumptionDef := on fun t => (t.map fun r => (r[0]?, r[1]?)).Nodup
def throughName : AssumptionDef := on fun t => ∀ r ∈ t, amount r ≠ some none
def filtered : AssumptionDef := on fun t => ∀ r ∈ t.filter fun r => r[1]? == some none, r[0]? ≠ some none
def filteredCount : AssumptionDef := on fun t => (t.filter fun r => r[1]? == some none).length ≤ 5
def all : AssumptionDef := on fun t => t.all (fun r => r[0]? != some none) = true
def count : AssumptionDef := on fun t => t.length ≤ 5
def anyTable : AssumptionDef := { tables := ["t.a"], pred := fun db => ∀ n, db n = none }

def whole : Option (Array (String × Option (Array Nat))) := some #[("t.a", none)]
def only (cs : Array Nat) : Option (Array (String × Option (Array Nat))) := some #[("t.a", some cs)]

run_meta do
  for (n, expected) in [(``found, whole), (``foundByOwn, whole), (``first, whole), (``last, whole), (``nth, whole),
      (``folded, whole), (``compared, whole), (``noRepeat, whole), (``kept, whole),
      (``byIndex, whole), (``byMatch, whole), (``passedOn, whole),
      (``reversed, only #[0]), (``key, only #[0, 1]), (``throughName, only #[2]), (``filtered, only #[1, 0]), (``filteredCount, only #[1]),
      (``all, only #[0]), (``count, only #[]), (``anyTable, none)] do
    let order (cs : Array Nat) : Array Nat := cs.qsort (· < ·)
    let sorted (a : Option (Array (String × Option (Array Nat)))) : Option (Array (String × Option (Array Nat))) :=
      a.map fun ts => ts.map fun (t, cs) => (t, cs.map order)
    let got := sorted (← Generator.Premises.dependsOn n)
    unless got == sorted expected do logError m!"{n}: {repr got}, not {repr (sorted expected)}"

end ReadbackCases.Premises
