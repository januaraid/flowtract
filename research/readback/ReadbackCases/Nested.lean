import Flowtract.Words
import Flowtract.Reading.Vocabulary

/-!
Definitions that are nested deep or long, for the bound on the work of a reading
(`Generator.Readings.nestingLimit`): below it they are read, above it their original is shown with
the reason, and the run ends either way. Long and flat terms are no case for the bound.
-/
namespace ReadbackCases.Nested
open Lean
set_option maxRecDepth 100000

/-- `nestedSum n k` : `n + n + … + n` with `k` additions. -/
syntax "nestedSum " ident num : term
macro_rules
  | `(nestedSum $x:ident $k:num) => do
    let mut t : TSyntax `term := ⟨x.raw⟩
    for _ in [0:k.getNat] do t ← `($t + $x)
    return t

/-- `nestedIf n k` : `if n = 0 then 1 else if n = 1 then 2 else …` with `k` branches. -/
syntax "nestedIf " ident num : term
macro_rules
  | `(nestedIf $x:ident $k:num) => do
    let mut t : TSyntax `term := ← `(0)
    for i in [0:k.getNat] do
      let j := k.getNat - 1 - i
      t ← `(if $x = $(quote j) then $(quote (j + 1)) else $t)
    return t

/-- `flatAnd n k` : a conjunction of `k` parts. -/
syntax "flatAnd " ident num : term
macro_rules
  | `(flatAnd $x:ident $k:num) => do
    let mut t : TSyntax `term := ← `($x = 0)
    for i in [0:k.getNat] do t ← `($x = $(quote (k.getNat - i)) ∧ $t)
    return t

def if200 (n : Nat) : Nat := nestedIf n 200
def sum8 (n : Nat) : Nat := nestedSum n 8
def sum20 (n : Nat) : Nat := nestedSum n 20
def sum200 (n : Nat) : Nat := nestedSum n 200
def sum300 (n : Nat) : Nat := nestedSum n 300
def if600 (n : Nat) : Nat := nestedIf n 600
def if900 (n : Nat) : Nat := nestedIf n 900
def and1000 (n : Nat) : Prop := flatAnd n 1000
end ReadbackCases.Nested
