import Lean

/-!
# Notations of a module that the propositions read do not use (F-4 of the study)

Loading this module next to the cases must not change any reading: the readings are made
from the structure of the terms and the words, and the parts shown in Lean's notation are
printed with the printing tables of the Lean distribution (`Generator.graft`).
-/

open Lean Elab Term

macro_rules | `(¬ $p) => `(Not $p)
macro_rules | `($a ∧ $b) => `(And $a $b)
elab_rules : term | `(Fin $n) => do
  let n ← elabTerm n (some (mkConst ``Nat))
  return mkApp (mkConst ``Fin) n
notation:max "‖" l "‖" => List.length l
