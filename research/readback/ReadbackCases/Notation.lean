/-!
Notations declared in one module. The reading of a proposition of another module — and of a
proposition of this module that shows no constant of it — must not depend on whether this
module is loaded: parts in Lean's notation are printed and read with the notations of the
Lean distribution and of the modules of the constants the reading shows.
-/
namespace ReadbackCases.Notation
notation:max "o" => (0 : Nat)
notation:max "ℕℕ" => Int
def intVariable : Prop := ∀ (x : ℕℕ), x = 0
def zeroMatch : Prop := ∀ (k : Option Nat), (match k with | some _ => o | none => 1) = o
end ReadbackCases.Notation
