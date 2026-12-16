/-!
An instance of high priority declared in one module: the same source text `max a b` is one
term before the declaration and another after it, and the reading of a proposition of
another module must not depend on whether this module is loaded.
-/
namespace ReadbackCases.Inst
def maxBefore : Prop := ∀ (a b : Nat), max a b = a
instance (priority := high) loud : Max Nat := ⟨fun a b => if a ≤ b then a else b⟩
def maxAfter : Prop := ∀ (a b : Nat), max a b = a
end ReadbackCases.Inst
