import Std

/-!
# Cases for the findings of the fifth review of the study (RB-13)

F-1: a renamed variable inside the type of another variable; N-3: two binders of the same
name in one entry; N-4: `default` with two local instances.
-/

namespace ReadbackCases.Rb13

def D2 (a : Nat) : Prop := ∀ n : Nat, ∀ v : Fin n, v.val = a
def f1 : Prop := ∀ n : Nat, D2 n
def f1x : Prop := ∀ n : Nat, ∀ m : Nat, ∀ v : Fin m, v.val = n
def f1y : Prop := ∀ n : Nat, ∀ m : Nat, ∀ v : Fin n, v.val = m
def f2 : Prop := ∀ n : Nat, ∀ n : Nat, ∀ v : Fin n, v.val = 0
def f2' : Prop := ∀ n : Nat, ∀ m : Nat, ∀ v : Fin n, v.val = m + 0
def n3 : Prop := ∀ (l : List Nat), (∀ pre ∈ l, pre = 0) ∧ (∀ pre ∈ l, pre = 1)
def n4 {α : Type} (i j : Inhabited α) : Prop := @default α j = @default α i

end ReadbackCases.Rb13
