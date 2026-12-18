import Std
namespace ReadbackCases.Rv6
def clauseOr : Prop := ∀ n : Nat, (match n with | 0 => True | _ => n > 5) ∨ n = 3
def clauseOrDisj : Prop := ∀ n : Nat, (match n with | 0 => True | k + 1 => k > 5) ∨ n = 3
def lamMatch : Prop := ∀ l : List Nat, (l.map fun | 0 => 1 | _ => 0).sum ≤ 1
def premMatch : Prop := ∀ n : Nat, (match n with | 2 => False | _ => True) → n ≠ 2
end ReadbackCases.Rv6
