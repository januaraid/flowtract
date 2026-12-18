import Std
namespace ReadbackCases.Rv7
def condMatch2 : Prop := ∀ p : Nat → Prop, p = fun n => match n with | 0 => True | _ => n > 5
def condMatchD : Prop := ∀ p : Nat → Prop, p = fun n => match n with | 0 => True | k + 1 => k > 5
def notMatch : Prop := ∀ n : Nat, ¬ (match n with | 0 => True | _ => n > 5)
def iffMatch : Prop := ∀ n : Nat, (match n with | 0 => True | _ => n > 5) ↔ n ≠ 3
end ReadbackCases.Rv7
