import Flowtract.GoogleSql.Core.Fn

/-!
# Flowtract.GoogleSql.Core.Equal — `=` of SQL is symmetric and transitive

`eqD` is the comparison `=` of two values that are not NULL. It is not the equality of Lean: `0`
and `-0` are equal for SQL, a NaN is equal to nothing. Symmetry and transitivity hold.
-/

namespace Flowtract.GoogleSql.Core

private theorem unpacked_beq (a b : Float.Model.UnpackedFloat) :
    a.beq b = true ↔ (a = b ∧ a ≠ .notANumber) ∨ ∃ s t, a = .zero s ∧ b = .zero t := by
  unfold Float.Model.UnpackedFloat.beq
  rw [beq_iff_eq]
  cases a with
  | infinity s => cases b <;> cases s <;> simp [Float.Model.UnpackedFloat.compare] <;> rename_i t <;> cases t <;> decide
  | notANumber => cases b <;> simp [Float.Model.UnpackedFloat.compare]
  | zero s =>
    cases b with
    | finite t => cases t <;> simp [Float.Model.UnpackedFloat.compare]
    | infinity t => cases t <;> simp [Float.Model.UnpackedFloat.compare]
    | _ => simp [Float.Model.UnpackedFloat.compare]
  | finite s m e h =>
    cases b with
    | finite t m' e' h' =>
      cases s <;> cases t <;>
        simp [Float.Model.UnpackedFloat.compare, Ordering.swap_eq_eq, Ordering.then_eq_eq, and_comm]
    | infinity t => cases s <;> cases t <;> simp [Float.Model.UnpackedFloat.compare]
    | _ => cases s <;> simp [Float.Model.UnpackedFloat.compare]

private theorem float_symm {a b : Float.Model} (h : a.beq b = true) : b.beq a = true := by
  rcases (unpacked_beq _ _).1 h with ⟨h1, h2⟩ | ⟨s, t, h1, h2⟩
  · exact (unpacked_beq _ _).2 (.inl ⟨h1.symm, h1 ▸ h2⟩)
  · exact (unpacked_beq _ _).2 (.inr ⟨t, s, h2, h1⟩)

private theorem float_trans {a b c : Float.Model} (h : a.beq b = true) (h' : b.beq c = true) : a.beq c = true := by
  rcases (unpacked_beq _ _).1 h with ⟨h1, h2⟩ | ⟨s, t, h1, h2⟩ <;>
    rcases (unpacked_beq _ _).1 h' with ⟨h3, h4⟩ | ⟨s', t', h3, h4⟩
  · exact (unpacked_beq _ _).2 (.inl ⟨h1.trans h3, h2⟩)
  · exact (unpacked_beq _ _).2 (.inr ⟨s', t', h1.trans h3, h4⟩)
  · exact (unpacked_beq _ _).2 (.inr ⟨s, t, h1, h3 ▸ h2⟩)
  · exact (unpacked_beq _ _).2 (.inr ⟨s, t', h1, h4⟩)

theorem eqD_symm {a b : Datum} (h : eqD a b = some true) : eqD b a = some true := by
  cases a <;> cases b <;> simp only [eqD, Option.some.injEq, reduceCtorEq] at h ⊢
  case float => exact float_symm h
  all_goals simp_all

theorem eqD_trans {a b c : Datum} (h : eqD a b = some true) (h' : eqD b c = some true) : eqD a c = some true := by
  cases a <;> cases b <;> simp only [eqD, Option.some.injEq, reduceCtorEq] at h <;>
    cases c <;> simp only [eqD, Option.some.injEq, reduceCtorEq] at h' ⊢
  case float => exact float_trans h h'
  all_goals simp_all

end Flowtract.GoogleSql.Core
