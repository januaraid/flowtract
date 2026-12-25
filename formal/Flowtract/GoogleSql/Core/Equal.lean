import Flowtract.GoogleSql.Core.Scalar

/-!
# Flowtract.GoogleSql.Core.Equal — `=` of SQL is symmetric and transitive

`eqD` is the comparison `=` of two values that are not NULL. It is not the equality of Lean: `0`
and `-0` are equal for SQL, a NaN is equal to nothing. Symmetry and transitivity hold. `equal` compares two STRUCTs field by field; that
its answer TRUE is symmetric and transitive as well is `equal?_symm` and `equal?_trans`.
-/

namespace Flowtract.GoogleSql.Core

theorem unpacked_beq (a b : Float.Model.UnpackedFloat) :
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

theorem float_symm {a b : Float.Model} (h : a.beq b = true) : b.beq a = true := by
  rcases (unpacked_beq _ _).1 h with ⟨h1, h2⟩ | ⟨s, t, h1, h2⟩
  · exact (unpacked_beq _ _).2 (.inl ⟨h1.symm, h1 ▸ h2⟩)
  · exact (unpacked_beq _ _).2 (.inr ⟨t, s, h2, h1⟩)

theorem float_trans {a b c : Float.Model} (h : a.beq b = true) (h' : b.beq c = true) : a.beq c = true := by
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

/-! ## `=` with STRUCTs -/

theorem bothTrue_yes {a b : Except Err Value} :
    bothTrue a b = .ok (some (.bool true)) ↔ a = .ok (some (.bool true)) ∧ b = .ok (some (.bool true)) := by
  constructor
  · intro h
    unfold bothTrue at h
    split at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem cmp_yes {f : Datum → Datum → Option Bool} {a b : Datum} : cmp f [some a, some b] = .ok (some (.bool true)) ↔ f a b = some true := by
  simp only [cmp, strict2]
  cases f a b <;> simp

theorem eqDatum_of {a b : Datum} (h : eqD a b = some true) : eqDatum a b = .ok (some (.bool true)) := by
  cases a <;> cases b <;> first | exact (cmp_yes (f := eqD)).2 h | cases h

theorem eqDatum_struct {xs : List Value} {b : Datum} (h : eqDatum (.struct xs) b = .ok (some (.bool true))) :
    ∃ ys, b = .struct ys ∧ eqFields xs ys = .ok (some (.bool true)) := by
  cases b <;> first | exact ⟨_, rfl, h⟩ | cases (cmp_yes (f := eqD)).1 h

theorem eqDatum_notStruct {a b : Datum} (ha : ∀ xs, a ≠ .struct xs) (h : eqDatum a b = .ok (some (.bool true))) : eqD a b = some true := by
  cases a <;> first | exact (ha _ rfl).elim | exact (cmp_yes (f := eqD)).1 h

theorem plain_symm {a b : Datum} (ha : ∀ xs, a ≠ .struct xs) (h : eqDatum a b = .ok (some (.bool true))) : eqDatum b a = .ok (some (.bool true)) :=
  eqDatum_of (eqD_symm (eqDatum_notStruct ha h))

theorem plain_trans {a b c : Datum} (ha : ∀ xs, a ≠ .struct xs) (h : eqDatum a b = .ok (some (.bool true)))
    (h' : eqDatum b c = .ok (some (.bool true))) : eqDatum a c = .ok (some (.bool true)) := by
  have h1 := eqDatum_notStruct ha h
  have hb : ∀ ys, b ≠ .struct ys := fun ys e => by subst e; cases a <;> cases h1
  exact eqDatum_of (eqD_trans h1 (eqDatum_notStruct hb h'))

mutual
theorem eqFields_symm : ∀ (xs ys : List Value), eqFields xs ys = .ok (some (.bool true)) → eqFields ys xs = .ok (some (.bool true))
  | [], [], h => h
  | [], _ :: _, h | _ :: _, [], h => by unfold eqFields at h; cases h
  | x :: xs, y :: ys, h => by
    unfold eqFields at h ⊢
    have h := bothTrue_yes.1 h
    exact bothTrue_yes.2 ⟨eqCell_symm x y h.1, eqFields_symm xs ys h.2⟩
theorem eqCell_symm : ∀ (x y : Option Datum), eqCell x y = .ok (some (.bool true)) → eqCell y x = .ok (some (.bool true))
  | some a, some b, h => eqDatum_symm a b h
  | none, none, h | none, some _, h | some _, none, h => by cases h
theorem eqDatum_symm : ∀ (x y : Datum), eqDatum x y = .ok (some (.bool true)) → eqDatum y x = .ok (some (.bool true))
  | .struct xs, y, h => by
    obtain ⟨ys, rfl, h⟩ := eqDatum_struct h
    exact eqFields_symm xs ys h
  | .bool _, _, h | .int _, _, h | .float _, _, h | .str _, _, h | .date _, _, h | .timestamp _, _, h | .json _, _, h | .numeric _, _, h
  | .bignumeric _, _, h | .bytes _, _, h | .time _, _, h | .datetime _, _, h | .interval .., _, h | .geography _, _, h | .range .., _, h
  | .arr _, _, h => plain_symm (fun _ e => by cases e) h
end

mutual
theorem eqFields_trans : ∀ (xs ys zs : List Value), eqFields xs ys = .ok (some (.bool true)) → eqFields ys zs = .ok (some (.bool true)) →
    eqFields xs zs = .ok (some (.bool true))
  | [], [], _, _, h' => h'
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by unfold eqFields at h; cases h
  | _ :: _, _ :: _, [], _, h' => by unfold eqFields at h'; cases h'
  | x :: xs, y :: ys, z :: zs, h, h' => by
    unfold eqFields at h h' ⊢
    have h := bothTrue_yes.1 h
    have h' := bothTrue_yes.1 h'
    exact bothTrue_yes.2 ⟨eqCell_trans x y z h.1 h'.1, eqFields_trans xs ys zs h.2 h'.2⟩
theorem eqCell_trans : ∀ (x y z : Option Datum), eqCell x y = .ok (some (.bool true)) → eqCell y z = .ok (some (.bool true)) →
    eqCell x z = .ok (some (.bool true))
  | some a, some b, some c, h, h' => eqDatum_trans a b c h h'
  | none, none, _, h, _ | none, some _, _, h, _ | some _, none, _, h, _ => by cases h
  | some _, some _, none, _, h' => by cases h'
theorem eqDatum_trans : ∀ (x y z : Datum), eqDatum x y = .ok (some (.bool true)) → eqDatum y z = .ok (some (.bool true)) →
    eqDatum x z = .ok (some (.bool true))
  | .struct xs, y, z, h, h' => by
    obtain ⟨ys, rfl, h⟩ := eqDatum_struct h
    obtain ⟨zs, rfl, h'⟩ := eqDatum_struct h'
    exact eqFields_trans xs ys zs h h'
  | .bool _, _, _, h, h' | .int _, _, _, h, h' | .float _, _, _, h, h' | .str _, _, _, h, h' | .date _, _, _, h, h' | .timestamp _, _, _, h, h'
  | .json _, _, _, h, h' | .numeric _, _, _, h, h' | .bignumeric _, _, _, h, h' | .bytes _, _, _, h, h' | .time _, _, _, h, h'
  | .datetime _, _, _, h, h' | .interval .., _, _, h, h' | .geography _, _, _, h, h' | .range .., _, _, h, h'
  | .arr _, _, _, h, h' => plain_trans (fun _ e => by cases e) h h'
end

theorem equal_some (a b : Datum) : equal [some a, some b] = eqDatum a b := by cases a <;> cases b <;> rfl

theorem equal_yes {a b : Value} : equal [a, b] = .ok (some (.bool true)) ↔ equal? a b = some true := by
  constructor
  · intro h; simp only [equal?, h]
  · intro h
    unfold equal? at h
    split at h
    · cases h; assumption
    · cases h

theorem equal?_yes {a b : Value} : equal? a b = some true ↔ ∃ d e, a = some d ∧ b = some e ∧ eqDatum d e = .ok (some (.bool true)) := by
  constructor
  · intro h
    have h := equal_yes.2 h
    cases a with
    | none =>
      cases b with
      | none => cases h
      | some d => cases d <;> cases h
    | some d =>
      cases b with
      | none => cases d <;> cases h
      | some e => exact ⟨d, e, rfl, rfl, (equal_some d e).symm.trans h⟩
  · rintro ⟨d, e, rfl, rfl, h⟩
    exact equal_yes.1 ((equal_some d e).trans h)

theorem equal?_symm {a b : Value} (h : equal? a b = some true) : equal? b a = some true := by
  obtain ⟨d, e, rfl, rfl, k⟩ := equal?_yes.1 h
  exact equal?_yes.2 ⟨e, d, rfl, rfl, eqDatum_symm d e k⟩

theorem equal?_trans {a b c : Value} (h : equal? a b = some true) (h' : equal? b c = some true) : equal? a c = some true := by
  obtain ⟨d, e, rfl, rfl, k⟩ := equal?_yes.1 h
  obtain ⟨e', f, h1, rfl, k'⟩ := equal?_yes.1 h'
  cases h1
  exact equal?_yes.2 ⟨d, f, rfl, rfl, eqDatum_trans d e f k k'⟩

end Flowtract.GoogleSql.Core
