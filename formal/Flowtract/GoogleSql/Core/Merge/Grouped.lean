import Flowtract.GoogleSql.Core.Merge.Partitions

/-!
# Flowtract.GoogleSql.Core.Merge.Grouped — DISTINCT loses nothing for `=`

`equal?_distinct`: a value that is equal to one of the values of a list is also equal to one of those DISTINCT keeps. No type is asked for: `0` and `-0`, INTERVAL values that
are as long and STRUCT values are covered, and NaN is equal to nothing.
-/

namespace Flowtract.GoogleSql.Core

theorem bothTrue_true {a b : Except Err Value} : bothTrue a b = .ok (some (.bool true)) ↔ a = .ok (some (.bool true)) ∧ b = .ok (some (.bool true)) := by
  constructor
  · unfold bothTrue
    split <;> simp_all
  · rintro ⟨rfl, rfl⟩; rfl

mutual
/-- A value that `=` finds equal to `v` is equal to every value that stands in one group with `v`. -/
theorem eqDatum_group : ∀ (x v v' : Datum), v.standard = v'.standard → eqDatum x v = .ok (some (.bool true)) → eqDatum x v' = .ok (some (.bool true))
  | x, .int _, v', h, h1 | x, .bool _, v', h, h1 | x, .str _, v', h, h1 | x, .date _, v', h, h1 | x, .timestamp _, v', h, h1 | x, .numeric _, v', h, h1
  | x, .bignumeric _, v', h, h1 | x, .bytes _, v', h, h1 | x, .time _, v', h, h1 | x, .datetime _, v', h, h1 | x, .range .., v', h, h1
  | x, .json _, v', h, h1 | x, .geography _, v', h, h1 => by
    cases v' <;> simp only [Datum.standard, Datum.int.injEq, Datum.bool.injEq, Datum.str.injEq, Datum.date.injEq, Datum.timestamp.injEq, Datum.numeric.injEq, Datum.bignumeric.injEq,
      Datum.bytes.injEq, Datum.time.injEq, Datum.datetime.injEq, Datum.range.injEq, Datum.json.injEq, Datum.geography.injEq, reduceCtorEq] at h
    all_goals first | (cases h; exact h1) | (obtain ⟨rfl, rfl⟩ := h; exact h1)
  | x, .arr _, _, _, h1 => by cases x <;> simp [eqDatum, cmp, strict2, eqD] at h1
  | x, .struct _, v', h, h1 => by
    cases x
    case struct xs vs =>
      cases v' <;> simp only [Datum.standard, Datum.struct.injEq, reduceCtorEq] at h
      simp only [eqDatum] at h1 ⊢
      exact eqFields_group _ _ _ h h1
    all_goals simp [eqDatum, cmp, strict2, eqD] at h1
  | x, .float _, v', h, h1 => by
    cases x
    case float b a =>
      cases v' <;> try (simp only [Datum.standard, reduceCtorEq] at h; done)
      rename_i c
      have h2 := (float_group b c).2 h
      have h1 : a.beq b = true := by simpa [eqDatum, cmp, strict2, eqD] using h1
      have h3 : a.beq c = true := by
        rcases Bool.or_eq_true_iff.1 h2 with h2 | h2
        · have hb := (Bool.and_eq_true_iff.1 h2).1
          rcases float_beq.1 (float_symm h1) with ⟨-, h4⟩ | ⟨⟨s, h4⟩, -⟩
          · rw [hb] at h4; cases h4
          · unfold Float.Model.isNaN at hb; rw [h4] at hb; cases hb
        · exact float_trans h1 h2
      simp [eqDatum, cmp, strict2, eqD, h3]
    all_goals simp [eqDatum, cmp, strict2, eqD] at h1
  | x, .interval .., v', h, h1 => by
    cases x
    case interval =>
      cases v' <;> simp only [Datum.standard, Datum.interval.injEq, reduceCtorEq, true_and] at h
      simp only [eqDatum, cmp, strict2, eqD, ← h] at h1 ⊢
      exact h1
    all_goals simp [eqDatum, cmp, strict2, eqD] at h1
theorem eqFields_group : ∀ (xs vs vs' : List Value), Datum.standardAll vs = Datum.standardAll vs' → eqFields xs vs = .ok (some (.bool true)) → eqFields xs vs' = .ok (some (.bool true))
  | [], [], vs', h, h1 => by cases vs' <;> simp [Datum.standardAll] at h; exact h1
  | x :: xs, v :: vs, vs', h, h1 => by
    cases vs' with
    | nil => simp [Datum.standardAll] at h
    | cons v' vs' =>
      simp only [Datum.standardAll, List.cons.injEq] at h
      simp only [eqFields, bothTrue_true] at h1 ⊢
      refine ⟨?_, eqFields_group xs vs vs' h.2 h1.2⟩
      cases x with
      | none => simp [eqCell] at h1
      | some x => cases v with
        | none => simp [eqCell] at h1
        | some v => cases v' with
          | none => simp [Datum.standardOpt] at h
          | some v' =>
            simp only [eqCell] at h1 ⊢
            exact eqDatum_group x v v' (by simpa [Datum.standardOpt] using h.1) h1.1
  | [], _ :: _, _, _, h1 | _ :: _, [], _, _, h1 => by simp [eqFields] at h1
end

theorem equal?_iff (a b : Datum) : equal? (some a) (some b) = some true ↔ eqDatum a b = .ok (some (.bool true)) := by
  have h : equal [some a, some b] = eqDatum a b := by
    cases a <;> cases b <;> rfl
  unfold equal?
  rw [h]
  split
  · rename_i b' h1; rw [h1]; simp
  · rename_i h1
    constructor
    · nofun
    · exact fun h2 => absurd h2 (h1 _)

/-- **DISTINCT loses no value for `=`**: what `x` was equal to is still there, or a value of the same group that `x` is equal to as well. -/
theorem equal?_distinct {x v : Value} {rows : List Row} (h : [v] ∈ rows) (he : equal? x v = some true) : ∃ v', [v'] ∈ distinctRows rows ∧ equal? x v' = some true := by
  have m : Row.standard [v] ∈ (distinctRows rows).map Row.standard := by
    rw [distinctRows_standard _ rows (Nat.le_refl _), List.mem_eraseDups]; exact List.mem_map_of_mem h
  obtain ⟨r, h1, h2⟩ := List.mem_map.1 m
  have h3 : ∃ v', r = [v'] ∧ v'.standard = v.standard := by
    unfold Row.standard at h2
    rcases r with _ | ⟨v', _ | _⟩
    · simp at h2
    · exact ⟨v', rfl, by simpa using h2⟩
    · simp at h2
  obtain ⟨v', rfl, h3⟩ := h3
  refine ⟨v', h1, ?_⟩
  cases x with
  | none => cases v <;> simp [equal?, equal, cmp, strict2] at he
  | some x => cases v with
    | none => simp [equal?, equal, cmp, strict2] at he
    | some v => cases v' with
      | none => simp [Value.standard, Datum.standardOpt] at h3
      | some v' =>
        rw [equal?_iff] at he ⊢
        exact eqDatum_group x v v' (by simpa [Value.standard, Datum.standardOpt] using h3.symm) he

end Flowtract.GoogleSql.Core
