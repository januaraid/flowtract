import Flowtract.GoogleSql.Core.Lib.Time.Calendar

/-!
# Flowtract.GoogleSql.Core.Lib.Time.Order — cutting to a unit keeps the order

An earlier moment lies in the same hour, day, month or year as a later one, or in an earlier one.
-/

namespace Flowtract.GoogleSql.Core

/-- A day of an era of 400 years lies before the end of its year. The last day of the era is the one the count of leap years leaves out. -/
theorem yearEnd {doe yoe : Int} (h : 0 ≤ doe ∧ doe ≤ 146095) (hy : yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365) :
    doe < 365 * (yoe + 1) + (yoe + 1) / 4 - (yoe + 1) / 100 := by
  have he : doe / 146096 = 0 := by omega
  obtain ⟨a, ha⟩ : ∃ a, doe / 1460 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, doe / 36524 = b := ⟨_, rfl⟩
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have a1 : 1460 * a ≤ doe ∧ doe < 1460 * a + 1460 := by omega
  have b1 : 36524 * b ≤ doe ∧ doe < 36524 * b + 36524 := by omega
  rw [ha, hb, he] at hy
  clear ha hb he h
  have h1 : 365 * yoe ≤ doe - a + b ∧ doe - a + b < 365 * yoe + 365 := by omega
  clear hy
  obtain ⟨u, v, hu, u1, hv⟩ : ∃ u v, (yoe + 1) / 4 = u ∧ yoe = 4 * u + v - 1 ∧ (v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) :=
    ⟨_, (yoe + 1) % 4, rfl, by omega, by omega⟩
  obtain ⟨c, hc, c1, c2⟩ : ∃ c, (yoe + 1) / 100 = c ∧ 100 * c ≤ yoe + 1 ∧ yoe + 1 < 100 * c + 100 := ⟨_, rfl, by omega, by omega⟩
  rw [hu, hc]
  clear hu hc
  have hc : c = b ∨ c = b + 1 := by omega
  subst u1
  rcases hb' with rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> omega

/-- The next day is in the same year, or in the next one. -/
theorem nextYear {doe yoe yoe' : Int} (h : 0 ≤ doe ∧ doe ≤ 146095) (hy : yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365)
    (hy' : yoe' = (doe + 1 - (doe + 1) / 1460 + (doe + 1) / 36524 - (doe + 1) / 146096) / 365) : yoe' = yoe ∨ yoe' = yoe + 1 := by
  by_cases hx : doe = 146095
  · subst hx; rw [hy, hy']; decide
  · have g1 : (doe + 1) / 1460 = doe / 1460 ∨ (doe + 1) / 1460 = doe / 1460 + 1 := by omega
    have g2 : (doe + 1) / 36524 = doe / 36524 ∨ (doe + 1) / 36524 = doe / 36524 + 1 := by omega
    have g3 : (doe + 1) / 146096 = 0 := by omega
    have g4 : doe / 146096 = 0 := by omega
    rw [g3] at hy'; rw [g4] at hy
    clear g3 g4 h hx
    generalize (doe + 1) / 1460 = a' at *
    generalize doe / 1460 = a at *
    generalize (doe + 1) / 36524 = b' at *
    generalize doe / 36524 = b at *
    rcases g1 with rfl | rfl <;> rcases g2 with rfl | rfl <;> omega

/-- The next day of a year is the next of its month, or the first of a month. -/
theorem nextDay {n : Int} (h : 0 ≤ n ∧ n ≤ 365) :
    n + 1 - (153 * ((5 * (n + 1) + 2) / 153) + 2) / 5 + 1 = n - (153 * ((5 * n + 2) / 153) + 2) / 5 + 1 + 1 ∨
      n + 1 - (153 * ((5 * (n + 1) + 2) / 153) + 2) / 5 + 1 = 1 := by
  have all : ∀ k : Fin 366, (k.val : Int) + 1 - (153 * ((5 * ((k.val : Int) + 1) + 2) / 153) + 2) / 5 + 1 =
      (k.val : Int) - (153 * ((5 * (k.val : Int) + 2) / 153) + 2) / 5 + 1 + 1 ∨
      (k.val : Int) + 1 - (153 * ((5 * ((k.val : Int) + 1) + 2) / 153) + 2) / 5 + 1 = 1 := by decide +kernel
  have := all ⟨n.toNat, by omega⟩
  rwa [show ((n.toNat : Nat) : Int) = n by omega] at this

/-- The next day is the next of the same month, or the first of a month. -/
theorem civil_next (d : Int) : (civil (d + 1)).2.2 = (civil d).2.2 + 1 ∨ (civil (d + 1)).2.2 = 1 := by
  obtain ⟨era, h0⟩ : ∃ era, (d + 719468) / 146097 = era := ⟨_, rfl⟩
  obtain ⟨doe, h1⟩ : ∃ doe, d + 719468 - era * 146097 = doe := ⟨_, rfl⟩
  obtain ⟨yoe, h2⟩ : ∃ yoe, yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365 := ⟨_, rfl⟩
  have hr : 0 ≤ doe ∧ doe ≤ 146096 := by omega
  by_cases hl : doe = 146096
  · right
    have e0 : (d + 1 + 719468) / 146097 = era + 1 := by omega
    have e1 : d + 1 + 719468 - (era + 1) * 146097 = 0 := by omega
    simp only [civil, e0, e1]; decide
  · have hr' : 0 ≤ doe ∧ doe ≤ 146095 := ⟨hr.1, by omega⟩
    have e0 : (d + 1 + 719468) / 146097 = era := by omega
    have e1 : d + 1 + 719468 - era * 146097 = doe + 1 := by omega
    obtain ⟨yoe', h2'⟩ : ∃ yoe', yoe' = (doe + 1 - (doe + 1) / 1460 + (doe + 1) / 36524 - (doe + 1) / 146096) / 365 := ⟨_, rfl⟩
    have b1 := dayInEra hr h2
    have b2 := dayInEra (doe := doe + 1) ⟨by omega, by omega⟩ h2'
    have b3 := yearEnd hr' h2
    have hc := nextYear hr' h2 h2'
    simp only [civil, h0, h1, e0, e1, ← h2, ← h2']
    clear h2 h2' h0 h1 e0 e1
    rcases hc with rfl | rfl
    · generalize 365 * yoe' + yoe' / 4 - yoe' / 100 = s at *
      rw [show doe + 1 - s = doe - s + 1 by omega]
      exact nextDay b1
    · generalize 365 * (yoe + 1) + (yoe + 1) / 4 - (yoe + 1) / 100 = s at *
      rw [show doe + 1 - s = 0 by omega]
      right; decide

theorem truncMonth_mono {d e : Int} (h : d ≤ e) : truncMonth d ≤ truncMonth e := by
  have key : ∀ k : Nat, truncMonth d ≤ truncMonth (d + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := civil_next (d + k)
      have h2 := truncMonth_le (d + k)
      rw [show d + ((k + 1 : Nat) : Int) = d + k + 1 by omega]
      simp only [truncMonth] at *
      omega
  have := key (e - d).toNat
  rwa [show d + ((e - d).toNat : Int) = e by omega] at this

theorem yearStart_mono {d e : Int} (h : d ≤ e) : yearStart d ≤ yearStart e := by
  have h1 := truncMonth_mono h
  rw [← monthStart_monthNo, ← monthStart_monthNo] at h1
  have h2 : monthNo d ≤ monthNo e := by
    refine Int.not_lt.1 fun h3 => ?_
    have h4 := monthStart_succ (monthNo e)
    have h5 := monthStart_mono (show monthNo e + 1 ≤ monthNo d by omega)
    omega
  have a1 := civil_month (d := d)
  have a2 := civil_month (d := e)
  exact monthStart_mono (by simp only [monthNo] at h2; omega)

theorem truncMicros_mono {u : TimePart} (hu : [TimePart.hour, .day, .month, .year].contains u = true) {s t : Int} (h : s ≤ t) :
    truncMicros u s ≤ truncMicros u t := by
  have hd : s / dayMicros ≤ t / dayMicros := by simp only [dayMicros]; omega
  have hu : u = .hour ∨ u = .day ∨ u = .month ∨ u = .year := by simpa using hu
  rcases hu with rfl | rfl | rfl | rfl <;> simp only [truncMicros, TimePart.isTime, truncDate, TimePart.micros, ↓reduceIte, Bool.false_eq_true]
  · omega
  · simp only [dayMicros] at *; omega
  · have := truncMonth_mono hd; simp only [dayMicros] at *; omega
  · have := yearStart_mono hd; simp only [dayMicros] at *; omega

end Flowtract.GoogleSql.Core
