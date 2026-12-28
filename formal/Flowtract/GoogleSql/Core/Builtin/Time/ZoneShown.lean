import Flowtract.GoogleSql.Core.Builtin.Time.Zone

/-!
# Flowtract.GoogleSql.Core.Builtin.Time.ZoneShown — which local times of a named zone have an instant

`toUtc_named` says what the instant of a local time is where there is one. Here: a local time that the clocks show within the stated years has one, but for the first
days, in which the earlier of two instants could lie before those years.
-/

namespace Flowtract.GoogleSql.Core

namespace ClockRules

/-- Only a local time that the clocks skip is left without an instant. -/
theorem instantAt_none {a m : Int} {cs : List (Int × Int)} (h : spaced a m cs = true) {l : Int} (ht : instantAt m cs l = none) (u : Int) :
    u + offsetAt m cs u * minuteMicros ≠ l := by
  induction cs generalizing a m with
  | nil => simp [instantAt] at ht
  | cons c r ih =>
    obtain ⟨s, n⟩ := c
    simp only [spaced, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold instantAt at ht
    simp only [offsetAt]
    split at ht
    · cases ht
    · rename_i h1
      have before : u < s * minuteMicros → u + m * minuteMicros ≠ l := fun hu => by simp only [minuteMicros] at *; omega
      split at ht
      · rename_i h2
        split
        · exact before ‹_›
        · have := local_after h.2 (u := u) (by omega); omega
      · split
        · exact before ‹_›
        · exact ih h.2 ht

theorem offsetAt_bound {a m : Int} {cs : List (Int × Int)} (h : spaced a m cs = true) (u : Int) : -900 ≤ offsetAt m cs u ∧ offsetAt m cs u ≤ 900 := by
  induction cs generalizing a m with
  | nil => exact spaced_bound h
  | cons c r ih =>
    obtain ⟨s, n⟩ := c
    have hb := spaced_bound h
    simp only [spaced, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [offsetAt]
    split
    · exact hb
    · exact ih h.2

theorem toUtc_shown {r : ClockRules} (h : spaced r.start r.first r.changes = true) {l u : Int}
    (hu : (r.minutes u).map (fun m => u + m * minuteMicros) = some l) (ha : (r.start + 4680) * minuteMicros ≤ u) : ∃ t, r.toUtc l = some t := by
  unfold minutes at hu
  split at hu
  · rename_i hw
    have hu : u + offsetAt r.first r.changes u * minuteMicros = l := by simpa using hu
    cases ht : instantAt r.first r.changes l with
    | none => exact absurd hu (instantAt_none h ht u)
    | some t =>
      obtain ⟨h1, h2⟩ := instantAt_spec h ht
      have h1 := h1.resolve_right fun x => x.2 u hu
      have h2 := h2 u hu
      have b1 := offsetAt_bound h u
      have b2 := offsetAt_bound h t
      refine ⟨t, ?_⟩
      unfold toUtc
      rw [ht]
      exact ite_eq_left (by simp only [minuteMicros] at *; omega)
  · cases hu

end ClockRules

/-- 題名: 名前のあるタイムゾーンの時計が、表の述べる期間の最初の 78 時間より後に指す日付と時刻には、それの表す時刻がある

最初の 78 時間を除くのは、2 度ある時刻の先のほうが、期間より前にありうるからである。時計が指さない時刻、つまり飛ばされる時刻のうち、値が無いのは、時計が 1 時間でなく進められるところのものである。例: `Australia/Lord_Howe` の 30 分。

変数:
* `z` — タイムゾーンの名前
* `r` — その時計の進み方
* `l` — 日付と時刻
* `u` — 時計が `l` を指す時刻 -/
theorem toUtc_shown {z : String} {r : ClockRules} (hz : zoneOf z = some (.ruled r)) {l u : Int} (hu : (Zone.ruled r).toLocal u = some l)
    (ha : (r.start + 4680) * minuteMicros ≤ u) : ∃ t, (Zone.ruled r).toUtc l = some t :=
  ClockRules.toUtc_shown (zoneOf_spaced hz) hu ha

end Flowtract.GoogleSql.Core
