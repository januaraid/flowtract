import Flowtract.GoogleSql.Core.Lib.Time

/-!
# Flowtract.GoogleSql.Core.Builtin.Time.ZoneRow — the clocks of a time zone that changes its offset

`ClockRules` says how far the clocks of a place are ahead of UTC between two instants, and when that changes. The way from UTC to the local time is then
clear. The way back is not where the clocks change (documentation: "Data types", "Daylight saving time"): a local time that is skipped counts as if it were
written an hour later, and one that occurs twice is the earlier of the two instants. Where the clocks are not put forward by exactly an hour, the text says nothing
certain about the skipped times, and the value stays open. `ClockRules.toUtc_spec` says that `ClockRules.toUtc` does this.

Nothing is said outside the two instants: the rules of the future are not known, and those of the past are revised now and then.
-/

namespace Flowtract.GoogleSql.Core

/-- The number of microseconds of a minute. -/
abbrev minuteMicros : Int := 60000000

/-- 意味: 時計の進み方。`start` 以後 `stop` より前の時刻（1970 年からの分）について、`start` での UTC との差（分）が `first` で、その後の変わり目が
`changes`（時刻と、そこからの差）。 -/
structure ClockRules where
  start : Int
  stop : Int
  first : Int
  changes : List (Int × Int)
  deriving DecidableEq, Repr

namespace ClockRules

/-- 意味: 差が `m` から始まり、`changes` で変わるときの、時刻 `t` での差（分）。 -/
def offsetAt : (m : Int) → (changes : List (Int × Int)) → (t : Int) → Int
  | m, [], _ => m
  | m, (s, n) :: r, t => if t < s * minuteMicros then m else offsetAt n r t

/-- 意味: 日付と時刻 `l` を表す時刻。飛ばされた 1 時間の中の `l` は、変わる前の差で読む。1 時間でない飛び方の中では「なし」。 -/
def instantAt : (m : Int) → (changes : List (Int × Int)) → (l : Int) → Option Int
  | m, [], l => some (l - m * minuteMicros)
  | m, (s, n) :: r, l =>
    if l < (s + m) * minuteMicros then some (l - m * minuteMicros)
    else if l < (s + n) * minuteMicros then (if n = m + 60 then some (l - m * minuteMicros) else none)
    else instantAt n r l

/-- 意味: 時刻 `t` での、UTC との差（分）。述べている期間の外では「なし」。 -/
def minutes (r : ClockRules) (t : Int) : Option Int :=
  if r.start * minuteMicros ≤ t ∧ t < r.stop * minuteMicros then some (offsetAt r.first r.changes t) else none

/-- 意味: 日付と時刻 `l` の表す時刻。述べている期間の最初の 2 日と、期間の外では「なし」。 -/
def toUtc (r : ClockRules) (l : Int) : Option Int := (instantAt r.first r.changes l).bind fun t =>
  if (r.start + 2880) * minuteMicros ≤ t ∧ t < r.stop * minuteMicros then some t else none

/-- 意味: 差がどれも 15 時間以内で、変わり目が 2 日より近くには並ばないこと。 -/
def spaced : (from' : Int) → (m : Int) → (changes : List (Int × Int)) → Bool
  | _, m, [] => decide (-900 ≤ m ∧ m ≤ 900)
  | a, m, (s, n) :: r => decide (-900 ≤ m ∧ m ≤ 900 ∧ a + 2880 ≤ s) && spaced s n r

theorem spaced_bound {a m : Int} {cs : List (Int × Int)} (h : spaced a m cs = true) : -900 ≤ m ∧ m ≤ 900 := by
  cases cs with
  | nil => simpa [spaced] using h
  | cons c r => simp only [spaced, Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- After the instant `a` the clocks show at least the time that they show at `a`. -/
theorem local_after {a m : Int} {cs : List (Int × Int)} (h : spaced a m cs = true) {u : Int} (hu : a * minuteMicros ≤ u) :
    (a + m) * minuteMicros ≤ u + offsetAt m cs u * minuteMicros := by
  induction cs generalizing a m with
  | nil => simp only [offsetAt, minuteMicros] at *; omega
  | cons c r ih =>
    obtain ⟨s, n⟩ := c
    simp only [spaced, Bool.and_eq_true, decide_eq_true_eq] at h
    have hb := spaced_bound h.2
    unfold offsetAt
    split
    · simp only [minuteMicros] at *; omega
    · have := ih h.2 (by simp only [minuteMicros] at *; omega)
      simp only [minuteMicros] at *; omega

theorem instant_after {a m : Int} {cs : List (Int × Int)} (h : spaced a m cs = true) {l t : Int} (hl : (a + m) * minuteMicros ≤ l)
    (ht : instantAt m cs l = some t) : a * minuteMicros ≤ t := by
  induction cs generalizing a m with
  | nil => simp only [instantAt, Option.some.injEq, minuteMicros] at *; omega
  | cons c r ih =>
    obtain ⟨s, n⟩ := c
    simp only [spaced, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold instantAt at ht
    split at ht
    · simp only [Option.some.injEq, minuteMicros] at *; omega
    · split at ht
      · split at ht <;> simp only [Option.some.injEq, reduceCtorEq, minuteMicros] at *; omega
      · have := ih h.2 (by simp only [minuteMicros] at *; omega) ht
        simp only [minuteMicros] at *; omega

theorem instantAt_spec {a m : Int} {cs : List (Int × Int)} (h : spaced a m cs = true) {l t : Int} (ht : instantAt m cs l = some t) :
    (t + offsetAt m cs t * minuteMicros = l ∨
      (t + offsetAt m cs t * minuteMicros = l + 60 * minuteMicros ∧ ∀ u, u + offsetAt m cs u * minuteMicros ≠ l)) ∧
    ∀ u, u + offsetAt m cs u * minuteMicros = l → t ≤ u := by
  induction cs generalizing a m with
  | nil =>
    simp only [instantAt, offsetAt, Option.some.injEq] at *
    exact ⟨.inl (by omega), fun u hu => by omega⟩
  | cons c r ih =>
    obtain ⟨s, n⟩ := c
    simp only [spaced, Bool.and_eq_true, decide_eq_true_eq] at h
    have hb := spaced_bound h.2
    have after : ∀ u, ¬ u < s * minuteMicros → (s + n) * minuteMicros ≤ u + offsetAt n r u * minuteMicros :=
      fun u hu => local_after h.2 (by omega)
    unfold instantAt at ht
    simp only [offsetAt]
    split at ht
    · rename_i h1
      cases ht
      have hs : l - m * minuteMicros < s * minuteMicros := by simp only [minuteMicros] at *; omega
      refine ⟨.inl (by rw [ite_eq_left hs]; omega), fun u hu => ?_⟩
      split at hu <;> omega
    · rename_i h1
      split at ht
      · rename_i h2
        split at ht
        · rename_i hn
          cases ht
          have hs : ¬ l - m * minuteMicros < s * minuteMicros := by simp only [minuteMicros] at *; omega
          have none' : ∀ u, u + (if u < s * minuteMicros then m else offsetAt n r u) * minuteMicros ≠ l := by
            intro u hu
            split at hu
            · simp only [minuteMicros] at *; omega
            · have := after u ‹_›; omega
          have ho : offsetAt n r (l - m * minuteMicros) = n := by
            cases r with
            | nil => rfl
            | cons d r =>
              obtain ⟨s', n'⟩ := d
              have h' := h.2
              simp only [spaced, Bool.and_eq_true, decide_eq_true_eq] at h'
              exact ite_eq_left (by simp only [minuteMicros] at *; omega)
          refine ⟨.inr ⟨?_, none'⟩, fun u hu => absurd hu (none' u)⟩
          rw [ite_eq_right hs, ho]; simp only [minuteMicros] at *; omega
        · cases ht
      · rename_i h2
        have hs := instant_after h.2 (by omega) ht
        obtain ⟨h3, h4⟩ := ih h.2 ht
        rw [ite_eq_right (by omega : ¬ t < s * minuteMicros)]
        have before : ∀ u, u < s * minuteMicros → u + m * minuteMicros ≠ l := fun u hu => by simp only [minuteMicros] at *; omega
        constructor
        · refine h3.imp id fun ⟨h5, h6⟩ => ⟨h5, fun u hu => ?_⟩
          split at hu
          · exact before u ‹_› hu
          · exact h6 u hu
        · intro u hu
          split at hu
          · exact absurd hu (before u ‹_›)
          · exact h4 u hu

/-- **What a local time stands for.** `spaced` is checked for every zone of the table (`zoneRows_spaced`).

意味: 日付と時刻 `l` から求めた時刻 `t` では、時計は `l` を指すか、`l` が飛ばされる時刻で、時計はその 1 時間後を指す。時計が `l` を指す時刻が、述べている期間の中に
ほかにもあるなら、`t` は、そのうちの最初のものである。 -/
theorem toUtc_spec {r : ClockRules} (h : spaced r.start r.first r.changes = true) {l t : Int} (ht : r.toUtc l = some t) :
    ((r.minutes t).map (fun m => t + m * minuteMicros) = some l ∨
      ((r.minutes t).map (fun m => t + m * minuteMicros) = some (l + 60 * minuteMicros) ∧
        ∀ u, (r.minutes u).map (fun m => u + m * minuteMicros) ≠ some l)) ∧
    ∀ u, (r.minutes u).map (fun m => u + m * minuteMicros) = some l → t ≤ u := by
  unfold toUtc at ht
  obtain ⟨t', h1, h2⟩ := Option.bind_eq_some_iff.1 ht
  split at h2
  · rename_i hw
    cases h2
    have hm : r.minutes t = some (offsetAt r.first r.changes t) := ite_eq_left (by simp only [minuteMicros] at *; omega)
    obtain ⟨h3, h4⟩ := instantAt_spec h h1
    have use : ∀ u, (r.minutes u).map (fun m => u + m * minuteMicros) = some l → u + offsetAt r.first r.changes u * minuteMicros = l := by
      intro u hu
      unfold minutes at hu
      split at hu
      · simpa using hu
      · cases hu
    rw [hm]
    exact ⟨h3.imp (congrArg some) fun ⟨h5, h6⟩ => ⟨congrArg some h5, fun u hu => h6 u (use u hu)⟩, fun u hu => h4 u (use u hu)⟩
  · cases h2

end ClockRules

/-- **A row of the table of named zones.** Each name has its characters beside it as one number, which only makes the search fast: `zoneRow?` compares the
name as well. `code` holds the changes, the first one in the last place: of every 40 binary digits the lower 28 are the minute of the change since 1970, the upper 12 the new
offset in minutes plus 2048.

意味: 名前のあるタイムゾーンの表の 1 行。`names` は名前（と、それを数にしたもの）、`start` は述べている最初の年、`stop` は最後の年の次の年、`first` は最初の差（分）、
`code` は変わり目の並びを 1 つの数にしたもの。 -/
structure ZoneRow where
  names : List (String × Nat)
  start : Int
  stop : Int
  first : Int
  code : Nat

/-- 意味: 1 つの数にした変わり目の並びを、元に戻したもの。`fuel` は、並びの長さの上限。 -/
def decodeChanges : (fuel : Nat) → Nat → List (Int × Int)
  | 0, _ => []
  | k + 1, n => if n = 0 then [] else (((n % 2 ^ 28 : Nat) : Int), ((n / 2 ^ 28 % 2 ^ 12 : Nat) : Int) - 2048) :: decodeChanges k (n / 2 ^ 40)

/-- 意味: 1970 年から 2099 年までの年 `y` の始まり（UTC）を、1970 年からの分で表したもの。 -/
def yearMinutes (y : Int) : Int := (365 * (y - 1970) + (y - 1969) / 4) * 1440

/-- 意味: 表の行の述べる、時計の進み方。 -/
def ZoneRow.rules (r : ZoneRow) : ClockRules := ⟨yearMinutes r.start, yearMinutes r.stop, r.first, decodeChanges 400 r.code⟩

/-- 意味: 名前の文字を、1 つの数にしたもの。 -/
def nameCode (z : String) : Nat := z.toList.foldl (fun n c => n * 256 + c.toNat) 0

end Flowtract.GoogleSql.Core
