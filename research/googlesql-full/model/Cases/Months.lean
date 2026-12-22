import GModel.Typing

/-!
# P8. DATE_TRUNC(day, MONTH)

`SELECT day, DATE_TRUNC(day, MONTH) FROM t`. Requirement: the second column is the first day
of the month of the first column. DATE is a number of days with a range; the calendar is
arithmetic, so that `omega` proves facts about every day and the kernel computes examples.
-/

namespace Cases.Months

open GModel

def query : Rel := .project [.col 0, .call .monthOf [.col 0]] (.table "t")

def Post (out : Table) : Prop :=
  ∀ r ∈ out, r = [.null, .null] ∨ ∃ d m : Int, r = [.date d, .date m] ∧
    (civil m).1 = (civil d).1 ∧ (civil m).2.1 = (civil d).2.1 ∧ (civil m).2.2 = 1

-- begin proof
/-- The year of the 400-year era, from the day of the era. -/
def yoe (doe : Nat) : Nat := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365

/-- The first day of a year (from 1 March) of the era. -/
def start (y : Nat) : Nat := 365 * y + y / 4 - y / 100

theorem yoe_mono {a b : Nat} (h : a ≤ b) : yoe a ≤ yoe b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => refine Nat.le_trans ih (Nat.div_le_div_right ?_); omega

/-- The first and the last day of every year of the era, checked one by one. -/
theorem yoe_ends : ∀ y < 400, yoe (start y) = y ∧ yoe (min (start (y + 1)) 146097 - 1) = y := by decide +kernel

/-- A day not before the start of its year has the same year as every earlier day of it. -/
theorem yoe_same {a b y : Nat} (hy : y < 400) (hb : yoe b = y) (h : a ≤ b) (hs : start y ≤ a) : yoe a = y :=
  Nat.le_antisymm (hb ▸ yoe_mono h) ((yoe_ends y hy).1 ▸ yoe_mono hs)

theorem start_le {b : Nat} (hb : b < 146097) : yoe b < 400 ∧ start (yoe b) ≤ b := by
  have hy : yoe b < 400 := Nat.lt_succ_of_le (yoe_mono (b := 146096) (by omega))
  refine ⟨hy, Nat.le_of_not_lt fun h => ?_⟩
  cases hc : yoe b with
  | zero => rw [hc] at h; simp [start] at h
  | succ y =>
    rw [hc] at h hy
    have h2 := (yoe_ends y (by omega)).2
    have : yoe b ≤ y := h2 ▸ yoe_mono (by omega)
    omega

/-- `civil` in terms of the year of the era. -/
theorem civil_eq (era : Int) {n : Nat} (hn : n < 146097) (hs : start (yoe n) ≤ n) :
    civil (era * 146097 + n - 719468) =
      let doy := n - start (yoe n)
      let mp := (5 * doy + 2) / 153
      let m : Int := if mp < 10 then mp + 3 else mp - 9
      ((yoe n : Int) + era * 400 + (if m ≤ 2 then 1 else 0), m, (doy : Int) - (153 * mp + 2) / 5 + 1) := by
  have h1 : (era * 146097 + n - 719468 + 719468) / 146097 = era := by omega
  have h2 : era * 146097 + n - 719468 + 719468 - era * 146097 = (n : Int) := by omega
  have h3 : ((n : Int) - n / 1460 + n / 36524 - n / 146096) / 365 = (yoe n : Nat) := by unfold yoe; omega
  have h4 : (n : Int) - (365 * (yoe n : Nat) + (yoe n : Nat) / 4 - (yoe n : Nat) / 100) =
      ((n - start (yoe n) : Nat) : Int) := by unfold start at *; omega
  unfold civil
  simp only [h1, h2, h3, h4]
  generalize n - start (yoe n) = doy
  have h5 : (5 * (doy : Int) + 2) / 153 = ((5 * doy + 2) / 153 : Nat) := by omega
  rw [h5]
  generalize (5 * doy + 2) / 153 = mp
  by_cases h : mp < 10
  · have : (mp : Int) < 10 := by omega
    simp only [h, this, ↓reduceIte]
  · have : ¬ (mp : Int) < 10 := by omega
    simp only [h, this, ↓reduceIte]

/-- The first of the month has the year and the month of the day, and the day 1. -/
theorem civil_trunc (d : Int) : (civil (truncMonth d)).1 = (civil d).1 ∧
    (civil (truncMonth d)).2.1 = (civil d).2.1 ∧ (civil (truncMonth d)).2.2 = 1 := by
  obtain ⟨era, n, hn, rfl⟩ : ∃ era : Int, ∃ n : Nat, n < 146097 ∧ d = era * 146097 + n - 719468 :=
    ⟨(d + 719468) / 146097, ((d + 719468) % 146097).toNat, by omega, by omega⟩
  obtain ⟨hy, hs⟩ := start_le hn
  have hc := civil_eq era hn hs
  simp only at hc
  -- the days gone since the first of the month
  obtain ⟨k, hk, hkd⟩ : ∃ k : Nat, k = (n - start (yoe n)) - (153 * ((5 * (n - start (yoe n)) + 2) / 153) + 2) / 5 ∧
      truncMonth (era * 146097 + n - 719468) = era * 146097 + (n - k : Nat) - 719468 := by
    refine ⟨_, rfl, ?_⟩
    simp only [truncMonth, hc]; omega
  have hsame : yoe (n - k) = yoe n := yoe_same hy rfl (Nat.sub_le _ _) (by omega)
  have hc' := civil_eq era (n := n - k) (by omega) (by rw [hsame]; omega)
  have hmp : (5 * (n - k - start (yoe n)) + 2) / 153 = (5 * (n - start (yoe n)) + 2) / 153 := by omega
  rw [hkd, hc', hc, hsame]
  simp only [hmp, true_and]
  omega

/-- 0001-01-01 is the first of a month. -/
theorem first_month : ∀ k < 31, dateMin ≤ truncMonth (dateMin + (k : Nat)) := by decide

theorem verified (w : World) (db : Database) (t : Table) (hdb : db "t" = some t)
    (hs : ∀ r ∈ t, Val.hasTypes r [.date] = true) : Verified w query db Post := by
  have hrow : ∀ r ∈ t, r = [.null] ∨ ∃ d, r = [.date d] ∧ dateMin ≤ truncMonth d ∧ truncMonth d ≤ dateMax := by
    intro r hr
    have := hs r hr
    rcases r with _ | ⟨a, _ | _⟩ <;> simp [Val.hasTypes] at this
    cases a <;> simp [Val.hasType] at this
    · exact .inl rfl
    · rename_i d
      refine .inr ⟨d, rfl, ?_, Int.le_trans (truncMonth_le d) this.2⟩
      by_cases h : d < dateMin + 31
      · obtain ⟨k, hk, rfl⟩ : ∃ k : Nat, k < 31 ∧ d = dateMin + k := ⟨(d - dateMin).toNat, by omega, by omega⟩
        exact first_month k hk
      · have := lt_truncMonth d; omega
  refine Rel.verified (fun _ _ hp h r hr => h r (hp.mem_iff.2 hr)) fun ch => ?_
  simp only [Rel.run, query, Rel.den, hdb, Den.project, List.nil_append, Den.reach_leaf, errsOnAll_nil]
  constructor
  · intro f hf r hr
    simp at hf
    rcases hrow r hr with rfl | ⟨d, rfl, h⟩ <;> rcases hf with rfl | rfl <;>
      simp [Expr.den, Expr.denList, EDen.call, EDen.ofRes, EDen.pure, Fn.app, strict1, date?, *]
  · intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
    rcases hrow a ha with rfl | ⟨d, rfl, h⟩
    · exact .inl rfl
    · refine .inr ⟨d, truncMonth d, ?_, civil_trunc d⟩
      simp [valsOf, Expr.den, Expr.denList, EDen.call, EDen.ofRes, EDen.pure, Fn.app, strict1, date?, h]
-- end proof

/-! ## Boundary dates -/

/-- 1970-01-01, 2024-02-29, 2000-02-29, 0001-01-01, 9999-12-31. -/
example : [0, 19782, 11016, dateMin, dateMax].map civil =
    [(1970, 1, 1), (2024, 2, 29), (2000, 2, 29), (1, 1, 1), (9999, 12, 31)] := by decide
example : (Fn.dateAdd.app ⟨0, fun _ _ => .error .raised⟩ [.date dateMax, .int 1]).toOption = none := by decide

end Cases.Months
