import Flowtract.GoogleSql.Core.Builtins

/-!
# Flowtract.GoogleSql.Core.Builtin.CastLaws — a value written as a text and read again

For authors: numbers and dates keep their identity as texts. Two different INT64 values, or two different dates, have
different texts, and reading the text gives the value back.
-/

namespace Flowtract.GoogleSql.Core

theorem natChars_digit {n : Nat} {c : Char} (h : c ∈ natChars n) : c.isDigit = true :=
  Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem natChars_ne_nil (n : Nat) : natChars n ≠ [] := by
  intro h
  have := Nat.length_toDigits_pos (b := 10) (n := n)
  simp only [natChars] at h; simp [h] at this

theorem natOf?_natChars (n : Nat) : natOf? (natChars n) = some n := by
  unfold natOf?
  rw [ite_eq_left ⟨natChars_ne_nil n, List.all_eq_true.2 fun c => natChars_digit⟩]
  exact congrArg some Nat.ofDigitChars_ten_toDigits

theorem padChars_digit {w n : Nat} {c : Char} (h : c ∈ padChars w n) : c.isDigit = true := by
  simp only [padChars, List.mem_append, List.mem_replicate] at h
  rcases h with ⟨_, rfl⟩ | h
  · decide
  · exact natChars_digit h

theorem natOf?_padChars (w n : Nat) : natOf? (padChars w n) = some n := by
  unfold natOf?
  rw [ite_eq_left ⟨by simp [padChars, natChars_ne_nil], List.all_eq_true.2 fun c => padChars_digit⟩]
  simp only [padChars, Nat.ofDigitChars_append, Nat.ofDigitChars_replicate_zero, Nat.mul_zero]
  exact congrArg some Nat.ofDigitChars_ten_toDigits

theorem padChars_length {w n : Nat} (hw : 0 < w) (h : n < 10 ^ w) : (padChars w n).length = w := by
  have : (natChars n).length ≤ w := (Nat.length_toDigits_le_iff (by decide) hw).2 h
  simp only [padChars, List.length_append, List.length_replicate]; omega

theorem ne_of_digit {c d : Char} (h : c.isDigit = true) (hd : d.isDigit = false) : c ≠ d := fun e => by simp [e, hd] at h

theorem digit_not_blank {c : Char} (h : c.isDigit = true) : isBlank c = false := by
  have h1 := ne_of_digit h (d := ' ') (by decide)
  rw [Char.isDigit_iff_toNat] at h
  have : '0'.toNat = 48 := by decide
  simp only [isBlank, h1, decide_false, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem signOf_digits {cs : List Char} (h : ∀ c ∈ cs, c.isDigit = true) : signOf cs = (false, cs) := by
  unfold signOf
  split
  · exact absurd (h '-' (by simp)) (by decide)
  · exact absurd (h '+' (by simp)) (by decide)
  · rfl

theorem signOf_intChars (i : Int) : signOf (intChars i) = (decide (i < 0), natChars i.natAbs) := by
  unfold intChars
  split
  · simp [signOf, *]
  · rw [signOf_digits fun c => natChars_digit]; simp [*]

theorem applySign_natAbs (i : Int) : applySign (decide (i < 0)) i.natAbs = i := by
  unfold applySign; by_cases h : i < 0 <;> simp [h] <;> omega

/-- 題名: INT64 の整数を文字列に書いて読み戻すと、元の整数になる -/
theorem readInt_intChars {i : Int} (h : InInt64 i) : readTrimmed readInt (intChars i) = .value (.int i) := by
  have hb : (intChars i).any isBlank = false := by
    rw [List.any_eq_false]
    intro c hc
    unfold intChars at hc
    have key : ∀ c ∈ natChars i.natAbs, ¬ isBlank c = true := fun c hc => by simp [digit_not_blank (natChars_digit hc)]
    split at hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · decide
      · exact key c hc
    · exact key c hc
  simp only [readTrimmed, hb, Bool.false_eq_true, ite_false, readInt, signOf_intChars, natOf?_natChars, applySign_natAbs, intDatum?, ite_eq_left h,
    TextRead.ofOption]

/-- 題名: 異なる整数は、異なる文字列に書かれる -/
theorem intChars_inj {i j : Int} (h : intChars i = intChars j) : i = j := by
  have h2 := congrArg signOf h
  rw [signOf_intChars, signOf_intChars, Prod.mk.injEq] at h2
  have h3 := congrArg natOf? h2.2
  rw [natOf?_natChars, natOf?_natChars] at h3
  rw [← applySign_natAbs i, ← applySign_natAbs j, h2.1, Option.some.inj h3]

theorem splitChars_ne_nil (sep : Char) : ∀ cs, splitChars sep cs ≠ []
  | [] => by simp [splitChars]
  | c :: cs => by
    unfold splitChars; split
    · simp
    · split <;> simp

theorem splitChars_part {sep : Char} : ∀ {a : List Char}, sep ∉ a → splitChars sep a = [a]
  | [], _ => rfl
  | c :: a, h => by
    simp only [List.mem_cons, not_or] at h
    simp [splitChars, Ne.symm h.1, splitChars_part h.2]

theorem splitChars_append {sep : Char} {b : List Char} : ∀ {a : List Char}, sep ∉ a → splitChars sep (a ++ sep :: b) = a :: splitChars sep b
  | [], _ => by simp [splitChars]
  | c :: a, h => by
    simp only [List.mem_cons, not_or] at h
    simp [splitChars, Ne.symm h.1, splitChars_append h.2]

/-- Within 400 years of 146097 days: the year of a day, and the day of its year. -/
theorem yearOfEra {n y : Int} (h : 0 ≤ n ∧ n < 146097) (hy : y = (n - n / 1460 + n / 36524 - n / 146096) / 365) :
    (0 ≤ y ∧ y < 400) ∧ 0 ≤ n - (365 * y + y / 4 - y / 100) ∧ n - (365 * y + y / 4 - y / 100) ≤ 365 := by
  have h1 : 0 ≤ y ∧ y < 400 := by omega
  refine ⟨h1, ?_⟩
  have hc : y / 100 = 0 ∨ y / 100 = 1 ∨ y / 100 = 2 ∨ y / 100 = 3 := by omega
  have he : n / 36524 = 0 ∨ n / 36524 = 1 ∨ n / 36524 = 2 ∨ n / 36524 = 3 ∨ n / 36524 = 4 := by omega
  have hf : n / 146096 = 0 ∨ n / 146096 = 1 := by omega
  rcases hc with hc | hc | hc | hc <;> rcases he with he | he | he | he | he <;> rcases hf with hf | hf <;> rw [hc] <;> rw [he, hf] at hy <;> omega

/-- A date is taken apart into 400 years, a year of them counted from March, a day of the year and a month. -/
theorem civil_parts (d : Int) : ∃ era y q m : Int, (0 ≤ y ∧ y < 400) ∧ (0 ≤ q ∧ q ≤ 365) ∧ m = (5 * q + 2) / 153 ∧
    d + 719468 = era * 146097 + (365 * y + y / 4 - y / 100) + q ∧
    civil d = (y + era * 400 + (if (if m < 10 then m + 3 else m - 9) ≤ 2 then 1 else 0), if m < 10 then m + 3 else m - 9,
      q - (153 * m + 2) / 5 + 1) := by
  have hn : 0 ≤ d + 719468 - (d + 719468) / 146097 * 146097 ∧ d + 719468 - (d + 719468) / 146097 * 146097 < 146097 := by omega
  obtain ⟨h1, h2, h3⟩ := yearOfEra hn rfl
  exact ⟨(d + 719468) / 146097, _, _, _, h1, ⟨h2, h3⟩, rfl, by omega, rfl⟩

/-- 題名: 日付を年、月、日に分けて組み立て直すと、元の日付になる -/
theorem daysFromCivil_civil (d : Int) : daysFromCivil (civil d).1 (civil d).2.1 (civil d).2.2 = d := by
  obtain ⟨era, y, q, m, hy, hq, hm, hd, h⟩ := civil_parts d
  rw [h]
  by_cases hc : m < 10 <;> simp only [daysFromCivil, hc, ite_true, ite_false]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), show (m + 3 + 9) % 12 = m by omega, show (y + era * 400 + 0) / 400 = era by omega,
      show y + era * 400 + 0 - era * 400 = y by omega]
    omega
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), show (m - 9 + 9) % 12 = m by omega, show (y + era * 400 + 1 - 1) / 400 = era by omega,
      show y + era * 400 + 1 - 1 - era * 400 = y by omega]
    omega

theorem civil_bounds {d : Int} (h : dateMin ≤ d ∧ d ≤ dateMax) :
    (0 ≤ (civil d).1 ∧ (civil d).1 < 10000) ∧ (0 ≤ (civil d).2.1 ∧ (civil d).2.1 < 100) ∧ (0 ≤ (civil d).2.2 ∧ (civil d).2.2 < 100) := by
  simp only [dateMin, dateMax] at h
  obtain ⟨era, y, q, m, hy, hq, hm, hd, h'⟩ := civil_parts d
  rw [h']
  by_cases hc : m < 10 <;> simp only [hc, ite_true, ite_false]
  · rw [ite_eq_right (by omega)]; omega
  · rw [ite_eq_left (by omega)]; omega
theorem natIn?_padChars {lo hi w n : Nat} (hw : 0 < w) (h : n < 10 ^ w) (hl : lo ≤ w) (hh : w ≤ hi) :
    natIn? lo hi (padChars w n) = some n := by
  simp only [natIn?, padChars_length hw h, hl, hh, and_self, ite_true, natOf?_padChars]

/-- 題名: 日付を文字列に書いて読み戻すと、元の日付になる -/
theorem dateOf?_dateChars {d : Int} (h : dateMin ≤ d ∧ d ≤ dateMax) : dateOf? (dateChars d) = some d := by
  obtain ⟨hy, hm, hk⟩ := civil_bounds h
  have hr := daysFromCivil_civil d
  have no : ∀ w n, '-' ∉ padChars w n := fun w n hc => ne_of_digit (padChars_digit hc) (by decide) rfl
  unfold dateOf? dateChars
  simp only [List.append_assoc, List.cons_append, splitChars_append (no _ _), splitChars_part (no _ _)]
  have b1 : (civil d).1.toNat < 10 ^ 4 := by omega
  have b2 : (civil d).2.1.toNat < 10 ^ 2 := by omega
  have b3 : (civil d).2.2.toNat < 10 ^ 2 := by omega
  rw [natIn?_padChars (by decide) b1 (by decide) (by decide), natIn?_padChars (by decide) b2 (by decide) (by decide),
    natIn?_padChars (by decide) b3 (by decide) (by decide)]
  simp only [Int.toNat_of_nonneg hy.1, Int.toNat_of_nonneg hm.1, Int.toNat_of_nonneg hk.1, hr, h, and_self, ite_true]

/-- 題名: 異なる日付は、異なる文字列に書かれる -/
theorem dateChars_inj {d e : Int} (hd : dateMin ≤ d ∧ d ≤ dateMax) (he : dateMin ≤ e ∧ e ≤ dateMax) (h : dateChars d = dateChars e) :
    d = e := by
  have := dateOf?_dateChars hd
  rw [h, dateOf?_dateChars he] at this
  exact (Option.some.inj this).symm

/-! ## The same for the functions of SQL -/

/-- 題名: CAST(i AS STRING) は、整数を十進法で書いた文字列 -/
theorem cast_int_string (i : Int) : CastFn.intToString.app [some (.int i)] = .ok (some (.str (String.ofList (intChars i)))) := rfl

/-- 題名: CAST(i AS STRING) = CAST(j AS STRING) なら、i = j -/
theorem cast_int_string_inj {i j : Int} (h : CastFn.intToString.app [some (.int i)] = CastFn.intToString.app [some (.int j)]) : i = j := by
  simp only [cast_int_string, Except.ok.injEq, Option.some.injEq, Datum.str.injEq] at h
  exact intChars_inj (by simpa using congrArg String.toList h)

theorem cast_known (f : CastFact) : (BuiltinFn.cast f).entry.known = f.known := rfl

/-- 題名: CAST(CAST(i AS STRING) AS INT64) は、i である -/
theorem cast_string_int (F : Fns) {i : Int} (h : InInt64 i) :
    F.value (.cast .stringToInt) [some (.str (String.ofList (intChars i)))] = .ok (some (.int i)) := by
  have hk : (BuiltinFn.cast .stringToInt).entry.known [some (.str (String.ofList (intChars i)))] = some (.ok (some (.int i))) := by
    rw [cast_known]
    simp only [CastFact.known, CastFact.read, CastFact.readText, String.toList_ofList, readInt_intChars h]
    exact ite_eq_left h
  simp only [Fns.value, hk]

/-- 題名: CAST(d AS STRING) = CAST(e AS STRING) なら、d = e（d と e は DATE） -/
theorem cast_date_string_inj {d e : Int} (hd : dateMin ≤ d ∧ d ≤ dateMax) (he : dateMin ≤ e ∧ e ≤ dateMax)
    (h : CastFn.dateToString.app [some (.date d)] = CastFn.dateToString.app [some (.date e)]) : d = e := by
  simp only [CastFn.app, strict1, CastFn.conv, CastFn.text, CastFn.give, Except.ok.injEq, Option.some.injEq, Datum.str.injEq] at h
  exact dateChars_inj hd he (by simpa using congrArg String.toList h)

/-- 題名: CAST(CAST(d AS STRING) AS DATE) は、d である -/
theorem cast_string_date {d : Int} (h : dateMin ≤ d ∧ d ≤ dateMax) :
    CastFn.stringToDate.app [some (.str (String.ofList (dateChars d)))] = .ok (some (.date d)) := by
  simp only [CastFn.app, strict1, CastFn.conv, String.toList_ofList, dateOf?_dateChars h, Option.map_some, CastFn.orErr, CastFn.give]

end Flowtract.GoogleSql.Core
