import Flowtract.GoogleSql.Core.Builtins

/-!
# Flowtract.GoogleSql.Core.Builtin.CastLaws — a value written as a text and read again

For authors: numbers, dates and timestamps keep their identity as texts. Two different values of one of these types have different
texts (`append_sep_inj` for texts joined with a separator); for numbers and dates, reading the text gives the value back.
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

/-- What stands before the first separator, and what after it, can be read off a text. -/
theorem append_sep_inj {α : Type} {sep : α} : ∀ {a a' b b' : List α}, sep ∉ a → sep ∉ a' → a ++ sep :: b = a' ++ sep :: b' → a = a' ∧ b = b'
  | [], [], _, _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], _ :: _, _, _, _, h', h => absurd ((List.cons.inj h).1 ▸ List.mem_cons_self) h'
  | _ :: _, [], _, _, h', _, h => absurd ((List.cons.inj h).1 ▸ List.mem_cons_self) h'
  | x :: a, y :: a', b, b', ha, ha', h => by
    simp only [List.mem_cons, not_or] at ha ha'
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := append_sep_inj ha.2 ha'.2 h
    exact ⟨rfl, rfl⟩

theorem padChars_inj {w n m : Nat} (h : padChars w n = padChars w m) : n = m := by
  have := natOf?_padChars w n
  rw [h, natOf?_padChars] at this
  exact (Option.some.inj this).symm

/-- A character that is no digit does not occur in a number, also when it is filled up with zeros. -/
theorem padChars_free {w n : Nat} {c : Char} (hc : c.isDigit = false) : c ∉ padChars w n := fun h => ne_of_digit (padChars_digit h) hc rfl

theorem intChars_free {i : Int} {c : Char} (hc : c.isDigit = false) (hm : c ≠ '-') : c ∉ intChars i := by
  intro h
  unfold intChars at h
  split at h
  · rcases List.mem_cons.1 h with h | h
    · exact hm h
    · exact ne_of_digit (natChars_digit h) hc rfl
  · exact ne_of_digit (natChars_digit h) hc rfl

theorem subsecondChars_inj {n m : Nat} (hn : n < 1000000) (hm : m < 1000000) (h : subsecondChars n = subsecondChars m) : n = m := by
  have l3 : ∀ k, k < 1000000 → (padChars 3 (k / 1000)).length = 3 := fun k hk => padChars_length (by decide) (by omega)
  have l6 : ∀ k, k < 1000000 → (padChars 6 k).length = 6 := fun k hk => padChars_length (by decide) (by omega)
  have h' := congrArg List.length h
  unfold subsecondChars at h h'
  by_cases n0 : n = 0 <;> by_cases m0 : m = 0 <;> by_cases n1 : n % 1000 = 0 <;> by_cases m1 : m % 1000 = 0 <;>
    simp only [n0, m0, n1, m1, ↓reduceIte, List.length_cons, List.length_nil, l3 n hn, l3 m hm, l6 n hn, l6 m hm] at h h' <;>
    first
      | omega
      | (have := padChars_inj (List.cons.inj h).2; omega)

/-- 題名: 異なる時刻は、異なる文字列に書かれる -/
theorem timeChars_inj {t u : Nat} (h : timeChars t = timeChars u) : t = u := by
  unfold timeChars at h
  simp only [List.append_assoc, List.cons_append] at h
  obtain ⟨h1, h⟩ := append_sep_inj (padChars_free (by decide)) (padChars_free (by decide)) h
  obtain ⟨h2, h⟩ := append_sep_inj (padChars_free (by decide)) (padChars_free (by decide)) h
  obtain ⟨h3, h4⟩ := List.append_inj h (by rw [padChars_length (by decide) (by omega), padChars_length (by decide) (by omega)])
  have := padChars_inj h1
  have := padChars_inj h2
  have := padChars_inj h3
  have := subsecondChars_inj (by omega) (by omega) h4
  omega

/-- 題名: 異なる時点は、異なる文字列に書かれる -/
theorem timestampChars_inj {t u : Int} (ht : timestampMin ≤ t ∧ t ≤ timestampMax) (hu : timestampMin ≤ u ∧ u ≤ timestampMax)
    (h : timestampChars t = timestampChars u) : t = u := by
  have free : ∀ d, ' ' ∉ dateChars d := fun d h => by
    unfold dateChars at h
    simp only [List.mem_append, List.mem_cons, padChars_free (c := ' ') (by decide), false_or, or_false] at h
    revert h; decide
  unfold timestampChars datetimeChars at h
  obtain ⟨h1, h2⟩ := append_sep_inj (free _) (free _) (List.append_cancel_right h)
  simp only [timestampMin, timestampMax, dateMin, dateMax, dayMicros] at *
  have h1 := dateChars_inj (by simp only [dateMin, dateMax]; omega) (by simp only [dateMin, dateMax]; omega) h1
  have h2 := timeChars_inj h2
  omega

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

/-- 題名: CAST(t AS STRING) = CAST(u AS STRING) なら、t = u（t と u は TIMESTAMP） -/
theorem cast_timestamp_string_inj {t u : Int} (ht : timestampMin ≤ t ∧ t ≤ timestampMax) (hu : timestampMin ≤ u ∧ u ≤ timestampMax)
    (h : CastFn.timestampToString.app [some (.timestamp t)] = CastFn.timestampToString.app [some (.timestamp u)]) : t = u := by
  simp only [CastFn.app, strict1, CastFn.conv, CastFn.text, CastFn.give, Except.ok.injEq, Option.some.injEq, Datum.str.injEq] at h
  exact timestampChars_inj ht hu (by simpa using congrArg String.toList h)

/-- 題名: CAST(CAST(d AS STRING) AS DATE) は、d である -/
theorem cast_string_date {d : Int} (h : dateMin ≤ d ∧ d ≤ dateMax) :
    CastFn.stringToDate.app [some (.str (String.ofList (dateChars d)))] = .ok (some (.date d)) := by
  simp only [CastFn.app, strict1, CastFn.conv, String.toList_ofList, dateOf?_dateChars h, Option.map_some, CastFn.orErr, CastFn.give]

end Flowtract.GoogleSql.Core
