import Flowtract.GoogleSql.Core.Equal

/-!
# Flowtract.GoogleSql.Core.GroupKey — one text for all the values of a group

GROUP BY, SELECT DISTINCT and UNION DISTINCT put NaN and NaN, `0` and `-0`, and INTERVAL values that are as long into one group, also inside
arrays and STRUCT values ("Groupable data types", data-types). `groupText` gives every value a text that two values share exactly if they are
in one group (`groupText_eq`, `sameGroup_iff`). Grouping by the value is then grouping by the text, and texts are compared as they are.
-/

namespace Flowtract.GoogleSql.Core

mutual
/-- 意味: NULL でない値についての、`Value.standard` と同じもの。 -/
def Datum.standard : Datum → Datum
  | .float x => .float (if x.isNaN then .nan else if x.beq (.ofInt 0) then .ofInt 0 else x)
  | .interval m d u => .interval 0 0 (intervalMicros m d u)
  | .arr xs => .arr (Datum.standardAll xs)
  | .struct xs => .struct (Datum.standardAll xs)
  | d => d
def Datum.standardOpt : Option Datum → Option Datum
  | none => none
  | some d => some d.standard
/-- 意味: 配列の要素、STRUCT の欄のそれぞれを、代表する値にしたもの。 -/
def Datum.standardAll : List (Option Datum) → List (Option Datum)
  | [] => []
  | x :: xs => Datum.standardOpt x :: Datum.standardAll xs
end

/-- **The value that stands for all values equal to it where values are grouped.** All NaN values are one, `0` and `-0` are one ("Grouping
with floating point types", data-types), and two INTERVAL values are one if they are as long. Arrays are one if they have as many elements and
the elements at the same places are one, and STRUCT values if their fields are ("Grouping with arrays", "Grouping with structs", data-types).
Every other value stands for itself.

意味: 重複を除くときに、等しい値を代表する値。NaN どうし、`0` と `-0`、長さの等しい INTERVAL どうしは、同じ代表を持つ。配列は要素ごと、
STRUCT は欄ごとに代表する値にする。ほかの値の代表は、その値自身。 -/
def Value.standard (v : Value) : Value := Datum.standardOpt v

theorem Value.standard_isSome (v : Value) : v.standard.isSome = v.isSome := by
  cases v with
  | none => rfl
  | some d => cases d <;> rfl

mutual
/-- 意味: 値を `GROUP BY` と `SELECT DISTINCT` でまとめられる型。JSON と GEOGRAPHY のほかのすべてで、配列は要素の型、STRUCT はすべての欄の型が
そうであるときに限る（data-types の "Groupable data types"）。 -/
def SqlType.canGroup : SqlType → Bool
  | .json | .geography => false
  | .array t => t.canGroup
  | .struct fs => SqlType.canGroupAll fs
  | _ => true
def SqlType.canGroupAll : List (String × SqlType) → Bool
  | [] => true
  | (_, t) :: fs => t.canGroup && SqlType.canGroupAll fs
end

mutual
/-- **Whether two values are in one group**, as the documentation says it ("Groupable data types", data-types): NULL and NULL; NaN and NaN;
`0` and `-0`; INTERVAL values that are as long; arrays with as many elements, those at the same places in one group; STRUCT values with every
field in one group; otherwise equal values.

意味: NULL でない 2 つの値が、`GROUP BY` で同じ組に入ること。 -/
def Datum.sameGroup : Datum → Datum → Bool
  | .float a, .float b => (a.isNaN && b.isNaN) || a.beq b
  | .interval m d u, .interval m' d' u' => decide (intervalMicros m d u = intervalMicros m' d' u')
  | .arr as, .arr bs | .struct as, .struct bs => Datum.sameGroups as bs
  | a, b => decide (a = b)
/-- 意味: 2 つの値が、`GROUP BY` で同じ組に入ること。NULL どうしは同じ組である。 -/
def Datum.sameGroupOpt : Option Datum → Option Datum → Bool
  | none, none => true
  | some a, some b => a.sameGroup b
  | _, _ => false
/-- 意味: 2 つの並びの長さが同じで、同じ位置の値どうしが、`GROUP BY` で同じ組に入ること。 -/
def Datum.sameGroups : List (Option Datum) → List (Option Datum) → Bool
  | [], [] => true
  | a :: as, b :: bs => Datum.sameGroupOpt a b && Datum.sameGroups as bs
  | _, _ => false
end

/-- An integer as a natural number. -/
def intToken : Int → Nat
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

def optToken : Option Int → List Nat
  | none => [0]
  | some i => [1, intToken i]

/-- A list with its length before it. -/
def listTokens (l : List Nat) : List Nat := l.length :: l

mutual
/-- 意味: 値を、自然数の並びで書いたもの。異なる値の並びは異なり、どの並びも、ほかの並びの初めの部分ではない。 -/
def Datum.tokens : Datum → List Nat
  | .bool b => [1, if b then 1 else 0]
  | .int i => [2, intToken i]
  | .float x => [3, x.toBits.toNat]
  | .str s => 4 :: listTokens (s.toList.map (·.toNat))
  | .date d => [5, intToken d]
  | .timestamp t => [6, intToken t]
  | .json s => 7 :: listTokens (s.toList.map (·.toNat))
  | .numeric n => [8, intToken n]
  | .bignumeric n => [9, intToken n]
  | .bytes bs => 10 :: listTokens (bs.map (·.toNat))
  | .time t => [11, intToken t]
  | .datetime t => [12, intToken t]
  | .interval m d u => [13, intToken m, intToken d, intToken u]
  | .geography s => 14 :: listTokens (s.toList.map (·.toNat))
  | .range a b => 15 :: (optToken a ++ optToken b)
  | .arr xs => 16 :: Datum.tokensAll xs
  | .struct xs => 17 :: Datum.tokensAll xs
def Datum.tokensOpt : Option Datum → List Nat
  | none => [0]
  | some d => d.tokens
def Datum.tokensAll : List (Option Datum) → List Nat
  | [] => [0]
  | x :: xs => 1 :: (Datum.tokensOpt x ++ Datum.tokensAll xs)
end

/-- The numbers in decimal, each with a comma after it. -/
def tokenChars : List Nat → List Char
  | [] => []
  | n :: l => Nat.toDigits 10 n ++ ',' :: tokenChars l

/-- 意味: 値の組を表す文字列。2 つの値の文字列が等しいのは、`GROUP BY` で同じ組に入るとき、かつそのときに限る。NULL には NULL。 -/
def Value.groupText : Value → Value
  | none => none
  | some d => some (.str (String.ofList (tokenChars d.standard.tokens)))

theorem groupText_typed (v : Value) : v.groupText.HasType .string := by
  cases v with
  | none => exact Value.null_hasType _
  | some d => intro d' h; cases h; trivial

theorem intToken_inj {a b : Int} (h : intToken a = intToken b) : a = b := by
  cases a <;> cases b <;> simp only [intToken] at h
  · exact congrArg _ (by omega)
  · omega
  · omega
  · exact congrArg _ (by omega)

theorem optToken_inj {a b : Option Int} {r s : List Nat} (h : optToken a ++ r = optToken b ++ s) : a = b ∧ r = s := by
  cases a <;> cases b <;> simp_all [optToken]
  exact intToken_inj h.1

theorem listTokens_inj {a b r s : List Nat} (h : listTokens a ++ r = listTokens b ++ s) : a = b ∧ r = s := by
  simp only [listTokens, List.cons_append, List.cons.injEq] at h
  exact List.append_inj h.2 h.1

theorem charTokens_inj {a b : String} (h : a.toList.map (·.toNat) = b.toList.map (·.toNat)) : a = b :=
  String.toList_inj.1 ((List.map_inj_right fun _ _ e => Char.toNat_inj.1 e).1 h)

mutual
theorem Datum.tokens_inj : ∀ (a b : Datum) {r s : List Nat}, a.tokens ++ r = b.tokens ++ s → a = b ∧ r = s
  | .arr as, b, r, s, h => by
    cases b <;> simp only [Datum.tokens, List.cons_append, List.cons.injEq] at h <;> try omega
    obtain ⟨rfl, h1⟩ := Datum.tokensAll_inj as _ h.2; exact ⟨rfl, h1⟩
  | .struct as, b, r, s, h => by
    cases b <;> simp only [Datum.tokens, List.cons_append, List.cons.injEq] at h <;> try omega
    obtain ⟨rfl, h1⟩ := Datum.tokensAll_inj as _ h.2; exact ⟨rfl, h1⟩
  | .str a, b, r, s, h | .json a, b, r, s, h | .geography a, b, r, s, h => by
    cases b <;> simp only [Datum.tokens, List.cons_append, List.cons.injEq] at h <;> try omega
    obtain ⟨h1, h2⟩ := listTokens_inj h.2; exact ⟨congrArg _ (charTokens_inj h1), h2⟩
  | .bytes a, b, r, s, h => by
    cases b <;> simp only [Datum.tokens, List.cons_append, List.cons.injEq] at h <;> try omega
    obtain ⟨h1, h2⟩ := listTokens_inj h.2
    exact ⟨congrArg _ ((List.map_inj_right fun _ _ e => UInt8.toNat_inj.1 e).1 h1), h2⟩
  | .range a a', b, r, s, h => by
    cases b <;> simp only [Datum.tokens, List.cons_append, List.append_assoc, List.cons.injEq] at h <;> try omega
    obtain ⟨rfl, h1⟩ := optToken_inj h.2; obtain ⟨rfl, h2⟩ := optToken_inj h1; exact ⟨rfl, h2⟩
  | .float x, b, r, s, h => by
    cases b <;> simp only [Datum.tokens, List.cons_append, List.nil_append, List.cons.injEq] at h <;> try omega
    rename_i y
    obtain ⟨x, _⟩ := x; obtain ⟨y, _⟩ := y
    obtain rfl := UInt64.toNat_inj.1 h.2.1; exact ⟨rfl, h.2.2⟩
  | .interval m d u, b, r, s, h => by
    cases b <;> simp only [Datum.tokens, List.cons_append, List.nil_append, List.cons.injEq] at h <;> try omega
    exact ⟨by rw [intToken_inj h.2.1, intToken_inj h.2.2.1, intToken_inj h.2.2.2.1], h.2.2.2.2⟩
  | .bool a, b, r, s, h => by
    cases b <;> simp only [Datum.tokens, List.cons_append, List.nil_append, List.cons.injEq] at h <;> try omega
    rename_i b; cases a <;> cases b <;> simp_all
  | .int a, b, r, s, h | .date a, b, r, s, h | .timestamp a, b, r, s, h | .numeric a, b, r, s, h | .bignumeric a, b, r, s, h
  | .time a, b, r, s, h | .datetime a, b, r, s, h => by
    cases b <;> simp only [Datum.tokens, List.cons_append, List.nil_append, List.cons.injEq] at h <;> try omega
    exact ⟨congrArg _ (intToken_inj h.2.1), h.2.2⟩
theorem Datum.tokensOpt_inj : ∀ (a b : Option Datum) {r s : List Nat}, Datum.tokensOpt a ++ r = Datum.tokensOpt b ++ s → a = b ∧ r = s
  | none, none, _, _, h => by simpa [Datum.tokensOpt] using h
  | some a, some b, _, _, h => by obtain ⟨rfl, h1⟩ := Datum.tokens_inj a b h; exact ⟨rfl, h1⟩
  | none, some b, _, _, h => by cases b <;> simp [Datum.tokensOpt, Datum.tokens] at h
  | some a, none, _, _, h => by cases a <;> simp [Datum.tokensOpt, Datum.tokens] at h
theorem Datum.tokensAll_inj : ∀ (a b : List (Option Datum)) {r s : List Nat}, Datum.tokensAll a ++ r = Datum.tokensAll b ++ s → a = b ∧ r = s
  | [], [], _, _, h => by simpa [Datum.tokensAll] using h
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [Datum.tokensAll] at h
  | a :: as, b :: bs, _, _, h => by
    simp only [Datum.tokensAll, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨rfl, h1⟩ := Datum.tokensOpt_inj a b h
    obtain ⟨rfl, h2⟩ := Datum.tokensAll_inj as bs h1; exact ⟨rfl, h2⟩
end

theorem digits_inj : ∀ {a b r s : List Char}, (∀ c ∈ a, c.isDigit = true) → (∀ c ∈ b, c.isDigit = true) →
    a ++ ',' :: r = b ++ ',' :: s → a = b ∧ r = s
  | [], [], _, _, _, _, h => by simpa using h
  | [], c :: _, _, _, _, hb, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    have := hb c (.head _); rw [← h.1] at this; exact absurd this (by decide)
  | c :: _, [], _, _, ha, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    have := ha c (.head _); rw [h.1] at this; exact absurd this (by decide)
  | c :: a, d :: b, r, s, ha, hb, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h1⟩ := h
    obtain ⟨rfl, h2⟩ := digits_inj (fun x hx => ha x (.tail _ hx)) (fun x hx => hb x (.tail _ hx)) h1; exact ⟨rfl, h2⟩

theorem tokenChars_inj : ∀ {a b : List Nat}, tokenChars a = tokenChars b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [tokenChars] at h
  | m :: a, n :: b, h => by
    have hd : ∀ n, ∀ c ∈ Nat.toDigits 10 n, c.isDigit = true := fun _ _ hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
    obtain ⟨h1, h2⟩ := digits_inj (hd m) (hd n) h
    rw [tokenChars_inj h2, show m = n by rw [← Nat.ofDigitChars_ten_toDigits (n := m), h1, Nat.ofDigitChars_ten_toDigits]]

/-- Two values have one text exactly if one value stands for both. -/
theorem groupText_eq {a b : Value} : a.groupText = b.groupText ↔ a.standard = b.standard := by
  cases a <;> cases b <;> simp only [Value.groupText, Value.standard, Datum.standardOpt, Option.some.injEq, Datum.str.injEq, reduceCtorEq]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h := tokenChars_inj (String.ofList_inj.1 h)
  exact (Datum.tokens_inj _ _ (r := []) (s := []) (by rw [h])).1

/-! ## The standard value is that of the documentation -/

section
open Float.Model Float.Model.UnpackedFloat
private abbrev F := Format.binary64

private theorem parts_inj {a b : BitVec F.numBits} (h1 : unpackSign a = unpackSign b) (h2 : unpackExponent a = unpackExponent b)
    (h3 : unpackMantissa a = unpackMantissa b) : a = b := by
  have h1 := congrArg BitVec.toNat h1
  have h2 := congrArg BitVec.toNat h2
  have h3 := congrArg BitVec.toNat h3
  simp only [unpackSign, unpackExponent, unpackMantissa, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at h1 h2 h3
  have ha := a.isLt; have hb := b.isLt
  refine BitVec.eq_of_toNat_eq ?_
  simp only [F, Format.numBits] at ha hb h1 h2 h3
  omega

private theorem sign_inj {a b : BitVec 1} (h : Sign.ofBitVec a = Sign.ofBitVec b) : a = b := by
  revert a b; decide

/-- A double is determined by what it unpacks to. -/
theorem unpack_inj {a b : Float.Model} (h : a.unpack = b.unpack) : a = b := by
  obtain ⟨⟨a⟩, ha⟩ := a
  obtain ⟨⟨b⟩, hb⟩ := b
  suffices a = b by subst this; rfl
  have ha := ha.eq_packedNaN
  have hb := hb.eq_packedNaN
  have la := (unpackMantissa (spec := F) a).isLt
  have lb := (unpackMantissa (spec := F) b).isLt
  simp only [Float.Model.unpack, UnpackedFloat.unpack] at h ha hb
  have one : ∀ m : BitVec 52, (1#1 ++ m).toNat = 2 ^ 52 + m.toNat := fun m => by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt m.isLt]; rfl
  have la := (unpackMantissa (spec := F) a).isLt
  have lb := (unpackMantissa (spec := F) b).isLt
  have done := @parts_inj a b
  by_cases a1 : unpackExponent (spec := F) a = -1#11 <;> by_cases b1 : unpackExponent (spec := F) b = -1#11
  · rw [ite_eq_left a1, ite_eq_left b1] at h
    by_cases a3 : unpackMantissa (spec := F) a = 0#52 <;> by_cases b3 : unpackMantissa (spec := F) b = 0#52
    · rw [ite_eq_left a3, ite_eq_left b3] at h
      exact done (sign_inj (UnpackedFloat.infinity.inj h)) (a1.trans b1.symm) (a3.trans b3.symm)
    · rw [ite_eq_left a3, ite_eq_right b3] at h; exact absurd h (by simp)
    · rw [ite_eq_right a3, ite_eq_left b3] at h; exact absurd h (by simp)
    · exact (ha a1 a3).trans (hb b1 b3).symm
  · rw [ite_eq_left a1, ite_eq_right b1] at h
    exfalso; (repeat' split at h) <;> simp at h
  · rw [ite_eq_right a1, ite_eq_left b1] at h
    exfalso; (repeat' split at h) <;> simp at h
  · rw [ite_eq_right a1, ite_eq_right b1] at h
    by_cases a2 : unpackExponent (spec := F) a = 0#11 <;> by_cases b2 : unpackExponent (spec := F) b = 0#11
    · rw [ite_eq_left a2, ite_eq_left b2] at h
      by_cases a3 : unpackMantissa (spec := F) a = 0#52 <;> by_cases b3 : unpackMantissa (spec := F) b = 0#52
      · rw [dite_eq_left a3, dite_eq_left b3] at h
        exact done (sign_inj (UnpackedFloat.zero.inj h)) (a2.trans b2.symm) (a3.trans b3.symm)
      · rw [dite_eq_left a3, dite_eq_right b3] at h; exact absurd h (by simp)
      · rw [dite_eq_right a3, dite_eq_left b3] at h; exact absurd h (by simp)
      · rw [dite_eq_right a3, dite_eq_right b3] at h
        have h := UnpackedFloat.finite.inj h
        exact done (sign_inj h.1) (a2.trans b2.symm) (BitVec.eq_of_toNat_eq h.2.1)
    · rw [ite_eq_left a2, ite_eq_right b2] at h
      split at h
      · exact absurd h (by simp)
      · have h := (UnpackedFloat.finite.inj h).2.1
        have := one (unpackMantissa (spec := F) b)
        simp only [F] at *; omega
    · rw [ite_eq_right a2, ite_eq_left b2] at h
      split at h
      · exact absurd h (by simp)
      · have h := (UnpackedFloat.finite.inj h).2.1
        have := one (unpackMantissa (spec := F) a)
        simp only [F] at *; omega
    · rw [ite_eq_right a2, ite_eq_right b2] at h
      have h := UnpackedFloat.finite.inj h
      have h1 := one (unpackMantissa (spec := F) a)
      have h2 := one (unpackMantissa (spec := F) b)
      refine done (sign_inj h.1) (BitVec.eq_of_toNat_eq ?_) (BitVec.eq_of_toNat_eq ?_)
      · have := h.2.2; simp only [F] at *; omega
      · have := h.2.1; simp only [F] at *; omega
end

theorem float_beq {a b : Float.Model} :
    a.beq b = true ↔ (a = b ∧ a.isNaN = false) ∨ (∃ s, a.unpack = .zero s) ∧ ∃ t, b.unpack = .zero t := by
  refine (unpacked_beq _ _).trans ?_
  have hn : a.isNaN = false ↔ a.unpack ≠ .notANumber := by
    unfold Float.Model.isNaN; cases a.unpack <;> simp [Float.Model.UnpackedFloat.isNaN]
  rw [hn]
  exact ⟨fun h => h.imp (fun h => ⟨unpack_inj h.1, h.2⟩) fun ⟨s, t, h1, h2⟩ => ⟨⟨s, h1⟩, t, h2⟩,
    fun h => h.imp (fun h => ⟨congrArg _ h.1, h.2⟩) fun ⟨⟨s, h1⟩, t, h2⟩ => ⟨s, t, h1, h2⟩⟩

/-- 意味: NaN と NaN、等しい FLOAT64 どうしは、代表する値が同じで、ほかは違う。 -/
theorem float_group (a b : Float.Model) :
    ((a.isNaN && b.isNaN) || a.beq b) = true ↔ Datum.standard (.float a) = Datum.standard (.float b) := by
  have n0 : Float.Model.isNaN .nan = true := by decide +kernel
  have z0 : ∃ s, (Float.Model.ofInt 0).unpack = .zero s := ⟨.positive, rfl⟩
  have hz : ∀ x : Float.Model, x.beq (.ofInt 0) = true ↔ ∃ s, x.unpack = .zero s := fun x => by
    refine float_beq.trans ⟨fun h => ?_, fun h => .inr ⟨h, z0⟩⟩
    rcases h with ⟨rfl, -⟩ | h
    · exact z0
    · exact h.1
  have hnz : ∀ x : Float.Model, (∃ s, x.unpack = .zero s) → x.isNaN = false := fun x ⟨s, h⟩ => by
    unfold Float.Model.isNaN; rw [h]; rfl
  simp only [Datum.standard, Datum.float.injEq, Bool.or_eq_true, Bool.and_eq_true, float_beq, hz]
  have ha := hnz a; have hb := hnz b; have h0 := hnz _ z0
  split <;> split <;> (try split) <;> (try split) <;> grind

mutual
theorem Datum.sameGroup_iff : ∀ a b : Datum, a.sameGroup b = true ↔ a.standard = b.standard
  | .arr as, b => by cases b <;> simp [Datum.sameGroup, Datum.standard, Datum.sameGroups_iff as]
  | .struct as, b => by cases b <;> simp [Datum.sameGroup, Datum.standard, Datum.sameGroups_iff as]
  | .float x, b => by
    cases b with
    | float y => exact float_group x y
    | _ => simp [Datum.sameGroup, Datum.standard]
  | .bool _, b | .int _, b | .str _, b | .date _, b | .timestamp _, b | .json _, b | .numeric _, b | .bignumeric _, b
  | .bytes _, b | .time _, b | .datetime _, b | .interval .., b | .geography _, b | .range .., b => by
    cases b <;> simp [Datum.sameGroup, Datum.standard]
theorem Datum.sameGroupOpt_iff : ∀ a b : Option Datum, Datum.sameGroupOpt a b = true ↔ Datum.standardOpt a = Datum.standardOpt b
  | none, b => by cases b <;> simp [Datum.sameGroupOpt, Datum.standardOpt]
  | some a, b => by cases b <;> simp [Datum.sameGroupOpt, Datum.standardOpt, Datum.sameGroup_iff a]
theorem Datum.sameGroups_iff : ∀ as bs : List (Option Datum), Datum.sameGroups as bs = true ↔ Datum.standardAll as = Datum.standardAll bs
  | [], bs => by cases bs <;> simp [Datum.sameGroups, Datum.standardAll]
  | a :: as, bs => by cases bs <;> simp [Datum.sameGroups, Datum.standardAll, Datum.sameGroupOpt_iff a, Datum.sameGroups_iff as]
end

/-- 題名: 2 つの値の、組を表す文字列が等しいのは、GROUP BY で同じ組に入るとき、かつそのときに限る

**Grouping by the text is grouping as the documentation says it.** -/
theorem groupText_sameGroup {a b : Value} : a.groupText = b.groupText ↔ Datum.sameGroupOpt a b = true :=
  groupText_eq.trans (Datum.sameGroupOpt_iff a b).symm

example : Datum.sameGroupOpt (some (.arr [some (.float .nan), none])) (some (.arr [some (.float .nan), none])) ∧
    Datum.sameGroupOpt (some (.struct [some (.interval 1 0 0)])) (some (.struct [some (.interval 0 30 0)])) ∧
    !Datum.sameGroupOpt (some (.arr [none])) (some (.arr [none, none])) ∧ !Datum.sameGroupOpt (some (.arr [])) none := by decide +kernel
example : Value.groupText (some (.arr [some (.int 1), none])) = some (.str "16,1,2,2,1,0,0,") := by decide +kernel

end Flowtract.GoogleSql.Core
