import Flowtract.GoogleSql.Core.Lib.Other
import Flowtract.GoogleSql.Core.Agg.Pos

/-!
# Flowtract.GoogleSql.Core.Lib.Signed — where a FLOAT64 cannot be -0.0

What `Tree.Signed` rests on: which value `Datum.unsigned` changes, and operations whose result is never -0.0.
-/

namespace Flowtract.GoogleSql.Core

section
open Float.Model Float.Model.UnpackedFloat
private abbrev F := Format.binary64

private theorem unpackSign_parts {s : Sign} {e : BitVec F.exponentBits} {m : BitVec F.mantissaBitsWithoutImplicit} :
    unpackSign (packComponents F s e m) = s.toBitVec := by
  have key : BitVec.getLsbD (s.toBitVec ++ e ++ m) 63 = s.toBitVec.getLsbD 0 := by
    rw [BitVec.getLsbD_append, BitVec.getLsbD_append, ite_eq_right (by decide), ite_eq_right (by decide)]
    rfl
  ext i hi
  have : i = 0 := by omega
  subst this
  simp only [unpackSign, packComponents]
  rw [BitVec.getElem_extractLsb', ← BitVec.getLsbD_eq_getElem]
  exact key

private theorem minus_sign : unpackSign (spec := F) minusZero.toBits.toBitVec = 1#1 := by decide +kernel

/-- What is packed with a positive sign is not -0.0. -/
private theorem ne_of_sign {u : UnpackedFloat} (h : unpackSign (UnpackedFloat.pack F u) = 0#1) : Float.Model.pack u ≠ minusZero := fun e => by
  have := minus_sign
  rw [← e] at this
  exact absurd (h.symm.trans this) (by decide)

/-- 題名: FLOAT64 の値の ABS の結果は、-0 にならない

変数:
* `x` — 値。例: -0 -/
theorem abs_ne_minus (x : Float.Model) : x.abs ≠ minusZero := by
  refine ne_of_sign ?_
  cases x.unpack <;> simp only [UnpackedFloat.abs, UnpackedFloat.pack, packedNaN, packedInfinity, packedZero] <;> (repeat' split) <;>
    (rw [unpackSign_parts]; rfl)

private theorem minus_parts : unpackExponent (spec := F) minusZero.toBits.toBitVec = 0#11 ∧ unpackMantissa (spec := F) minusZero.toBits.toBitVec = 0#52 := by decide +kernel

/-- A number other than zero is not -0.0, also after it was packed. -/
private theorem finite_zero {s : Sign} {m : Nat} {e : Int} {h : 0 < m} (good : m < 2 ^ 52 ∨ m.log2 = 52 ∧ 0 < e + 1075) {z : Float.Model}
    (hp : unpackExponent (spec := F) z.toBits.toBitVec = 0#11 ∧ unpackMantissa (spec := F) z.toBits.toBitVec = 0#52) :
    Float.Model.pack (.finite s m e h) ≠ z := fun he => by
  rw [← he] at hp
  simp only [Float.Model.pack, UnpackedFloat.pack] at hp
  split at hp
  · rw [packedInfinity, unpackExponent_packComponents] at hp
    exact absurd hp.1 (by decide)
  · rename_i hi
    split at hp
    · rename_i hl
      rw [unpackExponent_packComponents] at hp
      have h1 := congrArg BitVec.toNat hp.1
      have hl : m.log2 = 52 := Nat.succ.inj hl
      have hi : ¬ 2048 ≤ (e + (1023 : Nat) + (52 : Nat)).toNat + 1 := hi
      have h1 : (e + (1023 : Nat) + (52 : Nat)).toNat % 2 ^ 11 = 0 := h1
      rcases good with g | g
      · have := (Nat.log2_lt (Nat.ne_of_gt h)).2 g; omega
      · omega
    · rename_i hl
      rw [unpackMantissa_packComponents] at hp
      have h1 : m % 2 ^ 52 = 0 := congrArg BitVec.toNat hp.2
      rcases good with g | g
      · omega
      · exact hl (congrArg (· + 1) g.1)

private theorem finite_ne {s : Sign} {m : Nat} {e : Int} {h : 0 < m} (good : m < 2 ^ 52 ∨ m.log2 = 52 ∧ 0 < e + 1075) :
    Float.Model.pack (.finite s m e h) ≠ minusZero := finite_zero good minus_parts

private theorem unpack_good {x : Float.Model} {s : Sign} {m : Nat} {e : Int} {h : 0 < m} (hx : x.unpack = .finite s m e h) :
    m < 2 ^ 52 ∨ m.log2 = 52 ∧ 0 < e + 1075 := by
  obtain ⟨⟨b⟩, hb⟩ := x
  have hlt : (unpackMantissa (spec := F) b).toNat < 2 ^ 52 := (unpackMantissa (spec := F) b).isLt
  have one : (1#1 ++ unpackMantissa (spec := F) b).toNat = 2 ^ 52 + (unpackMantissa (spec := F) b).toNat := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (unpackMantissa (spec := F) b).isLt]; rfl
  simp only [Float.Model.unpack, UnpackedFloat.unpack] at hx
  split at hx
  · split at hx <;> cases hx
  · split at hx
    · split at hx
      · cases hx
      · obtain ⟨-, rfl, -⟩ := UnpackedFloat.finite.inj hx
        exact .inl hlt
    · rename_i h0
      obtain ⟨-, h1, h2⟩ := UnpackedFloat.finite.inj hx
      have h1 := one.symm.trans h1
      have h2 : ((unpackExponent (spec := F) b).toNat : Int) - ((1023 : Nat) + (52 : Nat)) = e := h2
      have h3 : (unpackExponent (spec := F) b).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
      refine .inr ⟨(Nat.log2_eq_iff (Nat.ne_of_gt h)).2 ⟨by omega, by omega⟩, by omega⟩

private theorem shifted (em : ExtendedMantissa) : ∀ k : Nat, (em >>> k).mantissa = em.mantissa / 2 ^ k
  | 0 => by simp [HShiftRight.hShiftRight, Nat.repeat]
  | k + 1 => by
    have ih := shifted em k
    show (ExtendedMantissa.shiftRightOne (em >>> k)).mantissa = _
    rw [ExtendedMantissa.shiftRightOne, ih, Nat.div_div_eq_div_mul, Nat.pow_succ]

private theorem rounded (em : ExtendedMantissa) : em.mantissa ≤ em.roundedMantissa ∧ em.roundedMantissa ≤ em.mantissa + 1 := by
  obtain ⟨m, _ | _, _ | _⟩ := em <;>
    simp only [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy, Accuracy.roundToNearestEven] <;> omega

private theorem log2_iff {n k : Nat} : (0 < n ∧ n.log2 = k) ↔ 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
  constructor
  · rintro ⟨h, rfl⟩; exact (Nat.log2_eq_iff (Nat.ne_of_gt h)).1 rfl
  · intro h
    have h0 : 0 < n := Nat.lt_of_lt_of_le (Nat.two_pow_pos k) h.1
    exact ⟨h0, (Nat.log2_eq_iff (Nat.ne_of_gt h0)).2 h⟩

/-- A mantissa with enough digits keeps 53 of them. -/
private theorem shift_target {m : Nat} {e : Int} {a : Accuracy} (h : 2 ^ 52 ≤ m) (he : -1000 ≤ e) :
    ((shiftToTargetExponent F m e a).1.mantissa.log2 = 52 ∧ 0 < (shiftToTargetExponent F m e a).1.mantissa) ∧ e ≤ (shiftToTargetExponent F m e a).2 := by
  have hm : 0 < m := by omega
  have hl : 52 ≤ m.log2 := (Nat.le_log2 (Nat.ne_of_gt hm)).2 h
  obtain ⟨h1, h2⟩ := log2_iff.1 ⟨hm, rfl⟩
  have ht : F.targetExponent (totalExponent m e) = e + (m.log2 - 52 : Nat) := by
    have : F.minExponent = -1074 := rfl
    have hb : F.mantissaBits = 53 := rfl
    rw [Format.targetExponent, totalExponent, this, hb]; omega
  have hk : (F.targetExponent (totalExponent m e) - e).toNat = m.log2 - 52 := by rw [ht]; omega
  simp only [shiftToTargetExponent, shiftToExponent, hk, shifted]
  have hm' : (ExtendedMantissa.ofMantissaAndAccuracy m a).mantissa = m := by unfold ExtendedMantissa.ofMantissaAndAccuracy; split <;> rfl
  rw [hm']
  refine ⟨And.symm (log2_iff.2 ⟨?_, ?_⟩), by omega⟩
  · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add, show 52 + (m.log2 - 52) = m.log2 by omega]; exact h1
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show 52 + 1 + (m.log2 - 52) = m.log2 + 1 by omega]; exact h2

/-- A mantissa with enough digits is not rounded to zero. -/
private theorem round_finite {s : Sign} {m : Nat} {e : Int} {a : Accuracy} (h : 2 ^ 52 ≤ m) (he : -1000 ≤ e) :
    ∃ m' e' h', roundWithAccuracy F s m e a = .finite s m' e' h' ∧ m'.log2 = 52 ∧ 0 < e' + 1075 := by
  have a1 := shift_target (a := a) h he
  have b := rounded (shiftToTargetExponent F m e a).1
  have a' := (log2_iff.1 ⟨a1.1.2, a1.1.1⟩).1
  have c := shift_target (a := .exact) (Nat.le_trans a' b.1) (Int.le_trans he a1.2)
  simp only [roundWithAccuracy]
  exact ⟨_, _, c.1.2, dite_eq_right (Nat.ne_of_gt c.1.2), c.1.1, by have := c.2; have := a1.2; omega⟩

private theorem round_ne {s : Sign} {m : Nat} (h : 0 < m) : Float.Model.pack (UnpackedFloat.round F s m 0) ≠ minusZero := by
  obtain ⟨h1, h2⟩ := log2_iff.1 ⟨h, rfl⟩
  have ht : (0 - F.targetExponent (totalExponent m 0)).toNat = 52 - m.log2 := by
    have : F.minExponent = -1074 := rfl
    have hb : F.mantissaBits = 53 := rfl
    rw [Format.targetExponent, totalExponent, this, hb]; omega
  simp only [UnpackedFloat.round, decreaseExponent, ht, Nat.shiftLeft_eq]
  have hbig : 2 ^ 52 ≤ m * 2 ^ (52 - m.log2) := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ h1)
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨m', e', h', h3, h4⟩ := round_finite (s := s) (a := .exact) (e := 0 - (52 - m.log2 : Nat)) hbig (by omega)
  rw [h3]
  exact finite_ne (.inr h4)

/-- A quotient of two whole numbers has enough digits. -/
private theorem quotient_big {m n : Nat} (h : 0 < m) (hn : 0 < n) (hs : n.log2 ≤ 900) :
    2 ^ 52 ≤ (divCore F m 0 n 0).1 ∧ -1000 ≤ (divCore F m 0 n 0).2.1 := by
  obtain ⟨h1, -⟩ := log2_iff.1 ⟨h, rfl⟩
  obtain ⟨-, h2⟩ := log2_iff.1 ⟨hn, rfl⟩
  have ht : min ((0 : Int) - 0) (F.targetExponent (totalExponent m 0 - totalExponent n 0)) = -(n.log2 + 53 - m.log2 : Nat) := by
    have : F.minExponent = -1074 := rfl
    have hb : F.mantissaBits = 53 := rfl
    rw [Format.targetExponent, totalExponent, totalExponent, this, hb]; omega
  have hk : ((0 : Int) - 0 - -(n.log2 + 53 - m.log2 : Nat)).toNat = n.log2 + 53 - m.log2 := by omega
  simp only [divCore, ht, hk, Nat.shiftLeft_eq]
  refine ⟨?_, by omega⟩
  rw [Nat.le_div_iff_mul_le hn]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt h2)) (Nat.le_trans ?_ (Nat.mul_le_mul_right _ h1))
  rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem neg_ne {x : Float.Model} (h : x ≠ .ofInt 0) : x.neg ≠ minusZero := by
  show Float.Model.pack x.unpack.neg ≠ minusZero
  cases hx : x.unpack with
  | notANumber => decide +kernel
  | infinity s => cases s <;> decide +kernel
  | zero s =>
    cases s
    · decide +kernel
    · exact absurd (unpack_inj hx) h
  | finite s m e h => exact finite_ne (unpack_good hx)

/-- A decimal number with few places after the point. -/
private theorem decimal_ne {n : Int} {k : Nat} (hk : 0 < k) (hs : (10 ^ k).log2 ≤ 900) (hk' : k ≤ 900) :
    decimalFloat (decide (n < 0)) n.natAbs (-(k : Int)) ≠ minusZero := by
  by_cases h0 : n = 0
  · subst h0; exact (by decide +kernel : Float.Model.pack (.zero .positive) ≠ minusZero)
  have hm : 0 < n.natAbs := Int.natAbs_pos.2 h0
  have hp : 0 < 10 ^ k := Nat.pow_pos (by decide)
  obtain ⟨q1, q2⟩ := quotient_big hm hp hs
  obtain ⟨m', e', h', h3, h4⟩ := round_finite (s := .positive) (a := (divCore F n.natAbs 0 (10 ^ k) 0).2.2) q1 q2
  have e : Float.Model.ofScientific n.natAbs (-(k : Int)) = Float.Model.pack (.finite .positive m' e' h') := by
    show Float.Model.pack (UnpackedFloat.ofScientific F n.natAbs (-(k : Int))) = _
    unfold UnpackedFloat.ofScientific
    have g1 : ¬ -(k : Int) > 2 ^ F.exponentBits := by have : (2 : Int) ^ F.exponentBits = 2048 := rfl; omega
    have g2 : ¬ -(k : Int) < -((2 ^ F.exponentBits : Int) + n.natAbs.log2) := by have : (2 : Int) ^ F.exponentBits = 2048 := rfl; omega
    rw [dite_eq_right (Nat.ne_of_gt hm), ite_eq_right g1, ite_eq_right g2, ite_eq_right (by omega)]
    simp only [Int.neg_neg, Int.toNat_natCast, UnpackedFloat.div]
    exact congrArg _ h3
  unfold decimalFloat
  rw [e]
  simp only
  split
  · exact neg_ne (finite_zero (.inr h4) (by decide +kernel))
  · exact finite_ne (.inr h4)

/-- 題名: NUMERIC の値を FLOAT64 に変換した結果は、-0 にならない

変数:
* `n` — 10⁹ 倍した整数で表した値。例: 0 -/
theorem numeric_ne_minus (n : Int) : decimalFloat (decide (n < 0)) n.natAbs (-9) ≠ minusZero :=
  decimal_ne (k := 9) (by decide) (by decide +kernel) (by decide)

/-- 題名: BIGNUMERIC の値を FLOAT64 に変換した結果は、-0 にならない

変数:
* `n` — 10³⁸ 倍した整数で表した値。例: 0 -/
theorem bignumeric_ne_minus (n : Int) : decimalFloat (decide (n < 0)) n.natAbs (-38) ≠ minusZero :=
  decimal_ne (k := 38) (by decide) (by decide +kernel) (by decide)

/-- 題名: 整数を FLOAT64 に変換した結果は、-0 にならない

変数:
* `n` — 整数。例: 0 -/
theorem int_ne_minus (n : Int) : Float.Model.ofInt n ≠ minusZero := by
  unfold Float.Model.ofInt UnpackedFloat.ofInt normalize
  split
  · rename_i h; exact round_ne (by have := Int.compare_eq_lt.1 h; omega)
  · decide +kernel
  · rename_i h; exact round_ne (by have := Int.compare_eq_gt.1 h; omega)

/-- 題名: FLOAT64 の値に 0.0 を足した結果は、-0 にならない

変数:
* `x` — 足される値。例: -0 -/
theorem add_ne_minus (x : Float.Model) : x + .ofInt 0 ≠ minusZero := by
  show Float.Model.pack (UnpackedFloat.add F x.unpack (Float.Model.ofInt 0).unpack) ≠ minusZero
  rw [show (Float.Model.ofInt 0).unpack = .zero .positive from rfl]
  cases hx : x.unpack with
  | notANumber => decide +kernel
  | infinity s => cases s <;> decide +kernel
  | zero s => cases s <;> decide +kernel
  | finite s m e h => exact finite_ne (unpack_good hx)

/-- 題名: 0.0 に FLOAT64 の値を足した結果は、-0 にならない

変数:
* `x` — 足される値。例: -0 -/
theorem zero_add_ne_minus (x : Float.Model) : Float.Model.ofInt 0 + x ≠ minusZero := by
  show Float.Model.pack (UnpackedFloat.add F (Float.Model.ofInt 0).unpack x.unpack) ≠ minusZero
  rw [show (Float.Model.ofInt 0).unpack = .zero .positive from rfl]
  cases hx : x.unpack with
  | notANumber => decide +kernel
  | infinity s => cases s <;> decide +kernel
  | zero s => cases s <;> decide +kernel
  | finite s m e h => exact finite_ne (unpack_good hx)

end

theorem minus_unpack : minusZero.unpack = .zero .negative := rfl
theorem plus_unpack : (Float.Model.ofInt 0).unpack = .zero .positive := rfl

theorem zero_iff {x : Float.Model} : x.beq (.ofInt 0) = true ↔ x = .ofInt 0 ∨ x = minusZero := by
  constructor
  · intro h
    rcases float_beq.1 h with ⟨h, -⟩ | ⟨⟨s, h⟩, -⟩
    · exact .inl h
    · cases s
      · exact .inr (unpack_inj (h.trans minus_unpack.symm))
      · exact .inl (unpack_inj (h.trans plus_unpack.symm))
  · rintro (rfl | rfl) <;> decide +kernel

/-- Only -0.0 loses its sign. -/
theorem plusZero_self {x : Float.Model} (h : x ≠ minusZero) : plusZero x = x := by
  unfold plusZero; split
  · rename_i h'; exact ((zero_iff.1 h').resolve_right h).symm
  · rfl

theorem plusZero_minus : plusZero minusZero = .ofInt 0 := by decide +kernel

/-- 意味: `zero` の値は、FLOAT64 の `0` か `-0` のどちらかであり、どちらもありうる。 -/
theorem FreshFn.zero_allows {v : Value} : FreshFn.zero.Allows v = true ↔ v = some (.float (.ofInt 0)) ∨ v = some (.float minusZero) := by
  constructor
  · intro h
    simp only [FreshFn.Allows, FreshFn.allowed] at h
    split at h <;> first | (rename_i e; cases e; done) | skip
    · exact (zero_iff.1 h).imp (congrArg (some <| Datum.float ·)) (congrArg (some <| Datum.float ·))
    · cases h
  · rintro (rfl | rfl) <;> decide +kernel

end Flowtract.GoogleSql.Core
