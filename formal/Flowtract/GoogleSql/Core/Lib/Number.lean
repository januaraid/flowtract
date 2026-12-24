import Flowtract.GoogleSql.Core.Lib.Family

/-!
# Flowtract.GoogleSql.Core.Lib.Number — functions on INT64, NUMERIC, BIGNUMERIC and FLOAT64

The operators of arithmetic for every numeric type, signs, whole numbers, division, bits and `RANGE_BUCKET`. Sources: the pages
"Mathematical functions", "Operators" and "Bit functions" of the documentation; where these say nothing (the last digit of a
product of NUMERIC, the sign of a zero), the source of GoogleSQL (`public/numeric_value.cc`, `public/functions/math.h`,
`public/functions/bitwise.cc`).

NUMERIC and BIGNUMERIC are integers times 10⁻⁹ and 10⁻³⁸, so their sums are exact, and products and quotients are rounded
to the last digit, half away from zero. FLOAT64 is computed as IEEE 754 says. Functions whose last digit is not certain
(`EXP`, `ROUND(x, n)` of FLOAT64) are in `Core.Builtin.Number`.
-/

namespace Flowtract.GoogleSql.Core

/-! ## Numbers with a fixed number of digits -/

/-- One, in units of NUMERIC and of BIGNUMERIC. -/
def numericOne : Int := 1000000000
def bignumericOne : Int := 100000000000000000000000000000000000000

/-- 意味: NUMERIC の範囲にあればその値、なければ桁あふれ。引数は 10⁹ 倍した整数。 -/
def numeric? (x : Int) : Except Err Value :=
  if -numericMax ≤ x ∧ x ≤ numericMax then .ok (some (.numeric x)) else .error .overflow

/-- 意味: BIGNUMERIC の範囲にあればその値、なければ桁あふれ。引数は 10³⁸ 倍した整数。 -/
def bignumeric? (x : Int) : Except Err Value :=
  if bignumericMin ≤ x ∧ x ≤ bignumericMax then .ok (some (.bignumeric x)) else .error .overflow

/-- `n / d` rounded to a whole number, half away from zero.

意味: `n / d` に最も近い整数。ちょうど中間なら、0 から遠いほう。 -/
def roundDiv (n d : Int) : Int := n.sign * d.sign * ((2 * n.natAbs + d.natAbs) / (2 * d.natAbs) : Nat)

/-- 意味: `x` を超えない、最大の `one` の倍数。 -/
def floorTo (one x : Int) : Int := x / one * one
/-- 意味: `x` を下回らない、最小の `one` の倍数。 -/
def ceilTo (one x : Int) : Int := -(-x / one * one)

example : roundDiv 5 2 = 3 ∧ roundDiv (-5) 2 = -3 ∧ roundDiv 7 (-3) = -2 ∧ roundDiv 0 7 = 0 := by decide

/-- **The rounding is to the nearest whole number**: twice the distance to the exact quotient is at most one divisor. -/
theorem roundDiv_near (n : Int) {d : Int} (h : 0 < d) : -d ≤ 2 * (n - roundDiv n d * d) ∧ 2 * (n - roundDiv n d * d) ≤ d := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt h)
  have hk : 0 < k := by omega
  have h1 := Nat.div_add_mod (2 * n.natAbs + k) (2 * k)
  have h2 := Nat.mod_lt (2 * n.natAbs + k) (show 0 < 2 * k by omega)
  unfold roundDiv
  simp only [Int.natAbs_natCast]
  generalize (2 * n.natAbs + k) / (2 * k) = q at h1 ⊢
  generalize (2 * n.natAbs + k) % (2 * k) = r at h1 h2
  have h3 : 2 * k * q = 2 * (k * q) := Nat.mul_assoc ..
  have hs : (k : Int).sign = 1 := Int.sign_eq_one_of_pos h
  have h4 : (q : Int) * (k : Int) = ((k * q : Nat) : Int) := by rw [Int.natCast_mul, Int.mul_comm]
  rw [hs, Int.mul_one, Int.mul_assoc, h4]
  rcases Int.lt_trichotomy n 0 with hn | rfl | hn
  · rw [Int.sign_eq_neg_one_of_neg hn]; omega
  · simp; try omega
  · rw [Int.sign_eq_one_of_pos hn]; omega

/-! ## FLOAT64 to whole numbers -/

/-- A whole number with a sign, as FLOAT64; a zero keeps the sign. -/
def wholeFloat (s : Float.Model.UnpackedFloat.Sign) (n : Nat) : Float.Model :=
  if n = 0 then .pack (.zero s) else .pack (.round .binary64 s n 0)

/-- A FLOAT64 made whole: `r` gets the sign, the whole part, the rest and what the rest is a part of, and gives the whole
number without its sign. Infinities, NaN, zeros and numbers that are whole already stay.

意味: FLOAT64 の値を整数にする。`r` は、符号、絶対値の整数部、余り、割る数から、結果の絶対値を決める。無限大、NaN、もともと整数の値は変わらない。 -/
def toWhole (r : Float.Model.UnpackedFloat.Sign → Nat → Nat → Nat → Nat) (x : Float.Model) : Float.Model :=
  match x.unpack with
  | .finite s m (.negSucc e) _ => wholeFloat s (r s (m / 2 ^ (e + 1)) (m % 2 ^ (e + 1)) (2 ^ (e + 1)))
  | _ => x

/-- 意味: 0 に近いほうの整数、小さいほうの整数、大きいほうの整数、最も近い整数（中間なら 0 から遠いほう）。 -/
def truncFloat : Float.Model → Float.Model := toWhole fun _ q _ _ => q
def floorFloat : Float.Model → Float.Model := toWhole fun s q r _ => if s = .negative ∧ r ≠ 0 then q + 1 else q
def ceilFloat : Float.Model → Float.Model := toWhole fun s q r _ => if s = .positive ∧ r ≠ 0 then q + 1 else q
def roundFloat : Float.Model → Float.Model := toWhole fun _ q r d => if d ≤ 2 * r then q + 1 else q

/-- 意味: 符号。正なら 1、負なら -1、0 なら 0、NaN なら NaN。 -/
def signFloat (x : Float.Model) : Float.Model :=
  if x.isNaN then x else if x.beq (.ofInt 0) then .ofInt 0 else if x.lt (.ofInt 0) then .ofInt (-1) else .ofInt 1

/-! ## Bits -/

/-- 意味: INT64 の、2 の補数での 64 ビット。 -/
def bits64 (x : Int) : BitVec 64 := .ofInt 64 x

/-- Bytes as one number, the first byte the highest, and back to `n` bytes. -/
def bytesNat (bs : List UInt8) : Nat := bs.foldl (fun n b => n * 256 + b.toNat) 0
def natBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => UInt8.ofNat (x / 256 ^ n) :: natBytes n x

/-- 意味: 1 であるビットの数。`n` は、見るビットの数。 -/
def onesOf (n x : Nat) : Nat := (List.range n).countP x.testBit

/-- Two texts of bytes of one length, byte by byte; an error if the lengths differ. -/
def bytesWith (f : UInt8 → UInt8 → UInt8) (a b : List UInt8) : Except Err Value :=
  if a.length = b.length then .ok (some (.bytes (List.zipWith f a b))) else .error .argument

/-! ## RANGE_BUCKET -/

/-- 意味: NaN であること。 -/
def Datum.isNaN : Datum → Bool
  | .float x => x.isNaN
  | _ => false

/-- 意味: `RANGE_BUCKET` の配列として使えること。NULL も NaN も無く、どの要素も次の要素より大きくない。 -/
def ascending : List Value → Bool
  | [] => true
  | none :: _ => false
  | some a :: xs => !a.isNaN && (match xs with
    | some b :: _ => ltD b a != some true
    | _ => true) && ascending xs

/-- 意味: 先頭から続く、`p` 以下の要素の数。 -/
def bucketOf (p : Datum) (xs : List Value) : Nat :=
  (xs.takeWhile fun
    | some b => ltD p b != some true
    | none => false).length

/-! ## The functions -/

/-- 意味: 数の関数。四則演算は、INT64、NUMERIC、BIGNUMERIC、FLOAT64 のどれでも、引数の型の決まりに従う。 -/
inductive NumberFn where
  | add | sub | mul
  /-- `/`: INT64 arrives here as FLOAT64. -/
  | divide
  | div | mod | neg | abs | sign | ceil | floor
  | isNan | isInf | ieeeDivide
  | bitNot | bitAnd | bitOr | bitXor | shiftLeft | shiftRight | bitCount
  | rangeBucket
  deriving DecidableEq, Repr

namespace NumberFn

/-- The type of a function that takes `n` numbers of one of the types and gives a number of the same type. -/
def same (types : List SqlType) : Nat → List SqlType → Option SqlType
  | 1, [a] => if a ∈ types then some a else none
  | 2, [a, b] => if a = b ∧ a ∈ types then some a else none
  | _, _ => none

def exactTypes : List SqlType := [.int64, .numeric, .bignumeric]
def pointTypes : List SqlType := [.numeric, .bignumeric, .float64]

def sig : NumberFn → List SqlType → Option SqlType
  | .add | .sub | .mul => same (.float64 :: exactTypes) 2
  | .divide => same pointTypes 2
  | .div | .mod => same exactTypes 2
  | .neg | .abs | .sign => same (.float64 :: exactTypes) 1
  | .ceil | .floor => same pointTypes 1
  | .isNan | .isInf => fun ts => if ts = [.float64] then some .bool else none
  | .ieeeDivide => same [.float64] 2
  | .bitNot => same [.int64, .bytes] 1
  | .bitAnd | .bitOr | .bitXor => same [.int64, .bytes] 2
  | .shiftLeft | .shiftRight => fun ts => if ts = [.int64, .int64] then some .int64 else if ts = [.bytes, .int64] then some .bytes else none
  | .bitCount => fun ts => if ts = [.int64] ∨ ts = [.bytes] then some .int64 else none
  | .rangeBucket => fun
    | [a, .array b] => if a = b ∧ a.comparable = true then some .int64 else none
    | _ => none

/-- 意味: 引数がどれも NULL でないときの値かエラー。 -/
def on : NumberFn → List Datum → Except Err Value
  | .add => fun
    | [.int a, .int b] => int64? (a + b)
    | [.float a, .float b] => float? a b (a + b)
    | [.numeric a, .numeric b] => numeric? (a + b)
    | [.bignumeric a, .bignumeric b] => bignumeric? (a + b)
    | _ => .error .typeMismatch
  | .sub => fun
    | [.int a, .int b] => int64? (a - b)
    | [.float a, .float b] => float? a b (a - b)
    | [.numeric a, .numeric b] => numeric? (a - b)
    | [.bignumeric a, .bignumeric b] => bignumeric? (a - b)
    | _ => .error .typeMismatch
  | .mul => fun
    | [.int a, .int b] => int64? (a * b)
    | [.float a, .float b] => float? a b (a * b)
    | [.numeric a, .numeric b] => numeric? (roundDiv (a * b) numericOne)
    | [.bignumeric a, .bignumeric b] => bignumeric? (roundDiv (a * b) bignumericOne)
    | _ => .error .typeMismatch
  | .divide => fun
    | [.float a, .float b] => if b.beq (.ofInt 0) then .error .divByZero else float? a b (a / b)
    | [.numeric a, .numeric b] => if b = 0 then .error .divByZero else numeric? (roundDiv (a * numericOne) b)
    | [.bignumeric a, .bignumeric b] => if b = 0 then .error .divByZero else bignumeric? (roundDiv (a * bignumericOne) b)
    | _ => .error .typeMismatch
  | .div => fun
    | [.int a, .int b] => if b = 0 then .error .divByZero else int64? (a.tdiv b)
    | [.numeric a, .numeric b] => if b = 0 then .error .divByZero else numeric? (a.tdiv b * numericOne)
    | [.bignumeric a, .bignumeric b] => if b = 0 then .error .divByZero else bignumeric? (a.tdiv b * bignumericOne)
    | _ => .error .typeMismatch
  | .mod => fun
    | [.int a, .int b] => if b = 0 then .error .divByZero else int64? (a.tmod b)
    | [.numeric a, .numeric b] => if b = 0 then .error .divByZero else numeric? (a.tmod b)
    | [.bignumeric a, .bignumeric b] => if b = 0 then .error .divByZero else bignumeric? (a.tmod b)
    | _ => .error .typeMismatch
  | .neg => fun
    | [.int a] => int64? (-a)
    | [.float a] => .ok (some (.float (-a)))
    | [.numeric a] => numeric? (-a)
    | [.bignumeric a] => bignumeric? (-a)
    | _ => .error .typeMismatch
  | .abs => fun
    | [.int a] => int64? a.natAbs
    | [.float a] => .ok (some (.float a.abs))
    | [.numeric a] => numeric? a.natAbs
    | [.bignumeric a] => bignumeric? a.natAbs
    | _ => .error .typeMismatch
  | .sign => fun
    | [.int a] => .ok (some (.int a.sign))
    | [.float a] => .ok (some (.float (signFloat a)))
    | [.numeric a] => .ok (some (.numeric (a.sign * numericOne)))
    | [.bignumeric a] => .ok (some (.bignumeric (a.sign * bignumericOne)))
    | _ => .error .typeMismatch
  | .ceil => fun
    | [.float a] => .ok (some (.float (ceilFloat a)))
    | [.numeric a] => numeric? (ceilTo numericOne a)
    | [.bignumeric a] => bignumeric? (ceilTo bignumericOne a)
    | _ => .error .typeMismatch
  | .floor => fun
    | [.float a] => .ok (some (.float (floorFloat a)))
    | [.numeric a] => numeric? (floorTo numericOne a)
    | [.bignumeric a] => bignumeric? (floorTo bignumericOne a)
    | _ => .error .typeMismatch
  | .isNan => fun
    | [.float a] => .ok (some (.bool a.isNaN))
    | _ => .error .typeMismatch
  | .isInf => fun
    | [.float a] => .ok (some (.bool a.isInf))
    | _ => .error .typeMismatch
  | .ieeeDivide => fun
    | [.float a, .float b] => .ok (some (.float (a / b)))
    | _ => .error .typeMismatch
  | .bitNot => fun
    | [.int a] => .ok (some (.int (~~~ bits64 a).toInt))
    | [.bytes a] => .ok (some (.bytes (a.map (~~~ ·))))
    | _ => .error .typeMismatch
  | .bitAnd => fun
    | [.int a, .int b] => .ok (some (.int (bits64 a &&& bits64 b).toInt))
    | [.bytes a, .bytes b] => bytesWith (· &&& ·) a b
    | _ => .error .typeMismatch
  | .bitOr => fun
    | [.int a, .int b] => .ok (some (.int (bits64 a ||| bits64 b).toInt))
    | [.bytes a, .bytes b] => bytesWith (· ||| ·) a b
    | _ => .error .typeMismatch
  | .bitXor => fun
    | [.int a, .int b] => .ok (some (.int (bits64 a ^^^ bits64 b).toInt))
    | [.bytes a, .bytes b] => bytesWith (· ^^^ ·) a b
    | _ => .error .typeMismatch
  | .shiftLeft => fun
    | [.int a, .int n] => if n < 0 then .error .argument else
        .ok (some (.int (if 64 ≤ n then 0 else (bits64 a <<< n.toNat).toInt)))
    | [.bytes a, .int n] => if n < 0 then .error .argument else
        .ok (some (.bytes (if 8 * a.length ≤ n then a.map fun _ => 0 else natBytes a.length (bytesNat a * 2 ^ n.toNat))))
    | _ => .error .typeMismatch
  | .shiftRight => fun
    | [.int a, .int n] => if n < 0 then .error .argument else
        .ok (some (.int (if 64 ≤ n then 0 else (bits64 a >>> n.toNat).toInt)))
    | [.bytes a, .int n] => if n < 0 then .error .argument else
        .ok (some (.bytes (if 8 * a.length ≤ n then a.map fun _ => 0 else natBytes a.length (bytesNat a / 2 ^ n.toNat))))
    | _ => .error .typeMismatch
  | .bitCount => fun
    | [.int a] => .ok (some (.int (onesOf 64 (bits64 a).toNat)))
    -- eight times the length of a text of bytes is a size like the length itself
    | [.bytes a] => size? .length ((a.map fun b => onesOf 8 b.toNat).sum)
    | _ => .error .typeMismatch
  | .rangeBucket => fun
    | [p, .arr xs] => if p.isNaN then .ok none else if ascending xs then .ok (some (.int (bucketOf p xs))) else .error .argument
    | _ => .error .typeMismatch

def app (f : NumberFn) (vs : List Value) : Except Err Value := strictN f.on vs

def total : NumberFn → Bool
  | .sign | .isNan | .isInf | .ieeeDivide | .bitNot => true
  | _ => false

def measures : NumberFn → Option SizeKind
  | .bitCount => some .length
  | _ => none

def text : NumberFn → String
  | .add => "+" | .sub => "-" | .mul => "*" | .divide => "/" | .div => "DIV" | .mod => "MOD" | .neg => "- (sign)"
  | .abs => "ABS" | .sign => "SIGN" | .ceil => "CEIL" | .floor => "FLOOR" | .isNan => "IS_NAN" | .isInf => "IS_INF"
  | .ieeeDivide => "IEEE_DIVIDE" | .bitNot => "~" | .bitAnd => "&" | .bitOr => "|" | .bitXor => "^" | .shiftLeft => "<<"
  | .shiftRight => ">>" | .bitCount => "BIT_COUNT" | .rangeBucket => "RANGE_BUCKET"

/-- What Lean calls the function. -/
def name : NumberFn → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .divide => "divide" | .div => "div" | .mod => "mod" | .neg => "neg"
  | .abs => "abs" | .sign => "sign" | .ceil => "ceil" | .floor => "floor" | .isNan => "isNan" | .isInf => "isInf"
  | .ieeeDivide => "ieeeDivide" | .bitNot => "bitNot" | .bitAnd => "bitAnd" | .bitOr => "bitOr" | .bitXor => "bitXor"
  | .shiftLeft => "shiftLeft" | .shiftRight => "shiftRight" | .bitCount => "bitCount" | .rangeBucket => "rangeBucket"

/-! ## Types -/

theorem judge_int {x : Int} : Judged (int64? x) .int64 := by
  unfold int64?; split
  · exact hasType_some.2 ‹_›
  · rfl
theorem judge_numeric {x : Int} : Judged (numeric? x) .numeric := by
  unfold numeric?; split
  · exact hasType_some.2 ‹_›
  · rfl
theorem judge_bignumeric {x : Int} : Judged (bignumeric? x) .bignumeric := by
  unfold bignumeric?; split
  · exact hasType_some.2 ‹_›
  · rfl
theorem judge_float {a b r : Float.Model} : Judged (float? a b r) .float64 := by
  unfold float?; split
  · rfl
  · exact hasType_some.2 trivial
theorem judge_size {k : SizeKind} {n : Nat} : Judged (size? k n) .int64 := by
  unfold size?; split
  · exact hasType_some.2 ‹_›
  · rfl
theorem judge_bytes {f : UInt8 → UInt8 → UInt8} {a b : List UInt8} : Judged (bytesWith f a b) .bytes := by
  unfold bytesWith; split
  · exact hasType_some.2 trivial
  · rfl
theorem judge_guard {c : Prop} [Decidable c] {e : Err} {r : Except Err Value} {u : SqlType} (he : e.ofPlan = false) (h : Judged r u) :
    Judged (if c then .error e else r) u := by
  split
  · exact he
  · exact h

theorem bits_int (b : BitVec 64) : InInt64 b.toInt := by
  have h1 := BitVec.toInt_lt (x := b)
  have h2 := BitVec.le_toInt (x := b)
  simp only [InInt64, int64Min, int64Max]; omega

theorem ones_le (n x : Nat) : onesOf n x ≤ n := by
  have := List.countP_le_length (p := x.testBit) (l := List.range n)
  simpa [onesOf] using this

theorem bucket_le (p : Datum) (xs : List Value) : bucketOf p xs ≤ xs.length :=
  (List.takeWhile_sublist _).length_le

theorem sign_cases (i : Int) : i.sign = -1 ∨ i.sign = 0 ∨ i.sign = 1 := by
  rcases Int.lt_trichotomy i 0 with h | rfl | h
  · exact .inl (Int.sign_eq_neg_one_of_neg h)
  · exact .inr (.inl rfl)
  · exact .inr (.inr (Int.sign_eq_one_of_pos h))

theorem same_cases {types : List SqlType} {n : Nat} {ts : List SqlType} {u : SqlType} (h : same types n ts = some u) :
    u ∈ types ∧ (ts = [u] ∧ n = 1 ∨ ts = [u, u] ∧ n = 2) := by
  unfold same at h
  split at h
  · split at h <;> cases h
    exact ⟨‹_›, .inl ⟨rfl, rfl⟩⟩
  · split at h <;> cases h
    rename_i h; obtain ⟨rfl, h⟩ := h; exact ⟨h, .inr ⟨rfl, rfl⟩⟩
  · cases h

/-- Every function on values of the types, none of them NULL. -/
theorem on_judged {f : NumberFn} {ts : List SqlType} {u : SqlType} {ds : List Datum} (hs : f.sig ts = some u)
    (ht : Row.Typed (ds.map some) ts) : Judged (f.on ds) u := by
  cases f
  case rangeBucket =>
    simp only [sig] at hs
    split at hs
    · split at hs <;> cases hs
      obtain ⟨p, a, rfl, -, ha⟩ := typed_some_two ht
      cases a <;> simp only [Datum.HasType] at ha
      simp only [on]
      split
      · exact Value.null_hasType _
      · split
        · refine hasType_some.2 ?_
          have := bucket_le p ‹_›
          have := ha.1
          simp only [Datum.HasType, InInt64, int64Min, int64Max] at *; omega
        · rfl
    · cases hs
  case isNan | isInf =>
    simp only [sig, Option.ite_none_right_eq_some] at hs
    obtain ⟨rfl, hs⟩ := hs; cases hs
    obtain ⟨a, rfl, ha⟩ := typed_some_one ht
    cases a <;> simp only [Datum.HasType] at ha
    exact hasType_some.2 trivial
  case shiftLeft | shiftRight =>
    simp only [sig] at hs
    split at hs
    · cases hs; rename_i h; subst h
      obtain ⟨a, b, rfl, ha, hb⟩ := typed_some_two ht
      cases a <;> simp only [Datum.HasType] at ha <;> cases b <;> simp only [Datum.HasType] at hb
      refine judge_guard rfl (hasType_some.2 ?_)
      split
      · exact (by decide : InInt64 0)
      · exact bits_int _
    · split at hs <;> cases hs
      rename_i h; subst h
      obtain ⟨a, b, rfl, ha, hb⟩ := typed_some_two ht
      cases a <;> simp only [Datum.HasType] at ha <;> cases b <;> simp only [Datum.HasType] at hb
      exact judge_guard rfl (hasType_some.2 trivial)
  case bitCount =>
    simp only [sig] at hs
    split at hs <;> cases hs
    rename_i h
    rcases h with rfl | rfl
    · obtain ⟨a, rfl, ha⟩ := typed_some_one ht
      cases a <;> simp only [Datum.HasType] at ha
      rename_i i
      refine hasType_some.2 ?_
      have := ones_le 64 (bits64 i).toNat
      simp only [Datum.HasType, InInt64, int64Min, int64Max]; omega
    · obtain ⟨a, rfl, ha⟩ := typed_some_one ht
      cases a <;> simp only [Datum.HasType] at ha
      exact judge_size
  all_goals
    obtain ⟨hu, ⟨rfl, hn⟩ | ⟨rfl, hn⟩⟩ := same_cases hs <;> cases hn
    first
      | (obtain ⟨a, rfl, ha⟩ := typed_some_one ht
         simp only [exactTypes, pointTypes, List.mem_cons, List.not_mem_nil, or_false] at hu
         rcases hu with rfl | rfl | rfl | rfl)
      | (obtain ⟨a, rfl, ha⟩ := typed_some_one ht
         simp only [exactTypes, pointTypes, List.mem_cons, List.not_mem_nil, or_false] at hu
         rcases hu with rfl | rfl | rfl)
      | (obtain ⟨a, rfl, ha⟩ := typed_some_one ht
         simp only [exactTypes, pointTypes, List.mem_cons, List.not_mem_nil, or_false] at hu
         rcases hu with rfl | rfl)
      | (obtain ⟨a, b, rfl, ha, hb⟩ := typed_some_two ht
         simp only [exactTypes, pointTypes, List.mem_cons, List.not_mem_nil, or_false] at hu
         rcases hu with rfl | rfl | rfl | rfl)
      | (obtain ⟨a, b, rfl, ha, hb⟩ := typed_some_two ht
         simp only [exactTypes, pointTypes, List.mem_cons, List.not_mem_nil, or_false] at hu
         rcases hu with rfl | rfl | rfl)
      | (obtain ⟨a, b, rfl, ha, hb⟩ := typed_some_two ht
         simp only [exactTypes, pointTypes, List.mem_cons, List.not_mem_nil, or_false] at hu
         rcases hu with rfl | rfl)
      | (obtain ⟨a, b, rfl, ha, hb⟩ := typed_some_two ht
         simp only [exactTypes, pointTypes, List.mem_cons, List.not_mem_nil, or_false] at hu
         subst hu)
    all_goals
      cases a <;> simp only [Datum.HasType] at ha
      try cases b <;> simp only [Datum.HasType] at hb
      simp only [on]
      first
        | exact judge_int
        | exact judge_float
        | exact judge_numeric
        | exact judge_bignumeric
        | exact judge_bytes
        | exact judge_guard rfl judge_int
        | exact judge_guard rfl judge_float
        | exact judge_guard rfl judge_numeric
        | exact judge_guard rfl judge_bignumeric
        | exact hasType_some.2 trivial
        | exact hasType_some.2 (bits_int _)
        | (rename_i i
           rcases sign_cases i with h | h | h <;> rw [h] <;> exact hasType_some.2 (by decide))

theorem judged {f : NumberFn} {ts : List SqlType} {u : SqlType} {vs : List Value} (hs : f.sig ts = some u) (ht : Row.Typed vs ts) :
    Judged (f.app vs) u := by
  rcases strictN_cases (f := f.on) ht with h | ⟨ds, rfl, h⟩
  · unfold app; rw [h]; exact Value.null_hasType _
  · unfold app; rw [h]; exact on_judged hs ht

theorem totals {f : NumberFn} {ts : List SqlType} {u : SqlType} {vs : List Value} (hs : f.sig ts = some u) (ht : Row.Typed vs ts)
    (hf : f.total = true) : ∃ v, f.app vs = .ok v := by
  have hj := judged hs ht
  cases h : f.app vs with
  | ok v => exact ⟨v, rfl⟩
  | error e =>
    rw [h] at hj
    obtain ⟨ds, h⟩ := strictN_size h
    cases f <;> cases hf <;> simp only [on] at h <;> split at h <;> cases h <;> cases hj

theorem size {f : NumberFn} {vs : List Value} {k : SizeKind} (h : f.app vs = .error (.size k)) : f.measures = some k := by
  obtain ⟨ds, h⟩ := strictN_size h
  cases f <;> simp only [on, int64?, float?, numeric?, bignumeric?, size?, bytesWith] at h <;> (repeat' split at h) <;> cases h
  rfl

def forms : NumberFn → List (List SqlType)
  | .add | .sub | .mul => (SqlType.float64 :: exactTypes).map fun t => [t, t]
  | .divide => pointTypes.map fun t => [t, t]
  | .div | .mod => exactTypes.map fun t => [t, t]
  | .neg | .abs | .sign => (SqlType.float64 :: exactTypes).map fun t => [t]
  | .ceil | .floor => pointTypes.map fun t => [t]
  | .isNan | .isInf => [[.float64]]
  | .ieeeDivide => [[.float64, .float64]]
  | .bitNot => [[.int64], [.bytes]]
  | .bitAnd | .bitOr | .bitXor => [[.int64, .int64], [.bytes, .bytes]]
  | .shiftLeft | .shiftRight => [[.int64, .int64], [.bytes, .int64]]
  | .bitCount => [[.int64], [.bytes]]
  | .rangeBucket => (plainTypes.filter (·.comparable)).map fun t => [t, .array t]

theorem forms_all {f : NumberFn} {ts : List SqlType} {u : SqlType} (hs : f.sig ts = some u) (hl : ∀ t ∈ ts, t ∈ listedTypes) :
    ts ∈ f.forms := by
  cases f
  case rangeBucket =>
    simp only [sig] at hs
    split at hs
    · split at hs <;> cases hs
      rename_i h; obtain ⟨rfl, h⟩ := h
      have := hl _ (.head _)
      simp only [listedTypes, List.mem_append, List.mem_map] at this
      refine List.mem_map.2 ⟨_, List.mem_filter.2 ⟨?_, h⟩, rfl⟩
      rcases this with h' | ⟨t, -, rfl⟩
      · exact h'
      · cases h
    · cases hs
  case isNan | isInf | shiftLeft | shiftRight | bitCount =>
    simp only [sig] at hs
    (repeat' split at hs) <;> cases hs <;> simp_all [forms]
  all_goals
    obtain ⟨hu, ⟨rfl, hn⟩ | ⟨rfl, hn⟩⟩ := same_cases hs <;> cases hn <;>
      simp only [exactTypes, pointTypes, List.mem_cons, List.not_mem_nil, or_false] at hu <;>
      simp only [forms, exactTypes, pointTypes, List.map, List.mem_cons, List.cons.injEq, and_true, and_self, List.not_mem_nil, or_false] <;>
      exact hu

end NumberFn

instance : Family NumberFn where
  sig := NumberFn.sig
  forms := NumberFn.forms
  app := NumberFn.app
  total := NumberFn.total
  measures := NumberFn.measures
  static f := f.total || f.measures.isSome
  text := NumberFn.text
  code f := [f.ctorIdx]
  ctor f := .mk f.name []
  forms_all hs h := NumberFn.forms_all hs h
  code_inj {f g} h := by cases f <;> cases g <;> first | rfl | (revert h; decide)
  typed hs ht h := by have := NumberFn.judged hs ht; rwa [h] at this
  totals hs ht hf := NumberFn.totals hs ht hf
  proper hs ht h := by have := NumberFn.judged hs ht; rwa [h] at this
  size h := NumberFn.size h
  statics {f ts u vs e} hs ht hf h := by
    by_cases ht' : f.total = true
    · obtain ⟨v, hv⟩ := NumberFn.totals hs ht ht'; rw [hv] at h; cases h
    · have hj := NumberFn.judged hs ht
      rw [h] at hj
      obtain ⟨ds, h⟩ := strictN_size h
      cases f <;> first | (exact absurd hf (by decide)) | (exact absurd rfl ht') | skip
      simp only [NumberFn.on, size?] at h
      (repeat' split at h) <;> cases h
      · exact ⟨_, rfl⟩
      · cases hj

/-! ## Values the documentation gives -/

section Examples
open NumberFn

private def fl (m : Int) (tenths : Nat := 0) : Value :=
  some (.float (if m < 0 then -(Float.Model.ofScientific m.natAbs (-tenths)) else Float.Model.ofScientific m.natAbs (-tenths)))

-- DIV and MOD of the page "Mathematical functions"
example : app .div [some (.int 12), some (.int (-7))] = .ok (some (.int (-1))) ∧ app .div [some (.int 0), some (.int 20)] = .ok (some (.int 0)) ∧
    app .div [some (.int 20), some (.int 0)] = .error .divByZero ∧ app .mod [some (.int 25), some (.int 12)] = .ok (some (.int 1)) := ⟨rfl, rfl, rfl, rfl⟩
-- NUMERIC: 1 / 3 and 2 / 3 are rounded to nine digits; the greatest value plus the smallest step overflows
example : app .divide [some (.numeric numericOne), some (.numeric (3 * numericOne))] = .ok (some (.numeric 333333333)) ∧
    app .divide [some (.numeric (2 * numericOne)), some (.numeric (3 * numericOne))] = .ok (some (.numeric 666666667)) ∧
    app .add [some (.numeric numericMax), some (.numeric 1)] = .error .overflow ∧ app .add [none, some (.numeric 1)] = .ok none := ⟨rfl, rfl, rfl, rfl⟩
example : app .neg [some (.int int64Min)] = .error .overflow ∧ app .abs [some (.int int64Min)] = .error .overflow := ⟨rfl, rfl⟩
-- CEIL and FLOOR
example : app .ceil [fl 23 1] = .ok (fl 3) ∧ app .ceil [fl (-28) 1] = .ok (fl (-2)) ∧ app .floor [fl 28 1] = .ok (fl 2) ∧
    app .floor [fl (-23) 1] = .ok (fl (-3)) := ⟨rfl, rfl, rfl, rfl⟩
example : app .ceil [some (.numeric (-1500000000))] = .ok (some (.numeric (-numericOne))) ∧
    app .floor [some (.numeric (-1500000000))] = .ok (some (.numeric (-2 * numericOne))) := ⟨rfl, rfl⟩
-- the page "Bit functions" gives BIT_COUNT(-1) = 64 and BIT_COUNT(b'\xFF\xFF') = 16
example : app .bitCount [some (.int (-1))] = .ok (some (.int 64)) ∧ app .bitCount [some (.bytes [255, 255])] = .ok (some (.int 16)) := ⟨rfl, rfl⟩
example : app .shiftRight [some (.int (-1)), some (.int 1)] = .ok (some (.int int64Max)) ∧ app .shiftLeft [some (.int 1), some (.int 64)] = .ok (some (.int 0)) ∧
    app .shiftLeft [some (.int 1), some (.int (-1))] = .error .argument ∧ app .bitNot [some (.int 0)] = .ok (some (.int (-1))) ∧
    app .shiftLeft [some (.bytes [1, 129]), some (.int 1)] = .ok (some (.bytes [3, 2])) := ⟨rfl, rfl, rfl, rfl, rfl⟩
-- RANGE_BUCKET
example : app .rangeBucket [some (.int 20), some (.arr ([0, 10, 20, 30, 40].map fun i => some (.int i)))] = .ok (some (.int 3)) ∧
    app .rangeBucket [some (.int 25), some (.arr [])] = .ok (some (.int 0)) ∧
    app .rangeBucket [some (.int 25), some (.arr [some (.int 30), some (.int 10)])] = .error .argument ∧
    app .rangeBucket [none, some (.arr [])] = .ok none := ⟨rfl, rfl, rfl, rfl⟩

end Examples

end Flowtract.GoogleSql.Core
