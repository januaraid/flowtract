import Flowtract.GoogleSql.Core.Lib.Hash.Word

/-!
# Flowtract.GoogleSql.Core.Lib.Hash.Farm — Fingerprint64 of the library FarmHash

The reference says that `FARM_FINGERPRINT` is the function `Fingerprint64` of the open-source library FarmHash and that its value never
changes. In the library this is `farmhashna::Hash64`. All words have 64 bits, and bytes are read as numbers with the first byte lowest.
-/

namespace Flowtract.GoogleSql.Core.Hash

/-- The three constants of the library: primes between `2 ^ 63` and `2 ^ 64`. -/
def farm0 : Nat := 0xc3a5c85c97cb3127
def farm1 : Nat := 0xb492b66fbe98f273
def farm2 : Nat := 0x9ae16a3b2f90404f

/-- 意味: 64 ビットの語の足し算と掛け算。`2 ^ 64` を法とする。 -/
def add64 (a b : Nat) : Nat := (a + b) % 2 ^ 64
def mul64 (a b : Nat) : Nat := a * b % 2 ^ 64

/-- 意味: 位置 `i`（先頭が 0）からの 8 バイトと 4 バイトが表す数。 -/
def fetch64 (s : List UInt8) (i : Nat) : Nat := ofLittle ((s.drop i).take 8)
def fetch32 (s : List UInt8) (i : Nat) : Nat := ofLittle ((s.drop i).take 4)

/-- `ShiftMix` of the library. -/
def shiftMix (a : Nat) : Nat := a ^^^ a >>> 47

/-- `HashLen16` of the library: two words into one. -/
def farmPair (u v mul : Nat) : Nat :=
  now (shiftMix (mul64 (u ^^^ v) mul)) fun a => now (shiftMix (mul64 (v ^^^ a) mul)) fun b => mul64 b mul

/-- `HashLen0to16` of the library. -/
def farm16 (s : List UInt8) : Nat :=
  let n := s.length
  let mul := farm2 + 2 * n
  if 8 ≤ n then
    now (add64 (fetch64 s 0) farm2) fun a => now (fetch64 s (n - 8)) fun b =>
      farmPair (add64 (mul64 (rotr 64 37 b) mul) a) (mul64 (add64 (rotr 64 25 a) b) mul) mul
  else if 4 ≤ n then farmPair (n + 8 * fetch32 s 0) (fetch32 s (n - 4)) mul
  else if 0 < n then
    let y := (s.getD 0 0).toNat + 256 * (s.getD (n / 2) 0).toNat
    let z := n + 4 * (s.getD (n - 1) 0).toNat
    mul64 (shiftMix (mul64 y farm2 ^^^ mul64 z farm0)) farm2
  else farm2

/-- The part `HashLen17to32` and `HashLen33to64` have in common, with what is done next with its values: `a`, the sum, and the hash of the
first and the last 16 bytes. -/
def farmEnds (s : List UInt8) (k1 : Nat) (next : (a y z : Nat) → Nat) : Nat :=
  let n := s.length
  let mul := farm2 + 2 * n
  now (mul64 (fetch64 s 0) k1) fun a => now (fetch64 s 8) fun b => now (mul64 (fetch64 s (n - 8)) mul) fun c =>
    now ((rotr 64 43 (add64 a b) + rotr 64 30 c + mul64 (fetch64 s (n - 16)) farm2) % 2 ^ 64) fun y =>
      now (farmPair y ((a + rotr 64 18 (add64 b farm2) + c) % 2 ^ 64) mul) fun z => next a y z

/-- `HashLen17to32` of the library. -/
def farm32 (s : List UInt8) : Nat := farmEnds s farm1 fun _ _ z => z

/-- `HashLen33to64` of the library. -/
def farm64 (s : List UInt8) : Nat :=
  let n := s.length
  let mul := farm2 + 2 * n
  farmEnds s farm2 fun a y z =>
    now (mul64 (fetch64 s 16) mul) fun e => now (fetch64 s 24) fun f => now (mul64 (add64 y (fetch64 s (n - 32))) mul) fun g =>
      now (mul64 (add64 z (fetch64 s (n - 24))) mul) fun h =>
        farmPair ((rotr 64 43 (add64 e f) + rotr 64 30 g + h) % 2 ^ 64) ((e + rotr 64 18 (add64 f a) + g) % 2 ^ 64) mul

/-- `WeakHashLen32WithSeeds` of the library, for the 32 bytes from `i`, with what is done next with its two words. -/
def farmWeak {α : Type} (s : List UInt8) (i a b : Nat) (next : Nat → Nat → α) : α :=
  now (fetch64 s (i + 24)) fun z => now (add64 a (fetch64 s i)) fun c =>
    now ((c + fetch64 s (i + 8) + fetch64 s (i + 16)) % 2 ^ 64) fun a' =>
      now ((rotr 64 21 ((b + c + z) % 2 ^ 64) + rotr 64 44 a') % 2 ^ 64) fun b' => now (add64 a' z) fun lo => now (add64 b' c) fun hi => next lo hi

/-- 意味: 64 バイトを超えるときの状態。`Fingerprint64` の 7 つの語。 -/
structure Farm where
  x : Nat
  y : Nat
  z : Nat
  v0 : Nat
  v1 : Nat
  w0 : Nat
  w1 : Nat

/-- One round of the loop over 64 bytes, with what is done next. In the loop `mul` is `farm1` and `nine` is 1; the round over the last 64 bytes has another factor, and 9. -/
def Farm.round {α : Type} (st : Farm) (mul nine : Nat) (s : List UInt8) (next : Farm → α) : α :=
  now (mul64 (rotr 64 37 ((st.x + st.y + st.v0 + fetch64 s 8) % 2 ^ 64)) mul ^^^ mul64 st.w1 nine) fun x =>
    now ((mul64 (rotr 64 42 ((st.y + st.v1 + fetch64 s 48) % 2 ^ 64)) mul + st.v0 * nine + fetch64 s 40) % 2 ^ 64) fun y =>
      now (mul64 (rotr 64 33 (add64 st.z st.w0)) mul) fun z =>
        farmWeak s 0 (mul64 st.v1 mul) (add64 x st.w0) fun v0 v1 =>
          farmWeak s 32 (add64 z st.w1) (add64 y (fetch64 s 16)) fun w0 w1 => next ⟨z, y, x, v0, v1, w0, w1⟩

/-- The rounds over the first `count` blocks of 64 bytes. -/
def Farm.rounds {α : Type} (next : Farm → α) : (count : Nat) → Farm → List UInt8 → α
  | 0, st, _ => next st
  | count + 1, st, s => st.round farm1 1 (s.take 64) fun st => Farm.rounds next count st (s.drop 64)

/-- The end for more than 64 bytes: one round more, over the last 64 bytes. -/
def Farm.finish (st : Farm) (s : List UInt8) : Nat :=
  let left := (s.length - 1) % 64
  now (farm1 + 2 * (st.z % 256)) fun mul => now (add64 st.w0 left) fun w => now (add64 st.v0 w) fun v0 => now (add64 w v0) fun w0 =>
    { st with v0, w0 }.round mul 9 (s.drop (s.length - 64)) fun st =>
      farmPair ((farmPair st.v0 st.w0 mul + mul64 (shiftMix st.y) farm0 + st.z) % 2 ^ 64) (add64 (farmPair st.v1 st.w1 mul) st.x) mul

/-- 意味: バイトの並びの、FarmHash の `Fingerprint64`。64 ビットの語。長さが 16、32、64 バイトを超えるかどうかで、計算が変わる。 -/
def fingerprint64 (s : List UInt8) : Nat :=
  if s.length ≤ 16 then farm16 s
  else if s.length ≤ 32 then farm32 s
  else if s.length ≤ 64 then farm64 s
  else
    let y := (81 * farm1 + 113) % 2 ^ 64
    let st : Farm := ⟨(81 * farm2 + fetch64 s 0) % 2 ^ 64, y, mul64 (shiftMix ((y * farm2 + 113) % 2 ^ 64)) farm2, 0, 0, 0, 0⟩
    st.rounds (·.finish s) ((s.length - 1) / 64) s

/-- 意味: `FARM_FINGERPRINT` の値。`Fingerprint64` の 64 ビットを、符号のある整数（INT64）として読んだもの。 -/
@[irreducible] def farmFingerprint (s : List UInt8) : Int :=
  let n : Nat := fingerprint64 s % 2 ^ 64
  if n < 2 ^ 63 then (n : Int) else (n : Int) - 2 ^ 64

theorem farmFingerprint_range (s : List UInt8) : -9223372036854775808 ≤ farmFingerprint s ∧ farmFingerprint s ≤ 9223372036854775807 := by
  unfold farmFingerprint
  have := Nat.mod_lt (fingerprint64 s) (show 0 < 2 ^ 64 by decide)
  dsimp only; split <;> omega

end Flowtract.GoogleSql.Core.Hash
