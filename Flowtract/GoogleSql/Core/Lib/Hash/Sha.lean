import Flowtract.GoogleSql.Core.Lib.Hash.Word

/-!
# Flowtract.GoogleSql.Core.Lib.Hash.Sha — SHA-1, SHA-256 and SHA-512 (FIPS 180-4)

The published source of GoogleSQL writes other bytes for a text whose SHA-1 begins with twelve zero bytes. The reference does not say so, no
such text is known, and it is not written here.
-/

namespace Flowtract.GoogleSql.Core.Hash

/-- 意味: 語の並び（はじめは 16 個）を、`count` 個だけ延ばしたもの。`next` は、直前の 16 個から次の語を決める。 -/
def schedule (next : List Nat → Nat) : (count : Nat) → List Nat → List Nat
  | 0, ws => ws
  | _ + 1, [] => []
  | count + 1, w :: ws => now (next (w :: ws)) fun x => w :: schedule next count (ws ++ [x])

/-! ### SHA-1 -/

/-- 意味: SHA-1 の、番号 `t`（先頭が 0）の段階での、3 つの語の混ぜ方と定数の和。 -/
def sha1Mix (t b c d : Nat) : Nat :=
  match t / 20 with
  | 0 => (b &&& c ^^^ flip 32 b &&& d) + 0x5a827999
  | 1 => (b ^^^ c ^^^ d) + 0x6ed9eba1
  | 2 => (b &&& c ^^^ b &&& d ^^^ c &&& d) + 0x8f1bbcdc
  | _ => (b ^^^ c ^^^ d) + 0xca62c1d6

/-- The steps from number `t` on, with the rest of the schedule. -/
def sha1Steps : (t : Nat) → List Nat → (a b c d e : Nat) → List Nat
  | _, [], a, b, c, d, e => [a, b, c, d, e]
  | t, w :: ws, a, b, c, d, e =>
    now ((rotl 32 5 a + sha1Mix t b c d + e + w) % 2 ^ 32) fun x => now (rotl 32 30 b) fun y => sha1Steps (t + 1) ws x a y c d

/-- 意味: 1 ブロック（64 バイト）を状態に混ぜた、次の状態。 -/
def sha1Block (h : List Nat) (block : List UInt8) : List Nat :=
  let w := schedule (fun w => rotl 32 1 (w.getD 13 0 ^^^ w.getD 8 0 ^^^ w.getD 2 0 ^^^ w.getD 0 0)) 64 ((pieces 4 16 block).map ofBig)
  List.zipWith (add 32) h (sha1Steps 0 w (h.getD 0 0) (h.getD 1 0) (h.getD 2 0) (h.getD 3 0) (h.getD 4 0))

/-- 意味: バイトの並びの SHA-1（FIPS 180-4）。20 バイト。 -/
@[irreducible] def sha1 (s : List UInt8) : List UInt8 :=
  let p := padded 64 (toBig 8 (8 * s.length)) s
  written 5 (toBig 4) ((pieces 64 (p.length / 64) p).foldl sha1Block [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0])

/-! ### SHA-256 and SHA-512 -/

/-- 意味: SHA-256 と SHA-512 の違い。`bits` は語のビット数。`table` は段階ごとの定数。`first` は最初の状態。`up1`・`up0` は段階で、
`low1`・`low0` は語の並びを延ばすときに使う、回転の幅。`low1` と `low0` の最後の数は、回転でなくずらす幅。 -/
structure Sha2 where
  bits : Nat
  table : List Nat
  first : List Nat
  up1 : Nat × Nat × Nat
  up0 : Nat × Nat × Nat
  low1 : Nat × Nat × Nat
  low0 : Nat × Nat × Nat

namespace Sha2
variable (p : Sha2)

/-- 意味: 3 つの幅で右に回転したものの、ビットごとの排他的論理和。 -/
def upper (r : Nat × Nat × Nat) (x : Nat) : Nat := rotr p.bits r.1 x ^^^ rotr p.bits r.2.1 x ^^^ rotr p.bits r.2.2 x
/-- 意味: 2 つの幅で右に回転したものと、3 つ目の幅だけ右にずらしたものの、ビットごとの排他的論理和。 -/
def lower (r : Nat × Nat × Nat) (x : Nat) : Nat := rotr p.bits r.1 x ^^^ rotr p.bits r.2.1 x ^^^ x >>> r.2.2

/-- 意味: 直前の 16 個の語から決まる、次の語。 -/
def next (w : List Nat) : Nat :=
  (p.lower p.low1 (w.getD 14 0) + w.getD 9 0 + p.lower p.low0 (w.getD 1 0) + w.getD 0 0) % 2 ^ p.bits

/-- The steps with the rest of the constants and of the schedule. -/
def steps : List Nat → List Nat → (a b c d e f g h : Nat) → List Nat
  | k :: ks, w :: ws, a, b, c, d, e, f, g, h =>
    now (h + p.upper p.up1 e + (e &&& f ^^^ flip p.bits e &&& g) + k + w) fun t =>
      now ((t + p.upper p.up0 a + (a &&& b ^^^ a &&& c ^^^ b &&& c)) % 2 ^ p.bits) fun x =>
        now (add p.bits d t) fun y => steps ks ws x a b c y e f g
  | _, _, a, b, c, d, e, f, g, h => [a, b, c, d, e, f, g, h]

/-- 意味: 1 ブロック（語 16 個）を状態に混ぜた、次の状態。 -/
def block (h : List Nat) (b : List UInt8) : List Nat :=
  let w := schedule p.next (p.table.length - 16) ((pieces (p.bits / 8) 16 b).map ofBig)
  List.zipWith (add p.bits) h
    (p.steps p.table w (h.getD 0 0) (h.getD 1 0) (h.getD 2 0) (h.getD 3 0) (h.getD 4 0) (h.getD 5 0) (h.getD 6 0) (h.getD 7 0))

/-- 意味: バイトの並びのハッシュ値。語 8 個分のバイト。ブロックは語 16 個分、書き足す長さは語 2 個分のバイト。 -/
def digest (s : List UInt8) : List UInt8 :=
  let size := 2 * p.bits
  let m := padded size (toBig (p.bits / 4) (8 * s.length)) s
  written 8 (toBig (p.bits / 8)) ((pieces size (m.length / size) m).foldl p.block p.first)

end Sha2

/-- The constants of FIPS 180-4: the first bits of the fractional parts of the cube roots (`table`) and the square roots (`first`) of
the first primes. -/
def sha256Rule : Sha2 where
  bits := 32
  table :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
   0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
   0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
   0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]
  first := [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  up1 := (6, 11, 25)
  up0 := (2, 13, 22)
  low1 := (17, 19, 10)
  low0 := (7, 18, 3)

def sha512Rule : Sha2 where
  bits := 64
  table :=
  [0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc, 0x3956c25bf348b538, 0x59f111f1b605d019,
   0x923f82a4af194f9b, 0xab1c5ed5da6d8118, 0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
   0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694, 0xe49b69c19ef14ad2, 0xefbe4786384f25e3,
   0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65, 0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
   0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4, 0xc6e00bf33da88fc2, 0xd5a79147930aa725,
   0x06ca6351e003826f, 0x142929670a0e6e70, 0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
   0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b, 0xa2bfe8a14cf10364, 0xa81a664bbc423001,
   0xc24b8b70d0f89791, 0xc76c51a30654be30, 0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
   0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8, 0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb,
   0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3, 0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
   0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b, 0xca273eceea26619c, 0xd186b8c721c0c207,
   0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178, 0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
   0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c, 0x4cc5d4becb3e42b6, 0x597f299cfc657e2a,
   0x5fcb6fab3ad6faec, 0x6c44198c4a475817]
  first :=
  [0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f,
   0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]
  up1 := (14, 18, 41)
  up0 := (28, 34, 39)
  low1 := (19, 61, 6)
  low0 := (1, 8, 7)

/-- 意味: バイトの並びの SHA-256（FIPS 180-4）。32 バイト。 -/
@[irreducible] def sha256 (s : List UInt8) : List UInt8 := sha256Rule.digest s
/-- 意味: バイトの並びの SHA-512（FIPS 180-4）。64 バイト。 -/
@[irreducible] def sha512 (s : List UInt8) : List UInt8 := sha512Rule.digest s

/-- 題名: SHA-1 の結果は、いつも 20 バイトである -/
@[simp] theorem sha1_length (s : List UInt8) : (sha1 s).length = 20 := by
  unfold sha1; exact written_length (toBig_length 4) _ _
/-- 題名: SHA-256 の結果は、いつも 32 バイトである -/
@[simp] theorem sha256_length (s : List UInt8) : (sha256 s).length = 32 := by
  unfold sha256; exact written_length (toBig_length 4) _ _
/-- 題名: SHA-512 の結果は、いつも 64 バイトである -/
@[simp] theorem sha512_length (s : List UInt8) : (sha512 s).length = 64 := by
  unfold sha512; exact written_length (toBig_length 8) _ _

end Flowtract.GoogleSql.Core.Hash
