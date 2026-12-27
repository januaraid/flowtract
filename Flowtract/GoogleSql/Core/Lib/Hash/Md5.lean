import Flowtract.GoogleSql.Core.Lib.Hash.Word

/-!
# Flowtract.GoogleSql.Core.Lib.Hash.Md5 — MD5 (RFC 1321)
-/

namespace Flowtract.GoogleSql.Core.Hash

/-- The table of RFC 1321, 3.4: the integer part of `2 ^ 32 * |sin i|`, for `i` from 1. -/
def md5Table : List Nat :=
  [0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee, 0xf57c0faf, 0x4787c62a, 0xa8304613, 0xfd469501, 0x698098d8, 0x8b44f7af, 0xffff5bb1, 0x895cd7be,
   0x6b901122, 0xfd987193, 0xa679438e, 0x49b40821, 0xf61e2562, 0xc040b340, 0x265e5a51, 0xe9b6c7aa, 0xd62f105d, 0x02441453, 0xd8a1e681, 0xe7d3fbc8,
   0x21e1cde6, 0xc33707d6, 0xf4d50d87, 0x455a14ed, 0xa9e3e905, 0xfcefa3f8, 0x676f02d9, 0x8d2a4c8a, 0xfffa3942, 0x8771f681, 0x6d9d6122, 0xfde5380c,
   0xa4beea44, 0x4bdecfa9, 0xf6bb4b60, 0xbebfbc70, 0x289b7ec6, 0xeaa127fa, 0xd4ef3085, 0x04881d05, 0xd9d4d039, 0xe6db99e5, 0x1fa27cf8, 0xc4ac5665,
   0xf4292244, 0x432aff97, 0xab9423a7, 0xfc93a039, 0x655b59c3, 0x8f0ccc92, 0xffeff47d, 0x85845dd1, 0x6fa87e4f, 0xfe2ce6e0, 0xa3014314, 0x4e0811a1,
   0xf7537e82, 0xbd3af235, 0x2ad7d2bb, 0xeb86d391]

/-- 意味: MD5 の 1 段階。`i` は段階の番号（先頭が 0）、`t` は表の値、`m` はブロックの 16 個の語。4 つの語の状態のうち 1 つを、混ぜた値に替える。 -/
def md5Step (m : List Nat) (i t a b c d : Nat) : Nat :=
  let (f, g, s) := match i / 16 with
    | 0 => (b &&& c ||| flip 32 b &&& d, i % 16, [7, 12, 17, 22])
    | 1 => (b &&& d ||| c &&& flip 32 d, (5 * i + 1) % 16, [5, 9, 14, 20])
    | 2 => (b ^^^ c ^^^ d, (3 * i + 5) % 16, [4, 11, 16, 23])
    | _ => (c ^^^ (b ||| flip 32 d), 7 * i % 16, [6, 10, 15, 21])
  add 32 b (rotl 32 (s.getD (i % 4) 0) ((a + f + m.getD g 0 + t) % 2 ^ 32))

/-- The steps from number `i` on, with the rest of the table. -/
def md5Steps (m : List Nat) : (i : Nat) → List Nat → (a b c d : Nat) → List Nat
  | _, [], a, b, c, d => [a, b, c, d]
  | i, t :: ts, a, b, c, d => now (md5Step m i t a b c d) fun x => md5Steps m (i + 1) ts d x b c

/-- 意味: 1 ブロック（64 バイト）を状態に混ぜた、次の状態。 -/
def md5Block (h : List Nat) (block : List UInt8) : List Nat :=
  let m := (pieces 4 16 block).map ofLittle
  List.zipWith (add 32) h (md5Steps m 0 md5Table (h.getD 0 0) (h.getD 1 0) (h.getD 2 0) (h.getD 3 0))

/-- 意味: バイトの並びの MD5（RFC 1321）。16 バイト。 -/
@[irreducible] def md5 (s : List UInt8) : List UInt8 :=
  let p := padded 64 (toLittle 8 (8 * s.length)) s
  written 4 (toLittle 4) ((pieces 64 (p.length / 64) p).foldl md5Block [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476])

/-- 題名: MD5 の結果は、いつも 16 バイトである -/
@[simp] theorem md5_length (s : List UInt8) : (md5 s).length = 16 := by
  unfold md5; exact written_length (toLittle_length 4) _ _

end Flowtract.GoogleSql.Core.Hash
