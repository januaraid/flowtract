/-!
# Flowtract.GoogleSql.Core.Lib.Hash.Word — machine words for the hash functions

A word of `w` bits is a natural number below `2 ^ w`. Numbers, not a type of words, because the Lean kernel computes with them at once.
-/

namespace Flowtract.GoogleSql.Core.Hash

/-- The same as `k n`, but the kernel computes `n` before it goes on: without this, a long computation would be carried along unevaluated.

意味: `k n` と同じ値。計算の順序だけを指定するもので、値には関わらない。 -/
def now {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | n + 1 => k (n + 1)

@[simp] theorem now_eq {α : Type} (n : Nat) (k : Nat → α) : now n k = k n := by cases n <;> rfl

/-- 意味: `w` ビットの語の足し算。`2 ^ w` を法とする。 -/
def add (w a b : Nat) : Nat := (a + b) % 2 ^ w

/-- 意味: `w` ビットの語の、`n` ビットの左回転。 -/
def rotl (w n a : Nat) : Nat := (a <<< n ||| a >>> (w - n)) % 2 ^ w

/-- 意味: `w` ビットの語の、`n` ビットの右回転。 -/
def rotr (w n a : Nat) : Nat := (a >>> n ||| a <<< (w - n)) % 2 ^ w

/-- 意味: `w` ビットの語の、すべてのビットの反転。 -/
def flip (w a : Nat) : Nat := a ^^^ (2 ^ w - 1)

/-- 意味: バイトの並びが表す数。先頭のバイトを上の桁とする（ビッグエンディアン）。 -/
def ofBig (bs : List UInt8) : Nat := bs.foldl (fun n b => 256 * n + b.toNat) 0

/-- 意味: バイトの並びが表す数。先頭のバイトを下の桁とする（リトルエンディアン）。 -/
def ofLittle (bs : List UInt8) : Nat := bs.foldr (fun b n => b.toNat + 256 * n) 0

/-- 意味: 数の下の `n` バイト。下の桁を先頭に置く（リトルエンディアン）。 -/
def toLittle (n a : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (a >>> (8 * i))

/-- 意味: 数の下の `n` バイト。上の桁を先頭に置く（ビッグエンディアン）。 -/
def toBig (n a : Nat) : List UInt8 := (toLittle n a).reverse

/-- 意味: 並びを、先頭から `n` 個ずつに、`count` 回分けたもの。 -/
def pieces {α : Type} (n : Nat) : (count : Nat) → List α → List (List α)
  | 0, _ => []
  | count + 1, s => s.take n :: pieces n count (s.drop n)

/-- 意味: ハッシュの前にメッセージの末尾に足すもの。0x80 のバイト、0 のバイトをいくつか、長さを書いた `len`。全体が `block` バイトの倍数になる、最も少ない 0 を使う。 -/
def padded (block : Nat) (len message : List UInt8) : List UInt8 :=
  let used := message.length + 1 + len.length
  message ++ 0x80 :: List.replicate ((block - used % block) % block) 0 ++ len

/-- 意味: 結果の語を `count` 個、それぞれ `write` でバイトに直して並べたもの。 -/
def written (count : Nat) (write : Nat → List UInt8) (words : List Nat) : List UInt8 :=
  (List.range count).flatMap fun i => write (words.getD i 0)

@[simp] theorem toLittle_length (n a : Nat) : (toLittle n a).length = n := by simp [toLittle]
@[simp] theorem toBig_length (n a : Nat) : (toBig n a).length = n := by simp [toBig]

theorem written_length {n : Nat} {write : Nat → List UInt8} (h : ∀ a, (write a).length = n) (count : Nat) (words : List Nat) :
    (written count write words).length = count * n := by
  simp [written, List.length_flatMap, h, List.map_const']

end Flowtract.GoogleSql.Core.Hash
