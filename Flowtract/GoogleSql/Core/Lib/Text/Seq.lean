/-!
# Flowtract.GoogleSql.Core.Lib.Text.Seq — operations on the characters of a STRING and the bytes of a BYTES value

Most functions mean the same for STRING and BYTES: on the list of characters, or on the list of bytes. They are written
here once, for lists.
-/

namespace Flowtract.GoogleSql.Core.Txt

section
variable {α : Type} [DecidableEq α]

/-- 意味: 並び `s` のうち、並び `p` がそこから始まる位置のすべて。先頭を 0 と数え、小さい順に並べる。重なるものも含む。

例: `banana` のうち `an` が始まる位置は 1 と 3。 -/
def starts (p s : List α) : List Nat := (List.range (s.length + 1)).filter fun i => p.isPrefixOf (s.drop i)

/-- 意味: 並び `s` の中で `p` が最初に始まる位置。先頭を 1 と数える。無ければ 0。 -/
def firstPosition (p s : List α) : Nat :=
  match starts p s with
  | i :: _ => i + 1
  | [] => 0

/-- 意味: 並び `p` が、並び `s` の中に、続いたまま現れること。 -/
def isPart (p s : List α) : Bool := !(starts p s).isEmpty

/-- 意味: 長さ `n` の並びの位置 `p` から始めるために、飛ばす要素の数。位置は先頭が 1 で、負なら末尾から数える。0 と、長さを超える負の位置は、先頭を指す。 -/
def skipped (n : Nat) (p : Int) : Nat := if 0 < p then (p - 1).toNat else if p < 0 then (n + p).toNat else 0

/-- 意味: 並び `s` の、位置 `p` から末尾まで。 -/
def substr (s : List α) (p : Int) : List α := s.drop (skipped s.length p)

/-- 意味: 並び `p` を繰り返して作る、長さ `n` の並び。最後の繰り返しは途中で切れうる。 -/
def fill (p : List α) (n : Nat) : List α := (List.replicate n p).flatten.take n

/-- 意味: 並び `s` の左に `p` を繰り返し詰めて、長さを `n` にしたもの。`s` が `n` より長ければ、先頭から `n` 個だけを残す。 -/
def padLeft (s : List α) (n : Nat) (p : List α) : List α := fill p (n - s.length) ++ s.take n

/-- 意味: 並び `s` の右に `p` を繰り返し詰めて、長さを `n` にしたもの。`s` が `n` より長ければ、先頭から `n` 個だけを残す。 -/
def padRight (s : List α) (n : Nat) (p : List α) : List α := s.take n ++ fill p (n - s.length)

/-- 意味: 並びの先頭から、条件に合う要素が続くあいだ取り除いたもの。 -/
def trimLeft (p : α → Bool) (s : List α) : List α := s.dropWhile p

/-- 意味: 並びの末尾から、条件に合う要素が続くあいだ取り除いたもの。 -/
def trimRight (p : α → Bool) (s : List α) : List α := (s.reverse.dropWhile p).reverse

/-- Going through `s` from the left: each place where `old` stands is replaced, and the search goes on behind it. The
number bounds the steps; the length of `s` is enough. -/
def replaceIn (old new : List α) : Nat → List α → List α
  | 0, s => s
  | _ + 1, [] => []
  | n + 1, c :: s => if old.isPrefixOf (c :: s) then new ++ replaceIn old new n ((c :: s).drop old.length) else c :: replaceIn old new n s

/-- 意味: 並び `s` に現れる `old` を、左から重ならないように順に `new` へ置き換えたもの。`old` が空なら、`s` のまま。 -/
def replace (s old new : List α) : List α := if old.isEmpty then s else replaceIn old new s.length s

/-- Going through `s` from the left; `piece` is the part since the last delimiter, in reverse. -/
def splitIn (d : List α) : Nat → List α → List α → List (List α)
  | 0, piece, s => [piece.reverse ++ s]
  | _ + 1, piece, [] => [piece.reverse]
  | n + 1, piece, c :: s =>
    if d.isPrefixOf (c :: s) then piece.reverse :: splitIn d n [] ((c :: s).drop d.length) else splitIn d n (c :: piece) s

/-- 意味: 並び `s` を、区切り `d` の現れるところで分けたもの。区切りは、左から重ならないように探す。区切りが空なら、要素 1 つずつに分ける。
空の並びを分けると、空の並び 1 つになる。 -/
def split (s d : List α) : List (List α) :=
  if s.isEmpty then [[]] else if d.isEmpty then s.map ([·]) else splitIn d s.length [] s

/-- 意味: 要素 `c` の置き換え先。`source` での位置にある `target` の要素。`source` に無ければ `c` のまま、`target` の側に相手が無ければ消える。 -/
def translateOne (source target : List α) (c : α) : List α :=
  match source.idxOf? c with
  | none => [c]
  | some i => (target[i]?).toList

/-- 意味: 並びのどの要素も、`source` と `target` の対応で 1 回だけ置き換えたもの。`source` に同じ要素が 2 度あれば「なし」（エラー）。 -/
def translate (s source target : List α) : Option (List α) :=
  if source.Nodup then some (s.flatMap (translateOne source target)) else none

/-- One row of the table of distances: `left` is the number to the left, `diag` the one above that, and the list the row above. -/
def distanceRow (x : α) (left diag : Nat) : List α → List Nat → List Nat
  | y :: ys, up :: ups =>
    let here := min (min (left + 1) (up + 1)) (diag + if x = y then 0 else 1)
    here :: distanceRow x here up ys ups
  | _, _ => []

/-- The last row of the table of distances for `a` against all beginnings of `b`, except the empty one; with the number of
elements of `a` gone through. -/
def distanceRows (b : List α) : List α → Nat → List Nat → Nat × List Nat
  | [], n, row => (n, row)
  | x :: a, n, row => distanceRows b a (n + 1) (distanceRow x (n + 1) n b row)

/-- 意味: 2 つの並びの編集距離（レーベンシュタイン距離）。1 つの要素を、加える、消す、別のものに替える操作を何回行えば、一方を他方にできるか。その最小の回数。

例: `aa` と `ba` の距離は 1。 -/
def distance (a b : List α) : Nat :=
  let (n, row) := distanceRows b a 0 ((List.range b.length).map (· + 1))
  row.getLastD n

/-! ### What a proof needs about them -/

theorem starts_iff {p s : List α} {i : Nat} : i ∈ starts p s ↔ i ≤ s.length ∧ p <+: s.drop i := by
  simp [starts, Nat.lt_succ_iff]

/-- 題名: 位置が 0 になるのは、探すものが 1 度も現れないとき、そのときに限る -/
theorem firstPosition_eq_zero {p s : List α} : firstPosition p s = 0 ↔ ∀ i ≤ s.length, ¬ p <+: s.drop i := by
  have : starts p s = [] ↔ ∀ i ≤ s.length, ¬ p <+: s.drop i := by
    rw [List.eq_nil_iff_forall_not_mem]; simp [starts_iff]
  rw [← this, firstPosition]; split <;> simp [*]

theorem firstPosition_le (p s : List α) : firstPosition p s ≤ s.length + 1 := by
  unfold firstPosition; split
  · rename_i i l h
    have : i ∈ starts p s := h ▸ .head _
    have := (starts_iff.1 this).1; omega
  · omega

omit [DecidableEq α] in
theorem fill_length {p : List α} {n : Nat} (h : p ≠ []) : (fill p n).length = n := by
  have : 0 < p.length := List.length_pos_iff.2 h
  simp only [fill, List.length_take, List.length_flatten, List.map_replicate, List.sum_replicate_nat]
  exact Nat.min_eq_left (Nat.le_mul_of_pos_right n this)

omit [DecidableEq α] in
/-- 題名: 空でないものを詰めた結果は、ちょうど指定した長さになる -/
theorem padLeft_length {s p : List α} {n : Nat} (h : p ≠ []) : (padLeft s n p).length = n := by
  simp only [padLeft, List.length_append, fill_length h, List.length_take]; omega
omit [DecidableEq α] in
theorem padRight_length {s p : List α} {n : Nat} (h : p ≠ []) : (padRight s n p).length = n := by
  simp only [padRight, List.length_append, fill_length h, List.length_take]; omega

omit [DecidableEq α] in
theorem substr_length_le (s : List α) (p : Int) : (substr s p).length ≤ s.length := by simp [substr]

/-! ## LIKE -/

/-- 意味: `LIKE` のパターンの部品。`%`（0 個以上の任意の並び）、`_`（任意の 1 つ）、そのままの文字。 -/
inductive LikePart (α : Type) where
  | any
  | one
  | is (c : α)
  deriving DecidableEq, Repr

/-- The part one character stands for that is not after a backslash. -/
def likePart (percent underscore c : α) : LikePart α := if c = percent then .any else if c = underscore then .one else .is c

/-- 意味: `LIKE` のパターンを部品に分けたもの。`\` の次の文字は、そのままの文字になる。`\` で終わるパターンは正しくなく、「なし」になる。
`escaped` は、直前が `\` であること。 -/
def likeParts (percent underscore backslash : α) (escaped : Bool) : List α → Option (List (LikePart α))
  | [] => if escaped then none else some []
  | c :: s =>
    if escaped then (likeParts percent underscore backslash false s).map (.is c :: ·)
    else if c = backslash then likeParts percent underscore backslash true s
    else (likeParts percent underscore backslash false s).map (likePart percent underscore c :: ·)

/-- 意味: 並びの全体が、`LIKE` のパターンに合うこと。 -/
def likeMatches : List (LikePart α) → List α → Bool
  | [], s => s.isEmpty
  | .any :: p, s => (List.range (s.length + 1)).any fun i => likeMatches p (s.drop i)
  | .one :: p, s => match s with
    | [] => false
    | _ :: s => likeMatches p s
  | .is c :: p, s => match s with
    | [] => false
    | d :: s => decide (c = d) && likeMatches p s

end

/-! ## Characters -/

/-- The characters with the property White_Space of Unicode.

意味: 空白の文字であること。Unicode の White_Space の文字で、空白、タブ、改行、全角の空白などである。 -/
def isWhiteSpace (c : Char) : Bool :=
  (9 ≤ c.toNat && c.toNat ≤ 13) || (0x2000 ≤ c.toNat && c.toNat ≤ 0x200A) ||
    [0x20, 0x85, 0xA0, 0x1680, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000].contains c.toNat

/-- 意味: 文字の並びを UTF-8 で表したバイトの並び。 -/
def utf8 (s : List Char) : List UInt8 := s.flatMap String.utf8EncodeChar

/-- 題名: UTF-8 で表したバイトの数は、文字の数の 4 倍を超えない -/
theorem utf8_length_le : ∀ s : List Char, (utf8 s).length ≤ 4 * s.length
  | [] => by simp [utf8]
  | c :: s => by
    have h1 := c.utf8Size_le_four
    have h2 := utf8_length_le s
    simp only [utf8, List.flatMap_cons, List.length_append, String.length_utf8EncodeChar, List.length_cons] at h2 ⊢
    omega

/-! ## Bytes as text -/

def hexDigits : List Char := "0123456789abcdef".toList

/-- 意味: バイトの並びを、1 バイトにつき 2 桁の、小文字の 16 進数で書いたもの。 -/
def toHex (bs : List UInt8) : List Char :=
  bs.flatMap fun b => [hexDigits.getD (b.toNat / 16) '0', hexDigits.getD (b.toNat % 16) '0']

/-- 意味: 16 進数の 1 桁の値。大文字と小文字を区別しない。16 進数の桁でなければ「なし」。 -/
def hexValue (c : Char) : Option Nat := hexDigits.idxOf? c.toLower

/-- Two digits a byte. -/
def hexPairs : List Nat → List UInt8
  | a :: b :: s => UInt8.ofNat (16 * a + b) :: hexPairs s
  | _ => []

/-- 意味: 16 進数で書いた文字列の表すバイトの並び。桁の数が奇数なら、先頭に 0 を補う。16 進数の桁でない文字があれば「なし」。 -/
def fromHex (s : List Char) : Option (List UInt8) :=
  (s.mapM hexValue).map fun ds => hexPairs (if ds.length % 2 = 0 then ds else 0 :: ds)

def base64Digits : List Char := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList
def base32Digits : List Char := "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567".toList

/-- The number with these digits. -/
def digitsValue (base : Nat) (ds : List Nat) : Nat := ds.foldl (fun n d => n * base + d) 0

/-- The last `n` digits of a number, the most significant one first. -/
def digitsOf (base n x : Nat) : List Nat := (List.range n).reverse.map fun i => x / base ^ i % base

/-- Groups of `n`; the last one can be shorter. The first number bounds the steps. -/
def groups {β : Type} (n : Nat) : Nat → List β → List (List β)
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, x :: xs => (x :: xs).take n :: groups n k ((x :: xs).drop n)

/-- The encodings of RFC 4648: `inSize` bytes are written with `outSize` digits of `bits` bits. A shorter group at the end
is written with the digits it needs, the missing bits being 0, and filled up with `=`. -/
def encodeGroups (digits : List Char) (bits inSize outSize : Nat) (bs : List UInt8) : List Char :=
  (groups inSize bs.length bs).flatMap fun g =>
    let used := (8 * g.length + bits - 1) / bits
    let value := digitsValue 256 (g.map (·.toNat) ++ List.replicate (inSize - g.length) 0)
    ((digitsOf (2 ^ bits) outSize value).take used).map (digits.getD · 'A') ++ List.replicate (outSize - used) '='

/-- 意味: バイトの並びを base64 で書いたもの。RFC 4648 の 4 節のもので、文字は `A-Z a-z 0-9 + /`、足りない分は `=` で埋める。 -/
def toBase64 : List UInt8 → List Char := encodeGroups base64Digits 6 3 4

/-- 意味: バイトの並びを base32 で書いたもの。RFC 4648 の 6 節のもので、文字は `A-Z 2-7`、足りない分は `=` で埋める。 -/
def toBase32 : List UInt8 → List Char := encodeGroups base32Digits 5 5 8

/-- The bytes a text stands for, its `=` left out; bits that fill no byte are dropped. -/
def decodeGroups (digits : List Char) (bits inSize outSize : Nat) (s : List Char) : Option (List UInt8) :=
  ((s.filter (· ≠ '=')).mapM digits.idxOf?).map fun ds => (groups outSize ds.length ds).flatMap fun g =>
    let value := digitsValue (2 ^ bits) (g ++ List.replicate (outSize - g.length) 0)
    ((digitsOf 256 inSize value).take (bits * g.length / 8)).map UInt8.ofNat

/-- What is encoded to exactly this text. Another text, with a missing `=` or a space, is not decoded here. -/
def fromBase (encode : List UInt8 → List Char) (decode : List Char → Option (List UInt8)) (s : List Char) : Option (List UInt8) :=
  (decode s).filter fun bs => encode bs = s

/-- 意味: base64 の文字列の表すバイトの並び。`toBase64` でちょうどその文字列になる並びがあるときだけ定める。 -/
def fromBase64 : List Char → Option (List UInt8) := fromBase toBase64 (decodeGroups base64Digits 6 3 4)

/-- 意味: base32 の文字列の表すバイトの並び。`toBase32` でちょうどその文字列になる並びがあるときだけ定める。 -/
def fromBase32 : List Char → Option (List UInt8) := fromBase toBase32 (decodeGroups base32Digits 5 5 8)

theorem fromBase_encodes {encode : List UInt8 → List Char} {decode : List Char → Option (List UInt8)} {s : List Char} {bs : List UInt8}
    (h : fromBase encode decode s = some bs) : encode bs = s := by
  simpa using (Option.filter_eq_some_iff.1 h).2

-- The first values are of the documentation and of RFC 4648.
example : toBase64 [0xab, 0xcd, 0xef, 0xaa, 0xbb] = "q83vqrs=".toList ∧ toBase32 (utf8 "abcde".toList) = "MFRGGZDF".toList ∧
    toBase32 (utf8 "f".toList) = "MY======".toList ∧ fromBase64 "/+A=".toList = some [0xff, 0xe0] ∧ fromBase64 "/+B=".toList = none ∧
    fromBase32 "MFRGGZDF74======".toList = some (utf8 "abcde".toList ++ [0xff]) := by decide

end Flowtract.GoogleSql.Core.Txt
