import Flowtract.GoogleSql.Core.Lib.Text.Rule
import Flowtract.GoogleSql.Core.Lib.Text.Seq

/-!
# Flowtract.GoogleSql.Core.Lib.Text — functions on STRING and BYTES

A STRING is a list of characters (Unicode code points), a BYTES value a list of bytes; positions and lengths count
characters or bytes. The meanings are those of the page "String functions" of the GoogleSQL reference of BigQuery, and of
the page "Operators" for `LIKE`; what comes from the published source of GoogleSQL only is said at the function.

`REPEAT`, `LPAD`, `RPAD` and `TRANSLATE` fail for a result of more than `maxTextBytes` bytes. The reference does not say so; the
published source does, and BigQuery was seen to do it. For `REPLACE` the source has the same limit, but BigQuery was seen to
give larger results, so there it is not written.

Not modelled: collation, and the general limits of BigQuery on the size of a value or a row, which are resource limits.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 文字列とバイト列の関数。 -/
inductive TextFn where
  | startsWith
  | endsWith
  | byteLength
  | charLength
  | substr
  | left
  | right
  | lpad
  | rpad
  | trim
  | ltrim
  | rtrim
  | replace
  | split
  | strpos
  | reverse
  | repeated
  | translate
  | editDistance
  | toHex
  | fromHex
  | toBase64
  | toBase32
  | unicode
  | toCodePoints
  | codePointsToBytes
  | like
  | likeAny
  | likeAll
  | notLikeAny
  | notLikeAll
  deriving DecidableEq, Repr

namespace TextFn
open Txt

/-- 意味: `STARTS_WITH(値, 前)`。値が、前で始まること。 -/
def startsWithOn : List Datum → Except Err Value
  | [.str s, .str p] => .ok (some (.bool (p.toList.isPrefixOf s.toList)))
  | [.bytes s, .bytes p] => .ok (some (.bool (p.isPrefixOf s)))
  | _ => .error .typeMismatch

/-- 意味: `ENDS_WITH(値, 後)`。値が、後で終わること。 -/
def endsWithOn : List Datum → Except Err Value
  | [.str s, .str p] => .ok (some (.bool (p.toList.isSuffixOf s.toList)))
  | [.bytes s, .bytes p] => .ok (some (.bool (p.isSuffixOf s)))
  | _ => .error .typeMismatch

/-- 意味: `BYTE_LENGTH(値)`。バイトの数。STRING では、UTF-8 で表したときのバイトの数。 -/
def byteLengthOn : List Datum → Except Err Value
  | [.str s] => size? .length (utf8 s.toList).length
  | [.bytes s] => size? .length s.length
  | _ => .error .typeMismatch

/-- 意味: `CHAR_LENGTH(値)`。文字の数。 -/
def charLengthOn : List Datum → Except Err Value
  | [.str s] => size? .length s.toList.length
  | _ => .error .typeMismatch

/-- 意味: `SUBSTR(値, 位置[, 長さ])`。位置から末尾まで。長さがあれば、そこから長くてもその個数だけ。位置は先頭が 1 で、負なら末尾から数える。
0 と、値の長さを超える負の位置は、先頭を指す。長さが負ならエラー。 -/
def substrOn : List Datum → Except Err Value
  | [.str s, .int p] => .ok (strV (Txt.substr s.toList p))
  | [.bytes s, .int p] => .ok (bytesV (Txt.substr s p))
  | [.str s, .int p, .int n] => if n < 0 then .error .argument else .ok (strV ((Txt.substr s.toList p).take n.toNat))
  | [.bytes s, .int p, .int n] => if n < 0 then .error .argument else .ok (bytesV ((Txt.substr s p).take n.toNat))
  | _ => .error .typeMismatch

/-- 意味: `LEFT(値, 長さ)`。先頭から、長くてもその個数だけ。長さが負ならエラー。 -/
def leftOn : List Datum → Except Err Value
  | [.str s, .int n] => if n < 0 then .error .argument else .ok (strV (s.toList.take n.toNat))
  | [.bytes s, .int n] => if n < 0 then .error .argument else .ok (bytesV (s.take n.toNat))
  | _ => .error .typeMismatch

/-- 意味: `RIGHT(値, 長さ)`。末尾の、長くてもその個数だけ。長さが負ならエラー。 -/
def rightOn : List Datum → Except Err Value
  | [.str s, .int n] => if n < 0 then .error .argument else .ok (strV (s.toList.drop (s.toList.length - n.toNat)))
  | [.bytes s, .int n] => if n < 0 then .error .argument else .ok (bytesV (s.drop (s.length - n.toNat)))
  | _ => .error .typeMismatch

/-- 意味: `LPAD(値, 長さ[, 詰めるもの])`。左に詰めて、ちょうどその長さにする。値の方が長ければ、先頭からその長さだけを残す。詰めるものを省くと、
STRING では空白の文字、BYTES では空白のバイト。長さが負のとき、詰めるものが空のとき、結果が `maxTextBytes` バイトを超えるときはエラー。 -/
def lpadOn : List Datum → Except Err Value
  | [.str s, .int n] => if n < 0 ∨ maxTextBytes < n.toNat then .error .argument else shortStr? (padLeft s.toList n.toNat [' '])
  | [.bytes s, .int n] => if n < 0 ∨ maxTextBytes < n.toNat then .error .argument else .ok (bytesV (padLeft s n.toNat [0x20]))
  | [.str s, .int n, .str p] =>
    if n < 0 ∨ maxTextBytes < n.toNat ∨ p.toList = [] then .error .argument else shortStr? (padLeft s.toList n.toNat p.toList)
  | [.bytes s, .int n, .bytes p] =>
    if n < 0 ∨ maxTextBytes < n.toNat ∨ p = [] then .error .argument else .ok (bytesV (padLeft s n.toNat p))
  | _ => .error .typeMismatch

/-- 意味: `RPAD(値, 長さ[, 詰めるもの])`。`LPAD` と同じで、右に詰める。 -/
def rpadOn : List Datum → Except Err Value
  | [.str s, .int n] => if n < 0 ∨ maxTextBytes < n.toNat then .error .argument else shortStr? (padRight s.toList n.toNat [' '])
  | [.bytes s, .int n] => if n < 0 ∨ maxTextBytes < n.toNat then .error .argument else .ok (bytesV (padRight s n.toNat [0x20]))
  | [.str s, .int n, .str p] =>
    if n < 0 ∨ maxTextBytes < n.toNat ∨ p.toList = [] then .error .argument else shortStr? (padRight s.toList n.toNat p.toList)
  | [.bytes s, .int n, .bytes p] =>
    if n < 0 ∨ maxTextBytes < n.toNat ∨ p = [] then .error .argument else .ok (bytesV (padRight s n.toNat p))
  | _ => .error .typeMismatch

/-- 意味: `TRIM(値[, 取り除くもの])`。先頭と末尾から、取り除くものの中にある文字（BYTES ではバイト）が続くあいだ取り除く。取り除くものを省けるのは
STRING だけで、そのときは Unicode の空白の文字を取り除く。 -/
def trimOn : List Datum → Except Err Value
  | [.str s] => .ok (strV (trimRight isWhiteSpace (trimLeft isWhiteSpace s.toList)))
  | [.str s, .str p] => .ok (strV (trimRight p.toList.contains (trimLeft p.toList.contains s.toList)))
  | [.bytes s, .bytes p] => .ok (bytesV (trimRight p.contains (trimLeft p.contains s)))
  | _ => .error .typeMismatch

/-- 意味: `LTRIM(値[, 取り除くもの])`。`TRIM` と同じで、先頭だけから取り除く。 -/
def ltrimOn : List Datum → Except Err Value
  | [.str s] => .ok (strV (trimLeft isWhiteSpace s.toList))
  | [.str s, .str p] => .ok (strV (trimLeft p.toList.contains s.toList))
  | [.bytes s, .bytes p] => .ok (bytesV (trimLeft p.contains s))
  | _ => .error .typeMismatch

/-- 意味: `RTRIM(値[, 取り除くもの])`。`TRIM` と同じで、末尾だけから取り除く。 -/
def rtrimOn : List Datum → Except Err Value
  | [.str s] => .ok (strV (trimRight isWhiteSpace s.toList))
  | [.str s, .str p] => .ok (strV (trimRight p.toList.contains s.toList))
  | [.bytes s, .bytes p] => .ok (bytesV (trimRight p.contains s))
  | _ => .error .typeMismatch

/-- 意味: `REPLACE(値, 前, 後)`。値に現れる「前」を、左から重ならないように、すべて「後」に置き換える。「前」が空なら、値のまま。 -/
def replaceOn : List Datum → Except Err Value
  | [.str s, .str a, .str b] => .ok (strV (Txt.replace s.toList a.toList b.toList))
  | [.bytes s, .bytes a, .bytes b] => .ok (bytesV (Txt.replace s a b))
  | _ => .error .typeMismatch

/-- 意味: `SPLIT(値[, 区切り])`。区切りの現れるところで分けた配列。区切りを省けるのは STRING だけで、そのときはコンマ。区切りが空なら、1 文字（BYTES では
1 バイト）ずつに分ける。空の値は、空の値 1 つの配列になる。 -/
def splitOn : List Datum → Except Err Value
  | [.str s] => arr? ((Txt.split s.toList [',']).map strV)
  | [.str s, .str d] => arr? ((Txt.split s.toList d.toList).map strV)
  | [.bytes s, .bytes d] => arr? ((Txt.split s d).map bytesV)
  | _ => .error .typeMismatch

/-- 意味: `STRPOS(値, 探すもの)`。探すものが最初に現れる位置。先頭を 1 と数え、無ければ 0。空のものを探すと 1（公開されているソースによる）。 -/
def strposOn : List Datum → Except Err Value
  | [.str s, .str p] => size? .length (firstPosition p.toList s.toList)
  | [.bytes s, .bytes p] => size? .length (firstPosition p s)
  | _ => .error .typeMismatch

/-- 意味: `REVERSE(値)`。文字（BYTES ではバイト）の順を逆にしたもの。 -/
def reverseOn : List Datum → Except Err Value
  | [.str s] => .ok (strV s.toList.reverse)
  | [.bytes s] => .ok (bytesV s.reverse)
  | _ => .error .typeMismatch

/-- The published source also refuses a value that is itself above the limit when the count is 0. The reference names no such error, and
BigQuery was seen to give the empty text, so it is not written here.

意味: `REPEAT(値, 回数)`。値を、その回数だけ続けたもの。回数が負のときと、結果が `maxTextBytes` バイトを超えるときはエラー。 -/
def repeatOn : List Datum → Except Err Value
  | [.str s, .int n] =>
    if n < 0 ∨ maxTextBytes < n.toNat * (utf8 s.toList).length then .error .argument
    else .ok (strV (List.replicate n.toNat s.toList).flatten)
  | [.bytes s, .int n] =>
    if n < 0 ∨ maxTextBytes < n.toNat * s.length then .error .argument else .ok (bytesV (List.replicate n.toNat s).flatten)
  | _ => .error .typeMismatch

/-- 意味: `TRANSLATE(値, 元の文字, 先の文字)`。値のどの文字（BYTES ではバイト）も、元の文字での位置と同じ位置にある先の文字に、1 回だけ置き換える。
元の文字に無い文字はそのまま、先の文字に相手の無い文字は消える。元の文字に同じ文字が 2 度あるときと、結果が `maxTextBytes` バイトを超えるときはエラー。 -/
def translateOn : List Datum → Except Err Value
  | [.str s, .str a, .str b] => match Txt.translate s.toList a.toList b.toList with
    | some r => shortStr? r
    | none => .error .argument
  | [.bytes s, .bytes a, .bytes b] => match Txt.translate s a b with
    | some r => if maxTextBytes < r.length then .error .argument else .ok (bytesV r)
    | none => .error .argument
  | _ => .error .typeMismatch

/-- 意味: `EDIT_DISTANCE(値 1, 値 2[, max_distance => 上限])`。文字（BYTES ではバイト）で数えた編集距離。上限を超えるなら、上限。上限が負ならエラー。 -/
def editDistanceOn : List Datum → Except Err Value
  | [.str a, .str b] => size? .length (distance a.toList b.toList)
  | [.bytes a, .bytes b] => size? .length (distance a b)
  | [.str a, .str b, .int n] => if n < 0 then .error .argument else size? .length (min (distance a.toList b.toList) n.toNat)
  | [.bytes a, .bytes b, .int n] => if n < 0 then .error .argument else size? .length (min (distance a b) n.toNat)
  | _ => .error .typeMismatch

/-- 意味: `TO_HEX(値)`。小文字の 16 進数で、1 バイトにつき 2 桁。 -/
def toHexOn : List Datum → Except Err Value
  | [.bytes s] => .ok (strV (Txt.toHex s))
  | _ => .error .typeMismatch

/-- 意味: `FROM_HEX(文字列)`。16 進数の文字列の表すバイト列。桁の数が奇数なら、先頭に 0 を補う。16 進数の桁でない文字があればエラー。 -/
def fromHexOn : List Datum → Except Err Value
  | [.str s] => match Txt.fromHex s.toList with
    | some r => .ok (bytesV r)
    | none => .error .argument
  | _ => .error .typeMismatch

/-- 意味: `TO_BASE64(値)`。RFC 4648 の 4 節の base64 で書いたもの。 -/
def toBase64On : List Datum → Except Err Value
  | [.bytes s] => .ok (strV (Txt.toBase64 s))
  | _ => .error .typeMismatch

/-- 意味: `TO_BASE32(値)`。RFC 4648 の 6 節の base32 で書いたもの。 -/
def toBase32On : List Datum → Except Err Value
  | [.bytes s] => .ok (strV (Txt.toBase32 s))
  | _ => .error .typeMismatch

/-- 意味: `UNICODE(値)`。最初の文字のコードポイント。空の文字列では 0。 -/
def unicodeOn : List Datum → Except Err Value
  | [.str s] => .ok (some (.int (match s.toList with | c :: _ => (c.toNat : Int) | [] => 0)))
  | _ => .error .typeMismatch

/-- 意味: `TO_CODE_POINTS(値)`。それぞれの文字のコードポイント（BYTES ではバイトの値）を並べた配列。 -/
def toCodePointsOn : List Datum → Except Err Value
  | [.str s] => arr? (s.toList.map fun c => some (.int c.toNat))
  | [.bytes s] => arr? (s.map fun b => some (.int b.toNat))
  | _ => .error .typeMismatch

/-- The byte of a number from 0 to 255. -/
def byte? : Value → Option UInt8
  | some (.int i) => if 0 ≤ i ∧ i ≤ 255 then some (UInt8.ofNat i.toNat) else none
  | _ => none

/-- The published source of GoogleSQL gives NULL for an array with a NULL element, before it looks at the numbers.

意味: `CODE_POINTS_TO_BYTES(配列)`。0 から 255 までの数を、バイトとして並べたもの。NULL の要素があれば NULL。ほかの数があればエラー。 -/
def codePointsToBytesOn : List Datum → Except Err Value
  | [.arr xs] =>
    if none ∈ xs then .ok none else
      match xs.mapM byte? with
      | some bs => .ok (bytesV bs)
      | none => .error .argument
  | _ => .error .typeMismatch

/-! ### LIKE -/

/-- `x LIKE pattern`. A backslash before any character makes it that character, and a pattern must not end with a backslash:
the reference names only `\`, `_` and `%` after a backslash, the rest is the published source of GoogleSQL.

意味: 値の全体がパターンに合うこと。`%` は 0 個以上の任意の文字、`_` は任意の 1 文字（BYTES では 1 バイト）で、`\` の次の文字はその文字そのもの。改行も文字の
1 つに数える。大文字と小文字は区別する。`\` で終わるパターンはエラー。 -/
def matchesOne : Datum → Datum → Except Err Bool
  | .str s, .str p => match likeParts '%' '_' '\\' false p.toList with
    | some ps => .ok (likeMatches ps s.toList)
    | none => .error .argument
  | .bytes s, .bytes p => match likeParts 0x25 0x5F 0x5C false p with
    | some ps => .ok (likeMatches ps s)
    | none => .error .argument
  | _, _ => .error .typeMismatch

/-- 意味: `値 LIKE パターン`。 -/
def likeOn : List Datum → Except Err Value
  | [s, p] => match matchesOne s p with
    | .ok b => .ok (some (.bool b))
    | .error e => .error e
  | _ => .error .typeMismatch

/-- The results for all patterns: `none` for a NULL pattern. Every pattern is looked at, so one that ends with a backslash is an
error also beside one that decides the result; so in the published source.

意味: 値を、それぞれのパターンと比べた結果の並び。`negated` なら、`NOT LIKE` の結果。NULL のパターンの結果は NULL。 -/
def matchesAll (negated : Bool) (s : Datum) : List Value → Except Err (List (Option Bool))
  | [] => .ok []
  | none :: ps => match matchesAll negated s ps with
    | .ok rs => .ok (none :: rs)
    | .error e => .error e
  | some p :: ps => match matchesOne s p, matchesAll negated s ps with
    | .ok b, .ok rs => .ok (some (b != negated) :: rs)
    | .error e, _ => .error e
    | _, .error e => .error e

/-- 意味: 結果の並びを 1 つにまとめたもの。`decisive` が 1 つでもあればそれ、なければ、NULL が 1 つでもあれば NULL、どちらも無ければ `decisive` の逆。`ANY` では
TRUE が、`ALL` では FALSE が、1 つで結果を決める。 -/
def quantified (decisive : Bool) (rs : List (Option Bool)) : Value :=
  if some decisive ∈ rs then some (.bool decisive) else if none ∈ rs then none else some (.bool (!decisive))

/-- 意味: `値 [NOT] LIKE ANY (パターン, …)` と `値 [NOT] LIKE ALL (パターン, …)`。値が NULL なら NULL。 -/
def likeManyOn (decisive negated : Bool) : List Value → Except Err Value
  | none :: _ => .ok none
  | some s :: ps => match matchesAll negated s ps with
    | .ok rs => .ok (quantified decisive rs)
    | .error e => .error e
  | [] => .error .typeMismatch

/-- 意味: 値と、同じ型の 1 つ以上のパターンを受け付け、BOOL を返す。 -/
def likeManySig (ts : List SqlType) : Option SqlType :=
  if 2 ≤ ts.length ∧ ((∀ t ∈ ts, t = .string) ∨ ∀ t ∈ ts, t = .bytes) then some .bool else none

def likeMany (text : String) (decisive negated : Bool) : TextRule where
  text := text
  sig := likeManySig
  forms := [2, 3, 4].flatMap fun n => [List.replicate n .string, List.replicate n .bytes]
  app := likeManyOn decisive negated
  refuses := true

/-! ### The functions -/

/-- 意味: 文字列とバイト列の関数それぞれの、SQL での名前、引数と結果の型、値。 -/
def rule : TextFn → TextRule
  | .startsWith => .strict "STARTS_WITH" [([.string, .string], .bool), ([.bytes, .bytes], .bool)] startsWithOn
  | .endsWith => .strict "ENDS_WITH" [([.string, .string], .bool), ([.bytes, .bytes], .bool)] endsWithOn
  | .byteLength => .strict "BYTE_LENGTH" [([.string], .int64), ([.bytes], .int64)] byteLengthOn false true
  | .charLength => .strict "CHAR_LENGTH" [([.string], .int64)] charLengthOn false true
  | .substr => .strict "SUBSTR" [([.string, .int64], .string), ([.bytes, .int64], .bytes),
      ([.string, .int64, .int64], .string), ([.bytes, .int64, .int64], .bytes)] substrOn true
  | .left => .strict "LEFT" [([.string, .int64], .string), ([.bytes, .int64], .bytes)] leftOn true
  | .right => .strict "RIGHT" [([.string, .int64], .string), ([.bytes, .int64], .bytes)] rightOn true
  | .lpad => .strict "LPAD" [([.string, .int64], .string), ([.bytes, .int64], .bytes),
      ([.string, .int64, .string], .string), ([.bytes, .int64, .bytes], .bytes)] lpadOn true
  | .rpad => .strict "RPAD" [([.string, .int64], .string), ([.bytes, .int64], .bytes),
      ([.string, .int64, .string], .string), ([.bytes, .int64, .bytes], .bytes)] rpadOn true
  | .trim => .strict "TRIM" [([.string], .string), ([.string, .string], .string), ([.bytes, .bytes], .bytes)] trimOn
  | .ltrim => .strict "LTRIM" [([.string], .string), ([.string, .string], .string), ([.bytes, .bytes], .bytes)] ltrimOn
  | .rtrim => .strict "RTRIM" [([.string], .string), ([.string, .string], .string), ([.bytes, .bytes], .bytes)] rtrimOn
  | .replace => .strict "REPLACE" [([.string, .string, .string], .string), ([.bytes, .bytes, .bytes], .bytes)] replaceOn
  | .split => .strict "SPLIT" [([.string], .array .string), ([.string, .string], .array .string), ([.bytes, .bytes], .array .bytes)]
      splitOn false true
  | .strpos => .strict "STRPOS" [([.string, .string], .int64), ([.bytes, .bytes], .int64)] strposOn false true
  | .reverse => .strict "REVERSE" [([.string], .string), ([.bytes], .bytes)] reverseOn
  | .repeated => .strict "REPEAT" [([.string, .int64], .string), ([.bytes, .int64], .bytes)] repeatOn true
  | .translate => .strict "TRANSLATE" [([.string, .string, .string], .string), ([.bytes, .bytes, .bytes], .bytes)] translateOn true
  | .editDistance => .strict "EDIT_DISTANCE" [([.string, .string], .int64), ([.bytes, .bytes], .int64),
      ([.string, .string, .int64], .int64), ([.bytes, .bytes, .int64], .int64)] editDistanceOn true true
  | .toHex => .strict "TO_HEX" [([.bytes], .string)] toHexOn
  | .fromHex => .strict "FROM_HEX" [([.string], .bytes)] fromHexOn true
  | .toBase64 => .strict "TO_BASE64" [([.bytes], .string)] toBase64On
  | .toBase32 => .strict "TO_BASE32" [([.bytes], .string)] toBase32On
  | .unicode => .strict "UNICODE" [([.string], .int64)] unicodeOn
  | .toCodePoints => .strict "TO_CODE_POINTS" [([.string], .array .int64), ([.bytes], .array .int64)] toCodePointsOn false true
  | .codePointsToBytes => .strict "CODE_POINTS_TO_BYTES" [([.array .int64], .bytes)] codePointsToBytesOn true
  | .like => .strict "LIKE" [([.string, .string], .bool), ([.bytes, .bytes], .bool)] likeOn true
  | .likeAny => likeMany "LIKE ANY" true false
  | .likeAll => likeMany "LIKE ALL" false false
  | .notLikeAny => likeMany "NOT LIKE ANY" true true
  | .notLikeAll => likeMany "NOT LIKE ALL" false true

/-! ### Proofs -/

theorem char_int64 (c : Char) : InInt64 c.toNat := by
  have h : c.toNat < 0x110000 := by
    have := c.valid; simp only [UInt32.isValidChar, Nat.isValidChar] at this; simp only [Char.toNat]; omega
  simp only [InInt64, int64Min, int64Max]; omega

theorem byte_int64 (b : UInt8) : InInt64 b.toNat := by
  have := b.toNat_lt; simp only [InInt64, int64Min, int64Max]; omega

/-- 題名: 長さの 4 倍が上限を超えなければ、空でないものを詰める LPAD は値を返す -/
theorem lpadOn_ok {s p : String} {n : Int} (h0 : 0 ≤ n) (hn : 4 * n.toNat ≤ maxTextBytes) (hp : p.toList ≠ []) :
    lpadOn [.str s, .int n, .str p] = .ok (strV (padLeft s.toList n.toNat p.toList)) := by
  have h : ¬ (n < 0 ∨ maxTextBytes < n.toNat ∨ p.toList = []) := by
    rintro (h | h | h)
    · omega
    · omega
    · exact hp h
  simp only [lpadOn]
  rw [ite_eq_right h]
  exact shortStr?_ok (by rw [padLeft_length hp]; exact hn)

/-- 題名: 長さの 4 倍が上限を超えなければ、空でないものを詰める RPAD は値を返す -/
theorem rpadOn_ok {s p : String} {n : Int} (h0 : 0 ≤ n) (hn : 4 * n.toNat ≤ maxTextBytes) (hp : p.toList ≠ []) :
    rpadOn [.str s, .int n, .str p] = .ok (strV (padRight s.toList n.toNat p.toList)) := by
  have h : ¬ (n < 0 ∨ maxTextBytes < n.toNat ∨ p.toList = []) := by
    rintro (h | h | h)
    · omega
    · omega
    · exact hp h
  simp only [rpadOn]
  rw [ite_eq_right h]
  exact shortStr?_ok (by rw [padRight_length hp]; exact hn)

theorem matchesOne_error {s p : Datum} {t : SqlType} {e : Err} (ht : t = .string ∨ t = .bytes) (hs : s.HasType t) (hp : p.HasType t)
    (h : matchesOne s p = .error e) : e = .argument := by
  rcases ht with rfl | rfl <;> cases s <;> simp only [Datum.HasType] at hs <;> cases p <;> simp only [Datum.HasType] at hp <;>
    simp only [matchesOne] at h <;> split at h <;> cases h <;> rfl

theorem matchesOne_str {s p : String} {e : Err} (h : matchesOne (.str s) (.str p) = .error e) : e = .argument :=
  matchesOne_error (s := .str s) (p := .str p) (.inl rfl) (t := .string) trivial trivial h
theorem matchesOne_bytes {s p : List UInt8} {e : Err} (h : matchesOne (.bytes s) (.bytes p) = .error e) : e = .argument :=
  matchesOne_error (s := .bytes s) (p := .bytes p) (.inr rfl) (t := .bytes) trivial trivial h

theorem matchesOne_size {s p : Datum} {k : SizeKind} : matchesOne s p ≠ .error (.size k) := by
  intro h; unfold matchesOne at h; (repeat' split at h) <;> cases h

theorem matchesOne_not_size {s p : Datum} {e : Err} {k : SizeKind} {P : Prop} (h : matchesOne s p = .error e)
    (h' : (Except.error e : Except Err Value) = .error (.size k)) : P := by
  cases h'; exact absurd h matchesOne_size

theorem matchesAll_error {neg : Bool} {s : Datum} {t : SqlType} (ht : t = .string ∨ t = .bytes) (hs : s.HasType t) :
    ∀ {ps : List Value} {e : Err}, (∀ p ∈ ps, p.HasType t) → matchesAll neg s ps = .error e → e = .argument
  | [], _, _, h => by cases h
  | none :: ps, e, hp, h => by
    simp only [matchesAll] at h
    split at h <;> cases h
    exact matchesAll_error ht hs (fun p hq => hp p (.tail _ hq)) ‹_›
  | some p :: ps, e, hp, h => by
    simp only [matchesAll] at h
    split at h <;> cases h
    · exact matchesOne_error ht hs (hp _ (.head _) p rfl) ‹_›
    · exact matchesAll_error ht hs (fun p hq => hp p (.tail _ hq)) ‹_›

theorem matchesAll_size {neg : Bool} {s : Datum} {k : SizeKind} : ∀ {ps : List Value}, matchesAll neg s ps ≠ .error (.size k)
  | [], h => by cases h
  | none :: ps, h => by
    simp only [matchesAll] at h
    split at h <;> cases h
    exact matchesAll_size ‹_›
  | some p :: ps, h => by
    simp only [matchesAll] at h
    split at h <;> cases h
    · exact matchesOne_size ‹_›
    · exact matchesAll_size ‹_›

theorem typed_all {t : SqlType} : ∀ {vs : List Value} {ts : List SqlType}, (∀ u ∈ ts, u = t) → Row.Typed vs ts → ∀ v ∈ vs, v.HasType t
  | [], _, _, _ => by simp
  | v :: vs, [], _, h => h.elim
  | v :: vs, u :: ts, hu, h => by
    intro w hw
    cases hw with
    | head => exact hu u (.head _) ▸ Datum.optHasType_iff.1 h.1
    | tail _ hw => exact typed_all (fun x hx => hu x (.tail _ hx)) h.2 w hw

theorem likeMany_ok {text : String} {d n : Bool} : (likeMany text d n).Ok where
  forms {ts u} h hl := by
    simp only [likeMany, likeManySig, Option.ite_none_right_eq_some] at h ⊢
    have key : ∀ t, (∀ x ∈ ts, x = t) → ts = List.replicate ts.length t := fun t h => List.eq_replicate_iff.2 ⟨rfl, h⟩
    have hn : ts.length = 2 ∨ ts.length = 3 ∨ ts.length = 4 := by omega
    rcases h.1.2 with h | h <;> (have e := key _ h; rcases hn with hn | hn | hn <;> rw [hn] at e <;> rw [e] <;> simp)
  typed {ts u vs} h hv := by
    simp only [likeMany, likeManySig, Option.ite_none_right_eq_some] at h ⊢
    obtain ⟨⟨hl, h⟩, hu⟩ := h; cases hu
    obtain ⟨t, ht, h⟩ : ∃ t, (t = .string ∨ t = .bytes) ∧ ∀ u ∈ ts, u = t := by
      rcases h with h | h
      · exact ⟨_, .inl rfl, h⟩
      · exact ⟨_, .inr rfl, h⟩
    have all := typed_all h hv
    match vs, hv with
    | [], hv => match ts, hl, hv with | _ :: _, _, hv => exact hv.elim
    | none :: _, _ => exact Value.null_hasType _
    | some s :: ps, _ =>
      simp only [likeManyOn]
      cases hm : matchesAll n s ps with
      | ok rs => simp only [quantified, TextRule.Gives]; (repeat' split) <;> first | exact hasType_some.2 trivial | exact Value.null_hasType _
      | error e => exact .inr ⟨rfl, matchesAll_error ht (all _ (.head _) s rfl) (fun p hp => all p (.tail _ hp)) hm⟩
  size {vs k} h := by
    simp only [likeMany] at h
    unfold likeManyOn at h
    split at h
    · cases h
    · split at h <;> cases h
      exact absurd ‹_› matchesAll_size
    · cases h

theorem rule_ok (f : TextFn) : f.rule.Ok := by
  cases f
  case startsWith => text_rule startsWithOn
  case endsWith => text_rule endsWithOn
  case byteLength => text_rule byteLengthOn
  case charLength => text_rule charLengthOn
  case substr => text_rule substrOn
  case left => text_rule leftOn
  case right => text_rule rightOn
  case lpad => text_rule lpadOn
  case rpad => text_rule rpadOn
  case trim => text_rule trimOn
  case ltrim => text_rule ltrimOn
  case rtrim => text_rule rtrimOn
  case replace => text_rule replaceOn
  case split => text_rule splitOn
  case strpos => text_rule strposOn
  case reverse => text_rule reverseOn
  case repeated => text_rule repeatOn
  case translate => text_rule translateOn
  case editDistance => text_rule editDistanceOn
  case toHex => text_rule toHexOn
  case fromHex => text_rule fromHexOn
  case toBase64 => text_rule toBase64On
  case toBase32 => text_rule toBase32On
  case unicode =>
    text_rule unicodeOn with first | exact hasType_some.2 (char_int64 _) | exact hasType_some.2 (by decide)
  case toCodePoints =>
    text_rule toCodePointsOn with
      first
        | exact arr?_map fun _ => hasType_some.2 (char_int64 _)
        | exact arr?_map fun _ => hasType_some.2 (byte_int64 _)
  case codePointsToBytes => text_rule codePointsToBytesOn
  case like =>
    text_rule likeOn with
      first
        | exact .inr ⟨rfl, matchesOne_str ‹_›⟩
        | exact .inr ⟨rfl, matchesOne_bytes ‹_›⟩
        | exact matchesOne_not_size ‹_› ‹_›
  all_goals exact likeMany_ok

end TextFn

instance : Family TextFn where
  sig f := f.rule.sig
  forms f := f.rule.forms
  app f := f.rule.app
  total f := !f.rule.refuses && !f.rule.measured
  measures f := if f.rule.measured then some .length else none
  static f := !f.rule.refuses
  text f := f.rule.text
  code f := [f.ctorIdx]
  ctor
    | .startsWith => .mk "startsWith" []
    | .endsWith => .mk "endsWith" []
    | .byteLength => .mk "byteLength" []
    | .charLength => .mk "charLength" []
    | .substr => .mk "substr" []
    | .left => .mk "left" []
    | .right => .mk "right" []
    | .lpad => .mk "lpad" []
    | .rpad => .mk "rpad" []
    | .trim => .mk "trim" []
    | .ltrim => .mk "ltrim" []
    | .rtrim => .mk "rtrim" []
    | .replace => .mk "replace" []
    | .split => .mk "split" []
    | .strpos => .mk "strpos" []
    | .reverse => .mk "reverse" []
    | .repeated => .mk "repeated" []
    | .translate => .mk "translate" []
    | .editDistance => .mk "editDistance" []
    | .toHex => .mk "toHex" []
    | .fromHex => .mk "fromHex" []
    | .toBase64 => .mk "toBase64" []
    | .toBase32 => .mk "toBase32" []
    | .unicode => .mk "unicode" []
    | .toCodePoints => .mk "toCodePoints" []
    | .codePointsToBytes => .mk "codePointsToBytes" []
    | .like => .mk "like" []
    | .likeAny => .mk "likeAny" []
    | .likeAll => .mk "likeAll" []
    | .notLikeAny => .mk "notLikeAny" []
    | .notLikeAll => .mk "notLikeAll" []
  forms_all {f _ _ hl} hs _ := f.rule_ok.forms hs hl
  code_inj {f g} h := by cases f <;> cases g <;> first | rfl | (revert h; decide)
  typed {f _ _ _ _} hs ht h := by have := f.rule_ok.typed hs ht; rw [h] at this; exact this
  totals {f _ _ vs} hs ht h := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have := f.rule_ok.typed hs ht
    cases e : f.rule.app vs with
    | ok v => exact ⟨v, rfl⟩
    | error x =>
      rw [e, h.1] at this
      rcases this with rfl | this
      · exact absurd (f.rule_ok.size e).1 (by rw [h.2]; decide)
      · exact absurd this.1 (by decide)
  proper {f _ _ _ _} hs ht h := by
    have := f.rule_ok.typed hs ht; rw [h] at this
    rcases this with rfl | ⟨_, rfl⟩ <;> rfl
  size {f _ _} h := by obtain ⟨h1, rfl⟩ := f.rule_ok.size h; simp [h1]
  statics {f _ _ _ _} hs ht h h' := by
    have := f.rule_ok.typed hs ht; rw [h'] at this
    simp only [Bool.not_eq_true'] at h
    rw [h] at this
    rcases this with rfl | this
    · exact ⟨_, rfl⟩
    · exact absurd this.1 (by decide)

/-! ## Examples: values of the documentation, and the ends of the ranges -/

section
open Value (str int bool)
private abbrev b (s : List UInt8) : Value := some (.bytes s)
private abbrev strs (l : List String) : Value := some (.arr (l.map str))
/-- The value; `none` for an error. -/
private abbrev call (f : TextFn) (vs : List Value) : Option Value := (f.rule.app vs).toOption

example : call .startsWith [str "bar", str "b"] = some (bool true) ∧ call .startsWith [b [1, 2], b [2]] = some (bool false) ∧
    call .endsWith [str "apple", str "e"] = some (bool true) ∧ call .endsWith [str "a", none] = some none := by decide
example : call .byteLength [str "абвгд"] = some (int 10) ∧ call .charLength [str "абвгд"] = some (int 5) ∧
    call .byteLength [b [1, 2]] = some (int 2) := by decide
example : call .substr [str "apple", int 2] = some (str "pple") ∧ call .substr [str "apple", int 2, int 2] = some (str "pp") ∧
    call .substr [str "apple", int (-2)] = some (str "le") ∧ call .substr [str "apple", int 1, int 123] = some (str "apple") ∧
    call .substr [str "apple", int 123] = some (str "") ∧ call .substr [str "apple", int 0, int 2] = some (str "ap") ∧
    call .substr [str "apple", int (-9), int 2] = some (str "ap") ∧ call .substr [str "apple", int 1, int (-1)] = none := by decide
example : call .left [str "banana", int 3] = some (str "ban") ∧ call .left [b [0xab, 0xcd, 0xef, 0xaa], int 3] = some (b [0xab, 0xcd, 0xef]) ∧
    call .right [str "apple", int 3] = some (str "ple") ∧ call .right [str "apple", int 9] = some (str "apple") ∧
    call .left [str "", int (-1)] = none := by decide
example : call .lpad [str "c", int 5] = some (str "    c") ∧ call .lpad [str "abc", int 10, str "ghd"] = some (str "ghdghdgabc") ∧
    call .lpad [str "abc", int 2, str "d"] = some (str "ab") ∧ call .rpad [str "abc", int 10, str "ghd"] = some (str "abcghdghdg") ∧
    call .rpad [str "abc", int 2, str ""] = none := by decide +kernel
example : call .trim [str "   apple \n"] = some (str "apple") ∧ call .trim [str "***apple***", str "*"] = some (str "apple") ∧
    call .ltrim [str "xxxapplexxx", str "xyz"] = some (str "applexxx") ∧ call .rtrim [b [98, 110, 0, 97, 98], b [97, 98]] = some (b [98, 110, 0]) := by
  decide
example : call .replace [str "apple pie", str "pie", str "cobbler"] = some (str "apple cobbler") ∧
    call .replace [str "aaa", str "aa", str "b"] = some (str "ba") ∧ call .replace [str "ab", str "", str "x"] = some (str "ab") := by decide
example : call .split [str "b c d", str " "] = some (strs ["b", "c", "d"]) ∧ call .split [str "", str " "] = some (strs [""]) ∧
    call .split [str ",a,"] = some (strs ["", "a", ""]) ∧ call .split [str "âb", str ""] = some (strs ["â", "b"]) := by decide
example : call .strpos [str "foo@example.com", str "@"] = some (int 4) ∧ call .strpos [str "quxexample.com", str "@"] = some (int 0) ∧
    call .strpos [str "abc", str ""] = some (int 1) := by decide
example : call .reverse [str "abc"] = some (str "cba") ∧ call .repeated [str "abc", int 3] = some (str "abcabcabc") ∧
    call .repeated [str "abc", int 0] = some (str "") ∧ call .repeated [none, int 3] = some none := by decide +kernel
example : call .repeated [str "é", int 524289] = none ∧ call .repeated [b [97], int 1048577] = none ∧
    call .lpad [str "a", int 1048577] = none ∧ call .rpad [b [97], int 9223372036854775807, b [98]] = none := by decide +kernel
example : call .translate [str "This is a cookie", str "sco", str "zku"] = some (str "Thiz iz a kuukie") ∧
    call .translate [str "abc", str "ab", str "x"] = some (str "xc") ∧ call .translate [str "", str "aa", str "bc"] = none := by decide +kernel
example : call .editDistance [str "a", str "b"] = some (int 1) ∧ call .editDistance [str "aa", str "b"] = some (int 2) ∧
    call .editDistance [str "aa", str "ba"] = some (int 1) ∧ call .editDistance [str "abcdefg", str "a", int 2] = some (int 2) ∧
    call .editDistance [str "kitten", str "sitting"] = some (int 3) ∧ call .editDistance [str "abc", str ""] = some (int 3) := by decide
example : call .toHex [b [0, 1, 2, 3, 0xaa, 0xee, 0xef, 0xff]] = some (str "00010203aaeeefff") ∧
    call .fromHex [str "00010203AAEEEFFF"] = some (b [0, 1, 2, 3, 0xaa, 0xee, 0xef, 0xff]) ∧
    call .fromHex [str "0AF"] = some (b [0, 0xaf]) ∧ call .fromHex [str "666f6f6261726"] = some (b [6, 0x66, 0xf6, 0xf6, 0x26, 0x17, 0x26]) ∧
    call .fromHex [str "0g"] = none := by decide
example : call .toBase64 [b [0xff, 0xe0]] = some (str "/+A=") ∧ call .toBase32 [b [97, 98, 99, 100, 101, 0xff]] = some (str "MFRGGZDF74======") := by decide
example : call .unicode [str "âbcd"] = some (int 226) ∧ call .unicode [str ""] = some (int 0) := by decide
example : call .toCodePoints [str "foo"] = some (some (.arr [int 102, int 111, int 111])) ∧
    call .toCodePoints [b [0, 1, 0x10, 0xff]] = some (some (.arr [int 0, int 1, int 16, int 255])) ∧
    call .codePointsToBytes [some (.arr [int 65, int 98, int 67, int 100])] = some (b [0x41, 0x62, 0x43, 0x64]) ∧
    call .codePointsToBytes [some (.arr [int 65, none])] = some none ∧ call .codePointsToBytes [some (.arr [int 256])] = none := by decide
example : call .like [str "abcd", str "a%d"] = some (bool true) ∧ call .like [str "abcd", str "a_d"] = some (bool false) ∧
    call .like [str "a\nb", str "a_b"] = some (bool true) ∧ call .like [str "50%", str "50\\%"] = some (bool true) ∧
    call .like [str "50x", str "50\\%"] = some (bool false) ∧ call .like [str "a", str "a\\"] = none ∧
    call .like [b [1, 2, 3], b [1, 0x25]] = some (bool true) := by decide
example : call .likeAny [str "Intend with clarity.", str "Intend%", str "%intention%"] = some (bool true) ∧
    call .likeAny [str "x", str "a%", none] = some none ∧ call .likeAll [str "x", str "a%", none] = some (bool false) ∧
    call .notLikeAny [str "ab", str "a%", str "b%"] = some (bool true) ∧ call .notLikeAll [str "ab", str "a%", str "b%"] = some (bool false) ∧
    call .notLikeAll [str "ab", str "c%", none] = some none ∧ call .likeAny [none, str "a%"] = some none := by decide
end

end Flowtract.GoogleSql.Core
