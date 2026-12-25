import Flowtract.GoogleSql.Core.Builtin.Text.Entry
import Flowtract.GoogleSql.Core.Builtin.Text.Format
import Flowtract.GoogleSql.Core.Builtin.Text.Regexp

/-!
# Flowtract.GoogleSql.Core.Builtin.Text — functions on texts whose value is not defined for every argument

They need the tables of Unicode or the library RE2, or the documentation says too little for some arguments. The facts are of
the page "String functions" of the GoogleSQL reference of BigQuery. Where a value comes from the published
source of GoogleSQL only, the function says so.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: NORMALIZE の正規化の形。 -/
inductive NormalForm where
  | nfc
  | nfkc
  | nfd
  | nfkd
  deriving DecidableEq, Repr

/-- 意味: 値を定めきっていない、文字列とバイト列の関数。 -/
inductive TextFact where
  | upper
  | lower
  | initcap
  | normalize (form : NormalForm)
  | normalizeAndCasefold (form : NormalForm)
  | soundex
  | ascii
  | chr
  | codePointsToString
  | instr
  | safeConvertBytesToString
  | fromBase64
  | fromBase32
  | format
  | like
  | likeAny
  | likeAll
  | notLikeAny
  | notLikeAll
  | likeAnyArray
  | likeAllArray
  | notLikeAnyArray
  | notLikeAllArray
  | regexpContains
  | regexpExtract
  | regexpExtractAll
  | regexpInstr
  | regexpReplace
  deriving DecidableEq, Repr

namespace TextFact
open Txt (starts isPart)

/-- 意味: 文字列が ASCII の文字だけから成ること。 -/
def isAscii (s : List Char) : Bool := s.all fun c => decide (c.toNat < 128)

/-- STRING for a STRING, BYTES for BYTES. -/
def same (bytes : Bool) : SqlType := if bytes then .bytes else .string

def ok (v : Value) : Option (Except Err Value) := some (.ok v)
def refused : Option (Except Err Value) := some (.error .argument)
/-- An INT64, if it is in the range. -/
def int? (i : Int) : Option (Except Err Value) := if InInt64 i then ok (some (.int i)) else none

/-! ### Letters -/

def upperByte (b : UInt8) : UInt8 := if 97 ≤ b ∧ b ≤ 122 then b - 32 else b
def lowerByte (b : UInt8) : UInt8 := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

/-- 意味: `UPPER` と `LOWER` の値。ASCII の文字だけの STRING と、すべての BYTES について定める。BYTES では、ASCII の英字のほかは変えない。 -/
def caseValue (c : Char → Char) (b : UInt8 → UInt8) : List Value → Option (Except Err Value)
  | [some (.str s)] => if isAscii s.toList then ok (strV (s.toList.map c)) else none
  | [some (.bytes s)] => ok (bytesV (s.map b))
  | _ => none

/-- The delimiters `INITCAP` has by itself, without the white space. -/
def initcapDelimiters : List Char := "[](){}/|\\<>!?@\"^#$&~_,.:;*%+-".toList

/-- Each letter in capitals at the beginning and after a delimiter, small elsewhere. -/
def capitalize (delimiter : Char → Bool) : Bool → List Char → List Char
  | _, [] => []
  | first, c :: s =>
    if delimiter c then c :: capitalize delimiter true s else (if first then c.toUpper else c.toLower) :: capitalize delimiter false s

/-- 意味: `INITCAP` の値。ASCII の文字だけの文字列について定める。空白かどうかを文書から決められない制御文字を含むものと、区切りに英字を含むものは除く。 -/
def initcapValue : List Value → Option (Except Err Value)
  | [some (.str s)] =>
    if s.toList.all fun c => (32 ≤ c.toNat && c.toNat < 127) || (9 ≤ c.toNat && c.toNat ≤ 13) then
      ok (strV (capitalize (fun c => Txt.isWhiteSpace c || initcapDelimiters.contains c) true s.toList))
    else none
  | [some (.str s), some (.str d)] =>
    if isAscii s.toList && d.toList.all fun c => c.toNat < 128 && !c.isAlpha then ok (strV (capitalize d.toList.contains true s.toList)) else none
  | _ => none

/-- `NORMALIZE` leaves a text of ASCII characters as it is, in every form. -/
def normalizeValue : List Value → Option (Except Err Value)
  | [some (.str s)] => if isAscii s.toList then ok (some (.str s)) else none
  | _ => none

/-- The digit of a letter in Soundex; 0 for a letter without one, none for a character that is no letter of the Latin alphabet. -/
def soundexDigit (c : Char) : Option Char :=
  let c := c.toUpper
  if "AEIOUYHW".toList.contains c then some '0' else if "BFPV".toList.contains c then some '1'
  else if "CGJKQSXZ".toList.contains c then some '2' else if "DT".toList.contains c then some '3' else if c = 'L' then some '4'
  else if "MN".toList.contains c then some '5' else if c = 'R' then some '6' else none

/-- The digits of the letters after the first: no 0, and none equal to the last digit before it. -/
def soundexDigits (last : Char) : List Char → List Char
  | [] => []
  | d :: s => if d = '0' ∨ d = last then soundexDigits last s else d :: soundexDigits d s

/-- The way of counting is that of the published source: a letter without a digit does not separate two equal digits. The algorithm the
reference links to counts otherwise (`Jackson` would be J250); BigQuery was observed to give J500, as the source does.

意味: `SOUNDEX` の値。最初の英字と、続く英字の数字を 3 つまで並べ、足りなければ 0 で埋めたもの。英字が無ければ空。 -/
def soundexValue : List Value → Option (Except Err Value)
  | [some (.str s)] => match s.toList.filter fun c => (soundexDigit c).isSome with
    | [] => ok (strV [])
    | c :: s => ok (strV (c :: (soundexDigits ((soundexDigit c).getD '0') (s.filterMap soundexDigit) ++ ['0', '0', '0']).take 3))
  | _ => none

/-! ### Characters and their numbers -/

/-- 意味: `ASCII` の値。空の値では 0、ほかでは最初の文字かバイトの番号。最初の文字が ASCII でない STRING については、文書に無いので定めない。 -/
def asciiValue : List Value → Option (Except Err Value)
  | [some (.str s)] => match s.toList with
    | [] => int? 0
    | c :: _ => if c.toNat < 128 then int? c.toNat else none
  | [some (.bytes s)] => int? (match s with | [] => 0 | b :: _ => b.toNat)
  | _ => none

/-- The character with a number, if there is one. -/
def char? (i : Int) : Option Char :=
  if 0 ≤ i then if (i.toNat).isValidChar then some (Char.ofNat i.toNat) else none else none

/-- For 0 the reference gives an empty text and the published source the character U+0000: the value is left open there.

意味: `CHR` の値。コードポイントの文字。コードポイントでない数ではエラー。0 では定めない。 -/
def chrValue : List Value → Option (Except Err Value)
  | [some (.int i)] => if i = 0 then none else match char? i with
    | some c => ok (strV [c])
    | none => refused
  | _ => none

/-- 意味: `CHR` が失敗しうること。コードポイントでない数のとき。 -/
def chrFails : List Value → Bool
  | [some (.int i)] => (char? i).isNone
  | _ => true

/-- The published source looks for a NULL before it looks at the numbers.

意味: `CODE_POINTS_TO_STRING` の値。コードポイントの文字を並べたもの。NULL の要素があれば NULL。無ければ、コードポイントでない数があればエラー。どれもコードポイントで、
0 を含むものについては定めない。 -/
def codePointsToStringValue : List Value → Option (Except Err Value)
  | [some (.arr xs)] =>
    let chars := xs.map fun | some (.int i) => char? i | _ => none
    if none ∈ xs then ok none
    else match chars.mapM id with
      | some cs => if some (.int 0) ∈ xs then none else ok (strV cs)
      | none => refused
  | _ => none

/-- 意味: `CODE_POINTS_TO_STRING` が失敗しうること。NULL の要素が無く、コードポイントでない数があるとき。 -/
def codePointsToStringFails : List Value → Bool
  | [some (.arr xs)] => decide (none ∉ xs) && xs.any (fun | some (.int i) => (char? i).isNone | _ => true)
  | _ => true

/-! ### Bytes and texts -/

/-- 意味: UTF-8 として正しいバイトの並びの表す文字列。正しくなければ「なし」。 -/
def utf8Text (bs : List UInt8) : Option String := String.fromUTF8? ⟨bs.toArray⟩

def safeConvertValue : List Value → Option (Except Err Value)
  | [some (.bytes s)] => (utf8Text s).bind fun t => ok (some (.str t))
  | _ => none

/-- 意味: UTF-8 として正しくないバイトの並びでは、結果に U+FFFD が含まれること。 -/
def safeConvertFact : List Value → Datum → Bool
  | [some (.bytes s)], .str t => (utf8Text s).isSome || t.toList.contains '\uFFFD'
  | _, _ => true

def decodeValue (decode : List Char → Option (List UInt8)) : List Value → Option (Except Err Value)
  | [some (.str s)] => (decode s.toList).bind fun bs => ok (bytesV bs)
  | _ => none

/-! ### INSTR -/

section
variable {α : Type} [DecidableEq α]

/-- 意味: `INSTR` の値。`position` が正なら、その位置から後ろで始まる `occurrence` 番目、負なら、末尾から数えたその位置から前で始まるものを、末尾の側から数えた
`occurrence` 番目の位置。重なるものも数える。無ければ 0。 -/
def nthPosition (p s : List α) (position occurrence : Int) : Nat :=
  let all : List Nat := starts p s
  let found := if 0 < position then all.filter fun (i : Nat) => decide (position ≤ (i : Int) + 1)
    else all.reverse.filter fun (i : Nat) => decide ((i : Int) ≤ s.length + position)
  match found[(occurrence - 1).toNat]? with
  | some i => i + 1
  | none => 0

/-- An empty subvalue is left open: about it the reference and the published source differ. -/
def instrOn (s p : List α) (position occurrence : Int) : Option (Except Err Value) :=
  if position = 0 ∨ occurrence ≤ 0 then refused else if p = [] then none else int? (nthPosition p s position occurrence)
end

/-- The position and the occurrence, each 1 where it is left out. -/
def places : List Value → Option (Int × Int)
  | [] => some (1, 1)
  | [some (.int p)] => some (p, 1)
  | [some (.int p), some (.int o)] => some (p, o)
  | _ => none

/-- 意味: 位置と何番目かを受け取り、関数を適用したもの。どちらかを省いたときは 1。 -/
def instrValue : List Value → Option (Except Err Value)
  | some (.str s) :: some (.str p) :: vs => (places vs).bind fun (i, k) => instrOn s.toList p.toList i k
  | some (.bytes s) :: some (.bytes p) :: vs => (places vs).bind fun (i, k) => instrOn s p i k
  | _ => none

/-- The number of characters or bytes of the first argument. -/
def firstLength : List Value → Nat
  | some (.str s) :: _ => s.toList.length
  | some (.bytes s) :: _ => s.length
  | _ => 0

/-- 意味: 結果が 0 か、値の中の位置であること。末尾のすぐ後ろも含む。 -/
def isPosition (vs : List Value) : Datum → Bool
  | .int r => 0 ≤ r && r ≤ firstLength vs + 1
  | _ => true

/-- 意味: `INSTR` が失敗しうること。位置が 0 か、何番目かが 0 以下のとき。 -/
def instrFails : List Value → Bool
  | _ :: _ :: vs => (places vs).all fun (i, k) => i = 0 || k ≤ 0
  | _ => true

/-! ### LIKE

The published source translates a pattern into a regular expression of RE2, which refuses one that becomes too large (`like.cc`). The reference
says nothing of it. BigQuery was seen to refuse patterns of 100,000 characters and more, and to take every pattern tried of 1,000 and of 10,000
characters, also those that are largest as a regular expression. Up to `likeLimit` characters no such failure is permitted here; for a longer
pattern it is, and it is not certain. -/

/-- 意味: LIKE のパターンのうち、大きすぎるという理由では失敗しないとみなす長さの上限。文字の数。BYTES ではバイトの数。 -/
def likeLimit : Nat := 1000

/-- 意味: LIKE のパターンの長さが `likeLimit` 以下であること。NULL も当たる。 -/
def shortPattern : Value → Bool
  | some (.str p) => decide (p.toList.length ≤ likeLimit)
  | some (.bytes p) => decide (p.length ≤ likeLimit)
  | _ => true

/-- 意味: `値 LIKE パターン` の、パターンの長さを問わずに計算した結果。 -/
def likeResult : List Value → Except Err Value := strictN TextFn.likeOn

/-- The rule for an array without patterns comes before that for a NULL value. The reference says it of an empty array, and of `UNNEST` that a
NULL array gives no rows.

意味: `値 [NOT] LIKE ANY UNNEST(配列)` と `値 [NOT] LIKE ALL UNNEST(配列)` の、パターンの長さを問わずに計算した結果。配列が空か NULL なら、値が NULL でも、`ANY` では FALSE、
`ALL` では TRUE。 -/
def likeArrayResult (decisive negated : Bool) : List Value → Except Err Value
  | [_, none] | [_, some (.arr [])] => .ok (some (.bool (!decisive)))
  | [v, some (.arr (p :: ps))] => TextFn.likeManyOn decisive negated (v :: p :: ps)
  | _ => .error .typeMismatch

/-- 意味: 引数のうちの、LIKE のパターン。最初の引数が NULL なら、パターンは使わないので、空の並び。 -/
def likePatterns : List Value → List Value
  | [some _, some (.arr ps)] => ps
  | some _ :: ps => ps
  | _ => []

/-- 意味: LIKE の仲間の値。パターンが正しくなければエラー。どのパターンも長くなければ、`r` の計算した結果。長いパターンがあれば、定めない。 -/
def likeValue (r : List Value → Except Err Value) (vs : List Value) : Option (Except Err Value) :=
  match r vs with
  | .ok v => if (likePatterns vs).all shortPattern then ok v else none
  | .error _ => refused

/-- 意味: LIKE の仲間が失敗しうること。パターンが正しくないか、長いパターンがあるとき。 -/
def likeFails (r : List Value → Except Err Value) (vs : List Value) : Bool :=
  match r vs with
  | .ok _ => !(likePatterns vs).all shortPattern
  | .error _ => true

/-- 題名: 正しく書かれた、長くないパターンとの LIKE は失敗しない -/
theorem like_succeeds {r : List Value → Except Err Value} {vs : List Value} {v : Value} (h : r vs = .ok v)
    (hs : (likePatterns vs).all shortPattern = true) : likeFails r vs = false := by
  simp [likeFails, h, hs]

/-- 意味: 長いパターンでも、失敗せずに TRUE か FALSE を返したなら、`r` の計算した結果と同じであること。 -/
def likeFact (r : List Value → Except Err Value) (vs : List Value) (d : Datum) : Bool :=
  match r vs with
  | .ok (some (.bool b)) => decide (d = .bool b)
  | _ => true

def likeSample (r : List Value → Except Err Value) (vs : List Value) : Datum :=
  match r vs with
  | .ok (some (.bool b)) => .bool b
  | _ => .bool false

theorem likeSample_ok (r : List Value → Except Err Value) (vs : List Value) :
    (likeSample r vs).HasType .bool ∧ likeFact r vs (likeSample r vs) = true := by
  unfold likeSample likeFact
  split <;> simp [Datum.HasType]

/-! ### FORMAT -/

/-- 意味: `FORMAT` の値。書式が NULL なら NULL。ほかは、読める書式で、どの指定子の書く文字列も定めていて、結果が `maxTextBytes` バイトを超えないと分かるとき。 -/
def formatValue : List Value → Option (Except Err Value)
  | none :: _ => ok none
  | some (.str f) :: vs => match Format.pieces? f.toList.length f.toList with
    | some ps =>
      if Format.accepts ps vs && Format.room ps vs ≤ maxTextBytes then (Format.text? ps vs).bind fun t => ok (strV t) else none
    | none => none
  | _ => none

/-- The published source refuses a result of more than 1 MB; the reference does not say so.

意味: `FORMAT` が失敗しうること。書式が読めて、引数の数と種類が合い、結果が `maxTextBytes` バイトを超えないと分かれば、失敗しない。 -/
def formatFails : List Value → Bool
  | none :: _ => false
  | some (.str f) :: vs => match Format.pieces? f.toList.length f.toList with
    | some ps => !Format.accepts ps vs || decide (maxTextBytes < Format.room ps vs)
    | none => true
  | _ => true

/-! ### Regular expressions -/

/-- The characters RE2 sees: those of a STRING, and for BYTES the characters with the numbers of the bytes. -/
def chars? : Value → Option (List Char)
  | some (.str s) => some s.toList
  | some (.bytes s) => some (s.map fun b => Char.ofNat b.toNat)
  | _ => none

/-- The value of the type of the first argument with these characters. -/
def fromChars (bytes : Bool) (s : List Char) : Value := if bytes then bytesV (s.map fun c => UInt8.ofNat c.toNat) else strV s

/-- The text and the pattern of a call, if the pattern is read. -/
def regexpCall : List Value → Option (List Char × Regexp × Nat)
  | v :: p :: _ => match chars? v, (chars? p).bind Regexp.parse? with
    | some s, some (r, n) => some (s, r, n)
    | _, _ => none
  | _ => none

/-- 意味: `REGEXP_CONTAINS` の値。一致があるか。 -/
def regexpContainsValue (vs : List Value) : Option (Except Err Value) :=
  (regexpCall vs).bind fun (s, r, _) => if r.simple then ok (some (.bool (r.firstMatch 0 s).isSome)) else none

/-- 意味: `regexpCall` が読めるパターンでは失敗しない。 -/
def regexpFails (vs : List Value) : Bool := (regexpCall vs).isNone

/-- The match a call of `REGEXP_EXTRACT` or `REGEXP_INSTR` is about; the inner `none` says that there is none. Left open: an empty match
where a later one is asked for, a position behind the end of a text that is not ASCII, and a pattern with `^` where the search does not
begin at the beginning of the text. -/
def nthMatch (r : Regexp) (s : List Char) (position occurrence : Int) : Option (Option Regexp.Match) :=
  if !r.simple || position ≤ 0 || occurrence ≤ 0 || (r.usesStart && position ≠ 1) then none
  else if s.length < position then if position ≠ 1 ∧ isAscii s then some none else if position = 1 ∧ occurrence = 1 then some (r.firstMatch 0 s) else none
  else
    let from_ := (position - 1).toNat
    if occurrence = 1 then some (r.firstMatch from_ (s.drop from_))
    else (r.allMatches (s.length + 1) from_ (s.drop from_)).map fun ms => ms[(occurrence - 1).toNat]?

/-- The part of a match such a function speaks about: the only group, or the whole. -/
def spanOf (groups : Nat) (m : Regexp.Match) : Option (Nat × Nat) := m.span (min groups 1)

/-- 意味: `REGEXP_EXTRACT` の値。一致か、括弧が 1 つあればその合ったところ。一致が無いときと、括弧が使われなかったときは NULL。 -/
def regexpExtractValue (vs : List Value) : Option (Except Err Value) :=
  (regexpCall vs).bind fun (s, r, n) => if 1 < n then none else
    (places (vs.drop 2)).bind fun (p, k) =>
      if p ≤ 0 ∨ k ≤ 0 then refused
      -- the page gives NULL for a position beyond the text, the source (regexp.cc) starts at 1 in an empty text: left open
      else if s.isEmpty ∧ p = 1 ∧ 2 < vs.length then none
      else (nthMatch r s p k).bind fun
        | none => ok none
        | some m => ok ((spanOf n m).bind fun (a, b) => fromChars (isBytes vs) (Regexp.between s a b))

/-- 意味: `REGEXP_EXTRACT` が失敗しうること。パターンが読めて、番号の付く括弧が 1 つまでで、位置と何番目かが正なら、失敗しない。 -/
def regexpExtractFails (vs : List Value) : Bool :=
  match regexpCall vs, places (vs.drop 2) with
  | some (_, _, n), some (p, k) => 1 < n || p ≤ 0 || k ≤ 0
  | _, _ => true

/-- 意味: 結果が、最初の引数の中に続いたまま現れること。 -/
def isPartOfFirst : List Value → Datum → Bool
  | some (.str s) :: _, .str r => isPart r.toList s.toList
  | some (.bytes s) :: _, .bytes r => isPart r s
  | _, _ => true

/-- 意味: `REGEXP_EXTRACT_ALL` の値。左から重ならないように見つけた一致か、括弧が 1 つあればその合ったところを並べた配列。空の一致があるものについては定めない。 -/
def regexpExtractAllValue (vs : List Value) : Option (Except Err Value) :=
  (regexpCall vs).bind fun (s, r, n) => if 1 < n || !r.simple then none else
    (r.allMatches (s.length + 1) 0 s).bind fun ms => (ms.mapM (spanOf n)).bind fun spans =>
      ok (some (.arr (spans.map fun (a, b) => fromChars (isBytes vs) (Regexp.between s a b))))

def regexpExtractAllFails (vs : List Value) : Bool :=
  match regexpCall vs with
  | some (_, _, n) => decide (1 < n)
  | none => true

/-- 意味: 結果のどの要素も、最初の引数の中に続いたまま現れること。 -/
def arePartsOfFirst (vs : List Value) : Datum → Bool
  | .arr xs => xs.all fun | some d => isPartOfFirst vs d | none => true
  | _ => true

/-- The three numbers of `REGEXP_INSTR`: position, occurrence, and whether the end is asked for. -/
def instrPlaces : List Value → Option (Int × Int × Int)
  | [some (.int p), some (.int o), some (.int e)] => some (p, o, e)
  | vs => (places vs).map fun (p, o) => (p, o, 0)

/-- 意味: `REGEXP_INSTR` の値。一致か、括弧が 1 つあればその合ったところの、始まりの位置。最後の引数が 1 なら、終わりのすぐ後ろの位置。一致が無ければ 0。空の一致と、
使われなかった括弧については定めない。 -/
def regexpInstrValue (vs : List Value) : Option (Except Err Value) :=
  (regexpCall vs).bind fun (s, r, n) => if 1 < n then none else
    (instrPlaces (vs.drop 2)).bind fun (p, k, e) =>
      if p ≤ 0 ∨ k ≤ 0 ∨ (e ≠ 0 ∧ e ≠ 1) then refused else (nthMatch r s p k).bind fun
        | none => int? 0
        | some m => if m.start = m.stop then none else
            (spanOf n m).bind fun (a, b) => int? ((if e = 0 then a else b) + 1 : Nat)

def regexpInstrFails (vs : List Value) : Bool :=
  match regexpCall vs, instrPlaces (vs.drop 2) with
  | some (_, _, n), some (p, k, e) => 1 < n || p ≤ 0 || k ≤ 0 || (e ≠ 0 && e ≠ 1)
  | _, _ => true

/-- 意味: 置き換えの文字列の部品。そのままの文字か、括弧の番号（`\0` は一致の全体）。`\` の後に数字か `\` が無ければ「なし」。 -/
def replacement? : Bool → List Char → Option (List (Char ⊕ Nat))
  | false, [] => some []
  | true, [] => none
  | false, c :: s => if c = '\\' then replacement? true s else (replacement? false s).map (.inl c :: ·)
  | true, c :: s =>
    if c = '\\' then (replacement? false s).map (.inl c :: ·)
    else if Format.isDigit c then (replacement? false s).map (.inr (c.toNat - 48) :: ·) else none

/-- The text put in for a match; none if it names a group that was not used. -/
def rewrite (s : List Char) (m : Regexp.Match) : List (Char ⊕ Nat) → Option (List Char)
  | [] => some []
  | .inl c :: ps => (rewrite s m ps).map (c :: ·)
  | .inr k :: ps => match m.span k, rewrite s m ps with
    | some (a, b), some t => some (Regexp.between s a b ++ t)
    | _, _ => none

/-- The text from `pos` on, with the matches replaced. -/
def replaceMatches (s : List Char) (ps : List (Char ⊕ Nat)) (pos : Nat) : List Regexp.Match → Option (List Char)
  | [] => some (s.drop pos)
  | m :: ms => match rewrite s m ps, replaceMatches s ps m.stop ms with
    | some a, some b => some (Regexp.between s pos m.start ++ a ++ b)
    | _, _ => none

/-- 意味: `REGEXP_REPLACE` が失敗しうること。パターンも置き換えの文字列も読めて、指す括弧がパターンにあれば、失敗しない。 -/
def regexpReplaceFails (vs : List Value) : Bool :=
  match regexpCall vs, vs with
  | some (_, _, n), [_, _, w] => match (chars? w).bind (replacement? false) with
    | some ps => ps.any fun | .inl _ => false | .inr k => n < k
    | none => true
  | _, _ => true

/-- 意味: `REGEXP_REPLACE` の値。左から重ならないように見つけた一致を、すべて置き換えたもの。空の一致があるものと、使われなかった括弧を指すものについては定めない。 -/
def regexpReplaceValue (vs : List Value) : Option (Except Err Value) :=
  if regexpReplaceFails vs then none else (regexpCall vs).bind fun (s, r, _) => if !r.simple then none else match vs with
    | [_, _, w] => (chars? w).bind fun w => (replacement? false w).bind fun ps =>
        (r.allMatches (s.length + 1) 0 s).bind fun ms => (replaceMatches s ps 0 ms).bind fun t => ok (fromChars (isBytes vs) t)
    | _ => none

/-! ### The functions -/

/-- The types a value can have that `FORMAT` is given here. -/
def formatTypes : List SqlType := [.bool, .int64, .numeric, .float64, .string, .date, .timestamp]

def formatForms : List (List SqlType) :=
  let more := fun (l : List (List SqlType)) => formatTypes.flatMap fun t => l.map (t :: ·)
  ([[]] ++ more [[]] ++ more (more [[]]) ++ more (more (more [[]]))).map (.string :: ·)

/-- 意味: `FORMAT` の引数の型。書式の STRING と、その後ろに `formatTypes` の型の値をいくつでも。 -/
def formatSig : List SqlType → Option SqlType
  | .string :: ts => if ∀ t ∈ ts, t ∈ formatTypes then some .string else none
  | _ => none

/-- 意味: LIKE の仲間について、値のほかに分かっていること。`r` は、パターンの長さを問わずに計算した結果。`strict` は、引数の 1 つでも NULL なら結果も NULL であること。 -/
def likeEntry (text : String) (forms : List (List SqlType)) (strict : Bool) (r : List Value → Except Err Value) : Entry :=
  { Entry.ofForms text forms fun _ => .bool with
    strict := strict, nonNull := strict, fails := likeFails r, fact := likeFact r, sample := likeSample r }

def likeOneForms : List (List SqlType) := [[.string, .string], [.bytes, .bytes]]
def likeManyForms : List (List SqlType) := [2, 3, 4].flatMap fun n => [List.replicate n .string, List.replicate n .bytes]
def likeArrayForms : List (List SqlType) := [[.string, .array .string], [.bytes, .array .bytes]]

/-- 意味: パターンをいくつか並べた LIKE について、値のほかに分かっていること。 -/
def likeMany (text : String) (decisive negated : Bool) : Entry :=
  { likeEntry text likeManyForms false (TextFn.likeManyOn decisive negated) with sig := TextFn.likeManySig }


/-- What is known besides the values.

意味: 関数それぞれの、SQL での名前、引数と結果の型、値のほかに分かっていること。 -/
def base : TextFact → Entry
  | .upper => { Entry.ofForms "UPPER" [[.string], [.bytes]] same with strict := true, nonNull := true, total := true }
  | .lower => { Entry.ofForms "LOWER" [[.string], [.bytes]] same with strict := true, nonNull := true, total := true }
  | .initcap => { Entry.ofForms "INITCAP" [[.string], [.string, .string]] fun _ => .string with strict := true, nonNull := true, total := true }
  | .normalize f => { Entry.ofForms (name "NORMALIZE" f) [[.string]] fun _ => .string with strict := true, nonNull := true, total := true }
  | .normalizeAndCasefold f => { Entry.ofForms (name "NORMALIZE_AND_CASEFOLD" f) [[.string]] fun _ => .string with strict := true, nonNull := true, total := true }
  | .soundex => { Entry.ofForms "SOUNDEX" [[.string]] fun _ => .string with strict := true, nonNull := true, total := true }
  | .ascii => { Entry.ofForms "ASCII" [[.string], [.bytes]] fun _ => .int64 with strict := true, nonNull := true, fails := fun vs => (asciiValue vs).isNone }
  | .chr => { Entry.ofForms "CHR" [[.int64]] fun _ => .string with strict := true, nonNull := true, fails := chrFails }
  | .codePointsToString => { Entry.ofForms "CODE_POINTS_TO_STRING" [[.array .int64]] fun _ => .string with
      strict := true, nonNull := false, fails := codePointsToStringFails }
  | .instr => { Entry.ofForms "INSTR" ([.string, .bytes].flatMap fun t => [[t, t], [t, t, .int64], [t, t, .int64, .int64]]) fun _ => .int64 with
      strict := true, nonNull := true, fails := instrFails, fact := isPosition }
  | .safeConvertBytesToString => { Entry.ofForms "SAFE_CONVERT_BYTES_TO_STRING" [[.bytes]] fun _ => .string with
      strict := true, nonNull := true, total := true, fact := safeConvertFact, sample := fun _ => .str "\uFFFD" }
  | .fromBase64 => { Entry.ofForms "FROM_BASE64" [[.string]] fun _ => .bytes with strict := true, nonNull := true, fails := Entry.outside (decodeValue Txt.fromBase64) }
  | .fromBase32 => { Entry.ofForms "FROM_BASE32" [[.string]] fun _ => .bytes with strict := true, nonNull := true, fails := Entry.outside (decodeValue Txt.fromBase32) }
  | .format => { text := "FORMAT", sig := formatSig, forms := formatForms, ret := fun _ => .string, strict := false, nonNull := true, fails := formatFails }
  | .like => likeEntry "LIKE" likeOneForms true likeResult
  | .likeAny => likeMany "LIKE ANY" true false
  | .likeAll => likeMany "LIKE ALL" false false
  | .notLikeAny => likeMany "NOT LIKE ANY" true true
  | .notLikeAll => likeMany "NOT LIKE ALL" false true
  | .likeAnyArray => likeEntry "LIKE ANY UNNEST" likeArrayForms false (likeArrayResult true false)
  | .likeAllArray => likeEntry "LIKE ALL UNNEST" likeArrayForms false (likeArrayResult false false)
  | .notLikeAnyArray => likeEntry "NOT LIKE ANY UNNEST" likeArrayForms false (likeArrayResult true true)
  | .notLikeAllArray => likeEntry "NOT LIKE ALL UNNEST" likeArrayForms false (likeArrayResult false true)
  | .regexpContains => { Entry.ofForms "REGEXP_CONTAINS" [[.string, .string], [.bytes, .bytes]] fun _ => .bool with strict := true, nonNull := true, fails := regexpFails }
  | .regexpExtract => { Entry.ofForms "REGEXP_EXTRACT" ([.string, .bytes].flatMap fun t => [[t, t], [t, t, .int64], [t, t, .int64, .int64]]) same with
      strict := true, nonNull := false, fails := regexpExtractFails, fact := isPartOfFirst }
  | .regexpExtractAll => { Entry.ofForms "REGEXP_EXTRACT_ALL" [[.string, .string], [.bytes, .bytes]] fun b => .array (same b) with
      strict := true, nonNull := true, fails := regexpExtractAllFails, fact := arePartsOfFirst }
  | .regexpInstr => { Entry.ofForms "REGEXP_INSTR" ([.string, .bytes].flatMap fun t =>
        [[t, t], [t, t, .int64], [t, t, .int64, .int64], [t, t, .int64, .int64, .int64]]) fun _ => .int64 with
      strict := true, nonNull := true, fails := regexpInstrFails, fact := isPosition }
  | .regexpReplace => { Entry.ofForms "REGEXP_REPLACE" [[.string, .string, .string], [.bytes, .bytes, .bytes]] same with strict := true, nonNull := true, fails := regexpReplaceFails }
where
  name (s : String) : NormalForm → String
    | .nfc => s
    | .nfkc => s ++ " (NFKC)"
    | .nfd => s ++ " (NFD)"
    | .nfkd => s ++ " (NFKD)"

/-- 意味: 関数それぞれの、値を定めている引数での値。 -/
def value : TextFact → List Value → Option (Except Err Value)
  | .upper => caseValue Char.toUpper upperByte
  | .lower => caseValue Char.toLower lowerByte
  | .initcap => initcapValue
  | .normalize _ => normalizeValue
  | .normalizeAndCasefold _ => caseValue Char.toLower lowerByte
  | .soundex => soundexValue
  | .ascii => asciiValue
  | .chr => chrValue
  | .codePointsToString => codePointsToStringValue
  | .instr => instrValue
  | .safeConvertBytesToString => safeConvertValue
  | .fromBase64 => decodeValue Txt.fromBase64
  | .fromBase32 => decodeValue Txt.fromBase32
  | .format => formatValue
  | .like => likeValue likeResult
  | .likeAny => likeValue (TextFn.likeManyOn true false)
  | .likeAll => likeValue (TextFn.likeManyOn false false)
  | .notLikeAny => likeValue (TextFn.likeManyOn true true)
  | .notLikeAll => likeValue (TextFn.likeManyOn false true)
  | .likeAnyArray => likeValue (likeArrayResult true false)
  | .likeAllArray => likeValue (likeArrayResult false false)
  | .notLikeAnyArray => likeValue (likeArrayResult true true)
  | .notLikeAllArray => likeValue (likeArrayResult false true)
  | .regexpContains => regexpContainsValue
  | .regexpExtract => regexpExtractValue
  | .regexpExtractAll => regexpExtractAllValue
  | .regexpInstr => regexpInstrValue
  | .regexpReplace => regexpReplaceValue

def entry (f : TextFact) : Entry := (base f).valued (value f)

theorem isPart_nil {α : Type} [DecidableEq α] (s : List α) : isPart [] s = true := by
  have : 0 ∈ starts [] s := Txt.starts_iff.2 ⟨Nat.zero_le _, by simp⟩
  unfold isPart; cases h : starts [] s with
  | nil => rw [h] at this; cases this
  | cons => rfl

theorem isPosition_zero (vs : List Value) : isPosition vs (.int 0) = true := by
  simp only [isPosition, Bool.and_eq_true, decide_eq_true_eq]; omega

theorem isPartOfFirst_empty (vs : List Value) : isPartOfFirst vs (same (isBytes vs)).someValue = true := by
  match vs with
  | [] | none :: _ => rfl
  | some d :: _ => cases d <;> first | rfl | exact isPart_nil (α := Char) _ | exact isPart_nil (α := UInt8) _

theorem formatForms_all : ∀ {ts : List SqlType} {u : SqlType}, ts.length ≤ 4 → formatSig ts = some u → ts ∈ formatForms := by
  intro ts u hl h
  unfold formatSig at h; split at h
  · rename_i ts
    simp only [Option.ite_none_right_eq_some] at h
    have ht := h.1
    simp only [formatForms, List.mem_map, List.cons.injEq, true_and, exists_eq_right, List.mem_append, List.mem_flatMap, List.mem_singleton,
      exists_eq_left]
    match ts, hl with
    | [], _ => simp
    | [a], _ => simp [ht a (by simp)]
    | [a, b], _ => simp [ht a (by simp), ht b (by simp)]
    | [a, b, c], _ => simp [ht a (by simp), ht b (by simp), ht c (by simp)]
  · cases h

theorem likeManyForms_all {ts : List SqlType} {u : SqlType} (hl : ts.length ≤ 4) (h : TextFn.likeManySig ts = some u) : ts ∈ likeManyForms := by
  simp only [TextFn.likeManySig, Option.ite_none_right_eq_some] at h
  have key : ∀ t, (∀ x ∈ ts, x = t) → ts = List.replicate ts.length t := fun t h => List.eq_replicate_iff.2 ⟨rfl, h⟩
  have hn : ts.length = 2 ∨ ts.length = 3 ∨ ts.length = 4 := by omega
  rcases h.1.2 with h | h <;> (have e := key _ h; rcases hn with hn | hn | hn <;> rw [hn] at e <;> rw [e] <;> simp [likeManyForms])

/-- **What is said about these functions is possible**: for typed arguments there always is a result of the kind described. -/
theorem entry_ok (f : TextFact) : f.entry.Ok := by
  cases f
  case format => exact {
    forms := fun {_ _ hl} h _ => formatForms_all hl h
    ret := fun {ts u vs} h _ _ => by
      change formatSig ts = some u at h
      unfold formatSig at h; split at h
      · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h; exact h.2
      · cases h
    known := fun _ _ h => (Entry.keeps_iff (Option.filter_eq_some_iff.1 h).2).1
    knownError := fun h => (Entry.keeps_iff (Option.filter_eq_some_iff.1 h).2).1.error
    settled := fun h => (Entry.keeps_iff (Option.filter_eq_some_iff.1 h).2).2 _ rfl
    sample := fun _ _ _ _ => ⟨trivial, rfl⟩ }
  case regexpExtract => exact Entry.valued_ok same rfl (fun _ => rfl) (.inl rfl) fun vs => ⟨SqlType.someValue_hasType _, isPartOfFirst_empty vs⟩
  case instr | regexpInstr =>
    exact Entry.valued_ok (fun _ => .int64) rfl (fun _ => rfl) (.inl rfl) fun vs => ⟨SqlType.someValue_hasType .int64, isPosition_zero vs⟩
  case safeConvertBytesToString =>
    refine Entry.valued_ok (fun _ => .string) rfl (fun _ => rfl) (.inl rfl) fun vs => ⟨trivial, ?_⟩
    change safeConvertFact vs (.str "\uFFFD") = true
    unfold safeConvertFact; split
    · rename_i h; cases h; rw [Bool.or_eq_true]; exact .inr (by decide)
    · rfl
  case upper | lower | regexpReplace => exact Entry.valued_ok same rfl (fun _ => rfl) (.inl rfl) fun vs => ⟨SqlType.someValue_hasType _, rfl⟩
  case regexpExtractAll =>
    exact Entry.valued_ok (fun b => .array (same b)) rfl (fun _ => rfl) (.inl rfl) fun vs =>
      ⟨SqlType.someValue_hasType (.array (same (isBytes vs))), rfl⟩
  case ascii =>
    exact Entry.valued_ok (fun _ => .int64) rfl (fun _ => rfl) (.inl rfl) fun vs => ⟨SqlType.someValue_hasType .int64, rfl⟩
  case fromBase64 | fromBase32 =>
    exact Entry.valued_ok (fun _ => .bytes) rfl (fun _ => rfl) (.inl rfl) fun vs => ⟨SqlType.someValue_hasType .bytes, rfl⟩
  case like => exact Entry.valued_ok (fun _ => .bool) rfl (fun _ => rfl) (.inr rfl) (likeSample_ok _)
  case likeAnyArray | likeAllArray | notLikeAnyArray | notLikeAllArray =>
    exact Entry.valued_ok (fun _ => .bool) rfl (fun _ => rfl) (.inr rfl) (likeSample_ok _)
  case likeAny | likeAll | notLikeAny | notLikeAll => exact {
    forms := fun {_ _ hl} h _ => likeManyForms_all hl h
    ret := fun {ts u vs} h _ _ => by
      change TextFn.likeManySig ts = some u at h
      simp only [TextFn.likeManySig, Option.ite_none_right_eq_some, Option.some.injEq] at h
      exact h.2
    known := fun _ _ h => (Entry.keeps_iff (Option.filter_eq_some_iff.1 h).2).1
    knownError := fun h => (Entry.keeps_iff (Option.filter_eq_some_iff.1 h).2).1.error
    settled := fun h => (Entry.keeps_iff (Option.filter_eq_some_iff.1 h).2).2 _ rfl
    sample := fun _ _ _ _ => likeSample_ok _ _ }
  case regexpContains => exact Entry.valued_ok (fun _ => .bool) rfl (fun _ => rfl) (.inl rfl) fun vs => ⟨SqlType.someValue_hasType .bool, rfl⟩
  all_goals exact Entry.valued_ok (fun _ => .string) rfl (fun _ => rfl) (.inl rfl) fun vs => ⟨SqlType.someValue_hasType .string, rfl⟩

def modes : List NormalForm := [.nfc, .nfkc, .nfd, .nfkd]

theorem mem_modes (m : NormalForm) : m ∈ modes := by cases m <;> decide

end TextFact

instance : Partly TextFact where
  entry := TextFact.entry
  -- the letters are those of the Unicode Character Database, the patterns those of RE2; only `FORMAT` can write an approximate value
  rests
    | .format => .when (Datum.anyHolds (·.isApprox)) [.engine] ++ .when (Datum.anyHolds (·.isTimestamp)) [.defaultZone]
    | _ => []
  code
    | .normalize f => [100, f.ctorIdx]
    | .normalizeAndCasefold f => [101, f.ctorIdx]
    | f => [f.ctorIdx]
  ctor
    | .upper => .mk "upper" []
    | .lower => .mk "lower" []
    | .initcap => .mk "initcap" []
    | .normalize f => .mk "normalize" [form f]
    | .normalizeAndCasefold f => .mk "normalizeAndCasefold" [form f]
    | .soundex => .mk "soundex" []
    | .ascii => .mk "ascii" []
    | .chr => .mk "chr" []
    | .codePointsToString => .mk "codePointsToString" []
    | .instr => .mk "instr" []
    | .safeConvertBytesToString => .mk "safeConvertBytesToString" []
    | .fromBase64 => .mk "fromBase64" []
    | .fromBase32 => .mk "fromBase32" []
    | .format => .mk "format" []
    | .like => .mk "like" []
    | .likeAny => .mk "likeAny" []
    | .likeAll => .mk "likeAll" []
    | .notLikeAny => .mk "notLikeAny" []
    | .notLikeAll => .mk "notLikeAll" []
    | .likeAnyArray => .mk "likeAnyArray" []
    | .likeAllArray => .mk "likeAllArray" []
    | .notLikeAnyArray => .mk "notLikeAnyArray" []
    | .notLikeAllArray => .mk "notLikeAllArray" []
    | .regexpContains => .mk "regexpContains" []
    | .regexpExtract => .mk "regexpExtract" []
    | .regexpExtractAll => .mk "regexpExtractAll" []
    | .regexpInstr => .mk "regexpInstr" []
    | .regexpReplace => .mk "regexpReplace" []
  all := [.upper, .lower, .initcap, .soundex, .ascii, .chr, .codePointsToString, .instr, .safeConvertBytesToString, .fromBase64, .fromBase32,
    .format, .like, .likeAny, .likeAll, .notLikeAny, .notLikeAll, .likeAnyArray, .likeAllArray, .notLikeAnyArray, .notLikeAllArray, .regexpContains,
    .regexpExtract, .regexpExtractAll, .regexpInstr, .regexpReplace] ++ TextFact.modes.map .normalize ++ TextFact.modes.map .normalizeAndCasefold
  code_inj {f g} h := by
    cases f <;> cases g <;> first
      | rfl
      | (rename_i a b; cases a <;> cases b <;> first | rfl | (revert h; decide))
      | (rename_i a; cases a <;> (revert h; decide))
      | (revert h; decide)
  ok := TextFact.entry_ok
where
  form : NormalForm → Ctor
    | .nfc => .mk "nfc" []
    | .nfkc => .mk "nfkc" []
    | .nfd => .mk "nfd" []
    | .nfkd => .mk "nfkd" []

end Flowtract.GoogleSql.Core
