import Flowtract.GoogleSql.Core.Scalar
import Flowtract.GoogleSql.Core.Lib.Text.Rule

/-!
# Flowtract.GoogleSql.Core.Builtin.Text.Format — the format strings of FORMAT that Flowtract reads

Page "String functions" of the reference, section `FORMAT`. A format string is read if it has only the specifiers of that section,
with a width and a precision of at most three digits, or `*`. For the texts it gives, see `Piece.text?`: integers,
strings and dates are written here; numbers with a fractional part, a width or precision from `*` and `%p` are not.
-/

namespace Flowtract.GoogleSql.Core

namespace Format

/-- 意味: 書式文字列の部品。そのままの文字か、幅か精度として引数を 1 つ受け取る `*` か、指定子（フラグ、最小の幅、精度、種類）。`*` は、それを
書いた指定子の前に置く。

例: `%*d` は、`*` と、幅の書かれていない `%d` の 2 つの部品。 -/
inductive Piece where
  | char (c : Char)
  | star
  | spec (flags : List Char) (width precision : Option Nat) (kind : Char)
  deriving DecidableEq, Repr

def isDigit (c : Char) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57

/-- A number of up to three digits, or none at all. -/
def number? (s : List Char) : Option (Option Nat) :=
  if s = [] then some none else if s.length ≤ 3 then some (some (s.foldl (fun n c => 10 * n + (c.toNat - 48)) 0)) else none

/-- A specifier, from after its `%`: a piece for each `*`, in the order of the arguments (width, precision), and the specifier. -/
def spec? (s : List Char) : Option (List Piece × List Char) :=
  let flags := s.takeWhile ("-+ #0'".toList.contains ·)
  let s := s.drop flags.length
  let (wide, width, s) : List Piece × List Char × List Char := match s with
    | '*' :: s => ([Piece.star], [], s)
    | s => ([], s.takeWhile isDigit, s.dropWhile isDigit)
  let (exact, precision, s) : List Piece × Option (List Char) × List Char := match s with
    | '.' :: '*' :: s => ([Piece.star], none, s)
    | '.' :: s => ([], some (s.takeWhile isDigit), s.dropWhile isDigit)
    | s => ([], none, s)
  -- a point without digits is not read
  let digits : Option (Option Nat) := match precision with
    | none => some none
    | some p => (number? p).bind (·.map some)
  match s, number? width, digits with
  | c :: s, some w, some p => if "dioxXfFeEgGstTpP".toList.contains c then some (wide ++ exact ++ [Piece.spec flags w p c], s) else none
  | _, _, _ => none

/-- 意味: 書式文字列を部品に分けたもの。読めない指定子があれば「なし」で、その書式が正しいかどうかについては何も言わない。最初の数は、手順の数の限り。 -/
def pieces? : Nat → List Char → Option (List Piece)
  | _, [] => some []
  | 0, _ => none
  | n + 1, '%' :: '%' :: s => (pieces? n s).map (.char '%' :: ·)
  | n + 1, '%' :: s => match spec? s with
    | some (p, s) => (pieces? n s).map (p ++ ·)
    | none => none
  | n + 1, c :: s => (pieces? n s).map (.char c :: ·)

/-- Whether a value fits the kind of a specifier. NULL fits only `%t` and `%T`: elsewhere the result is NULL if the type of the
argument is right, which the value does not show; `acceptsTyped` is given the type. Octal and hexadecimal numbers must not be negative. -/
def fits (kind : Char) : Value → Bool
  | none => kind = 't' || kind = 'T'
  | some d => kind = 't' || kind = 'T' || match d with
    | .int i => kind = 'd' || kind = 'i' || ("oxX".toList.contains kind && 0 ≤ i)
    | .float _ | .numeric _ | .bignumeric _ => "fFeEgG".toList.contains kind
    | .str _ => kind = 's'
    | .json _ => kind = 'p' || kind = 'P'
    | _ => false

/-- 意味: `*` に渡しても失敗しないと言える値。0 から 999 までの整数。 -/
def starFits : Value → Bool
  | some (.int i) => decide (0 ≤ i ∧ i ≤ 999)
  | _ => false

/-- 意味: 種類 `kind` の指定子が、型 `t` の引数を受け取ること。負の数を断る指定子も、INT64 を受け取るものに数える。 -/
def takes (kind : Char) (t : SqlType) : Bool :=
  kind = 't' || kind = 'T' || match t with
    | .int64 => "dioxX".toList.contains kind
    | .float64 | .numeric | .bignumeric => "fFeEgG".toList.contains kind
    | .string => kind = 's'
    | .json => kind = 'p' || kind = 'P'
    | _ => false

/-- 意味: 書式の指定子と引数が、数も種類も合うこと。NULL は、その型（`ts`）が指定子に合えばよい。このとき `FORMAT` は失敗しない。 -/
def acceptsTyped : List Piece → List SqlType → List Value → Bool
  | [], [], [] => true
  | .char _ :: ps, ts, vs => acceptsTyped ps ts vs
  | .star :: ps, t :: ts, v :: vs => (starFits v || (v.isNone && t = .int64)) && acceptsTyped ps ts vs
  | .spec _ _ _ k :: ps, t :: ts, v :: vs => (fits k v || (v.isNone && takes k t)) && acceptsTyped ps ts vs
  | _, _, _ => false

/-- 意味: NULL の引数が、`%t` と `%T` のほかの指定子に当たること。書式と引数が合っていれば、このとき `FORMAT` の結果は NULL。 -/
def meetsNull : List Piece → List Value → Bool
  | .char _ :: ps, vs => meetsNull ps vs
  | .star :: ps, v :: vs => v.isNone || meetsNull ps vs
  | .spec _ _ _ k :: ps, v :: vs => (v.isNone && !(k = 't' || k = 'T')) || meetsNull ps vs
  | _, _ => false

/-- 意味: 書式の指定子と引数が、数も種類も合うこと。このとき `FORMAT` は、結果が大きすぎるほかには失敗しない。 -/
def accepts : List Piece → List Value → Bool
  | [], vs => vs.isEmpty
  | .char _ :: ps, vs => accepts ps vs
  | .star :: ps, v :: vs => starFits v && accepts ps vs
  | .star :: _, [] => false
  | .spec _ _ _ k :: ps, v :: vs => fits k v && accepts ps vs
  | .spec .. :: _, [] => false

mutual
/-- A number of bytes a value does not exceed when it is written, without its width and precision. A character or byte of a STRING, a
BYTES or the text of a JSON is written with at most 10 bytes (`%T` can write `\U0010ffff`), and a value of another type without parts
with at most 1000; the longest is `%f` for a FLOAT64. An array and a STRUCT are written as their parts with `, ` between them, in
brackets, and a STRUCT without the names of its fields (section "%t and %T behavior" of the page). For a GEOGRAPHY no bound is known here.

意味: `FORMAT` が値を書いたものの超えることのないバイトの数。大きめに見積もったもの。配列と STRUCT では、要素や欄の分の和。GEOGRAPHY があれば、`maxTextBytes`
を超える数。 -/
def written : Datum → Nat
  | .str s => 1000 + 10 * s.toList.length
  | .bytes s => 1000 + 10 * s.length
  | .json s => 1000 + 10 * s.toList.length
  | .geography _ => 1000 + maxTextBytes
  | .arr xs => 1000 + writtenAll xs
  | .struct xs => 1000 + writtenAll xs
  | _ => 1000
def written? : Option Datum → Nat
  | none => 1000
  | some d => written d
def writtenAll : List (Option Datum) → Nat
  | [] => 0
  | x :: xs => 2 + written? x + writtenAll xs
end

/-- A number of bytes neither the format string nor the result exceeds; the source limits both. For `written?` see there; for `%P`, which
writes a JSON on several lines, indented by the depth, no bound is known here: it counts as too long.

意味: `FORMAT` の書式文字列も結果も超えることのないバイトの数。大きめに見積もったもの。GEOGRAPHY か、NULL でない値の `%P` があれば、`maxTextBytes` を超える数。 -/
def room : List Piece → List Value → Nat
  | [], _ => 0
  | .char _ :: ps, vs => 4 + room ps vs
  | .star :: ps, _ :: vs => 1000 + room ps vs
  | .star :: _, [] => 0
  | .spec flags w p k :: ps, v :: vs =>
    flags.length + w.getD 0 + p.getD 0 + (if k = 'P' && v.isSome then 1000 + maxTextBytes else written? v) + room ps vs
  | .spec .. :: _, [] => 0

/-- Filled up to the width with spaces: on the left, or with the flag `-` on the right. A width is not applied here to a text with
characters that are not ASCII. -/
def padded (flags : List Char) (width : Option Nat) (s : List Char) : Option (List Char) :=
  match width with
  | none => some s
  | some w =>
    if s.all (·.toNat < 128) then
      let fill := List.replicate (w - s.length) ' '
      some (if flags.contains '-' then s ++ fill else fill ++ s)
    else none

/-- Commas between groups of three digits; the digits are given in reverse and so is the result. -/
def grouped : List Char → List Char
  | a :: b :: c :: d :: s => a :: b :: c :: ',' :: grouped (d :: s)
  | s => s

/-- An integer with the flags of `%d`. -/
def integer (flags : List Char) (width : Option Nat) (i : Int) : Option (List Char) :=
  let sign := if i < 0 then ['-'] else if flags.contains '+' then ['+'] else if flags.contains ' ' then [' '] else []
  let digits := Nat.toDigits 10 i.natAbs
  if flags.contains '0' && !flags.contains '-' then
    if flags.contains '\'' then none else some (sign ++ List.replicate (width.getD 0 - sign.length - digits.length) '0' ++ digits)
  else padded flags width (sign ++ if flags.contains '\'' then (grouped digits.reverse).reverse else digits)

/-- `n` with at least `k` digits. -/
def atLeast (k n : Nat) : List Char :=
  let ds := Nat.toDigits 10 n
  List.replicate (k - ds.length) '0' ++ ds

/-- A date as `2015-09-01`. -/
def dateText (d : Int) : List Char :=
  let (y, m, d) := civil d
  atLeast 4 y.toNat ++ '-' :: atLeast 2 m.toNat ++ '-' :: atLeast 2 d.toNat

/-- A text with the character U+0000 is left open: BigQuery was seen to cut it there, the published source does so for `%s` only, and
the reference says nothing. In the format itself it is left open too: only the source has a ground there.

意味: 指定子 1 つの書く文字列。ここで定めているのは、`%d` と `%i` の整数、`%s` の文字列、`%t` の整数、文字列、日付、NULL で、精度の無いもの。ほかと、番号 0 の文字を含む文字列は「なし」。 -/
def Piece.text? : Piece → Value → Option (List Char)
  | .spec flags w none k, v => match v with
    | some (.int i) => if k = 'd' ∨ k = 'i' then integer flags w i else if k = 't' ∧ (∀ f ∈ flags, f = '-') then padded flags w (toString i).toList else none
    | some (.str s) => if (k = 's' ∨ k = 't') ∧ (∀ f ∈ flags, f = '-') ∧ '\x00' ∉ s.toList then padded flags w s.toList else none
    | some (.date d) => if k = 't' ∧ (∀ f ∈ flags, f = '-') then padded flags w (dateText d) else none
    | none => if (k = 't' ∨ k = 'T') ∧ (∀ f ∈ flags, f = '-') then padded flags w "NULL".toList else none
    | _ => none
  | _, _ => none

/-- 意味: `FORMAT` の結果の文字列。どの部品の書く文字列も定めていて、書式に番号 0 の文字が無いときだけ定める。 -/
def text? : List Piece → List Value → Option (List Char)
  | [], _ => some []
  | .char c :: ps, vs => if c = '\x00' then none else (text? ps vs).map (c :: ·)
  | p :: ps, v :: vs => match p.text? v, text? ps vs with
    | some a, some b => some (a ++ b)
    | _, _ => none
  | _ :: _, [] => none

end Format

end Flowtract.GoogleSql.Core
