import Flowtract.GoogleSql.Core.Scalar

/-!
# Flowtract.GoogleSql.Core.Builtin.Text.Format — the format strings of FORMAT that Flowtract reads

Page "String functions" of the reference, section `FORMAT`. A format string is read if it has only the specifiers of that section,
without `*`, `%p` and `%P`, with a width and a precision of at most three digits. For the texts it gives, see `Piece.text?`: integers,
strings and dates are written here, numbers with a fractional part are not.
-/

namespace Flowtract.GoogleSql.Core

namespace Format

/-- 意味: 書式文字列の部品。そのままの文字か、指定子（フラグ、最小の幅、精度、種類）。 -/
inductive Piece where
  | char (c : Char)
  | spec (flags : List Char) (width precision : Option Nat) (kind : Char)
  deriving DecidableEq, Repr

def isDigit (c : Char) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57

/-- A number of up to three digits, or none at all. -/
def number? (s : List Char) : Option (Option Nat) :=
  if s = [] then some none else if s.length ≤ 3 then some (some (s.foldl (fun n c => 10 * n + (c.toNat - 48)) 0)) else none

/-- A specifier, from after its `%`. -/
def spec? (s : List Char) : Option (Piece × List Char) :=
  let flags := s.takeWhile ("-+ #0'".toList.contains ·)
  let s := s.drop flags.length
  let width := s.takeWhile isDigit
  let s := s.drop width.length
  let (precision, s) := match s with
    | '.' :: s => (some (s.takeWhile isDigit), s.dropWhile isDigit)
    | s => (none, s)
  match s, number? width, precision with
  | c :: s, some w, none => if "dioxXfFeEgGstT".toList.contains c then some (.spec flags w none c, s) else none
  | c :: s, some w, some p => match number? p with
    | some (some p) => if "dioxXfFeEgGstT".toList.contains c then some (.spec flags w (some p) c, s) else none
    | _ => none
  | _, _, _ => none

/-- 意味: 書式文字列を部品に分けたもの。読めない指定子があれば「なし」で、その書式が正しいかどうかについては何も言わない。最初の数は、手順の数の限り。 -/
def pieces? : Nat → List Char → Option (List Piece)
  | _, [] => some []
  | 0, _ => none
  | n + 1, '%' :: '%' :: s => (pieces? n s).map (.char '%' :: ·)
  | n + 1, '%' :: s => match spec? s with
    | some (p, s) => (pieces? n s).map (p :: ·)
    | none => none
  | n + 1, c :: s => (pieces? n s).map (.char c :: ·)

/-- Whether a value fits the kind of a specifier. NULL fits only `%t` and `%T`: elsewhere the result is NULL if the type of the
argument is right, and the value does not show its type. Octal and hexadecimal numbers must not be negative. -/
def fits (kind : Char) : Value → Bool
  | none => kind = 't' || kind = 'T'
  | some d => kind = 't' || kind = 'T' || match d with
    | .int i => kind = 'd' || kind = 'i' || ("oxX".toList.contains kind && 0 ≤ i)
    | .float _ | .numeric _ | .bignumeric _ => "fFeEgG".toList.contains kind
    | .str _ => kind = 's'
    | _ => false

/-- 意味: 書式の指定子と引数が、数も種類も合うこと。このとき `FORMAT` は失敗しない。 -/
def accepts : List Piece → List Value → Bool
  | [], vs => vs.isEmpty
  | .char _ :: ps, vs => accepts ps vs
  | .spec _ _ _ k :: ps, v :: vs => fits k v && accepts ps vs
  | .spec .. :: _, [] => false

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

/-- 意味: 指定子 1 つの書く文字列。ここで定めているのは、`%d` と `%i` の整数、`%s` の文字列、`%t` の整数、文字列、日付、NULL で、精度の無いもの。ほかは「なし」。 -/
def Piece.text? : Piece → Value → Option (List Char)
  | .spec flags w none k, v => match v with
    | some (.int i) => if k = 'd' ∨ k = 'i' then integer flags w i else if k = 't' ∧ (∀ f ∈ flags, f = '-') then padded flags w (toString i).toList else none
    | some (.str s) => if (k = 's' ∨ k = 't') ∧ (∀ f ∈ flags, f = '-') then padded flags w s.toList else none
    | some (.date d) => if k = 't' ∧ (∀ f ∈ flags, f = '-') then padded flags w (dateText d) else none
    | none => if (k = 't' ∨ k = 'T') ∧ (∀ f ∈ flags, f = '-') then padded flags w "NULL".toList else none
    | _ => none
  | _, _ => none

/-- 意味: `FORMAT` の結果の文字列。どの部品の書く文字列も定めているときだけ定める。 -/
def text? : List Piece → List Value → Option (List Char)
  | [], _ => some []
  | .char c :: ps, vs => (text? ps vs).map (c :: ·)
  | p :: ps, v :: vs => match p.text? v, text? ps vs with
    | some a, some b => some (a ++ b)
    | _, _ => none
  | _ :: _, [] => none

end Format

end Flowtract.GoogleSql.Core
