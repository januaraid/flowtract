import Flowtract.GoogleSql.Core.Scalar

/-!
# Flowtract.GoogleSql.Core.Lib.Cast.Write — values written as texts

How `CAST(x AS STRING)` writes numbers, dates and times (Conversion functions, "CAST AS STRING"), and the UTF-8 bytes of
a text ("CAST AS BYTES").
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 自然数を十進法で書いた文字の並び。 -/
def natChars (n : Nat) : List Char := Nat.toDigits 10 n

/-- 意味: 整数を十進法で書いた文字の並び。負の数は `-` で始まる。 -/
def intChars (i : Int) : List Char := if i < 0 then '-' :: natChars i.natAbs else natChars i.natAbs

/-- 意味: 自然数を十進法で書き、`w` 桁に足りない分を左から `0` で埋めた文字の並び。 -/
def padChars (w n : Nat) : List Char := List.replicate (w - (natChars n).length) '0' ++ natChars n

/-- 意味: 文字の並びの末尾の `0` を除いたもの。 -/
def dropZeros (cs : List Char) : List Char := (cs.reverse.dropWhile (· == '0')).reverse

/-- 意味: 10 の `scale` 乗分の `units` という数を、十進法で書いた文字の並び。小数の末尾の `0` は書かず、小数の部分が無ければ小数点も書かない。 -/
def decimalChars (scale : Nat) (units : Int) : List Char :=
  let whole := units.natAbs / 10 ^ scale
  let part := dropZeros (padChars scale (units.natAbs % 10 ^ scale))
  (if units < 0 then ['-'] else []) ++ natChars whole ++ (if part = [] then [] else '.' :: part)

/-- 意味: 1 秒に満たないマイクロ秒の書き方。0 なら何も書かず、ミリ秒で割り切れれば 3 桁、そうでなければ 6 桁。 -/
def subsecondChars (us : Nat) : List Char :=
  if us = 0 then [] else if us % 1000 = 0 then '.' :: padChars 3 (us / 1000) else '.' :: padChars 6 us

/-- 意味: 日付を `YYYY-MM-DD` の形で書いた文字の並び。 -/
def dateChars (d : Int) : List Char :=
  let (y, m, k) := civil d
  padChars 4 y.toNat ++ '-' :: padChars 2 m.toNat ++ '-' :: padChars 2 k.toNat

/-- 意味: 時刻を `HH:MM:SS` の形で書いた文字の並び。秒に満たない部分があれば、続けて書く。 -/
def timeChars (us : Nat) : List Char :=
  padChars 2 (us / 3600000000) ++ ':' :: padChars 2 (us / 60000000 % 60) ++ ':' :: padChars 2 (us / 1000000 % 60) ++
    subsecondChars (us % 1000000)

/-- 意味: 日付と時刻を、間に空白を 1 つ置いて書いた文字の並び。 -/
def datetimeChars (us : Int) : List Char := dateChars (us / dayMicros) ++ ' ' :: timeChars (us % dayMicros).toNat

/-- 意味: 時点を、UTC の日付と時刻で書き、終わりに `+00` を付けた文字の並び。 -/
def timestampChars (us : Int) : List Char := datetimeChars us ++ "+00".toList

/-- 意味: 1 秒に満たないナノ秒の書き方。0 なら何も書かず、割り切れる桁に応じて、3 桁、6 桁、9 桁のどれか。 -/
def subsecondNanoChars (ns : Nat) : List Char :=
  if ns % 1000 = 0 then subsecondChars (ns / 1000) else '.' :: padChars 9 ns

/-- 意味: 期間を `年-月 日 時:分:秒` の形で書いた文字の並び。桁は 0 で埋めない。月と時刻が負なら、それぞれの前に `-` を付ける。 -/
def intervalChars (months days ns : Int) : List Char :=
  let m := months.natAbs
  let t := ns.natAbs
  (if months < 0 then ['-'] else []) ++ natChars (m / 12) ++ '-' :: natChars (m % 12) ++ ' ' :: intChars days ++
    ' ' :: (if ns < 0 then ['-'] else []) ++ natChars (t / 3600000000000) ++ ':' :: natChars (t / 60000000000 % 60) ++
    ':' :: natChars (t / 1000000000 % 60) ++ subsecondNanoChars (t % 1000000000)

/-- 意味: 範囲を `[始まり, 終わり)` の形で書いた文字の並び。端が無いところは `UNBOUNDED` と書く。 -/
def rangeChars (write : Int → List Char) (start stop : Option Int) : List Char :=
  let bound : Option Int → List Char
    | some x => write x
    | none => "UNBOUNDED".toList
  '[' :: bound start ++ ',' :: ' ' :: bound stop ++ [')']

/-- 意味: 文字の並びを UTF-8 で表したバイトの並び。 -/
def utf8Bytes (cs : List Char) : List UInt8 := cs.flatMap String.utf8EncodeChar

/-- The character the bytes begin with, if they are written as UTF-8 writes it: a candidate is read off the bytes and
written again, so a longer spelling than needed, a surrogate or a number beyond Unicode is refused.

意味: バイトの並びの先頭の `n` バイトが、番号 `code` の文字の UTF-8 での書き方そのものなら、その文字。 -/
def utf8Char? (bs : List UInt8) (n code : Nat) : Option Char :=
  if String.utf8EncodeChar (Char.ofNat code) = bs.take n then some (Char.ofNat code) else none

/-- 意味: UTF-8 のバイトの並びが表す文字の並び。正しい UTF-8 でなければ「なし」。 -/
def utf8Chars? : List UInt8 → Option (List Char)
  | [] => some []
  | a :: bs =>
    if a.toNat < 128 then
      match utf8Char? [a] 1 a.toNat, utf8Chars? bs with
      | some c, some cs => some (c :: cs)
      | _, _ => none
    else match bs with
      | [] => none
      | b :: bs =>
        if a.toNat < 224 then
          match utf8Char? [a, b] 2 (a.toNat % 32 * 64 + b.toNat % 64), utf8Chars? bs with
          | some c, some cs => some (c :: cs)
          | _, _ => none
        else match bs with
          | [] => none
          | c :: bs =>
            if a.toNat < 240 then
              match utf8Char? [a, b, c] 3 ((a.toNat % 16 * 64 + b.toNat % 64) * 64 + c.toNat % 64), utf8Chars? bs with
              | some c, some cs => some (c :: cs)
              | _, _ => none
            else match bs with
              | [] => none
              | d :: bs =>
                match utf8Char? [a, b, c, d] 4 (((a.toNat % 8 * 64 + b.toNat % 64) * 64 + c.toNat % 64) * 64 + d.toNat % 64),
                  utf8Chars? bs with
                | some c, some cs => some (c :: cs)
                | _, _ => none

/-- The values the documentation and the source of GoogleSQL give. -/
example : String.ofList (dateChars 20809) = "2026-12-22" ∧ String.ofList (dateChars dateMin) = "0001-01-01" := by decide
example : String.ofList (timestampChars 1230219000000000) = "2008-12-25 15:30:00+00" := by decide
example : String.ofList (timestampChars (-1)) = "1969-12-31 23:59:59.999999+00" := by decide
example : String.ofList (timeChars 45296789000) = "12:34:56.789" := by decide
example : String.ofList (intervalChars 0 3 0) = "0-0 3 0:0:0" ∧ String.ofList (intervalChars 14 3 14706789000000) = "1-2 3 4:5:6.789" ∧
    String.ofList (intervalChars 0 0 (-900)) = "0-0 0 -0:0:0.000000900" := by decide
example : String.ofList (decimalChars 9 (-1234567890)) = "-1.23456789" ∧ String.ofList (decimalChars 9 5000000000) = "5" ∧
    String.ofList (decimalChars 9 (-1)) = "-0.000000001" := by decide
example : String.ofList (rangeChars dateChars (some 18262) none) = "[2020-01-01, UNBOUNDED)" := by decide
example : utf8Bytes "©".toList = [0xC2, 0xA9] ∧ utf8Chars? [0xC2, 0xA9, 0x41] = some ['©', 'A'] := by decide
example : utf8Chars? [0xC0, 0x80] = none ∧ utf8Chars? [0xED, 0xA0, 0x80] = none ∧ utf8Chars? [0xF4, 0x90, 0x80, 0x80] = none ∧
    utf8Chars? [0xC2] = none ∧ utf8Chars? [0x80] = none := by decide

end Flowtract.GoogleSql.Core
