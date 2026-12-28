import Flowtract.GoogleSql.Tree.Constant
import Flowtract.GoogleSql.Tree.Sem
import Flowtract.GoogleSql.Core.Builtin.Cast

/-!
# Flowtract.GoogleSql.Tree.Folded — constants that the analyzer computed

The analyzer computes the cast of a constant itself, and the module does not always compute what BigQuery does: it reads seven digits after the
point of a second, where BigQuery finds no time, and every text with an exponent below -9 as the NUMERIC 0 (below -38 as a BIGNUMERIC), whatever its size: a defect of the build for 32 bits
(`numeric_parser.cc` negates a length without a sign). BigQuery reads `5e-10` as 0.000000001 (observed). So the value in the answer
is compared with what the casts of the model make of the constant as it is written, which is also what a cast of a column means.

* A constant that is one text or one number, under any number of casts, has the value the model computes, where the model settles one (`castResult`).
* In every other constant (an array, a STRUCT, what the model leaves open) no value is compared. Each text in it has to be of a form that both read alike
  (`readAlike`), as every type a cast or a type in the constant names and as the type of the constant.

Trusted: that the forms of `readAlike` are read alike; that a constant without a place and without a written type is made from no text; that the place of a constant
covers its casts, as in `Tree.Constant`; that a constant without a place comes from a conversion (`castTexts`); and values of BYTES and GEOGRAPHY, which are not compared.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)
open Flowtract.GoogleSql.Core (TextRead CastFact CastFn SqlType)

/-! ## The types of a constant -/

/-- 意味: SQL に書かれた型の名前（大文字）が表す型。BYTES と GEOGRAPHY と、中の型で決まる RANGE（`rangeOver?`）は入らない。 -/
def typeOfWord? (w : String) : Option SqlType :=
  [("INT64", SqlType.int64), ("INT", .int64), ("SMALLINT", .int64), ("INTEGER", .int64), ("BIGINT", .int64), ("TINYINT", .int64), ("BYTEINT", .int64),
    ("NUMERIC", .numeric), ("DECIMAL", .numeric), ("BIGNUMERIC", .bignumeric), ("BIGDECIMAL", .bignumeric), ("FLOAT64", .float64), ("BOOL", .bool),
    ("BOOLEAN", .bool), ("STRING", .string), ("DATE", .date), ("TIME", .time), ("DATETIME", .datetime), ("TIMESTAMP", .timestamp),
    ("INTERVAL", .interval), ("JSON", .json)].lookup w

/-- 意味: 解析器の答えの中での型の名前が表す型。入らない型は `typeOfWord?` と同じ。 -/
def typeOfKind? (k : String) : Option SqlType :=
  [("TYPE_INT64", SqlType.int64), ("TYPE_NUMERIC", .numeric), ("TYPE_BIGNUMERIC", .bignumeric), ("TYPE_DOUBLE", .float64), ("TYPE_BOOL", .bool),
    ("TYPE_STRING", .string), ("TYPE_DATE", .date), ("TYPE_TIME", .time), ("TYPE_DATETIME", .datetime), ("TYPE_TIMESTAMP", .timestamp),
    ("TYPE_INTERVAL", .interval), ("TYPE_JSON", .json)].lookup k

/-- 意味: 端の型が `t` の、範囲の型。 -/
def rangeOver? : SqlType → Option SqlType
  | .date => some (.range .date)
  | .datetime => some (.range .datetime)
  | .timestamp => some (.range .timestamp)
  | _ => none

/-! ## What the casts of the model compute -/

/-- 意味: 結果が決まっていること。 -/
def isSettled : TextRead → Bool
  | .unsettled => false
  | _ => true

/-- 意味: 文字列を、その型の値に変換した結果。TIMESTAMP の終わりには、規則の分かっているタイムゾーンの名前も書ける。範囲と JSON は、決まっていないものとする。 -/
def textAs (t : SqlType) (s : List Char) : TextRead := match t with
  | .string => .value (.str (String.ofList s))
  | .int64 => CastFact.stringToInt.readText s
  | .numeric => CastFact.stringToNumeric.readText s
  | .bignumeric => CastFact.stringToBignumeric.readText s
  | .float64 => CastFact.stringToFloat.readText s
  | .bool => .ofOption (CastFn.boolOf? (String.ofList s))
  | .date => .ofOption ((Core.dateOf? s).map .date)
  | .time => CastFact.stringToTime.readText s
  | .datetime => CastFact.stringToDatetime.readText s
  | .timestamp => match Core.readTimestamp s with
    | .unsettled => match Core.instantOf (String.ofList s) with
      | some t => .value (.timestamp t)
      | none => .unsettled
    | r => r
  | .interval => CastFact.stringToInterval.readText s
  | _ => .unsettled

/-- 意味: 型 `s` の値を、型 `t` に変換した結果。モデルに変換が無ければ、決まっていない。 -/
def datumAs (s t : SqlType) (d : Core.Datum) : TextRead :=
  if s = t then .value d else match s, d with
    | .string, .str x => textAs t x.toList
    | .float64, .float x => if t = .string then Core.writeFloat x else byFunction
    | _, _ => byFunction
where
  byFunction : TextRead := match CastFn.all.find? fun f => f.source = s && f.target = t with
    | some f => match f.conv d with
      | .ok (some v) => .value v
      | .ok none => .unsettled
      | .error _ => .fails
    | none => .unsettled

/-- 意味: 計算の途中の定数。書かれたままの数か、型の決まった結果。 -/
inductive Computed where
  | number (s : List Char)
  | typed (t : SqlType) (r : TextRead)

/-- **A cast of what was computed.** A number keeps the way it is written until its first cast: to NUMERIC and BIGNUMERIC, BigQuery reads the characters and not the FLOAT64
they stand for (observed: 1.5e-9 is 0.000000002, and 0.000000001 from a FLOAT64; one minus in front changes nothing).

意味: 計算の途中の定数を、型 `t` に変換した結果。書かれたままの数は、NUMERIC、BIGNUMERIC、FLOAT64 には、書かれた文字から変換する。ほかの型には、整数なら INT64、そうでなければ FLOAT64 の値にしてから変換する。 -/
def Computed.to (t : SqlType) : Computed → TextRead
  | .typed s r => step s r
  | .number n =>
    let whole := n.all fun c => !(c == '.' || c == 'e' || c == 'E') || n.contains 'x' || n.contains 'X'
    let own : SqlType := if whole then .int64 else .float64
    let natural := match textAs own n with
      | .fails => .unsettled
      | r => step own r
    if (t = .numeric ∨ t = .bignumeric ∨ t = .float64) ∧ !(n.contains 'x' || n.contains 'X') then
      textAs t n
    else natural
where
  step (s : SqlType) : TextRead → TextRead
    | .value d => datumAs s t d
    | r => r

/-! ## Forms that the module and BigQuery read alike -/

/-- 意味: 小数点の後に、数字が 7 つ以上続く所があること。 -/
def longFraction : List Char → Bool
  | [] => false
  | c :: s => (c == '.' && decide (6 < (s.takeWhile Char.isDigit).length)) || longFraction s

/-- 意味: 文字列が、日付（4 桁か 5 桁の数字と `-` と数字）か、`clock` なら時刻（1 桁か 2 桁の数字と `:` と数字）の始まり方をしていること。空白と符号は飛ばして見る。 -/
def startsDated (clock : Bool) (s : List Char) : Bool :=
  let s := s.dropWhile fun c => Core.isBlank c || c == '+' || c == '-'
  let n := (s.takeWhile Char.isDigit).length
  match s.dropWhile Char.isDigit with
  | '-' :: c :: _ => !clock && (n == 4 || n == 5) && c.isDigit
  | ':' :: c :: _ => clock && (n == 1 || n == 2) && c.isDigit
  | _ => false

/-- 意味: 範囲の文字列の書き方（`[` で始まり `)` で終わる。前後の空白は飛ばして見る）をしていること。 -/
def looksRange (s : List Char) : Bool :=
  (s.find? (!Core.isBlank ·)) == some '[' && (s.reverse.find? (!Core.isBlank ·)) == some ')'

/-- 意味: 十進法の数を、小数点の後ろが `scale` 桁の数として、丸めずに書けること。指数が負の数だけを見て、ほかの文字列では真。 -/
def exactAt (scale : Nat) (s : List Char) : Bool :=
  !((s.zip s.tail).any fun (a, b) => (a == 'e' || a == 'E') && b == '-') || match Core.readDecimal s with
    | .number d => d.digits == 0 || decide (0 ≤ d.exponent + scale)
    | _ => !(s.dropWhile fun c => Core.isBlank c || c == '+' || c == '-' || c == '.').head?.any Char.isDigit

/-- 意味: JSON の中の数の書き方（後ろから並べたもの）が、丸めや版の違いで値が変わりうるもの。指数のある数、19 桁以上の整数、16 桁以上の小数、`-0`。 -/
def roundedNumber (n : List Char) : Bool :=
  let digits := (n.filter Char.isDigit).length
  digits ≠ 0 && (n.any (fun c => c == 'e' || c == 'E') || decide (18 < digits) || n.contains '.' && decide (15 < digits) || n == ['0', '-'])

/-- 意味: JSON の文字列の、引用符の外に、`roundedNumber` の数があること。`q` は、引用符の中にいること。`n` は、途中まで読んだ数（後ろから並べたもの）。 -/
def longNumber (q : Bool) (n : List Char) : List Char → Bool
  | [] => roundedNumber n
  | '\\' :: _ :: s => longNumber q [] s
  | '"' :: s => roundedNumber n || longNumber (!q) [] s
  | c :: s =>
    if q then longNumber q [] s
    else if c.isDigit || ['.', '-', '+', 'e', 'E'].contains c then longNumber q (c :: n) s else roundedNumber n || longNumber q [] s

/-- **A form of which it is known that the module reads it as BigQuery does.**

意味: 文字列 `s` を型の値として読んだ結果が、解析器と BigQuery で同じになると分かっている形であること。

* 数と BOOL — モデルでの読み方が決まっている。NUMERIC と BIGNUMERIC では、さらに、指数が負なら、丸めずに書ける
* 日付と時刻 — モデルでの読み方が決まっていて、小数点の後が 6 桁までか、日付や時刻の始まり方をしていない
* 範囲 — その端の型でのモデルでの読み方が決まっていて、小数点の後が 6 桁までか、範囲の書き方をしていない
* INTERVAL — 数字が無いか、どの書き方の INTERVAL にも現れない文字があるか、数字、符号、`:`、`.`、空白だけから成る（小数点の後は、どちらも 9 桁まで受け入れて保ち、10 桁からは断る）
* JSON — 数はどれも、18 桁までの整数か、15 桁までの小数で、指数が無い -/
def readAlike (t : SqlType) (s : List Char) : Bool := match t with
  | .int64 | .float64 | .bool => isSettled (textAs t s)
  | .numeric => isSettled (textAs t s) && exactAt 9 s
  | .bignumeric => isSettled (textAs t s) && exactAt 38 s
  | .date | .datetime | .timestamp => !startsDated false s || isSettled (textAs t s) && !longFraction s
  | .time => !startsDated true s || isSettled (textAs t s) && !longFraction s
  | .range r => !looksRange s || !longFraction s && isSettled (Core.readRange r s)
  | .interval => !s.any Char.isDigit || s.any (fun c => !plain c && !"PTYMWDHS,".toList.contains c.toUpper && !Core.isBlank c) || s.all plain
  | .json => !longNumber false [] s
  | _ => true
where
  plain (c : Char) : Bool := c.isDigit || [' ', '-', '+', ':', '.'].contains c

/-! ## The texts and the numbers of a constant -/

/-- 意味: 定数の文字列を区切ったもの 1 つ。文字列が表す文字の並び、数の書き方、語（大文字）、それ以外の 1 文字。 -/
inductive Atom where
  | text (s : List Char)
  | number (s : List Char)
  | word (w : String)
  | sign (c : Char)
  deriving DecidableEq, Repr

/-- The number that is being put together, then the pieces that are left. The lexer cuts `1.5e-9` into five pieces.

意味: 部分の並びを区切ったもの。間に空白の無い数字、小数点、指数は、1 つの数にする。`n` は、途中まで読んだ数で、空なら数の途中ではない。文字列の書き方が
解析器の受け付けないものなら「なし」。BYTES の文字列は、語 `B` の後に置く。 -/
def atomsFrom (n : List Char) : List Lex.Piece → Option (List Atom)
  | [] => some (done n)
  | p :: ps =>
    if n ≠ [] ∧ (p.kind = .word ∨ p.is '.' = true ∨
        ((p.is '-' = true ∨ p.is '+' = true) ∧ (n.getLast? = some 'e' ∨ n.getLast? = some 'E') ∧ (n.take 2).map Char.toLower ≠ ['0', 'x'])) then
      atomsFrom (n ++ p.chars) ps
    else if p.is '.' = true ∨ (p.kind = .word ∧ p.chars.head?.any Char.isDigit = true) then (atomsFrom p.chars ps).map (done n ++ ·)
    else match p.kind with
      | .text => p.value?.bind fun v => (atomsFrom [] ps).map fun r => done n ++ if p.before.any (fun c => c == 'b' || c == 'B') then .word "B" :: .text v :: r else joined v r
      | .name => p.value?.bind fun v => (atomsFrom [] ps).map fun r => done n ++ .word (String.ofList (v.map Char.toUpper)) :: r
      | .word => (atomsFrom [] ps).map fun r => done n ++ .word p.upper :: r
      | .sign => (atomsFrom [] ps).map fun r => done n ++ (p.chars.head?.map Atom.sign).toList ++ r
      | .blank | .comment => (atomsFrom [] ps).map (done n ++ ·)
      | .broken => none
where
  done (n : List Char) : List Atom := if n = [] then [] else if n = ['.'] then [.sign '.'] else [.number n]
  /-- Two strings side by side are one. -/
  joined (v : List Char) : List Atom → List Atom
    | .text w :: r => .text (v ++ w) :: r
    | r => .text v :: r

def atoms (s : String) : Option (List Atom) := atomsFrom [] (Lex.lex s.toList)

/-- **The constant that the pieces begin with.**

意味: 字句の並びの始めにある、1 つの文字列、数、`T '…'`、`CAST(… AS T)`、`SAFE_CAST(… AS T)` を計算したものと、残りの字句。ほかの書き方では「なし」。`n` は、重なる変換の数の上限。 -/
def computedFrom : Nat → List Atom → Option (Computed × List Atom)
  | _, .text s :: r => some (.typed .string (textAs .string s), r)
  | _, .number s :: r => some (.number s, r)
  | _, .sign '+' :: .number s :: r => some (.number s, r)
  | _, .sign '-' :: .number s :: r => some (.number ('-' :: s), r)
  | _, .word w :: .text s :: r => (typeOfWord? w).map fun t => (.typed t (textAs t s), r)
  | n + 1, .word c :: .sign '(' :: r =>
    if c = "CAST" ∨ c = "SAFE_CAST" then match computedFrom n r with
      | some (x, .word "AS" :: .word w :: .sign ')' :: r) => (typeOfWord? w).map fun t => (.typed t (x.to t), r)
      | _ => none
    else none
  | _, _ => none

/-- 意味: 答えの中の、定数の型に現れる型の、すべて。 -/
def ownTypes (l : Msg) : List SqlType := match (oneMsg l "value").bind (oneMsg · "type") with
  | some t => kindTypes (enumsIn t)
  | none => []
where
  /-- The kind of the bounds follows the kind of the range. -/
  kindTypes : List String → List SqlType
    | [] => []
    | k :: r => (if k = "TYPE_RANGE" then (r.head?.bind typeOfKind?).bind rangeOver? else typeOfKind? k).toList ++ kindTypes r

/-- 意味: 字句の並び `ts` で書かれた、型が 1 つの語の定数を、モデルの変換で計算した結果。ほかの定数と、モデルが決めない所では、決まっていない。 -/
def castResult (own : List SqlType) (ts : List Atom) : TextRead := match computedFrom ts.length ts, own with
  | some (x, []), [t] => x.to t
  | _, _ => .unsettled

/-- 意味: 型の中と、変換の先に書かれた型の、すべて。`AS` の後で `)`、`(`、`<`、`FORMAT` が続く語と、`ARRAY<…>`、`STRUCT<…>`、`RANGE<…>` の中の語。列の別名も入りうる。
`d` は、開いている `<` の数。 -/
def writtenTypes (d : Nat) : List Atom → List SqlType
  | [] => []
  | .word "AS" :: .word w :: r =>
    (if r.head?.any [.sign ')', .sign '(', .sign '<', .word "FORMAT"].contains then (typeOfWord? w).toList else []) ++ writtenTypes d (.word w :: r)
  | .word w :: .sign '<' :: r =>
    if w = "RANGE" then (writtenRange r).toList ++ writtenTypes (d + 1) r else if d = 0 ∧ w ≠ "ARRAY" ∧ w ≠ "STRUCT" then writtenTypes 0 r else (typeOfWord? w).toList ++ writtenTypes (d + 1) r
  | .word w :: r => (if d = 0 then [] else (typeOfWord? w).toList) ++ writtenTypes d r
  | .sign '>' :: r => writtenTypes (d - 1) r
  | _ :: r => writtenTypes d r
where
  writtenRange : List Atom → Option SqlType
    | .word w :: _ => (typeOfWord? w).bind rangeOver?
    | _ => none

/-- By the value and not by the digits: `1e-400` is 0 as a FLOAT64. Half of the smallest positive FLOAT64 is 2⁻¹⁰⁷⁵, and what is not above it is rounded to 0.

意味: 数を書いた文字の並びが、FLOAT64 にすると 0 か、0 かどうか決まっていないこと。符号と、前後の空白があってもよい。 -/
def isZero (s : List Char) : Bool :=
  let s := (Core.signOf (Core.trimBlanks s)).2
  match Core.readDecimal s with
  | .number d => d.digits == 0 || d.exponent < 0 && decide (d.digits * 2 ^ 1075 ≤ 10 ^ d.exponent.natAbs)
  | .unsettled => true
  | .fails => match s with
    | '0' :: x :: ds => (x = 'x' || x = 'X') && ds ≠ [] && ds.all (· == '0')
    | _ => false

/-- 意味: 前の空白を除いた文字の並びが、`-` で始まること。 -/
def isNegative (s : List Char) : Bool := (Core.signOf (s.dropWhile Core.isBlank)).1

/-- 意味: 字句の並びの中のどの文字列と数も、`ts` のどの型と、すぐ前に書かれた型でも、解析器と BigQuery が同じに読むと分かっている形であること。引用符の無い数は、NUMERIC と
BIGNUMERIC としてだけ見る。ただし、STRING もあれば、FLOAT64 になる文字列の負の 0 は受け入れない（BigQuery は、場所によって `0` とも `-0` とも書く）。`before` は、すぐ前の字句。 -/
def eachAlike (ts : List SqlType) (before : Option Atom) : List Atom → Bool
  | [] => true
  | a :: r => (match a with
      | .text s => ts.all (readAlike · s) && !(ts.contains .string && ts.contains .float64 && isNegative s && isZero s) && match before with
        | some (.word w) => (typeOfWord? w).all (readAlike · s)
        | _ => true
      | .number s => (ts.filter fun t => t = .numeric || t = .bignumeric).all (readAlike · s)
      | _ => true) && eachAlike ts (some a) r

/-- 意味: 字句の並びの中に、負の 0 になりうる、`-` の後の 0 があること。`-` と 0 の間には、`(`、`+`、`CAST`、`SAFE_CAST`、型の名前だけがあってよい。数えるのは、`.` か指数のある数と、`float`（FLOAT64 への
変換がある）なら、整数と文字列も。`minus` は、前に `-` があること。 -/
def negatedZero (float : Bool) : (minus : Bool) → List Atom → Bool
  | _, [] => false
  | m, .number s :: r => (m && isZero s && (float || s.any (· ∈ ['.', 'e', 'E']))) || negatedZero float false r
  | m, .text s :: r => (m && isZero s && float) || negatedZero float false r
  | m, .word w :: r => negatedZero float (m && (w = "CAST" || w = "SAFE_CAST" || (typeOfWord? w).isSome)) r
  | m, .sign c :: r => negatedZero float (c = '-' || m && (c = '(' || c = '+')) r

/-- 意味: 字句の並びの中のどの文字列と数も、読まれうるどの型でも、解析器と BigQuery が同じに読むと分かっている形であること。STRING が型の中にあれば、`-` の付いた 0（`negatedZero`）も受け入れない。`own` は、定数の型の中の型。 -/
def allAlike (own : List SqlType) (ts : List Atom) : Bool :=
  let types := own ++ writtenTypes 0 ts
  eachAlike types none ts && !(types.contains .string && negatedZero (types.contains .float64) false ts)

/-! ## The value of a constant -/

/-- 意味: 答えの中の、定数の値。配列、STRUCT、範囲と、値の書き方が分からないものでは「なし」。 -/
def scalarValue? (l : Msg) : Option Core.Value := do
  match ← (oneMsg l "value").bind (oneMsg · "value") with
  | .mk _ [] => some none
  | .mk _ [(f, [v])] => match f, v with
    | "int64_value", .int i => some (some (.int i))
    | "bool_value", .bool b => some (some (.bool b))
    | "string_value", .str s => some (some (.str s))
    | "double_value", .double b => (Lit.double b).value?
    | "date_value", .int d => some (some (.date d))
    | _, v => (Encoded.datum? ⟨f, eraseVal v⟩).map some
  | _ => none

/-- 意味: 計算の結果が、定数の値であること。失敗する変換では、値は NULL である。 -/
def TextShows : TextRead → Core.Value → Prop
  | .value d, v => v = some d
  | .fails, v => v = none
  | .unsettled, _ => False

instance : ∀ r v, Decidable (TextShows r v)
  | .value d, v => inferInstanceAs (Decidable (v = some d))
  | .fails, v => inferInstanceAs (Decidable (v = none))
  | .unsettled, _ => inferInstanceAs (Decidable False)

/-- **What is accepted of the value of one constant, by the text it is written with.**

意味: 字句の並び `ts` で書かれた定数 `l` の値を、受け入れてよいこと。どちらかである。

* モデルの変換で計算した結果が決まっていて（`castResult`）、定数の値がそれである。失敗する変換では、値は NULL である
* 計算した結果が決まっておらず、中のどの文字列と数も、解析器と BigQuery が同じに読むと分かっている形をしている（`allAlike`） -/
def FoldedAs (l : Msg) (ts : List Atom) : Prop :=
  if isSettled (castResult (ownTypes l) ts) = true then ∃ v ∈ scalarValue? l, TextShows (castResult (ownTypes l) ts) v else allAlike (ownTypes l) ts = true

/-- 意味: `FoldedAs` の検査。 -/
def foldedAs (l : Msg) (ts : List Atom) : Bool :=
  let own := ownTypes l
  let r := castResult own ts
  if isSettled r then (scalarValue? l).any fun v => decide (TextShows r v) else allAlike own ts

theorem foldedAs_sound {l : Msg} {ts : List Atom} (h : foldedAs l ts = true) : FoldedAs l ts := by
  unfold foldedAs at h
  unfold FoldedAs
  dsimp only at h
  split at h
  · rename_i hs
    rw [ite_eq_left hs]
    cases hv : scalarValue? l with
    | none => rw [hv] at h; cases h
    | some v => rw [hv] at h; exact ⟨v, rfl, of_decide_eq_true h⟩
  · rename_i hs
    rw [ite_eq_right hs]
    exact h

/-- **What is accepted of the value of a constant.**

意味: 文 `sql` の、答え `m` の定数 `l` の値が、モデルが同じ書き方から計算した値と違わないと分かっていること。書かれた場所があれば、その文字列で決める（`FoldedAs`）。場所の無い、型が書かれた
定数では、書かれた値を変換しうるどの節（`castTexts`）でも、どの文字列と数も、解析器と BigQuery が同じに読む形であること。型の書かれていない、場所の無い定数は、文字列から作られていない。 -/
def ValueAgrees (sql : String) (m l : Msg) : Prop := match placeOf l with
  | some p => ∃ t ts, textAt sql p = some t ∧ atoms t = some ts ∧ FoldedAs l ts
  | none => l.get? "has_explicit_type" = some [.bool true] → ∀ t ∈ castTexts sql m, ∃ s ts, t = some s ∧ atoms s = some ts ∧ allAlike (ownTypes l) ts = true

/-- 意味: 1 つの定数を、値のために断る理由。受け入れるなら「なし」。`casts` は、書かれた値を変換しうる節の文字列（`castTexts`）を区切ったもの。 -/
def foldedReason (sql : String) (casts : Thunk (List (Option (List Atom)))) (l : Msg) : List ReadRefusal := match placeOf l with
  | some p => match textAt sql p with
    | some t => if (atoms t).any (foldedAs l) then [] else [.folded t]
    | none => [.folded ""]
  | none => if l.get? "has_explicit_type" = some [.bool true] ∧ casts.get.all (·.any (allAlike (ownTypes l))) = false then [.folded ""] else []

/-- 意味: 答えの中の定数を、値のために断る理由の、すべて。STRUCT の型の変換は、途中の型が定数の場所の文字列に現れないので、定数を変換しうる節（`aroundTexts`）に STRUCT の型があれば、その節の全体を
見る。 -/
def foldedReasons (sql : String) (m : Msg) : List ReadRefusal :=
  let casts := Thunk.mk fun _ => (castTexts sql m).map (·.bind atoms)
  (literals m).flatMap (foldedReason sql casts) ++
    let qs := conversions m
    (typedInStruct m).flatMap fun l =>
      if (aroundAmong qs sql l).all (·.any fun s => !namesStruct s.toList || (atoms s).any (allAlike (ownTypes l))) then [] else [.folded (((placeOf l).bind (textAt sql)).getD "")]

/-- 題名: 断る理由が無ければ、答えの中のどの定数の値も、モデルが同じ書き方から計算した値と違わないと分かっている

変数:
* `sql` — 解析した文
* `m` — 解析器の答え
* `l` — その中の、どの深さかにある定数 -/
theorem folded_ok {sql : String} {m : Msg} (h : foldedReasons sql m = []) : ∀ l ∈ literals m, ValueAgrees sql m l := by
  intro l hl
  have h := List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1 l hl
  unfold foldedReason at h
  unfold ValueAgrees
  split at h
  · split at h
    · rename_i t ht
      split at h
      · rename_i hc
        cases hx : atoms t with
        | none => rw [hx] at hc; cases hc
        | some ts => rw [hx] at hc; exact ⟨t, ts, ht, hx, foldedAs_sound hc⟩
      · cases h
    · cases h
  · intro he t ht
    split at h
    · cases h
    · rename_i hc
      have hc := all_any.1 (Bool.eq_true_of_ne_false fun hf => hc ⟨he, hf⟩) _ (List.mem_map_of_mem ht)
      obtain ⟨ts, h1, h2⟩ := hc
      obtain ⟨s, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
      exact ⟨s, ts, h3, h4, h2⟩

/-- 題名: 断る理由が無ければ、`STRUCT(…)` の中の定数を変換しうるどの節でも、STRUCT の型が書かれていれば、どの文字列と数も、解析器と BigQuery が同じに読む形である

変数:
* `sql` — 解析した文
* `m` — 解析器の答え
* `l` — その中の、`STRUCT(…)` の中にある、型が書かれた定数
* `t` — 変換しうる節の文字列 -/
theorem struct_folded_ok {sql : String} {m : Msg} (h : foldedReasons sql m = []) : ∀ l ∈ typedInStruct m, ∀ t ∈ aroundTexts sql m l,
    ∃ s, t = some s ∧ (namesStruct s.toList = true → ∃ ts, atoms s = some ts ∧ allAlike (ownTypes l) ts = true) := by
  intro l hl t ht
  have h := List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).2 l hl
  split at h
  · rename_i hc
    obtain ⟨s, h1, h2⟩ := all_any.1 hc t ht
    refine ⟨s, h1, fun hn => ?_⟩
    rw [hn] at h2
    cases hx : atoms s with
    | none => rw [hx] at h2; cases h2
    | some ts => rw [hx] at h2; exact ⟨ts, rfl, by simpa using h2⟩
  · cases h

/-! ## Cases -/

section
private def lit (kind field : String) (v : Val) (explicit := true) : Msg := .mk "googlesql.ResolvedLiteralProto"
  [("value", [.msg (.mk "googlesql.ValueWithTypeProto" [("type", [.msg (.mk "googlesql.TypeProto" [("type_kind", [.enum kind])])]),
    ("value", [.msg (.mk "googlesql.ValueProto" (if field = "" then [] else [(field, [v])]))])])]), ("has_explicit_type", [.bool explicit])]
private def null (kind : String) : Msg := lit kind "" (.int 0)
private def stamp (s ns : Int) : Msg := lit "TYPE_TIMESTAMP" "timestamp_value" (.msg (.mk "google.protobuf.Timestamp" [("seconds", [.int s]), ("nanos", [.int ns])]))
private def num (b : List UInt8) : Msg := lit "TYPE_NUMERIC" "numeric_value" (.bytes ⟨b.toArray⟩)
private def ok (l : Msg) (t : String) : Bool := (atoms t).any (foldedAs l)

/-- What was observed of BigQuery: seven digits after the point are no time, also where the last ones are 0. -/
example : ok (stamp 1704448800 123456000) "TIMESTAMP '2024-01-05T10:00:00.123456Z'" ∧ !ok (stamp 1704448800 123456000) "TIMESTAMP '2024-01-05T10:00:00.123456000Z'" ∧
    !ok (stamp 1704448800 123456000) "SAFE_CAST('2024-01-05T10:00:00.123456000Z' AS TIMESTAMP)" ∧ !ok (stamp 1704448800 0) "'2024-01-05 10:00:00.0000000+00'" ∧
    ok (null "TYPE_TIMESTAMP") "SAFE_CAST('2024-01-05T10:00:00.123456789Z' AS TIMESTAMP)" ∧
    ok (stamp 1704448800 0) "TIMESTAMP '2024-01-05 19:00:00 Asia/Tokyo'" ∧ !ok (stamp 1704448800 0) "TIMESTAMP '2024-01-05 10:00:00 Asia/Tokyo'" := by decide +kernel

/-- `5e-10` as a NUMERIC is 0.000000001 and not 0, written as a text or as a number; the module says 0. -/
example : ok (num [1]) "SAFE_CAST('5e-10' AS NUMERIC)" ∧ !ok (num [0]) "SAFE_CAST('5e-10' AS NUMERIC)" ∧ !ok (num [0]) "NUMERIC '5e-10'" ∧
    !ok (num [0]) "CAST(5e-10 AS NUMERIC)" ∧ !ok (num [0]) "5e-10" ∧ !ok (num [0]) "CAST(SAFE_CAST('5e-10' AS NUMERIC) AS NUMERIC)" ∧
    ok (null "TYPE_NUMERIC") "SAFE_CAST('abc' AS NUMERIC)" ∧ !ok (null "TYPE_NUMERIC") "SAFE_CAST('.5e-9' AS NUMERIC)" := by decide +kernel

/-- Observed: through a FLOAT64 1.5e-9 is 0.000000001, and 0.000000002 without; 5e-10 is 0.000000001 both ways. -/
example : ok (num [1]) "CAST(CAST(1.5e-9 AS FLOAT64) AS NUMERIC)" ∧ ok (num [2]) "CAST(1.5e-9 AS NUMERIC)" ∧ !ok (num [2]) "CAST(CAST(1.5e-9 AS FLOAT64) AS NUMERIC)" ∧
    ok (num [0xfe]) "CAST(-1.5e-9 AS NUMERIC)" ∧ ok (num [1]) "CAST(CAST('5e-10' AS FLOAT64) AS NUMERIC)" ∧ !ok (num [0]) "CAST(CAST(5e-10 AS FLOAT64) AS NUMERIC)" ∧
    !ok (num [0]) "CAST(STRUCT('5e-10' AS date) AS STRUCT<n NUMERIC>)" := by decide +kernel

/-- Observed: a number is cast as a value to INT64 and BOOL. -/
example : let int (i : Int) := lit "TYPE_INT64" "int64_value" (.int i); let bool (b : Bool) := lit "TYPE_BOOL" "bool_value" (.bool b);
    ok (int 2) "CAST(1.5 AS INT64)" ∧ ok (int 3) "CAST(2.5 AS INT64)" ∧ ok (int (-2)) "CAST(-1.5 AS INT64)" ∧ ok (int 1000000) "CAST(1e6 AS INT64)" ∧
    ok (int 100) "CAST(100.0 AS INT64)" ∧ !ok (int 1) "CAST(1.5 AS INT64)" ∧ ok (int 31) "0x1F" ∧ ok (bool true) "CAST(1 AS BOOL)" ∧ ok (bool false) "CAST(0 AS BOOL)" ∧
    !ok (int 2) "CAST('1.5' AS INT64)" := by decide +kernel

/-- Not a number, in any case of its letters. -/
example : let double (b : UInt64) := lit "TYPE_DOUBLE" "double_value" (.double b); ok (double 0x7FF8000000000000) "CAST('nan' AS FLOAT64)" ∧
    ok (double 0x7FF8000000000000) "CAST('NaN' AS FLOAT64)" ∧ !ok (double 0) "CAST('nan' AS FLOAT64)" ∧ !ok (null "TYPE_DOUBLE") "SAFE_CAST('nan' AS FLOAT64)" := by decide +kernel

/-- A JSON: what a text in it says is no number. -/
example : ["{\"a\": 1.5, \"id\": \"1e5-12345678901234567890\", \"b\": [true, -20]}", "{\"url\": \"https://a.b\", \"day\": \"2024-01-05\"}", "a.b"].all
      (readAlike .json ·.toList) ∧
    ["{\"a\": 1.2345678901234567}", "1e5", "[-0]", "1234567890123456789"].all (!readAlike .json ·.toList) := by decide +kernel

/-- Constants that are not compared: every text in them counts, for the types that are named as types only. -/
example : let whole (s : String) := (atoms s).any (allAlike []);
    whole "[DATE '2024-01-05', '2024-02-29']" ∧ whole "STRUCT(DATE '2024-01-31' AS d, 'Asia/Tokyo' AS zone_name)" ∧
    whole "ARRAY<STRUCT<d DATE, t TIME, s STRING>>[('2024-01-01', '10:00:00', '10%'), (DATE '2024-02-01', NULL, '2024-Q1'), (NULL, NULL, '0120-123-456')]" ∧
    whole "SELECT INTERVAL 7 DAY, INTERVAL '1-2 3 4:5:6.789' YEAR TO SECOND, 'delivered', JSON '{}', 'a.b 1e5', CAST(x AS INTERVAL)" ∧
    whole "SELECT SUM(x) OVER (ORDER BY y RANGE BETWEEN 1 PRECEDING AND CURRENT ROW), '[a-z]+', 1e-3, CAST(y AS NUMERIC), a < b, 'x'" ∧
    whole "SELECT SUM(x) OVER (ORDER BY y RANGE BETWEEN 1 PRECEDING AND CURRENT ROW), '[a-z]+', 1e-3, a < b, numeric, '5e-10'" ∧
    whole "SELECT CAST(0 AS INT64) FROM t WHERE note = '1/2 Europe/Paris' OR REGEXP_CONTAINS(note, r'^\\d+$')" ∧
    !whole "[TIMESTAMP '2024-01-05 10:00:00.0000000+00']" ∧ !whole "[CAST(CAST(5e-10 AS FLOAT64) AS NUMERIC)]" ∧
    ["[CAST(-0.0 AS STRING)]", "CAST(-0e0 AS STRING)", "CAST(-(0.0) AS STRING)", "CAST(- (CAST(0 AS FLOAT64)) AS STRING)", "CAST(-CAST('0' AS FLOAT64) AS STRING)"].all (!whole ·) ∧
    ["[CAST(-0 AS STRING)]", "SELECT a - b > 0.0, CAST(c AS STRING)"].all (whole ·) ∧ whole "[CAST(0.0 AS STRING), CAST(-1.5 AS STRING)]" ∧ !whole "CAST(STRUCT('12345678901e-10' AS int64) AS STRUCT<x NUMERIC>)" ∧
    whole "[STRUCT(1 AS a, NUMERIC '0.5' AS r), (2, 1e-3)]" ∧ !whole "ARRAY<DATETIME>['2024-01-05 10:00:00.\\x30000000']" ∧ !whole "ARRAY<STRUCT<a NUMERIC>>[STRUCT('5e-10')]" := by decide +kernel

/-- Observed: the text of a zero with a minus depends on the place, `-1e-400` and the FLOAT64 of `NUMERIC '0'` included. -/
example : let whole (s : String) := (atoms s).any (allAlike []);
    ["CAST(-1e-400 AS STRING)", "CAST(CAST('-1e-400' AS FLOAT64) AS STRING)", "CAST(-CAST(NUMERIC '0' AS FLOAT64) AS STRING)", "CAST(-CAST(0x0 AS FLOAT64) AS STRING)"].all (!whole ·) ∧
    ["CAST(1e-400 AS STRING)", "CAST(CAST('-1e-300' AS FLOAT64) AS STRING)", "SELECT DATE '2024-01-10', CAST(x AS FLOAT64) - y, CAST(z AS STRING), 0"].all (whole ·) := by decide +kernel

/-- A range counts for the type of its bounds: a bound with a time is no DATE. -/
example : let whole (s : String) := (atoms s).any (allAlike []);
    ["RANGE<DATE> '[2020-01-01, 2020-01-02)'", "SAFE_CAST('[2020-01-01, 2020-01-02)' AS RANGE<DATETIME>)", "[RANGE<TIMESTAMP> '[2020-01-01 00:00:00+09, NULL)', NULL]",
      "RANGE<DATETIME> '[2020-01-01 00:00:00, 2020-01-02 00:00:00)'"].all (whole ·) ∧
    ["SAFE_CAST('[2020-01-01 00:00:00, 2020-01-02 00:00:00)' AS RANGE<DATE>)", "ARRAY<RANGE<DATETIME>>['[2020-01-01 00:00:00+09, 2020-01-02)']"].all (!whole ·) := by decide +kernel
end

end Flowtract.GoogleSql.Tree
