import Flowtract.GoogleSql.Tree.Constant
import Flowtract.GoogleSql.Tree.Sem
import Flowtract.GoogleSql.Core.Builtin.Cast
import Flowtract.GoogleSql.Core.Builtin.Json

/-!
# Flowtract.GoogleSql.Tree.Folded — constants that the analyzer computed from a text

The analyzer computes the cast of a constant itself, and the module does not always compute what BigQuery does: it reads seven digits after the
point of a second, where BigQuery finds no time, and `5e-10` as the NUMERIC 0, where BigQuery finds 0.000000001 (observed). So the value in the answer
is compared with what the model makes of the same text (`Core.CastFact.readText`, `Core.dateOf?`), which is also what a cast of a column means.

* A constant that is one text or one number, with at most one type written at it, has exactly the value the model reads (`Folded.direct?`).
* In every other constant (an array, a STRUCT, a cast of a cast) no value is compared. Each text in it that a type is asked of has to be of a form that both
  read alike (`Folds.alike`): the form the model settles, without the two differences above.

Not compared: what is computed from a value and not from a text (`CAST(1.5 AS STRING)`), BYTES and GEOGRAPHY. Trusted: that the place of a constant covers its casts, as in
`Tree.Constant`.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)
open Flowtract.GoogleSql.Core (TextRead CastFact)

/-! ## The types a text is read as -/

/-- 意味: 文字列や数の書き方から値を作る変換の、先の型。STRING、BYTES、GEOGRAPHY は入らない。 -/
inductive Folds where
  | int | numeric | bignumeric | float | bool | date | time | datetime | timestamp | interval | range | json
  deriving DecidableEq, Repr

/-- 意味: SQL に書かれた型の名前（大文字）が表す型。 -/
def Folds.ofWord? (w : String) : Option Folds :=
  [("INT64", .int), ("INT", .int), ("SMALLINT", .int), ("INTEGER", .int), ("BIGINT", .int), ("TINYINT", .int), ("BYTEINT", .int),
    ("NUMERIC", .numeric), ("DECIMAL", .numeric), ("BIGNUMERIC", .bignumeric), ("BIGDECIMAL", .bignumeric), ("FLOAT64", .float), ("BOOL", .bool),
    ("BOOLEAN", .bool), ("DATE", .date), ("TIME", .time), ("DATETIME", .datetime), ("TIMESTAMP", .timestamp), ("INTERVAL", .interval),
    ("RANGE", .range), ("JSON", Folds.json)].lookup w

/-- 意味: 解析器の答えの中での型の名前が表す型。 -/
def Folds.ofKind? (k : String) : Option Folds :=
  [("TYPE_INT64", .int), ("TYPE_NUMERIC", .numeric), ("TYPE_BIGNUMERIC", .bignumeric), ("TYPE_DOUBLE", .float), ("TYPE_BOOL", .bool), ("TYPE_DATE", .date),
    ("TYPE_TIME", .time), ("TYPE_DATETIME", .datetime), ("TYPE_TIMESTAMP", .timestamp), ("TYPE_INTERVAL", .interval), ("TYPE_RANGE", .range),
    ("TYPE_JSON", Folds.json)].lookup k

/-- 意味: 文字列を、その型の値として、モデルが読んだ結果。TIMESTAMP の終わりには、規則の分かっているタイムゾーンの名前も書ける。RANGE と JSON は、
ここでは読まない。 -/
def Folds.reads : Folds → List Char → TextRead
  | .int, s => CastFact.stringToInt.readText s
  | .numeric, s => CastFact.stringToNumeric.readText s
  | .bignumeric, s => CastFact.stringToBignumeric.readText s
  | .float, s => CastFact.stringToFloat.readText s
  | .bool, s => .ofOption (Core.CastFn.boolOf? (String.ofList s))
  | .date, s => .ofOption ((Core.dateOf? s).map .date)
  | .time, s => CastFact.stringToTime.readText s
  | .datetime, s => CastFact.stringToDatetime.readText s
  | .timestamp, s => match Core.readTimestamp s with
    | .unsettled => match Core.instantOf (String.ofList s) with
      | some t => .value (.timestamp t)
      | none => .unsettled
    | r => r
  | .interval, s => CastFact.stringToInterval.readText s
  | .range, _ | .json, _ => .unsettled

/-! ## Forms that the module and BigQuery read alike -/

/-- 意味: 読んだ結果が決まっていること。 -/
def isSettled : TextRead → Bool
  | .unsettled => false
  | _ => true

/-- 意味: 読んだ結果が値であること。 -/
def isValue : TextRead → Bool
  | .value _ => true
  | _ => false

/-- 意味: 小数点の後に、数字が 7 つ以上続く所があること。 -/
def longFraction : List Char → Bool
  | [] => false
  | c :: s => (c == '.' && decide (6 < (s.takeWhile Char.isDigit).length)) || longFraction s

/-- 意味: 指数が負の数の書き方をしているかもしれないこと。数字か符号か小数点か空白で始まり、`e-` か `E-` がある。 -/
def negativeExponent (s : List Char) : Bool :=
  s.head?.any (fun c => c.isDigit || Core.isBlank c || ['+', '-', '.'].contains c) && (s.zip s.tail).any fun (a, b) => (a == 'e' || a == 'E') && b == '-'

/-- 意味: 文字列が、日付（4 桁か 5 桁の数字と `-`）か時刻（1 桁か 2 桁の数字と `:`）の始まり方をしていること。空白と符号は飛ばして見る。 -/
def startsDated (s : List Char) : Bool :=
  let s := s.dropWhile fun c => Core.isBlank c || c == '+' || c == '-'
  let n := (s.takeWhile Char.isDigit).length
  match s.dropWhile Char.isDigit with
  | '-' :: _ => n == 4 || n == 5
  | ':' :: _ => n == 1 || n == 2
  | _ => false

/-- 意味: 文字列が、日付か時刻としてモデルが読める形をしているか、日付や時刻の始まり方をしていないこと。 -/
def plainDated (s : List Char) : Bool :=
  !startsDated s || [Folds.date, .time, .datetime, .timestamp].any fun t => isValue (t.reads s)

/-- 意味: 範囲の文字列が、読み方の決まる形をしているか、範囲の始まり方をしていないこと。 -/
def plainRange (s : List Char) : Bool :=
  !(s.head?.any fun c => c == '[' || Core.isBlank c) || [Core.RangeOf.date, .datetime, .timestamp].any fun r => isSettled (Core.readRange r s)

/-- **A form of which it is known that the module reads it as BigQuery does.**

意味: 文字列 `s` を型の値として読んだ結果が、解析器と BigQuery で同じになると分かっている形であること。

* 数と BOOL — モデルでの読み方が決まっている。NUMERIC と BIGNUMERIC では、さらに、指数が負でない
* 日付と時刻 — モデルが読める形か、日付や時刻の始まり方をしていない
* INTERVAL — 数字、符号、`:`、`.`、空白だけから成り、小数点の後は 6 桁まで
* JSON — 桁の多い数が無い -/
def Folds.alike (t : Folds) (s : List Char) : Bool := match t with
  | .int | .float | .bool => isSettled (t.reads s)
  | .numeric | .bignumeric => isSettled (t.reads s) && !negativeExponent s
  | .date | .time | .datetime | .timestamp => plainDated s
  | .range => plainRange s && plainDated s
  | .interval => s.all (fun c => c.isDigit || [' ', '-', '+', ':', '.'].contains c) && !longFraction s
  | .json => !Core.wideNumber 0 s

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
解析器の受け付けないものなら「なし」。 -/
def atomsFrom (n : List Char) : List Lex.Piece → Option (List Atom)
  | [] => some (done n)
  | p :: ps =>
    if n ≠ [] ∧ (p.kind = .word ∨ p.is '.' = true ∨
        ((p.is '-' = true ∨ p.is '+' = true) ∧ (n.getLast? = some 'e' ∨ n.getLast? = some 'E') ∧ (n.take 2).map Char.toLower ≠ ['0', 'x'])) then
      atomsFrom (n ++ p.chars) ps
    else if p.is '.' = true ∨ (p.kind = .word ∧ p.chars.head?.any Char.isDigit = true) then (atomsFrom p.chars ps).map (done n ++ ·)
    else match p.kind with
      | .text => p.value?.bind fun v => (atomsFrom [] ps).map fun r => done n ++ joined v r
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

/-- 意味: 定数の中の、文字列か数の 1 つ。`type` は、すぐ外に書かれている型。無いか、値を文字列から作らない型なら「なし」。 -/
structure FoldSource where
  chars : List Char
  quoted : Bool
  type : Option Folds
  deriving DecidableEq, Repr

/-- 意味: 型が `T '…'` の形で前に書かれているか、`… AS T` の形で後に書かれているときの、その型。 -/
def typeBeside (before : Option Atom) (after : List Atom) : Option Folds := match before, after with
  | some (.word w), rest => match Folds.ofWord? w with
    | some t => some t
    | none => typeAfter rest
  | _, rest => typeAfter rest
where
  typeAfter : List Atom → Option Folds
    | .word "AS" :: .word w :: _ => Folds.ofWord? w
    | _ => none

/-- 意味: 定数の中の、文字列と数の、すべて。`before` は、すぐ前の字句。 -/
def sourcesFrom (before : Option Atom) : List Atom → List FoldSource
  | [] => []
  | a :: rest => (match a with
      | .text s => [⟨s, true, typeBeside before rest⟩]
      | .number s => [⟨s, false, typeBeside none rest⟩]
      | _ => []) ++ sourcesFrom (some a) rest

/-- 意味: 字句の並びに書かれている型の、すべて。 -/
def namedFolds (ts : List Atom) : List Folds := ts.filterMap fun
  | .word w => Folds.ofWord? w
  | _ => none

/-- 意味: 文字列か数を読む型の候補。すぐ外に型が書かれていれば、それだけ。書かれていなければ、`all` のすべて。引用符の無い数は、NUMERIC と
BIGNUMERIC としてだけ、書かれた文字から読み直される。 -/
def FoldSource.asked (all : List Folds) (x : FoldSource) : List Folds :=
  (x.type.elim all fun t => [t]).filter fun t => x.quoted || t = .numeric || t = .bignumeric

/-- 意味: 定数の中のどの文字列と数も、読まれうるどの型でも、解析器と BigQuery が同じに読むと分かっている形であること。`own` は、定数の型の中の型。 -/
def allAlike (own : List Folds) (ts : List Atom) : Bool :=
  (sourcesFrom none ts).all fun x => (x.asked (own ++ namedFolds ts)).all (·.alike x.chars)

/-! ## The value of a constant -/

/-- 意味: 符号の無い数か、符号の付いた数。 -/
def signedNumber? : List Atom → Option (List Char)
  | [.number n] => some n
  | [.sign '-', .number n] => some ('-' :: n)
  | [.sign '+', .number n] => some n
  | _ => none

/-- **A constant that is one text or one number.**

意味: 定数が、1 つの文字列か数だけから成るなら、その文字の並びと、書かれている型。`'…'`、`T '…'`、`CAST(… AS T)`、`SAFE_CAST(… AS T)` と、文字列の代わりに数を
書いたもの。ほかの書き方では「なし」。 -/
def direct? : List Atom → Option (List Char × Option String)
  | [.text s] => some (s, none)
  | [.word w, .text s] => some (s, some w)
  | .word c :: .sign '(' :: rest =>
    if c ≠ "CAST" ∧ c ≠ "SAFE_CAST" then none else match rest.reverse with
      | .sign ')' :: .word w :: .word "AS" :: x => match x.reverse with
        | [.text s] => some (s, some w)
        | x => (signedNumber? x).map (·, some w)
      | _ => none
  | ts => (signedNumber? ts).map (·, none)

/-- 意味: 答えの中の、定数の型に現れる型の、すべて。 -/
def ownFolds (l : Msg) : List Folds := match (oneMsg l "value").bind (oneMsg · "type") with
  | some t => (enumsIn t).filterMap Folds.ofKind?
  | none => []

/-- 意味: 答えの中の、定数の値。配列、STRUCT、範囲と、値の書き方が分からないものでは「なし」。 -/
def scalarValue? (l : Msg) : Option Core.Value := do
  match ← (oneMsg l "value").bind (oneMsg · "value") with
  | .mk _ [] => some none
  | .mk _ [(f, [v])] => match f, v with
    | "int64_value", .int i => some (some (.int i))
    | "bool_value", .bool b => some (some (.bool b))
    | "double_value", .double b => (Lit.double b).value?
    | "date_value", .int d => some (some (.date d))
    | _, v => (Encoded.datum? ⟨f, eraseVal v⟩).map some
  | _ => none

/-- 意味: 文字列を読んだ結果が、定数の値であること。読めない文字列では、値は NULL である。 -/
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

* 1 つの文字列か数だけから成り（`direct?`）、書かれた型が定数の型で、値が、モデルが同じ文字を読んだ値である。読めない文字では、値は NULL である
* 中のどの文字列と数も、解析器と BigQuery が同じに読むと分かっている形をしている（`allAlike`） -/
def FoldedAs (l : Msg) (ts : List Atom) : Prop :=
  (∃ s w t v, direct? ts = some (s, w) ∧ ownFolds l = [t] ∧ (∀ w' ∈ w, Folds.ofWord? w' = some t) ∧ scalarValue? l = some v ∧ TextShows (t.reads s) v) ∨
    (¬ (∃ s w t, direct? ts = some (s, w) ∧ ownFolds l = [t] ∧ (∀ w' ∈ w, Folds.ofWord? w' = some t) ∧ isSettled (t.reads s) = true) ∧ allAlike (ownFolds l) ts = true)

/-- 意味: `FoldedAs` の検査。 -/
def foldedAs (l : Msg) (ts : List Atom) : Bool := match direct? ts, ownFolds l with
  | some (s, w), [t] =>
    if w.all (Folds.ofWord? · == some t) && isSettled (t.reads s) then (scalarValue? l).any fun v => decide (TextShows (t.reads s) v)
    else allAlike [t] ts
  | _, own => allAlike own ts

theorem foldedAs_sound {l : Msg} {ts : List Atom} (h : foldedAs l ts = true) : FoldedAs l ts := by
  unfold foldedAs at h
  split at h
  · rename_i s w t hd ho
    split at h
    · rename_i hc
      obtain ⟨hw, _⟩ := Bool.and_eq_true_iff.1 hc
      cases hv : scalarValue? l with
      | none => rw [hv] at h; cases h
      | some v =>
        rw [hv] at h
        exact .inl ⟨s, w, t, v, hd, ho, fun w' hm => by cases hm; simpa using hw, hv, of_decide_eq_true h⟩
    · rename_i hc
      refine .inr ⟨?_, by rw [ho]; exact h⟩
      rintro ⟨s', w', t', hd', ho', hw, hs⟩
      rw [hd] at hd'; rw [ho] at ho'
      cases hd'; cases ho'
      refine hc (Bool.and_eq_true_iff.2 ⟨?_, hs⟩)
      cases w with
      | none => rfl
      | some w => simpa using hw w rfl
  · rename_i hn
    refine .inr ⟨?_, h⟩
    rintro ⟨s, w, t, hd, ho, _⟩
    exact hn s w t hd ho

/-- **What is accepted of the value of a constant.**

意味: 文 `sql` の中の定数 `l` の値が、モデルが同じ文字を読んだ値と違わないと分かっていること。書かれた場所があれば、その文字列で決める（`FoldedAs`）。場所の無い、型が書かれた
定数では、文の全体で、どの文字列と数も、解析器と BigQuery が同じに読む形であること。型の書かれていない、場所の無い定数は、文字列から作られていない。 -/
def ValueAgrees (sql : String) (l : Msg) : Prop := match placeOf l with
  | some p => ∃ t ts, textAt sql p = some t ∧ atoms t = some ts ∧ FoldedAs l ts
  | none => l.get? "has_explicit_type" = some [.bool true] → ∃ ts, atoms sql = some ts ∧ allAlike [] ts = true

/-- 意味: 1 つの定数を、値のために断る理由。受け入れるなら「なし」。 -/
def foldedReason (sql : String) (l : Msg) : List ReadRefusal := match placeOf l with
  | some p => match textAt sql p with
    | some t => if (atoms t).any (foldedAs l) then [] else [.folded t]
    | none => [.folded ""]
  | none => if l.get? "has_explicit_type" = some [.bool true] ∧ (atoms sql).any (allAlike []) = false then [.folded ""] else []

/-- 意味: 答えの中の定数を、値のために断る理由の、すべて。STRUCT の型の変換は、途中の型が定数の場所の文字列に現れないので、文に STRUCT の型があれば、文の全体を
見る。 -/
def foldedReasons (sql : String) (m : Msg) : List ReadRefusal :=
  (literals m).flatMap (foldedReason sql) ++
    if !(typedInStruct m).isEmpty && namesStruct sql.toList && !(atoms sql).any (allAlike []) then
      (typedInStruct m).map fun l => .folded (((placeOf l).bind (textAt sql)).getD "")
    else []

/-- 題名: 断る理由が無ければ、答えの中のどの定数の値も、モデルが同じ文字を読んだ値と違わないと分かっている

変数:
* `sql` — 解析した文
* `m` — 解析器の答え
* `l` — その中の、どの深さかにある定数 -/
theorem folded_ok {sql : String} {m : Msg} (h : foldedReasons sql m = []) : ∀ l ∈ literals m, ValueAgrees sql l := by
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
  · intro he
    split at h
    · cases h
    · rename_i hc
      cases hx : atoms sql with
      | none => exact absurd ⟨he, by rw [hx]; rfl⟩ hc
      | some ts =>
        refine ⟨ts, rfl, ?_⟩
        cases ha : allAlike [] ts with
        | true => rfl
        | false => exact absurd ⟨he, by rw [hx]; exact ha⟩ hc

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

/-- Texts that are not compared, because the constant is more than one text. -/
example : let whole (s : String) := (atoms s).any (allAlike []);
    whole "[DATE '2024-01-05', '2024-02-29']" ∧ whole "STRUCT(DATE '2024-01-31' AS d, 'Asia/Tokyo' AS zone_name)" ∧ whole "[('2024-01-01', '10%'), (DATE '2024-02-01', 'x')]" ∧
    whole "CAST(CAST('2024-01-05 10:00:00 Europe/Paris' AS TIMESTAMP) AS DATE)" ∧ whole "INTERVAL '1-2 3 4:5:6.789' YEAR TO SECOND" ∧
    whole "SELECT CAST(0 AS INT64) FROM t WHERE note = '1/2 Europe/Paris' OR REGEXP_CONTAINS(note, r'^\\d+$')" ∧
    !whole "CAST(TIMESTAMP '2024-01-05 10:00:00.0000000+00' AS STRING)" ∧ !whole "CAST(CAST('5e-10' AS NUMERIC) AS STRING)" ∧
    !whole "CAST(CAST('2024-01-05 10:00:00.\\x30000000' AS STRING) AS DATETIME)" ∧ !whole "CAST(CAST(5e-10 AS NUMERIC) AS STRING)" := by decide +kernel
end

end Flowtract.GoogleSql.Tree
