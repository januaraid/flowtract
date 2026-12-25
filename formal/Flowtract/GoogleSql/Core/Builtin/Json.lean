import Flowtract.GoogleSql.Core.Builtin.Cast
import Flowtract.GoogleSql.Core.Builtin.JsonDepth

/-!
# Flowtract.GoogleSql.Core.Builtin.Json — functions that make, read and change JSON

Source of all entries: the page "JSON functions" of the documentation (the rules of each function, "JSON encodings",
"JSONPath format"), and "JSON subscript operator" of the page "Operators".

JSON_REMOVE of a JSON that is NULL is NULL by the source (`reference_impl/function.cc`); the page does not say it.

How deep a JSON can be nested is in `Core.Builtin.JsonDepth`.

A JSON value is held as its text. Known are the results for texts whose meaning needs no JSON parser: `null`, `true`,
`false`, a whole number of INT64 written without a point or exponent, and a string without an escape. Everything else is
open, with the documented facts. The functions take no STRUCT, RANGE or GEOGRAPHY: a value of the model does not carry the
names of the fields, nor the type of the ends of a range, and the encoding depends on them.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: JSON を作り、読み、変える関数。 -/
inductive JsonFact where
  | toJson
  | toJsonString
  | parseJson
  /-- JSON_VALUE and JSON_EXTRACT_SCALAR; JSON_QUERY and JSON_EXTRACT; and so on. `old` is the function with the older way
  to write a key in a path. -/
  | value (old : Bool)
  | query (old : Bool)
  | valueArray (old : Bool)
  | queryArray (old : Bool)
  | subscript
  | jsonType
  | toBool
  | toInt
  | toFloat
  | toText
  | laxBool
  | laxInt
  | laxFloat
  | laxText
  | array
  | object
  | set
  | arrayAppend
  | arrayInsert
  | remove
  | stripNulls
  | keys
  | flatten
  deriving DecidableEq, Repr

/-! ## Texts of JSON values -/

/-- 意味: JSON の文字列の中に、そのまま書く文字。引用符、`\`、制御文字と、改行とみなされる文字は、含まない。 -/
def jsonPlain (c : Char) : Bool :=
  let n := c.toNat
  decide (0x20 ≤ n ∧ c ≠ '"' ∧ c ≠ '\\' ∧ (n < 0x7F ∨ 0xA0 ≤ n) ∧ n ≠ 0x2028 ∧ n ≠ 0x2029)

def quoted (cs : List Char) : List Char := '"' :: cs ++ ['"']

/-- 意味: NULL、真偽、文字列、日付、時刻などの、JSON での書き方。ほかの値では「なし」。NULL は `null`、日付と時刻は、間に `T` を置いて引用符で囲む。時点の終わりには `Z` を付ける。 -/
def plainJson : Value → Option (List Char)
  | none => some "null".toList
  | some (.bool b) => some (if b then "true".toList else "false".toList)
  | some (.str s) => if s.toList.all jsonPlain then some (quoted s.toList) else none
  | some (.date d) => some (quoted (dateChars d))
  | some (.datetime t) => some (quoted (dateChars (t / dayMicros) ++ 'T' :: timeChars (t % dayMicros).toNat))
  | some (.timestamp t) => some (quoted (dateChars (t / dayMicros) ++ 'T' :: timeChars (t % dayMicros).toNat ++ ['Z']))
  | some (.time t) => some (quoted (timeChars t.toNat))
  | _ => none

/-- 2⁵³: whole numbers up to it are numbers in the text of TO_JSON_STRING, the others texts. -/
def jsonExact : Nat := 2 ^ 53

/-- 意味: TO_JSON_STRING での、配列でない値の書き方。整数は、絶対値が 2⁵³ 以下なら数として、超えれば引用符で囲んで書く。NUMERIC と BIGNUMERIC は、そのうち整数だけを数として書く。 -/
def scalarJsonString : Value → Option (List Char)
  | some (.int i) => some (if i.natAbs ≤ jsonExact then intChars i else quoted (intChars i))
  | some (.numeric n) => some (decimal 9 n)
  | some (.bignumeric n) => some (decimal 38 n)
  | some (.float x) =>
    if x.isNaN then some (quoted "NaN".toList) else if x.isInf then none
    else if (Float.Model.ofInt 0).beq x then none
    else match writeFloat x with
      | .value (.str s) => some s.toList
      | _ => none
  | v => plainJson v
where
  decimal (scale : Nat) (n : Int) : List Char :=
    if n % (10 ^ scale : Nat) = 0 ∧ n.natAbs ≤ jsonExact * 10 ^ scale then decimalChars scale n else quoted (decimalChars scale n)

/-- 意味: TO_JSON での、配列でない値の書き方。整数は、いつも数として書く。 -/
def scalarJson : Value → Option (List Char)
  | some (.int i) => some (intChars i)
  | v => plainJson v

/-- Elements with a comma between them. -/
def commas : List (List Char) → List Char
  | [] => []
  | [a] => a
  | a :: as => a ++ ',' :: commas as

/-- 意味: 配列なら、要素の書き方を並べて `[ ]` で囲む。ほかの値は、`one` の書き方。 -/
def jsonOf (one : Value → Option (List Char)) : Value → Option (List Char)
  | some (.arr xs) => (xs.mapM one).map fun cs => '[' :: commas cs ++ [']']
  | v => one v

/-- 意味: JSON の文字列が表す値の種類の名前。最初の空白でない文字から決まる。 -/
def jsonKind (s : String) : Option String :=
  match s.toList.dropWhile fun c => c = ' ' || c = '\t' || c = '\n' || c = '\r' with
  | '{' :: _ => some "object"
  | '[' :: _ => some "array"
  | '"' :: _ => some "string"
  | 't' :: _ | 'f' :: _ => some "boolean"
  | 'n' :: _ => some "null"
  | c :: _ => if c = '-' ∨ c.isDigit = true then some "number" else none
  | [] => none

/-- 意味: JSON の文字列が、そのまま読める値（`null`、真偽、INT64 の整数、特別な書き方を含まない文字列）なら、その値。 -/
def jsonScalar (s : String) : Option Value :=
  if s = "null" then some none else if s = "true" then some (some (.bool true)) else if s = "false" then some (some (.bool false)) else
  match s.toList with
  | '"' :: cs =>
    let inner := cs.dropLast
    if cs = inner ++ ['"'] ∧ inner.all jsonPlain = true then some (some (.str (String.ofList inner))) else none
  | cs => match readInt cs with
    | .value (.int i) => if intChars i = cs then some (some (.int i)) else none
    | _ => none

/-- 意味: 真偽、整数、文字列を、文字列として表したもの。NULL は NULL。 -/
def scalarText : Value → Option Value
  | none => some none
  | some (.bool b) => some (some (.str (if b then "true" else "false")))
  | some (.int i) => some (some (.str (String.ofList (intChars i))))
  | some (.str s) => some (some (.str s))
  | _ => none

/-! ## Paths -/

/-- What follows a key that ends with the quote `q`. The key is not empty and has no backslash. -/
def afterKey (q : Char) (cs : List Char) : Option (List Char) :=
  let inside (c : Char) := c != q && c != '\\'
  match cs.dropWhile inside with
  | c :: rest => if c = q ∧ (cs.takeWhile inside).isEmpty = false then some rest else none
  | [] => none

/-- The positions in the steps after the `$`. Without quotes a key has ASCII letters, digits, `_`, `-` and `:` (the last two by the source,
`json_internal.cc`, `kKeyLexer`; the page does not say it). With quotes it is `."key"`, and `['key']` for the older functions. The number bounds the steps. -/
def pathSteps (old : Bool) : Nat → List Char → Option (List Nat)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, '.' :: '"' :: cs => if old then none else match afterKey '"' cs with
    | some rest => pathSteps old n rest
    | none => none
  | n + 1, '.' :: cs =>
    let word (c : Char) := c.isAlphanum || c = '_' || c = '-' || c = ':'
    if (cs.takeWhile word).isEmpty then none else pathSteps old n (cs.dropWhile word)
  | n + 1, '[' :: '\'' :: cs =>
    if old then match afterKey '\'' cs with
      | some (']' :: rest) => pathSteps old n rest
      | _ => none
    else none
  | n + 1, '[' :: cs =>
    let digits := cs.takeWhile Char.isDigit
    match cs.dropWhile Char.isDigit with
    | ']' :: rest => if digits.isEmpty = false ∧ digits.length ≤ 9 then (pathSteps old n rest).map (Nat.ofDigitChars 10 digits 0 :: ·) else none
    | _ => none
  | _ + 1, _ :: _ => none

/-- 意味: 正しい書き方だと分かっている JSONPath の中の、番号の並び。`$` に続けて、`.名前`、`[番号]`、引用符で囲んだ名前（`."名前"`。`old` が真の、
古い関数では `['名前']`）だけを並べたものが当たる。ほかの書き方では「なし」。 -/
def pathIndices (old : Bool) (s : String) : Option (List Nat) :=
  match s.toList with
  | '$' :: cs => pathSteps old cs.length cs
  | _ => none

/-- 意味: JSONPath のうち、正しい書き方だと分かっているもの（古い関数を除く）。 -/
def plainPath (s : String) : Bool := (pathIndices false s).isSome

example : plainPath "$.\"order-id\"[3].x" ∧ plainPath "$.order-id" ∧ !plainPath "$['order-id']" ∧ (pathIndices true "$['a b'].c[12]") = some [12] ∧
    (pathIndices true "$.\"a\"").isNone ∧ !plainPath "$.\"a" ∧ !plainPath "$.\"\"" ∧ !plainPath "$.a.*" ∧ !plainPath "lax $.a" := by decide +kernel

example : plainPath "$" ∧ plainPath "$.class.students[0]" ∧ !plainPath "INVALID_JSONPath" ∧ !plainPath "$." ∧ !plainPath "$[a]" := by decide +kernel

namespace JsonFact

/-! ## Types -/

/-- The types of the values the encodings are known for. -/
def valueTypes : List SqlType :=
  let ts := [SqlType.bool, .int64, .numeric, .bignumeric, .float64, .string, .bytes, .date, .time, .datetime, .timestamp, .interval, .json]
  ts ++ ts.map .array

def withPath : List (List SqlType) := [[.string], [.json], [.string, .string], [.json, .string]]

/-- One path with a value, and the option of the function. -/
def change : List (List SqlType) := valueTypes.map fun t => [.json, .string, t, .bool]

/-- Names, or paths, each with a value; `last` are the types after them. -/
def pairs (last : List SqlType) : List SqlType → Bool
  | .string :: t :: ts => t ∈ valueTypes && pairs last ts
  | ts => ts == last

def changeMany : List SqlType → Bool
  | .json :: ts => pairs [.bool] ts
  | _ => false

/-- The types of the values where JSON_OBJECT has two names; with one name, or three and more, it takes all of `valueTypes`. -/
def twoTypes : List SqlType := [.bool, .int64, .numeric, .float64, .string, .date, .timestamp, .json]

def objectForms : List (List SqlType) :=
  [] :: valueTypes.map (fun t => [.string, t]) ++ (valueTypes.filter fun t => t matches .array _).map (fun t => [.array .string, t]) ++
    twoTypes.flatMap fun t => twoTypes.map fun u => [.string, t, .string, u]

/-- Values of one type, or five and more of any types. -/
def arrayForms : List (List SqlType) := [] :: valueTypes.flatMap fun t => (List.range 4).map fun n => List.replicate (n + 1) t

/-- 意味: JSON への変換が失敗しうる値。正確に表せない数を含みうる、NUMERIC と BIGNUMERIC。JSON は、そのまま写されるので、当たらない。 -/
def risky : Value → Bool
  | some (.numeric _) | some (.bignumeric _) => true
  | some (.arr xs) => xs.any fun
    | some (.numeric _) | some (.bignumeric _) => true
    | _ => false
  | _ => false

/-- With the flag TRUE a number JSON cannot hold is written as a text; with NULL the result is NULL.

意味: TO_JSON が失敗しうること。`wide` は、値の中に、正確に表せない数がありうること。失敗しうるのは、`stringify_wide_numbers` が無いか、
FALSE のときだけ。 -/
def wideFails (wide : Bool) : List Value → Bool
  | [_] | [_, some (.bool false)] => wide
  | _ => false

mutual
/-- 意味: 値の中のどの配列の長さも超えない数。JSON では、その文字列の長さを使う。 -/
def bulk : Datum → Nat
  | .json s => s.toList.length + 1
  | .arr xs => 1 + bulks xs
  | .struct xs => 1 + bulks xs
  | _ => 1
def bulk? : Option Datum → Nat
  | none => 1
  | some d => bulk d
def bulks : List (Option Datum) → Nat
  | [] => 0
  | x :: xs => bulk? x + bulks xs
end

/-- The arguments after the JSON: paths, each with a value, and the flag.

意味: 変更の並びが、JSON の配列を長くしうる量の上限。場所が、NULL でも、正しいと分かっているものでもないか、値の変換が失敗しうるなら「なし」。
`grows` が偽（JSON_SET）なら、場所の中の番号だけを数える。 -/
def changeSize (grows : Bool) : List Value → Option Nat
  | p :: v :: vs =>
    let positions : Option Nat := match p with
      | none => some 0
      | some (.str p) => (pathIndices false p).map fun is => is.foldl (· + ·) 0
      | _ => none
    if risky v then none
    else positions.bind fun n => (changeSize grows vs).map fun m => n + m + (if grows then bulk? v else 0)
  | [_] => some 0
  | [] => none

/-- The arrays of a JSON have fewer than 1,000,000 elements (`kJSONMaxArraySize` in the source of GoogleSQL; the page does not mention it).

意味: `JSON_SET`、`JSON_ARRAY_APPEND`、`JSON_ARRAY_INSERT` が失敗しうること。場所が正しいと分かっていないとき、値の変換が失敗しうるとき、
および、配列の要素が 1,000,000 個に届きうるとき。JSON_SET（`grows` が偽）で届くのは、場所の中の番号が大きいときだけ。 -/
def changeFails (grows : Bool) : List Value → Bool
  | j :: vs => match changeSize grows vs with
    | some n => decide (1000000 ≤ n + (if grows then bulk? j else 0))
    | none => true
  | [] => true

/-- 意味: `JSON_STRIP_NULLS` が失敗しうること。場所があって、正しいと分かっていないとき。 -/
def stripFails : List Value → Bool
  | _ :: some (.str p) :: _ => !plainPath p
  | _ => false

/-- 意味: 名前と値の並びから JSON を作るとき、失敗しうること。名前が NULL か、変換が失敗しうる値がある。名前の配列では、いつも真。 -/
def objectFails : List Value → Bool
  | [] => false
  | some (.str _) :: v :: vs => risky v || objectFails vs
  | _ => true

/-- A step of a path has two characters or more, so half the length of the path bounds the levels it can make. JSON_ARRAY_APPEND can make one more, the array
the value goes into.

意味: 場所と値の組の並びを JSON に書き込んで、新しくできうる最も深い段の深さ。場所の段の数は、その文字の数の半分を超えない。要素を加える関数（`grows` が真）で
は、1 段多くなりうる。場所が NULL の組は、何も変えない。 -/
def changeDepth (grows : Bool) : List Value → Nat
  | some (.str p) :: v :: vs => max (p.toList.length / 2 + (if grows then 1 else 0) + nestings [v]) (changeDepth grows vs)
  | _ :: _ :: vs => changeDepth grows vs
  | _ => 0

/-- 意味: `JSON_SET`、`JSON_ARRAY_APPEND`、`JSON_ARRAY_INSERT` が、入れ子の深さの上限を超えて失敗しうること。 -/
def changeDeep (grows : Bool) (vs : List Value) : Bool := decide (valueDepth < changeDepth grows (vs.drop 1))

/-- 意味: 場所と値の組の並びを書き込んだ JSON の深さの上限。もとの JSON と、新しくできうる段の、深い方。 -/
def changedNesting (grows : Bool) (vs : List Value) : Nat := max (nestings (vs.take 1)) (changeDepth grows (vs.drop 1))

/-- 意味: TO_JSON が、入れ子の深さの上限を超えて失敗しうること。JSON の値は、そのまま写されるので、当たらない。 -/
def valueDeep : List Value → Bool
  | some (.json _) :: _ => false
  | v :: _ => tooDeep 0 [v]
  | [] => false

/-- 題名: JSON を含まない型の値の TO_JSON は、入れ子の深さでは失敗しない -/
theorem valueDeep_typed {vs : List Value} {ts : List SqlType} (h : Row.Typed vs ts) (hl : typeLevels ts ≤ valueDepth) : valueDeep vs = false := by
  have key := nestings_le_types h hl
  match vs with
  | [] => rfl
  | none :: _ => rfl
  | some d :: vs =>
    have : tooDeep 0 [some d] = false := tooDeep_of_le (n := valueDepth) (by simp only [nestings] at key ⊢; omega) (by omega)
    cases d <;> first | rfl | exact this

/-- 題名: 短い場所に、深さの分かっている値を書き込んでも、JSON の入れ子の深さの上限を超えない -/
theorem changeDeep_one {grows : Bool} {j v : Value} {p : String} {n : Nat} (hv : nestings [v] ≤ n)
    (hn : p.toList.length / 2 + 1 + n ≤ valueDepth) : ∀ {rest : List Value}, rest.length ≤ 1 → changeDeep grows (j :: some (.str p) :: v :: rest) = false
  | [], _ => by
    simp only [changeDeep, List.drop_succ_cons, List.drop_zero, changeDepth, decide_eq_false_iff_not]
    split <;> omega
  | [r], _ => by
    have h0 : changeDepth grows [r] = 0 := by cases r with | none => rfl | some d => cases d <;> rfl
    simp only [changeDeep, List.drop_succ_cons, List.drop_zero, changeDepth, h0, decide_eq_false_iff_not]
    split <;> omega

/-- 意味: 2 番目の引数の JSONPath が、正しい書き方だと分かっていないこと。無ければ `$` とみなすので、偽。`old` は、古い関数であること。 -/
def badPath (old : Bool) : List Value → Bool
  | [_, some (.str p)] => (pathIndices old p).isNone
  | [_] => false
  | _ => true

/-! ## Known values -/

private abbrev Known := List Value → Option (Except Err Value)
private def give (v : Value) : Option (Except Err Value) := some (.ok v)
private def fail : Option (Except Err Value) := some (.error .argument)
private def json (cs : List Char) : Option (Except Err Value) := give (some (.json (String.ofList cs)))

def knownToJson : Known
  | [v] | [v, some (.bool false)] => match v with
    | some (.json s) => give (some (.json s))
    | v => (jsonOf scalarJson v).bind json
  | [_, none] => give none
  | _ => none

def knownToJsonString : Known
  | [v] => (jsonOf scalarJsonString v).bind fun cs => give (some (.str (String.ofList cs)))
  | [_, none] => give none
  | _ => none

def parseMode (s : String) : Bool := s = "exact" || s = "round"

def knownParse : Known
  | [some (.str s)] => (jsonScalar s).bind fun _ => give (some (.json s))
  | [some (.str s), some (.str m)] => if parseMode m then (jsonScalar s).bind fun _ => give (some (.json s)) else none
  | _ => none

/-- The value at `$`: the text of a scalar, NULL for an object, an array and `null`. -/
def knownValue : Known
  | [some (.json s)] | [some (.json s), some (.str "$")] =>
    if jsonKind s = some "object" ∨ jsonKind s = some "array" then give none else (jsonScalar s).bind fun v => (scalarText v).bind give
  | [some (.str s)] | [some (.str s), some (.str "$")] => (jsonScalar s).bind fun v => (scalarText v).bind give
  | _ => none

def knownQuery : Known
  | [some (.json s), some (.str "$")] => give (some (.json s))
  | [some (.str "null"), some (.str "$")] => give none
  | _ => none

/-- An array is needed at `$`. -/
def knownArray : Known
  | [some (.json s)] | [some (.json s), some (.str "$")] =>
    if (jsonKind s).isSome ∧ jsonKind s ≠ some "array" then give none else none
  | _ => none

def knownSubscript : Known
  | [some (.json s), some (.int i)] =>
    if i < 0 ∨ ((jsonKind s).isSome ∧ jsonKind s ≠ some "array") then give none else none
  | [some (.json s), some (.str _)] => if (jsonKind s).isSome ∧ jsonKind s ≠ some "object" then give none else none
  | _ => none

/-- 意味: JSON の値が種類 `kind` でなければ失敗。そうであって、そのまま読める値なら、`f` の値。 -/
def strictly (kind : String) (f : Datum → Value) (s : String) : Option (Except Err Value) :=
  match jsonKind s with
  | some k => if k = kind then match jsonScalar s with
      | some (some d) => give (f d)
      | _ => none
    else fail
  | none => none

def knownText : Known
  | [some (.json s)] => strictly "string" some s
  | [some (.date d)] => give (some (.str (String.ofList (dateChars d))))
  | [some (.datetime t)] => give (some (.str (String.ofList (datetimeChars t))))
  | [some (.timestamp t)] => give (some (.str (String.ofList (timestampChars t))))
  | _ => none

/-- A whole number as FLOAT64, where FLOAT64 has it exactly. -/
def exactFloat (i : Int) : Option (Except Err Value) := if i.natAbs ≤ jsonExact then give (some (.float (.ofInt i))) else none

def knownFloat : Known
  | [some (.json s)] | [some (.json s), some (.str "round")] | [some (.json s), some (.str "exact")] =>
    match jsonKind s, jsonScalar s with
    | some "number", some (some (.int i)) => exactFloat i
    | some "number", _ | none, _ => none
    | _, _ => fail
  | _ => none

/-- 意味: 緩い変換の値。オブジェクト、配列、`null` では NULL、そのまま読める値では `f` の値。 -/
def loosely (f : Datum → Option (Except Err Value)) : Known
  | [some (.json s)] =>
    if jsonKind s = some "object" ∨ jsonKind s = some "array" ∨ jsonKind s = some "null" then give none else
    match jsonScalar s with
    | some (some d) => f d
    | _ => none
  | _ => none

/-- 意味: 1 つの場所の変更の値。JSON が NULL なら NULL、場所か指定が NULL なら、もとの JSON のまま。 -/
def knownChange : Known
  | [j, p, v, flag] =>
    let ok := !risky v && (match p with | some (.str p) => plainPath p | _ => true)
    if ok && (j.isNone || p.isNone || flag.isNone) then give j else none
  | _ => none

/-- 意味: 取り除く場所が、NULL か、正しいと分かっている `$` でない場所であること。 -/
def removable : Value → Bool
  | some (.str p) => plainPath p && p ≠ "$"
  | none => true
  | _ => false

def knownRemove : Known
  | j :: ps => if ps.all removable && (j.isNone || ps.all (·.isNone)) then give j
    else if j.isSome && ps.any (· = some (.str "$")) then fail else none
  | [] => none

/-- The path is checked before the JSON (`reference_impl/functions/json.cc`), so NULL is certain only where the path is absent,
NULL or known to be right.

意味: `JSON_STRIP_NULLS` の、分かっている値。場所が無いか、NULL か、正しいと分かっているときに限り、JSON が NULL なら NULL、場所か指定のどれかが
NULL なら、もとの JSON のまま。 -/
def knownStrip : Known
  | j :: ps =>
    let ok := match ps with | some (.str p) :: _ => plainPath p | _ => true
    if ok && (j.isNone || ps.any (·.isNone)) then give j else none
  | [] => none

def keysMode (s : String) : Bool := s = "strict" || s = "lax" || s = "lax recursive"

def depthOk : Value → Bool
  | some (.int n) => decide (0 < n)
  | none => true
  | _ => false

def keysFail : List Value → Bool
  | [_] => false
  | [_, d] => !depthOk d
  | [_, d, some (.str m)] => !(depthOk d && keysMode m)
  | [_, d, none] => !depthOk d
  | _ => true

def knownKeys : Known
  | none :: vs => if keysFail (none :: vs) then none else give none
  | [some _, d, none] => if depthOk d then give none else none
  | [some (.json _), some (.int n)] | [some (.json _), some (.int n), some _] => if n ≤ 0 then fail else none
  | _ => none

/-- 意味: 要素に NULL の無い配列であること。 -/
def noNull : Datum → Bool
  | .arr xs => xs.all (·.isSome)
  | _ => false

def kinds : List String := ["object", "array", "string", "number", "boolean", "null"]

/-- 意味: 結果の JSON が、`n` 段より深くないこと。結果が配列なら、配列の段も数える。値を定めている引数では、その値も当たる。 -/
def shallow (known : Known) (n : List Value → Nat) (vs : List Value) (d : Datum) : Bool :=
  (match known vs with | some (.ok (some e)) => decide (d = e) | _ => false) || decide (nesting d ≤ n vs)

theorem shallow_of_le {known : Known} {n : List Value → Nat} {vs : List Value} {d : Datum} (h : nesting d ≤ n vs) : shallow known n vs d = true := by
  simp [shallow, h]

/-- The depth of what a function reads out of its first argument is at most that of the argument. -/
def firstNesting (vs : List Value) : Nat := nestings (vs.take 1)

theorem nesting_null : nesting (.json "null") = 0 := by decide +kernel

theorem nesting_byFirst (vs : List Value) : nesting (byFirst SqlType.json SqlType.string vs).someValue = 0 := by
  unfold byFirst; split
  · exact nesting_null
  · rfl

/-! ## The entries -/

/-- 意味: 種類 `k` の値だけを受け付ける関数の、分かっている値。 -/
def knownScalar (k : String) : List Value → Option (Except Err Value)
  | [some (.json s)] => strictly k some s
  | _ => none

/-- 意味: 関数ごとの、分かっていること。 -/
def entry : JsonFact → Entry
  | .toJson => .sure { Entry.table "TO_JSON" (valueTypes.map (fun t => [t]) ++ valueTypes.map fun t => [t, .bool]) .json .json with
      nonNull := true, strict := false, fails := fun vs => wideFails (vs.any risky) vs || valueDeep vs,
      fact := shallow knownToJson firstNesting } knownToJson
  | .toJsonString => .sure { Entry.table "TO_JSON_STRING" (valueTypes.map (fun t => [t]) ++ valueTypes.map fun t => [t, .bool]) .string .string with
      nonNull := true, strict := false, total := true } knownToJsonString
  | .parseJson => .sure { Entry.table "PARSE_JSON" [[.string], [.string, .string]] .json .json with
      strict := true, nonNull := true, fails := Entry.outside knownParse, fact := shallow knownParse fun _ => valueDepth } knownParse
  | .value old => .sure { Entry.table (if old then "JSON_EXTRACT_SCALAR" else "JSON_VALUE") withPath .string .string with
      strict := true, nonNull := false, fails := fun vs => badPath old vs || (vs.take 1).any deepText } knownValue
  | .query old => .sure { Entry.table (if old then "JSON_EXTRACT" else "JSON_QUERY") withPath .json .string with
      strict := true, nonNull := false, fails := fun vs => badPath old vs || (vs.take 1).any deepText,
      fact := shallow knownQuery firstNesting } knownQuery
  | .valueArray old => .sure { Entry.table (if old then "JSON_EXTRACT_STRING_ARRAY" else "JSON_VALUE_ARRAY") withPath (.array .string) (.array .string) with
      -- the error the page names for a NULL element is one of the final output, not of the function
      strict := true, nonNull := false, fails := fun vs => badPath old vs || (vs.take 1).any deepText } knownArray
  | .queryArray old => .sure { Entry.table (if old then "JSON_EXTRACT_ARRAY" else "JSON_QUERY_ARRAY") withPath (.array .json) (.array .string) with
      strict := true, nonNull := false, fails := fun vs => badPath old vs || (vs.take 1).any deepText,
      fact := shallow knownArray fun vs => firstNesting vs + 1 } knownArray
  | .subscript => .sure { Entry.table "json[…]" [[.json, .string], [.json, .int64]] .json .json with
      strict := true, nonNull := false, total := true, fact := shallow knownSubscript firstNesting } knownSubscript
  | .jsonType => .sure { Entry.table "JSON_TYPE" [[.json]] .string .string with
      strict := true, nonNull := true, total := true, fact := fun _ d => decide (d ∈ kinds.map .str), sample := fun _ => .str "null" }
      fun | [some (.json s)] => (jsonKind s).bind fun k => give (some (.str k)) | _ => none
  | .toBool => .sure { Entry.table "BOOL" [[.json]] .bool .bool with strict := true, nonNull := true, fails := Entry.outside (knownScalar "boolean") } (knownScalar "boolean")
  | .toInt => .sure { Entry.table "INT64" [[.json]] .int64 .int64 with strict := true, nonNull := true, fails := Entry.outside (knownScalar "number") } (knownScalar "number")
  | .toFloat => .sure { Entry.table "FLOAT64" [[.json], [.json, .string]] .float64 .float64 with strict := true, nonNull := true, fails := Entry.outside knownFloat } knownFloat
  | .toText => .sure { Entry.table "STRING" [[.json], [.date], [.datetime], [.timestamp]] .string .string with strict := true, nonNull := true, fails := Entry.outside knownText } knownText
  | .laxBool => .sure { Entry.table "LAX_BOOL" [[.json]] .bool .bool with strict := true, nonNull := false, total := true } (loosely fun
      | .bool b => give (some (.bool b))
      | .int i => give (some (.bool (decide (i ≠ 0))))
      | .str s => give (CastFn.boolOf? s)
      | _ => none)
  | .laxInt => .sure { Entry.table "LAX_INT64" [[.json]] .int64 .int64 with strict := true, nonNull := false, total := true } (loosely fun
      | .bool b => give (some (.int (if b then 1 else 0)))
      | .int i => give (some (.int i))
      | _ => none)
  | .laxFloat => .sure { Entry.table "LAX_FLOAT64" [[.json]] .float64 .float64 with strict := true, nonNull := false, total := true } (loosely fun
      | .bool _ => give none
      | .int i => exactFloat i
      | _ => none)
  | .laxText => .sure { Entry.table "LAX_STRING" [[.json]] .string .string with strict := true, nonNull := false, total := true }
      (loosely fun d => (scalarText (some d)).bind give)
  | .array => .sure { Entry.table "JSON_ARRAY" arrayForms .json .json (fun ts => ts.all (· ∈ valueTypes)) with
      nonNull := true, strict := false, fails := fun vs => vs.any risky || tooDeep 1 vs,
      fact := shallow (fun _ => none) fun vs => nestings vs + 1 }
      fun vs => (jsonOf scalarJson (some (.arr vs))).bind json
  | .object => .sure { Entry.table "JSON_OBJECT" objectForms .json .json (pairs []) with
      nonNull := true, strict := false, fails := fun vs => objectFails vs || tooDeep 1 vs,
      fact := shallow (fun _ => none) fun vs => nestings vs + 1 }
      fun | [] => json "{}".toList | [none, _] => fail | _ => none
  | .set => .sure { Entry.table "JSON_SET" change .json .json changeMany with
      nonNull := true, strict := false, fails := fun vs => changeFails false vs || changeDeep false vs,
      fact := shallow knownChange (changedNesting false) } knownChange
  | .arrayAppend => .sure { Entry.table "JSON_ARRAY_APPEND" change .json .json changeMany with
      nonNull := true, strict := false, fails := fun vs => changeFails true vs || changeDeep true vs,
      fact := shallow knownChange (changedNesting true) } knownChange
  | .arrayInsert => .sure { Entry.table "JSON_ARRAY_INSERT" change .json .json changeMany with
      nonNull := true, strict := false, fails := fun vs => changeFails true vs || changeDeep true vs,
      fact := shallow knownChange (changedNesting true) } knownChange
  | .remove => .sure { Entry.table "JSON_REMOVE" ((List.range 3).map fun n => .json :: List.replicate (n + 1) .string) .json .json
      (fun ts => ts.head? = some .json && (ts.drop 1).all (· == .string)) with
      nonNull := true, strict := false, fails := fun vs => !(vs.drop 1).all removable, fact := shallow knownRemove firstNesting } knownRemove
  | .stripNulls => .sure { Entry.table "JSON_STRIP_NULLS" [[.json], [.json, .string], [.json, .string, .bool, .bool]] .json .json with
      nonNull := true, strict := false, fails := stripFails, fact := shallow knownStrip firstNesting } knownStrip
  | .keys => .sure { Entry.table "JSON_KEYS" [[.json], [.json, .int64], [.json, .int64, .string]] (.array .string) (.array .string) with
      nonNull := true, strict := false, fails := keysFail, fact := fun _ d => noNull d } knownKeys
  | .flatten => .sure { Entry.table "JSON_FLATTEN" [[.json]] (.array .json) (.array .json) with
      strict := true, nonNull := true, total := true, fact := shallow (fun _ => none) fun vs => firstNesting vs + 1 }
      fun | [some (.json s)] => if (jsonKind s).isSome ∧ jsonKind s ≠ some "array" then give (some (.arr [some (.json s)])) else none | _ => none

theorem entry_ok (f : JsonFact) : f.entry.Ok := by
  cases f
  case jsonType => exact Entry.table_ok (.inl rfl) fun vs => ⟨by unfold byFirst; split <;> trivial, by decide⟩
  case keys =>
    refine Entry.table_ok (.inl rfl) fun vs => ⟨byFirst_some vs, ?_⟩
    simp only [Entry.table, byFirst]; split <;> rfl
  case toJson | parseJson | array | object | set | arrayAppend | arrayInsert | subscript | remove | stripNulls =>
    refine Entry.table_ok (.inl rfl) fun vs => ⟨byFirst_some vs, shallow_of_le ?_⟩
    simp only [Entry.table, byFirst]
    have := nesting_null
    split <;> simp only [SqlType.someValue] <;> omega
  case query => exact Entry.table_ok (.inr rfl) fun vs => ⟨byFirst_some vs, shallow_of_le (by simp only [Entry.table]; rw [nesting_byFirst]; omega)⟩
  case queryArray =>
    refine Entry.table_ok (.inr rfl) fun vs => ⟨byFirst_some vs, shallow_of_le ?_⟩
    simp only [Entry.table, byFirst]
    split <;> simp [SqlType.someValue, nesting, nestings]
  case flatten =>
    refine Entry.table_ok (.inl rfl) fun vs => ⟨byFirst_some vs, shallow_of_le ?_⟩
    simp only [Entry.table, byFirst]
    split <;> simp [SqlType.someValue, nesting, nestings]
  all_goals exact Entry.table_ok (by first | exact .inl rfl | exact .inr rfl) fun vs => ⟨byFirst_some vs, rfl⟩

def all : List JsonFact :=
  [.toJson, .toJsonString, .parseJson, .value false, .value true, .query false, .query true, .valueArray false, .valueArray true,
   .queryArray false, .queryArray true, .subscript, .jsonType, .toBool, .toInt, .toFloat, .toText, .laxBool, .laxInt, .laxFloat, .laxText,
   .array, .object, .set, .arrayAppend, .arrayInsert, .remove, .stripNulls, .keys, .flatten]

/-- The constructor, and whether it is the older function. -/
def code (f : JsonFact) : List Nat :=
  [f.ctorIdx, match f with | .value true | .query true | .valueArray true | .queryArray true => 1 | _ => 0]

theorem code_mem (f : JsonFact) : f ∈ all := by
  cases f <;> (try rename_i b; cases b) <;> decide

theorem code_inj {f g : JsonFact} (h : code f = code g) : f = g := by
  have key : ∀ f ∈ all, ∀ g ∈ all, code f = code g → f = g := by decide +kernel
  exact key f (code_mem f) g (code_mem g) h

private def old (b : Bool) : List Ctor := [.mk (if b then "true" else "false") []]

def ctor : JsonFact → Ctor
  | .toJson => .mk "toJson" []
  | .toJsonString => .mk "toJsonString" []
  | .parseJson => .mk "parseJson" []
  | .value b => .mk "value" (old b)
  | .query b => .mk "query" (old b)
  | .valueArray b => .mk "valueArray" (old b)
  | .queryArray b => .mk "queryArray" (old b)
  | .subscript => .mk "subscript" []
  | .jsonType => .mk "jsonType" []
  | .toBool => .mk "toBool" []
  | .toInt => .mk "toInt" []
  | .toFloat => .mk "toFloat" []
  | .toText => .mk "toText" []
  | .laxBool => .mk "laxBool" []
  | .laxInt => .mk "laxInt" []
  | .laxFloat => .mk "laxFloat" []
  | .laxText => .mk "laxText" []
  | .array => .mk "array" []
  | .object => .mk "object" []
  | .set => .mk "set" []
  | .arrayAppend => .mk "arrayAppend" []
  | .arrayInsert => .mk "arrayInsert" []
  | .remove => .mk "remove" []
  | .stripNulls => .mk "stripNulls" []
  | .keys => .mk "keys" []
  | .flatten => .mk "flatten" []

end JsonFact

instance : Partly JsonFact where
  entry := JsonFact.entry
  -- a number of a JSON value is rounded, and its text is in no page; a text that is given is read as it stands, but PARSE_JSON makes a JSON of it
  rests
    | .toFloat | .laxFloat | .laxText => .always [.engine]
    | .toText => .when (Datum.anyHolds (·.isTimestamp)) [.defaultZone]
    | .jsonType | .toBool | .keys => []
    | .parseJson => .when (fun vs => match vs with | some (.str s) :: _ => wideNumber 0 s.toList | _ => false) [.engine]
    | .toJson | .array | .object | .set | .arrayAppend | .arrayInsert => .when (Datum.anyHolds (·.isWide)) [.engine]
    | _ => .when (Datum.anyHolds (·.isApprox)) [.engine]
  code := JsonFact.code
  ctor := JsonFact.ctor
  all := JsonFact.all
  code_inj := JsonFact.code_inj
  ok := JsonFact.entry_ok

section
private def gives (f : JsonFact) (vs : List Value) (v : Value) : Bool := match f.entry.known vs with
  | some (.ok w) => decide (w = v)
  | _ => false
private def bad (f : JsonFact) (vs : List Value) : Bool := match f.entry.known vs with
  | some (.error _) => true
  | _ => false
private def isOpen (f : JsonFact) (vs : List Value) : Bool := (f.entry.known vs).isNone
private def j (s : String) : Value := some (.json s)
private def s (s : String) : Value := some (.str s)

/-- Whether the entry permits a failure. -/
private def canFail (f : JsonFact) (vs : List Value) : Bool := !f.entry.total && f.entry.fails vs

-- A constant path that is right, and values that can be encoded, leave no failure.
example : !canFail (.value false) [j "{}", s "$.\"order-id\""] ∧ canFail (.value true) [j "{}", s "$.\"order-id\""] ∧ !canFail (.value true) [j "{}", s "$['a b']"] ∧
    !canFail (.valueArray false) [j "{}", s "$.tags"] ∧ canFail (.valueArray false) [j "{}", s "tags"] ∧ !canFail .jsonType [j "{}"] := by decide +kernel
example : canFail .toJson [some (.numeric 1)] ∧ !canFail .toJson [some (.numeric 1), some (.bool true)] ∧ !canFail .toJson [j "1", some (.bool false)] ∧
    gives .toJson [some (.int 1), none] none := by decide +kernel
example : !canFail .set [j "{}", s "$.status", s "x", some (.bool true)] ∧ canFail .set [j "{}", s "$[1000000]", s "x", some (.bool true)] ∧
    canFail .set [j "{}", s "$.a", some (.numeric 1), some (.bool true)] ∧ !canFail .arrayAppend [j "[1]", s "$", some (.int 2), some (.bool true)] ∧
    !canFail .stripNulls [j "{}"] ∧ canFail .stripNulls [j "{}", s "x"] := by decide +kernel

-- The encodings of the page.
example : gives .toJsonString [none] (s "null") ∧ gives .toJsonString [some (.int 9007199254740992)] (s "9007199254740992") ∧
    gives .toJsonString [some (.int 9007199254740993)] (s "\"9007199254740993\"") ∧
    gives .toJsonString [some (.numeric 123560000000)] (s "\"123.56\"") ∧ gives .toJsonString [some (.numeric (-1000000000))] (s "-1") ∧
    gives .toJsonString [some (.float (.ofInt 1))] (s "1") ∧ gives .toJsonString [some (.arr [some (.int 1), some (.int 2), none])] (s "[1,2,null]") ∧
    gives .toJsonString [some (.timestamp 1488803696789012)] (s "\"2017-03-06T12:34:56.789012Z\"") ∧
    gives .toJsonString [some (.int 1), none] none ∧ isOpen .toJsonString [s "a\"b"] := by decide +kernel
example : gives .toJson [none, some (.bool false)] (j "null") ∧ gives .toJson [some (.int 9007199254740993), some (.bool false)] (j "9007199254740993") ∧
    isOpen .toJson [some (.numeric 1), some (.bool false)] := by decide +kernel
-- TextRead.
example : bad .toBool [j "123"] ∧ bad .toBool [j "null"] ∧ gives .toBool [j "true"] (some (.bool true)) ∧ isOpen .toInt [j "10.0"] ∧
    bad .toInt [j "\"strawberry\""] ∧ gives .toInt [j "2005"] (some (.int 2005)) ∧ gives .toText [j "\"purple\""] (s "purple") ∧ bad .toText [j "123"] := by
  decide +kernel
example : gives .jsonType [j "{\"city\": \"New York\"}"] (s "object") ∧ gives .jsonType [j "3.14"] (s "number") ∧ gives .laxBool [j "\"TRUE\""] (some (.bool true)) ∧
    gives .laxBool [j "\"foo\""] none ∧ gives .laxInt [j "true"] (some (.int 1)) ∧ gives .laxText [j "[]"] none := by decide +kernel
example : gives (.value false) [j "{\"a\": 1}", s "$"] none ∧ gives (.value false) [s "\"abc\"", s "$"] (s "abc") ∧ isOpen (.value false) [j "{\"a\": 1}", s "$.a"] ∧
    gives (.query false) [s "null", s "$"] none ∧ gives (.query false) [j "null", s "$"] (j "null") := by decide +kernel
example : bad .remove [j "{}", s "$"] ∧ gives .object [] (j "{}") ∧ bad .object [none, some (.int 1)] ∧ gives .array [none] (j "[null]") ∧
    bad .keys [j "{}", some (.int 0), s "strict"] := by decide +kernel
-- The source checks the path first.
example : gives .stripNulls [none] none ∧ gives .stripNulls [none, s "$.a"] none ∧ isOpen .stripNulls [none, s "bad path"] ∧
    gives .stripNulls [j "1", none] (j "1") ∧ isOpen .stripNulls [j "1", s "bad path", none, some (.bool true)] := by decide +kernel
example : (JsonFact.entry .object).sig [.string, .int64, .string, .string, .string, .array .date] = some .json ∧
    (JsonFact.entry .object).sig [.string, .int64, .string, .string, .string] = none ∧
    (JsonFact.entry .set).sig [.json, .string, .int64, .string, .bool, .bool] = some .json ∧
    (JsonFact.entry .array).sig [.int64, .string, .bool, .int64, .date] = some .json := by decide +kernel
end

end Flowtract.GoogleSql.Core
