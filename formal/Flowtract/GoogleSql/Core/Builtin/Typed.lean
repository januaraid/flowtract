import Flowtract.GoogleSql.Core.Builtin.CastFormat
import Flowtract.GoogleSql.Core.Builtin.Json
import Flowtract.GoogleSql.Core.Lib.Nested
import Flowtract.GoogleSql.Core.Builtin.Text

/-!
# Flowtract.GoogleSql.Core.Builtin.Typed — functions whose result depends on the types of the arguments

A value of the model carries neither the names of the fields of a STRUCT nor the type of the ends of a RANGE, and a NULL shows no type at all.
The JSON functions, `FORMAT` and `TYPEOF` depend on them, so here a function is one name **with the types of its arguments**.

Sources: "JSON encodings" (page "JSON functions"), "%t and %T behavior" (page "String functions"), `TYPEOF` (page "Utility functions"), and
the page "Format elements" for `CAST(… AS … FORMAT …)` (see `CastFormat`). A cast of a STRUCT with a field of which the cast is only partly
known (`castNested`) is here too, because it needs the types of the fields. Known are the texts `TO_JSON_STRING` gives for values whose encoding is known, with
names of fields that need no escape and are all different; and the names `TYPEOF` gives for types without a STRUCT. A NULL time zone after
`AT TIME ZONE` is open: the page does not mention it.

`CONTAINS_SUBSTR` takes a value of nearly any type, with the fields and elements in it, and `REGEXP_EXTRACT_GROUPS` gives a STRUCT with one field
for every group of the pattern, so they are here too (page "String functions"). The page searches texts "normalized and case folded with NFKC"; the
value is known where both texts are ASCII. An error for a pattern RE2 refuses is not among the errors of a run: the pattern is a literal, and the
analyzer has read it already, or it could not have named the fields.

`ERROR` has the type its place asks for (page "Debugging functions": the return type is inferred from the context): in `IFNULL(name, ERROR('…'))` it is a STRING.
It never gives a value, so nothing is claimed of one.
-/

namespace Flowtract.GoogleSql.Core

mutual
/-- 意味: 型を見分ける数の並び。 -/
def SqlType.code : SqlType → List Nat
  | .bool => [0] | .int64 => [1] | .float64 => [2] | .string => [3] | .date => [4] | .timestamp => [5] | .json => [6] | .numeric => [7]
  | .bignumeric => [8] | .bytes => [9] | .time => [10] | .datetime => [11] | .interval => [12] | .geography => [13]
  | .range .date => [14] | .range .datetime => [15] | .range .timestamp => [16]
  | .array t => 17 :: t.code
  | .struct fs => 18 :: SqlType.codes fs
def SqlType.codes : List (String × SqlType) → List Nat
  | [] => [0]
  | (n, t) :: fs => 1 :: (Conv.nameCode n ++ (t.code ++ SqlType.codes fs))
end

mutual
theorem SqlType.code_inj : ∀ {a b : SqlType} {r s : List Nat}, a.code ++ r = b.code ++ s → a = b ∧ r = s
  | .array t, b, r, s, h => by
    cases b with
    | array u =>
      simp only [SqlType.code, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h1⟩ := SqlType.code_inj h; exact ⟨rfl, h1⟩
    | range k => cases k <;> simp [SqlType.code] at h
    | _ => simp [SqlType.code] at h
  | .struct fs, b, r, s, h => by
    cases b with
    | struct gs =>
      simp only [SqlType.code, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h1⟩ := SqlType.codes_inj h; exact ⟨rfl, h1⟩
    | range k => cases k <;> simp [SqlType.code] at h
    | _ => simp [SqlType.code] at h
  | .range k, b, r, s, h => by
    cases b with
    | range j => cases k <;> cases j <;> simp [SqlType.code] at h <;> exact ⟨rfl, h⟩
    | _ => cases k <;> simp [SqlType.code] at h
  | .bool, b, r, s, h | .int64, b, r, s, h | .float64, b, r, s, h | .string, b, r, s, h | .date, b, r, s, h | .timestamp, b, r, s, h
  | .json, b, r, s, h | .numeric, b, r, s, h | .bignumeric, b, r, s, h | .bytes, b, r, s, h | .time, b, r, s, h | .datetime, b, r, s, h
  | .interval, b, r, s, h | .geography, b, r, s, h => by
    cases b with
    | range j => cases j <;> simp [SqlType.code] at h
    | _ => first | (simp [SqlType.code] at h; done) | (simp [SqlType.code] at h; exact ⟨rfl, h⟩)
theorem SqlType.codes_inj : ∀ {a b : List (String × SqlType)} {r s : List Nat}, SqlType.codes a ++ r = SqlType.codes b ++ s → a = b ∧ r = s
  | [], [], _, _, h => by simp [SqlType.codes] at h; exact ⟨rfl, h⟩
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [SqlType.codes] at h
  | (n, t) :: a, (m, u) :: b, r, s, h => by
    simp only [SqlType.codes, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
    obtain ⟨rfl, h1⟩ := Conv.nameCode_inj h
    obtain ⟨rfl, h2⟩ := SqlType.code_inj h1
    obtain ⟨rfl, h3⟩ := SqlType.codes_inj h2
    exact ⟨rfl, h3⟩
end

def typesCode : List SqlType → List Nat
  | [] => [0]
  | t :: ts => 1 :: (t.code ++ typesCode ts)

theorem typesCode_inj : ∀ {a b : List SqlType}, typesCode a = typesCode b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [typesCode] at h
  | t :: a, u :: b, h => by
    simp only [typesCode, List.cons.injEq, true_and] at h
    obtain ⟨rfl, h1⟩ := SqlType.code_inj h
    rw [typesCode_inj h1]

/-- 意味: 引数の型によって結果の変わる関数の種類。`castTo` は、書式を指定した、型 `target` への変換で、引数は、値、書式、あればタイムゾーン。
`castNested` は、STRUCT から STRUCT への変換のうち、値の一部だけを定めた変換が、欄の中にあるもの。`castInner` は、失敗しうる変換が中にある、STRUCT か配列の
SAFE_CAST。SQL に STRUCT の値を欄ごとに書いた変換は、ここに来ない。解析器が、欄ごとの変換に書き換えるためである。
`contains` は、値か、その中の欄や要素の文字列の中を探す `CONTAINS_SUBSTR`。`groups` は、正規表現の括弧ごとの一致を並べた STRUCT（型 `target`）を返す
`REGEXP_EXTRACT_GROUPS`。`raiseAs` は、INT64 のほかの型 `target` の場所に書かれた `ERROR`。 -/
inductive TypedKind where
  | toJson
  | toJsonString
  | jsonArray
  | jsonObject
  | format
  | typeName
  | castTo (target : SqlType)
  | date
  | jsonSet
  | jsonArrayAppend
  | jsonArrayInsert
  | castNested (target : SqlType)
  | contains
  | groups (target : SqlType)
  | castInner (target : SqlType)
  | raiseAs (target : SqlType)
  deriving DecidableEq, Repr

/-- 意味: 関数の種類と、引数の型の並び。 -/
structure TypedFact where
  kind : TypedKind
  types : List SqlType
  deriving DecidableEq, Repr

mutual
/-- 意味: 型の中に、JSON にするときに失敗しうる値の型があること。文書に JSON での書き方の無い GEOGRAPHY と、`wide` が真なら、正確に表せない数を
含みうる NUMERIC と BIGNUMERIC。 -/
def SqlType.risky (wide : Bool) : SqlType → Bool
  | .numeric | .bignumeric => wide
  | .geography => true
  | .array t => SqlType.risky wide t
  | .struct fs => SqlType.anyRisky wide fs
  | _ => false
def SqlType.anyRisky (wide : Bool) : List (String × SqlType) → Bool
  | [] => false
  | (_, t) :: fs => SqlType.risky wide t || SqlType.anyRisky wide fs
end

mutual
/-- 意味: 型の中に STRUCT があること。 -/
def SqlType.hasStruct : SqlType → Bool
  | .array t => t.hasStruct
  | .struct _ => true
  | _ => false
end

/-- The text of an object with these names and texts of values. -/
def jsonFields : List (String × List Char) → List (List Char)
  | [] => []
  | (n, v) :: fs => (quoted n.toList ++ ':' :: v) :: jsonFields fs

/-- 意味: STRUCT の欄の名前が、どれも空でなく、JSON にそのまま書け、互いに異なること。 -/
def plainNames (ns : List String) : Bool := ns.all (fun n => n ≠ "" && n.toList.all jsonPlain) && decide ns.Nodup

mutual
/-- 意味: TO_JSON_STRING での、型 `t` の値の書き方。STRUCT は、欄の名前と値を並べて `{ }` で囲む。決めていない値では「なし」。

例: `STRUCT(1 AS id, [10, 20] AS coordinates)` は `{"id":1,"coordinates":[10,20]}`。 -/
def typedJson : SqlType → Value → Option (List Char)
  | .array t, some (.arr xs) => (xs.mapM (typedJson t)).map fun cs => '[' :: commas cs ++ [']']
  | .struct fs, some (.struct vs) =>
    if plainNames (fs.map (·.1)) then (typedFields fs vs).map fun cs => '{' :: commas (jsonFields cs) ++ ['}'] else none
  | .geography, some _ | .range _, some _ => none
  | _, v => scalarJsonString v
def typedFields : List (String × SqlType) → List Value → Option (List (String × List Char))
  | [], [] => some []
  | (n, t) :: fs, v :: vs => match typedJson t v, typedFields fs vs with
    | some c, some cs => some ((n, c) :: cs)
    | _, _ => none
  | _, _ => none
end

/-- The example of the documentation. -/
example : typedJson (.struct [("id", .int64), ("coordinates", .array .int64)]) (some (.struct [some (.int 1), some (.arr [some (.int 10), some (.int 20)])])) =
    some "{\"id\":1,\"coordinates\":[10,20]}".toList := by decide +kernel

namespace TypedFact

private def give (v : Value) : Option (Except Err Value) := some (.ok v)

def knownText (ts : List SqlType) : List Value → Option (Except Err Value)
  | [v] => match ts with
    | [t] => (typedJson t v).bind fun cs => give (some (.str (String.ofList cs)))
    | _ => none
  | [_, none] => give none
  | _ => none

/-- NULL for a value or a format that is NULL; else what `CastFormat` knows.

意味: 書式を指定した、型 `a` から `t` への変換の、分かっている値。 -/
def knownCast (a t : SqlType) : List Value → Option (Except Err Value)
  | none :: _ | some _ :: none :: _ => give none
  | vs => (CastFormat.value a t vs).bind fun d => give (some d)

/-- 意味: 型の変換について分かっていること。`sure` は、どの値でも失敗しないこと。`run` は、NULL でない値の変換で、値を定めていないか、失敗するなら「なし」。 -/
structure PartCast where
  sure : Bool
  run : Datum → Option Value

/-- 意味: 分かっている値。失敗と、分かっていないことは「なし」。 -/
def given : Option (Except Err Value) → Option Value
  | some (.ok v) => some v
  | _ => none

/-- 意味: STRUCT でも配列でもない型どうしの変換。`CastFn` と `CastFact` にあるもの。 -/
def leafCast (a t : SqlType) : Option PartCast :=
  if a = t then some ⟨true, fun d => some (some d)⟩
  else if a = .int64 ∧ t = .float64 then some ⟨true, fun d => given (some (Conv.toFloat.run d))⟩
  else match CastFn.all.find? fun f => decide (f.source = a ∧ f.target = t) with
    | some f => some ⟨f.always, fun d => given (some (f.conv d))⟩
    | none => match CastFact.all.find? fun f => !f.isParse && decide (f.source = a ∧ f.target = t) with
      | some f => some ⟨f.entry.total, fun d => given (f.known [some d])⟩
      | none => none

mutual
/-- An ARRAY is cast only where `convOf` casts it: between arrays the documentation allows equal types only.

意味: 型 `a` から型 `t` への変換。STRUCT は、欄ごとに変換する。定めていないものは「なし」。 -/
def partCast : SqlType → SqlType → Option PartCast
  | .struct fs, .struct gs => (partFields fs gs).map fun p => ⟨p.1, fun
    | .struct xs => (p.2 xs).map fun ys => some (.struct ys)
    | _ => none⟩
  | .array a, .array t => (convOf (.array a) (.array t)).map fun c => ⟨c.always, fun d => given (some (c.run d))⟩
  | a, t => leafCast a t
def partFields : List (String × SqlType) → List (String × SqlType) → Option (Bool × (List Value → Option (List Value)))
  | [], [] => some (true, fun xs => if xs.isEmpty then some [] else none)
  | (_, a) :: fs, (_, t) :: gs => match partCast a t, partFields fs gs with
    | some c, some p => some (c.sure && p.1, fun
      | [] => none
      | none :: xs => (p.2 xs).map (none :: ·)
      | some d :: xs => (c.run d).bind fun v => (p.2 xs).map (v :: ·))
    | _, _ => none
  | _, _ => none
end

def nestedSure (ts : List SqlType) (t : SqlType) : Bool := (ts.head?.bind (partCast · t)).any (·.sure)

/-- 意味: STRUCT の変換の、分かっている値。NULL は NULL。どの欄の値も分かるときだけ値がある。 -/
def knownNested (ts : List SqlType) (t : SqlType) : List Value → Option (Except Err Value)
  | [none] => give none
  | [some d] => (ts.head?.bind (partCast · t)).bind fun c => (c.run d).bind give
  | _ => none

/-! ### SAFE_CAST of a STRUCT or an ARRAY

"SAFE_CAST replaces runtime errors with NULLs" (page "Conversion functions"). For a STRUCT of which one field cannot be cast the page does not say
whether the field or the whole becomes NULL. The source of GoogleSQL gives a NULL as a whole (`cast.cc`, `CastFunction::Eval`), BigQuery was seen to
give NULL for the field only. Both are permitted, at every level. -/

/-- 意味: STRUCT でも配列でもない型どうしの SAFE_CAST で、結果が分かっていれば、その結果（失敗する変換では NULL）。分かっていなければ「なし」。 -/
def leafSafe (a t : SqlType) (d : Datum) : Option Value :=
  match CastFn.all.find? fun f => decide (f.source = a ∧ f.target = t) with
  | some f => some (((f.conv d).toOption).join)
  | none => match CastFact.all.find? fun f => !f.isParse && decide (f.source = a ∧ f.target = t) with
    | some f => (f.known [some d]).map fun r => r.toOption.join
    | none => none

mutual
/-- 意味: 型 `a` の値 `d` の、型 `t` への SAFE_CAST の結果として、`v` を許すこと。変換できると分かっている値では、その結果だけを許す。STRUCT に、そうでない欄が
あれば、全体の NULL と、欄ごとに変換した STRUCT とを許す。分からない変換の結果は、どの値も許す。 -/
def safeAllows : SqlType → SqlType → Datum → Value → Bool
  | .struct fs, .struct gs, d, v => match (partCast (.struct fs) (.struct gs)).bind (·.run d) with
    | some w => decide (v = w)
    | none => match d, v with
      | _, none => true
      | .struct xs, some (.struct ys) => safeFields fs gs xs ys
      | _, _ => false
  | a, t, d, v => match (partCast a t).bind (·.run d) with
    | some w => decide (v = w)
    | none => match leafSafe a t d with
      | some w => decide (v = w)
      | none => true
def safeFields : List (String × SqlType) → List (String × SqlType) → List Value → List Value → Bool
  | [], [], [], [] => true
  | _ :: fs, _ :: gs, none :: xs, y :: ys => y.isNone && safeFields fs gs xs ys
  | (_, a) :: fs, (_, t) :: gs, some d :: xs, y :: ys => safeAllows a t d y && safeFields fs gs xs ys
  | _, _, _, _ => false
end

/-- 意味: SAFE_CAST の、NULL でない引数と結果が、`safeAllows` に合うこと。 -/
def innerFact (ts : List SqlType) (t : SqlType) : List Value → Datum → Bool
  | [some x], d => ts.head?.any fun a => safeAllows a t x (some d)
  | _, _ => true

/-- A text that is a number is read, one that is not leaves the whole open; a cast without a meaning stays without one. -/
example : let c := partCast (.struct [("x", .int64), ("y", .string)]) (.struct [("a", .float64), ("b", .int64)]);
    (c.bind (·.run (.struct [none, some (.str "5")]))) = some (some (.struct [none, some (.int 5)])) ∧
    (c.bind (·.run (.struct [none, some (.str "five")]))).isNone ∧ c.any (·.sure) = false ∧
    (partCast (.struct [("x", .date)]) (.struct [("x", .int64)])).isNone := by decide +kernel

/-- The date of a DATE, or of a text that is a date and nothing else. The value of any other text is open. -/
def knownDate : List Value → Option (Except Err Value)
  | [some (.date d)] => give (some (.date d))
  | [some (.str s)] => (dateOf? s.toList).bind fun d => give (some (.date d))
  | _ => none

/-- 意味: `FORMAT` が失敗しうること。`ts` は、書式を含む引数の型。書式が NULL なら失敗しない。書式が読めて、引数の数と型と値が指定子に合えば、
NULL の引数があっても失敗しない。ただし、結果が `maxTextBytes` バイトを超えないと分かるときに限る。 -/
def formatFails (ts : List SqlType) : List Value → Bool
  | none :: _ => false
  | some (.str f) :: vs => match Format.pieces? f.toList.length f.toList with
    | some ps => !Format.acceptsTyped ps (ts.drop 1) vs || decide (maxTextBytes < Format.room ps vs)
    | none => true
  | _ => true

/-- 意味: `FORMAT` の値。書式と引数が合っていて、NULL の引数が `%t` と `%T` のほかの指定子に当たれば NULL。ほかは `TextFact.formatValue` と同じ。 -/
def knownFormat (ts : List SqlType) (vs : List Value) : Option (Except Err Value) :=
  match vs with
  | some (.str f) :: rest => match Format.pieces? f.toList.length f.toList with
    | some ps =>
      if Format.acceptsTyped ps (ts.drop 1) rest && Format.meetsNull ps rest && Format.room ps rest ≤ maxTextBytes then give none
      else TextFact.formatValue vs
    | none => none
  | _ => TextFact.formatValue vs

/-- A NULL of the right type gives NULL; one of a wrong type can be an error. -/
example : formatFails [.string, .int64] [some (.str "%05d"), none] = false ∧ formatFails [.string, .string] [some (.str "%d"), none] = true ∧
    (match knownFormat [.string, .int64] [some (.str "%05d"), none] with | some (.ok none) => true | _ => false) = true ∧
    (match knownFormat [.string, .string] [some (.str "%d"), none] with | none => true | _ => false) = true := by decide +kernel

mutual
/-- 意味: 値の中に、NULL の欄か要素があること。 -/
def holdsNull : Datum → Bool
  | .arr vs | .struct vs => anyHoldsNull vs
  | _ => false
def anyHoldsNull : List Value → Bool
  | [] => false
  | none :: _ => true
  | some d :: vs => holdsNull d || anyHoldsNull vs
end

mutual
/-- 意味: `CONTAINS_SUBSTR` が中を探せると文書にある型。STRUCT と配列では、欄と要素の型がどれもそうであること。JSON は、`json_scope` の説明に、探す対象として現れる。 -/
def searchable : SqlType → Bool
  | .string | .int64 | .bool | .numeric | .bignumeric | .timestamp | .time | .date | .datetime | .json => true
  | .array t => searchable t
  | .struct fs => allSearchable fs
  | _ => false
def allSearchable : List (String × SqlType) → Bool
  | [] => true
  | (_, t) :: fs => searchable t && allSearchable fs
end

/-- 意味: `CONTAINS_SUBSTR` の、分かっている値。NULL の中を探せば NULL。ASCII の文字だけの文字列の中で、空でない、ASCII の文字だけの文字列を探せば、大文字と小文字を
区別せずに続いて現れるかどうか。 -/
def knownContains : List Value → Option (Except Err Value)
  | [none, some _] => give none
  | [some (.str s), some (.str p)] =>
    if p ≠ "" ∧ TextFact.isAscii s.toList ∧ TextFact.isAscii p.toList then
      give (some (.bool (Txt.isPart (p.toList.map Char.toLower) (s.toList.map Char.toLower)))) else none
  | _ => none

/-- 意味: `CONTAINS_SUBSTR` の結果が FALSE なら、探した値の中に NULL の欄や要素は無い。 -/
def containsFact : List Value → Datum → Bool
  | some d :: _, .bool false => !holdsNull d
  | _, _ => true

/-- 意味: 括弧の数が `k` の正規表現による `REGEXP_EXTRACT_GROUPS` の、分かっている値。NULL の中を探すか、一致が無ければ NULL。一致すれば、括弧ごとの、合ったところ。
合わなかった括弧の欄は NULL。 -/
def knownGroups (k : Nat) : List Value → Option (Except Err Value)
  | none :: _ => give none
  | vs => (TextFact.regexpCall vs).bind fun (s, r, n) => if n ≠ k then none else (TextFact.nthMatch r s 1 1).bind fun
    | none => give none
    | some m => give (some (.struct ((List.range k).map fun i =>
        (m.span (i + 1)).bind fun (a, b) => TextFact.fromChars (isBytes vs) (Regexp.between s a b))))

/-- 意味: 結果の STRUCT の、NULL でない欄は、どれも、最初の引数の中に続いて現れる。 -/
def groupsFact (vs : List Value) : Datum → Bool
  | .struct xs => xs.all fun x => x.all (TextFact.isPartOfFirst vs)
  | _ => true

theorem groupsFact_empty (vs : List Value) (t : SqlType) : groupsFact vs t.someValue = true := by
  cases t <;> simp [SqlType.someValue, groupsFact, nulls]

/-- 意味: `REGEXP_EXTRACT_GROUPS` の結果の型が、値の型 `a` の欄だけの、欄が 1 つ以上ある STRUCT であること。 -/
def groupsOf (a : SqlType) : SqlType → Bool
  | .struct fs => !fs.isEmpty && fs.all (·.2 == a)
  | _ => false

def groupCount : SqlType → Nat
  | .struct fs => fs.length
  | _ => 0

/-- 意味: 関数の種類ごとに、引数の型の並びの形が正しいこと。名前と値を並べる関数では、1 つおきに STRING。ほかの正しさは、解析器が確かめている。 -/
def wellFormed : TypedKind → List SqlType → Bool
  | .toJson, [_] | .toJson, [_, .bool] | .toJsonString, [_] | .toJsonString, [_, .bool] | .typeName, [_] | .raiseAs _, [.string] => true
  | .castTo _, [_, .string] | .castTo _, [_, .string, .string] => true
  | .jsonArray, _ | .date, [.string] | .date, [.date] => true
  | .format, .string :: _ => true
  | .jsonObject, [.array .string, .array _] => true
  | .jsonObject, ts => pairsOf ts
  | .jsonSet, .json :: ts | .jsonArrayAppend, .json :: ts | .jsonArrayInsert, .json :: ts => changesOf ts
  | .castNested t, [a] | .castInner t, [a] => (partCast a t).isSome
  | .contains, [_, .string] => true
  | .groups t, [.string, .string] => groupsOf .string t
  | .groups t, [.bytes, .bytes] => groupsOf .bytes t
  | _, _ => false
where
  pairsOf : List SqlType → Bool
    | [] => true
    | .string :: _ :: ts => pairsOf ts
    | _ => false
  /-- One path with its value or more, and the flag. -/
  changesOf : List SqlType → Bool
    | .string :: _ :: ts => decide (ts = [.bool]) || changesOf ts
    | _ => false

def result : TypedKind → SqlType
  | .toJson | .jsonArray | .jsonObject | .jsonSet | .jsonArrayAppend | .jsonArrayInsert => .json
  | .toJsonString | .format | .typeName => .string
  | .castTo t | .castNested t | .groups t | .castInner t | .raiseAs t => t
  | .date => .date
  | .contains => .bool

/-- 意味: 関数ごとの、分かっていること。 -/
def entry (f : TypedFact) : Entry :=
  let base (text : String) := Entry.table text (if wellFormed f.kind f.types then [f.types] else []) (result f.kind) (result f.kind)
  let wide := f.types.any (SqlType.risky true)
  -- whether the types alone leave room for a value that is nested too deeply; without a JSON in them they do not
  let nests (extra : Nat) := decide (valueDepth < extra + typeLevels f.types)
  match f.kind with
  | .toJson => .sure { base "TO_JSON" with
      nonNull := true, strict := false, fails := fun vs => f.types.any (SqlType.risky false) || JsonFact.wideFails wide vs || (nests 0 && JsonFact.valueDeep vs),
      fact := JsonFact.shallow (fun _ => none) JsonFact.firstNesting } fun
      | [_, none] => give none
      | _ => none
  -- The source limits the text to 1 MiB by default (json_format_helpers.h) and lets an engine choose another limit; BigQuery was seen to
  -- give 2,000,007 characters, so that limit is not the one of BigQuery. The documents have no JSON form for GEOGRAPHY.
  | .toJsonString => .sure { base "TO_JSON_STRING" with nonNull := true, strict := false, total := !f.types.any (SqlType.risky false) } (knownText f.types)
  | .jsonArray => .sure { base "JSON_ARRAY" with
      nonNull := true, strict := false, fails := fun vs => wide || (nests 1 && tooDeep 1 vs),
      fact := JsonFact.shallow (fun _ => none) fun vs => nestings vs + 1 } fun _ => none
  | .jsonObject => .sure { base "JSON_OBJECT" with
      nonNull := true, strict := false, fails := fun vs => wide || JsonFact.objectFails vs || (nests 1 && tooDeep 1 vs),
      fact := JsonFact.shallow (fun _ => none) fun vs => nestings vs + 1 } fun _ => none
  | .format => .sure { base "FORMAT" with nonNull := true, strict := false, fails := formatFails f.types } (knownFormat f.types)
  | .typeName => .sure { base "TYPEOF" with nonNull := true, strict := false, total := true } fun _ => match f.types with
      | [t] => if t.hasStruct then none else give (some (.str t.text))
      | _ => none
  | .castTo t => .sure { base ("CAST(… AS " ++ t.text ++ " FORMAT …)") with
      nonNull := true, strict := false, fails := fun vs => CastFormat.fails (f.types.headD t) t vs && Entry.outside (knownCast (f.types.headD t) t) vs }
      (knownCast (f.types.headD t) t)
  | .castNested t => .sure { base ("CAST(… AS " ++ t.text ++ ")") with strict := true, nonNull := true, fails := fun vs => !nestedSure f.types t && Entry.outside (knownNested f.types t) vs } (knownNested f.types t)
  | .castInner t => .sure { base ("SAFE_CAST(… AS " ++ t.text ++ ")") with
      strict := true, total := true, nonNull := false, fact := innerFact f.types t } (knownNested f.types t)
  | .jsonSet => .sure { base "JSON_SET" with
      nonNull := true, strict := false, fails := fun vs => wide || JsonFact.changeFails false vs || JsonFact.changeDeep false vs,
      fact := JsonFact.shallow (fun _ => none) (JsonFact.changedNesting false) } fun _ => none
  | .jsonArrayAppend => .sure { base "JSON_ARRAY_APPEND" with
      nonNull := true, strict := false, fails := fun vs => wide || JsonFact.changeFails true vs || JsonFact.changeDeep true vs,
      fact := JsonFact.shallow (fun _ => none) (JsonFact.changedNesting true) } fun _ => none
  | .jsonArrayInsert => .sure { base "JSON_ARRAY_INSERT" with
      nonNull := true, strict := false, fails := fun vs => wide || JsonFact.changeFails true vs || JsonFact.changeDeep true vs,
      fact := JsonFact.shallow (fun _ => none) (JsonFact.changedNesting true) } fun _ => none
  | .date => .sure { base "DATE" with strict := true, nonNull := true, fails := fun vs => f.types != [.date] && Entry.outside knownDate vs } knownDate
  | .contains => .sure { base "CONTAINS_SUBSTR" with
      strict := false, nonNull := !f.types.head?.any (fun t => t.hasStruct || t == .json || t matches .array _),
      fails := fun vs => !f.types.head?.any searchable || decide (vs[1]? = some none), fact := containsFact, sample := fun _ => .bool true } knownContains
  | .raiseAs t => .sure { base ("ERROR, as a value of type " ++ t.text) with nonNull := true, strict := false } fun _ => some (.error .argument)
  | .groups t => .sure { base "REGEXP_EXTRACT_GROUPS" with
      strict := false, nonNull := false, fails := fun vs => decide (vs[1]? = some none), fact := groupsFact } (knownGroups (groupCount t))

/-- `DATE` of a text is not in the documentation; a text that is more than a date can name a time zone. A text that is a date has its value anyway (`knownDate`).

意味: 結果が、引数のほかに依るもの。STRUCT の変換では、文字列の欄がタイムゾーンの名前を含みうる。SAFE_CAST では、欄が変換できないときに、どこが NULL に
なるかを、文書が述べていない。書式を指定した変換は `CastFormat.rests` による。値の中に FLOAT64、GEOGRAPHY、JSON の中の短い整数でない数（JSON を作る関数では NUMERIC も）があれば、それを書いた文字列は、BigQuery の版に依る。 -/
def rests (f : TypedFact) : RestsOn :=
  match f.kind with
  | .castTo t => CastFormat.rests t
  | .castNested _ => .always [.zoneRules, .defaultZone, .engine]
  | .castInner _ => .always [.zoneRules, .defaultZone, .engine, .unknown]
  | .date => if f.types = [.date] then [] else .always [.zoneRules, .defaultZone]
  | .typeName | .groups _ | .raiseAs _ => []
  | .contains => .when (Datum.anyHolds (·.isApprox)) [.engine] ++ .when (Datum.anyHolds (·.isTimestamp)) [.defaultZone]
  | .format => .when (Datum.anyHolds (·.isApprox)) [.engine] ++ .when (Datum.anyHolds (·.isTimestamp)) [.defaultZone]
  | .toJsonString => .when (Datum.anyHolds (·.isApprox)) [.engine]
  | .toJson | .jsonArray | .jsonObject | .jsonSet | .jsonArrayAppend | .jsonArrayInsert => .when (Datum.anyHolds (·.isWide)) [.engine]

theorem entry_ok (f : TypedFact) : f.entry.Ok := by
  obtain ⟨k, ts⟩ := f
  cases k <;> dsimp only [entry]
  case contains =>
    refine Entry.table_ok (.inl rfl) fun vs => ⟨?_, by cases vs with | nil => rfl | cons v _ => cases v <;> rfl⟩
    unfold byFirst; split <;> trivial
  case castInner => exact Entry.table_ok_of (.inl rfl) nofun
  case groups => exact Entry.table_ok (.inl rfl) fun vs => ⟨byFirst_some vs, groupsFact_empty vs _⟩
  case toJson | jsonArray | jsonObject | jsonSet | jsonArrayAppend | jsonArrayInsert =>
    refine Entry.table_ok (.inl rfl) fun vs => ⟨byFirst_some vs, JsonFact.shallow_of_le ?_⟩
    simp only [Entry.table, byFirst, result]
    have := JsonFact.nesting_null
    split <;> simp only [SqlType.someValue] <;> omega
  all_goals exact Entry.table_ok (.inl rfl) fun vs => ⟨byFirst_some vs, rfl⟩

-- The examples of the documentation, and the finite trial of a case where a group takes no part.
example : let s (x : String) : Value := some (.str x)
    let is (r : Option (Except Err Value)) (v : Value) : Bool := match r with | some (.ok w) => decide (w = v) | _ => false
    is (knownContains [s "the blue house", s "Blue house"]) (some (.bool true)) ∧ is (knownContains [s "the red house", s "blue"]) (some (.bool false)) ∧
    is (knownGroups 3 [s "abc123xyz", s "([a-z]+)([0-9]+)([a-z]+)"]) (some (.struct [s "abc", s "123", s "xyz"])) ∧
    is (knownGroups 2 [s "b", s "(a)|(b)"]) (some (.struct [none, s "b"])) ∧ is (knownGroups 1 [s "x", s "(a)"]) none ∧
    (knownContains [s "é", s "É"]).isNone := by decide +kernel

def kindCode : TypedKind → List Nat
  | .toJson => [0]
  | .toJsonString => [1]
  | .jsonArray => [2]
  | .jsonObject => [3]
  | .format => [4]
  | .typeName => [5]
  | .castTo t => 6 :: t.code
  | .date => [7]
  | .jsonSet => [8]
  | .jsonArrayAppend => [9]
  | .jsonArrayInsert => [10]
  | .castNested t => 11 :: t.code
  | .contains => [12]
  | .groups t => 13 :: t.code
  | .castInner t => 14 :: t.code
  | .raiseAs t => 15 :: t.code

theorem code_inj {f g : TypedFact} (h : kindCode f.kind ++ typesCode f.types = kindCode g.kind ++ typesCode g.types) : f = g := by
  obtain ⟨a, ts⟩ := f
  obtain ⟨b, us⟩ := g
  cases a <;> cases b <;> simp only [kindCode, List.cons_append, List.nil_append, List.cons.injEq, true_and, reduceCtorEq, false_and,
    Nat.reduceEqDiff] at h
  all_goals first
    | (rw [typesCode_inj h]; done)
    | (obtain ⟨rfl, h1⟩ := SqlType.code_inj h; rw [typesCode_inj h1]; done)
    | (revert h; simp; done)

def kindCtor : TypedKind → Ctor
  | .toJson => .mk "toJson" []
  | .toJsonString => .mk "toJsonString" []
  | .jsonArray => .mk "jsonArray" []
  | .jsonObject => .mk "jsonObject" []
  | .format => .mk "format" []
  | .typeName => .mk "typeName" []
  | .castTo t => .mk "castTo" [.type t]
  | .date => .mk "date" []
  | .jsonSet => .mk "jsonSet" []
  | .jsonArrayAppend => .mk "jsonArrayAppend" []
  | .jsonArrayInsert => .mk "jsonArrayInsert" []
  | .castNested t => .mk "castNested" [.type t]
  | .contains => .mk "contains" []
  | .groups t => .mk "groups" [.type t]
  | .castInner t => .mk "castInner" [.type t]
  | .raiseAs t => .mk "raiseAs" [.type t]

end TypedFact

instance : Partly TypedFact where
  entry := TypedFact.entry
  rests := TypedFact.rests
  code f := TypedFact.kindCode f.kind ++ typesCode f.types
  ctor f := .mk "mk" [TypedFact.kindCtor f.kind, .types f.types]
  -- one for every list of types; there is no list of them
  all := []
  code_inj := TypedFact.code_inj
  ok := TypedFact.entry_ok

end Flowtract.GoogleSql.Core
