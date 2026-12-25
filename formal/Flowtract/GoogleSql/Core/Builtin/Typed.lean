import Flowtract.GoogleSql.Core.Builtin.Json
import Flowtract.GoogleSql.Core.Builtin.Text

/-!
# Flowtract.GoogleSql.Core.Builtin.Typed — functions whose result depends on the types of the arguments

A value of the model carries neither the names of the fields of a STRUCT nor the type of the ends of a RANGE. The JSON functions, `FORMAT`
with `%t` and `%T`, and `TYPEOF` depend on them, so here a function is one name **with the types of its arguments**.

Sources: "JSON encodings" (page "JSON functions"), "%t and %T behavior" (page "String functions"), `TYPEOF` (page "Utility functions"), and
the page "Format elements" for `CAST(… AS … FORMAT …)`. Known are the texts `TO_JSON_STRING` gives for values whose encoding is known, with
names of fields that need no escape and are all different; and the names `TYPEOF` gives for types without a STRUCT. A NULL time zone after
`AT TIME ZONE` is open: the page does not mention it.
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

/-- 意味: 引数の型によって結果の変わる関数の種類。`castTo` は、書式を指定した、型 `target` への変換で、引数は、値、書式、あればタイムゾーン。 -/
inductive TypedKind where
  | toJson
  | toJsonString
  | jsonArray
  | jsonObject
  | format
  | typeName
  | castTo (target : SqlType)
  | date
  deriving DecidableEq, Repr

/-- 意味: 関数の種類と、引数の型の並び。 -/
structure TypedFact where
  kind : TypedKind
  types : List SqlType
  deriving DecidableEq, Repr

mutual
/-- 意味: 型の中に、JSON にするときに失敗しうる値の型があること。正確に表せない数を含みうる NUMERIC と BIGNUMERIC、JSON、および、文書に JSON での
書き方の無い GEOGRAPHY。 -/
def SqlType.risky : SqlType → Bool
  | .numeric | .bignumeric | .json | .geography => true
  | .array t => t.risky
  | .struct fs => SqlType.anyRisky fs
  | _ => false
def SqlType.anyRisky : List (String × SqlType) → Bool
  | [] => false
  | (_, t) :: fs => t.risky || SqlType.anyRisky fs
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

/-- NULL for a value or a format that is NULL. -/
def knownCast : List Value → Option (Except Err Value)
  | none :: _ | some _ :: none :: _ => give none
  | _ => none

/-- The date of a DATE, or of a text that is a date and nothing else. The value of any other text is open. -/
def knownDate : List Value → Option (Except Err Value)
  | [some (.date d)] => give (some (.date d))
  | [some (.str s)] => (dateOf? s.toList).bind fun d => give (some (.date d))
  | _ => none

/-- 意味: 関数の種類ごとに、引数の型の並びの形が正しいこと。名前と値を並べる関数では、1 つおきに STRING。ほかの正しさは、解析器が確かめている。 -/
def wellFormed : TypedKind → List SqlType → Bool
  | .toJson, [_] | .toJson, [_, .bool] | .toJsonString, [_] | .toJsonString, [_, .bool] | .typeName, [_] => true
  | .castTo _, [_, .string] | .castTo _, [_, .string, .string] => true
  | .jsonArray, _ | .date, [.string] | .date, [.date] => true
  | .format, .string :: _ => true
  | .jsonObject, [.array .string, .array _] => true
  | .jsonObject, ts => pairsOf ts
  | _, _ => false
where
  pairsOf : List SqlType → Bool
    | [] => true
    | .string :: _ :: ts => pairsOf ts
    | _ => false

def result : TypedKind → SqlType
  | .toJson | .jsonArray | .jsonObject => .json
  | .toJsonString | .format | .typeName => .string
  | .castTo t => t
  | .date => .date

/-- 意味: 関数ごとの、分かっていること。 -/
def entry (f : TypedFact) : Entry :=
  let base (text : String) := Entry.table text (if wellFormed f.kind f.types then [f.types] else []) (result f.kind) (result f.kind)
  let wide := f.types.any (·.risky)
  match f.kind with
  | .toJson => .sure { base "TO_JSON" with strict := false, fails := fun vs => wide || (vs.drop 1).any (·.isNone) } fun _ => none
  | .toJsonString => .sure { base "TO_JSON_STRING" with strict := false, total := true } (knownText f.types)
  | .jsonArray => .sure { base "JSON_ARRAY" with strict := false, fails := fun _ => wide } fun _ => none
  | .jsonObject => .sure { base "JSON_OBJECT" with strict := false, fails := fun vs => wide || JsonFact.objectFails vs } fun _ => none
  | .format => .sure { base "FORMAT" with strict := false, fails := TextFact.formatFails } TextFact.formatValue
  | .typeName => .sure { base "TYPEOF" with strict := false, total := true } fun _ => match f.types with
      | [t] => if t.hasStruct then none else give (some (.str t.text))
      | _ => none
  | .castTo t => .sure { base ("CAST(… AS " ++ t.text ++ " FORMAT …)") with strict := false } knownCast
  | .date => .sure { base "DATE" with fails := fun _ => f.types != [.date] } knownDate

theorem entry_ok (f : TypedFact) : f.entry.Ok := by
  obtain ⟨k, ts⟩ := f
  cases k <;> dsimp only [entry] <;> exact Entry.table_ok (.inl rfl) fun vs => ⟨byFirst_some vs, rfl⟩

def kindCode : TypedKind → List Nat
  | .toJson => [0]
  | .toJsonString => [1]
  | .jsonArray => [2]
  | .jsonObject => [3]
  | .format => [4]
  | .typeName => [5]
  | .castTo t => 6 :: t.code
  | .date => [7]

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

end TypedFact

instance : Partly TypedFact where
  entry := TypedFact.entry
  code f := TypedFact.kindCode f.kind ++ typesCode f.types
  ctor f := .mk "mk" [TypedFact.kindCtor f.kind, .types f.types]
  -- one for every list of types; there is no list of them
  all := []
  code_inj := TypedFact.code_inj
  ok := TypedFact.entry_ok

end Flowtract.GoogleSql.Core
