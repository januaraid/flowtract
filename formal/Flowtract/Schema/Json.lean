import Flowtract.Schema
import Flowtract.Adapter.Json

/-!
# Flowtract.Schema.Json — the hand-over form of declared schemas (`flowtract-schemas/1`)

A declaration of external input tables lives in the user's Lean project as a constant of
type `List Flowtract.Schema.Table`. The program that reads that constant
(`flowtract-model --schemas`) and the program that uses it (`flowtract-translate`) are two
processes; this module defines the one document they exchange:

    {"schema":"flowtract-schemas/1",
     "tables":[{"table":"p.d.t",
                "columns":[{"name":"x","type":<type>,"mode":"NULLABLE","params":[10],
                            "collation":null}]}]}

    <type> = {"kind":"INT64"}                       one of the names of `ColType.name`
           | {"kind":"RANGE","element":<type>}
           | {"kind":"STRUCT","fields":[{"name":"f","type":<type>,"mode":"NULLABLE"}]}
           | {"kind":"OTHER","name":"<the type name as written>"}

It is a transport form of the Lean declaration, not a second place where schemas are
kept: nothing reads such a document from a file of a project.

* `toJson` writes the document, in a fixed order. Every member is always written, except `"pseudo":true` of a column, which
  only a pseudo column has, and `"expires"` of a table, which only a table that loses rows by age has: `true` if any row can go, or
  `{"column":"day","unit":"DAY","ms":2592000000}` for the partitions of a column; and `"external":true` of a table, which only an external table has.
* `ofJson` reads it and refuses everything else: another `schema` name, a missing member,
  a member this format does not have, a value of the wrong kind, a number that is not a
  decimal natural number, an unknown `kind` or `mode`, a `pseudo` that is not `true`, an `expires` of another form, types nested deeper than
  `maxDepth`. The order of the members of an object does not matter.

**Not proved**: that `ofJson (toJson ts) = .ok ts` for every declaration. It holds for
the examples at the end of this file (checked by the kernel), and for declarations nested
deeper than `maxDepth` it does not hold: `ofJson` refuses them. A repeated key in an
object is not detected here (`Flowtract.Adapter.Json`); the transport rejects it.
-/

namespace Flowtract.Schema

open Flowtract.Adapter (Json)

/-- 意味: 宣言の受け渡しの形式の名前。 -/
def schemasFormat : String := "flowtract-schemas/1"

/-- 意味: 型の入れ子の深さの上限（受け渡しの文書を読むとき）。これより深い入れ子は拒否する。 -/
def maxDepth : Nat := 32

/-- 意味: モードの名前（BigQuery の表記）。 -/
def Mode.name : Mode → String
  | .nullable => "NULLABLE"
  | .required => "REQUIRED"
  | .repeated => "REPEATED"

mutual
/-- 意味: 型を、STRUCT の項目（名前、型、モード）と RANGE の要素の型まで書き出したもの。人が実際のテーブルと見比べるための表記。

例: `STRUCT<city STRING REQUIRED, zip STRING NULLABLE>`。 -/
def ColType.text : ColType → String
  | .range e => "RANGE<" ++ e.text ++ ">"
  | .struct fs => "STRUCT<" ++ Field.listText fs ++ ">"
  | t => t.name
/-- 意味: STRUCT の項目の並びを、`, ` で区切って書いたもの。 -/
def Field.listText : List Field → String
  | [] => ""
  | [.mk n t m] => n ++ " " ++ t.text ++ " " ++ m.name
  | .mk n t m :: f :: rest => n ++ " " ++ t.text ++ " " ++ m.name ++ ", " ++ Field.listText (f :: rest)
end

/-- 意味: 列の宣言を書き出したもの。名前、型（引数と、STRUCT の中の項目まで）、モード、照合順序（宣言が無ければ書かない）、疑似列であれば、その印。

例: `address STRUCT<city STRING REQUIRED> NULLABLE`、`note STRING(10) NULLABLE COLLATE 'und:ci'`。 -/
def Column.text (c : Column) : String :=
  c.name ++ " " ++ c.type.text ++
    (if c.params.isEmpty then "" else "(" ++ ", ".intercalate (c.params.map toString) ++ ")") ++
    " " ++ c.mode.name ++ (match c.collation with | some k => " COLLATE '" ++ k ++ "'" | none => "") ++
    (if c.pseudo then " (pseudo column)" else "")

/-- 題名: 列の宣言を書き出したものは、疑似列なら、疑似列の印で終わる

変数:
* `c` — 宣言された列。例: `_PARTITIONTIME` -/
theorem Column.text_pseudo (c : Column) (h : c.pseudo = true) : ∃ s, c.text = s ++ " (pseudo column)" := by
  unfold Column.text
  rw [ite_eq_left h]
  exact ⟨_, rfl⟩

/-- 意味: モードの名前から、モード。知らない名前は「なし」。 -/
def Mode.ofName? (s : String) : Option Mode :=
  if s = "NULLABLE" then some .nullable
  else if s = "REQUIRED" then some .required
  else if s = "REPEATED" then some .repeated
  else none

/-- 意味: 引数を持たない型の名前から、その型。`RANGE`・`STRUCT` と知らない名前は「なし」。 -/
def ColType.ofSimpleName? (s : String) : Option ColType :=
  [ColType.bool, .int64, .float64, .numeric, .bignumeric, .string, .bytes, .date, .time,
    .datetime, .timestamp, .interval, .json, .geography].find? (·.name == s)

/-! ## Writing -/

mutual
/-- 意味: 型を、受け渡しの形式の JSON の値として書いたもの。 -/
def ColType.toJson : ColType → Json
  | .range e => .obj [("kind", .str "RANGE"), ("element", e.toJson)]
  | .struct fs => .obj [("kind", .str "STRUCT"), ("fields", .arr (Field.listToJson fs))]
  | .other n => .obj [("kind", .str "OTHER"), ("name", .str n)]
  | t => .obj [("kind", .str t.name)]
/-- 意味: STRUCT の項目の並びを、JSON の値の並びとして書いたもの。 -/
def Field.listToJson : List Field → List Json
  | [] => []
  | .mk n t m :: rest =>
    .obj [("name", .str n), ("type", t.toJson), ("mode", .str m.name)] :: Field.listToJson rest
end

/-- 意味: 列を、受け渡しの形式の JSON の値として書いたもの。`pseudo` は疑似列だけに書き、ほかの項目は省かずに書く。 -/
def Column.toJson (c : Column) : Json :=
  [("name", .str c.name), ("type", c.type.toJson), ("mode", .str c.mode.name),
    ("params", .arr (c.params.map fun n => .num (toString n))),
    ("collation", match c.collation with
      | some s => .str s
      | none => .null)] |> fun fs => .obj (if c.pseudo then fs ++ [("pseudo", .bool true)] else fs)

/-- 意味: テーブルの宣言を、受け渡しの形式の JSON の値として書いたもの。`expires` は、行が期限で消えるテーブルだけに、`external` は、外部テーブルだけに書く。 -/
def Table.toJson (t : Table) : Json :=
  [("table", .str t.table), ("columns", .arr (t.columns.map Column.toJson))] |> fun fs =>
    .obj ((match t.expires with
      | .never => fs
      | .anyRow => fs ++ [("expires", .bool true)]
      | .partitions c u ms => fs ++ [("expires", .obj [("column", .str c), ("unit", .str u.name), ("ms", .num (toString ms))])]) ++
      if t.external then [("external", .bool true)] else [])

/-- 意味: 宣言の一覧を、受け渡しの文書（`flowtract-schemas/1`）として書いたもの。

例: 宣言が 1 つも無ければ `{"schema":"flowtract-schemas/1","tables":[]}`。 -/
def toJson (ts : List Table) : Json :=
  .obj [("schema", .str schemasFormat), ("tables", .arr (ts.map Table.toJson))]

/-! ## Reading -/

/-- A decimal natural number written with digits only (no sign, no fraction, no exponent,
no leading zero except `0` itself). -/
def natOfText? (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | cs =>
    if cs.all Char.isDigit && (cs.length = 1 || cs.head? ≠ some '0') then
      some (cs.foldl (fun n c => n * 10 + (c.toNat - 48)) 0)
    else none

/-- The members of an object, checked: an object with exactly the keys `keys` (in any
order, each once). -/
def membersOf (what : String) (keys : List String) (j : Json) :
    Except String (List (String × Json)) :=
  match j with
  | .obj fs =>
    match (fs.map (·.1)).find? (fun k => !keys.contains k) with
    | some k => .error (what ++ ": unknown member " ++ k)
    | none =>
      match keys.find? (fun k => (fs.lookup k).isNone) with
      | some k => .error (what ++ ": member " ++ k ++ " is missing")
      | none =>
        if fs.length = keys.length then .ok fs
        else .error (what ++ ": a member occurs more than once")
  | _ => .error (what ++ ": not an object")

/-- The text of the member `k`. -/
def strOf (what k : String) (fs : List (String × Json)) : Except String String :=
  match fs.lookup k with
  | some (.str s) => .ok s
  | _ => .error (what ++ ": member " ++ k ++ " is not a text")

/-- The array of the member `k`. -/
def arrOf (what k : String) (fs : List (String × Json)) : Except String (List Json) :=
  match fs.lookup k with
  | some (.arr xs) => .ok xs
  | _ => .error (what ++ ": member " ++ k ++ " is not an array")

/-- The mode named by the member `mode`. -/
def modeOf (what : String) (fs : List (String × Json)) : Except String Mode :=
  match strOf what "mode" fs with
  | .error e => .error e
  | .ok s =>
    match Mode.ofName? s with
    | some m => .ok m
    | none => .error (what ++ ": unknown mode " ++ s)

/-- One field of a STRUCT, read with the reader `type` for its type. -/
def Field.ofJsonWith (type : Json → Except String ColType) (j : Json) : Except String Field :=
  match membersOf "field" ["name", "type", "mode"] j with
  | .error e => .error e
  | .ok fs =>
    match strOf "field" "name" fs, fs.lookup "type", modeOf "field" fs with
    | .ok n, some tj, .ok m =>
      match type tj with
      | .ok t => .ok (.mk n t m)
      | .error e => .error e
    | .error e, _, _ => .error e
    | _, none, _ => .error "field: member type is missing"
    | _, _, .error e => .error e

/-- The refusal of a type nested deeper than `maxDepth`. It is the one refusal of `ofJson`
that the content of a declaration can cause when the document was written by `toJson`. -/
def nestedTooDeeply : String := "type: nested too deeply"

/-- 意味: 受け渡しの形式の JSON の値から、型を読む。`fuel` は入れ子の深さの残り。 -/
def ColType.ofJson : (fuel : Nat) → Json → Except String ColType
  | 0, _ => .error nestedTooDeeply
  | fuel + 1, j =>
    match j with
    | .obj fs =>
      match fs.lookup "kind" with
      | some (.str "RANGE") =>
        match membersOf "type RANGE" ["kind", "element"] j with
        | .error e => .error e
        | .ok fs =>
          match fs.lookup "element" with
          | some e =>
            match ColType.ofJson fuel e with
            | .ok t => .ok (.range t)
            | .error err => .error err
          | none => .error "type RANGE: member element is missing"
      | some (.str "STRUCT") =>
        match membersOf "type STRUCT" ["kind", "fields"] j with
        | .error e => .error e
        | .ok fs =>
          match arrOf "type STRUCT" "fields" fs with
          | .error e => .error e
          | .ok xs =>
            match xs.mapM (Field.ofJsonWith (ColType.ofJson fuel)) with
            | .ok fields => .ok (.struct fields)
            | .error err => .error err
      | some (.str "OTHER") =>
        match membersOf "type OTHER" ["kind", "name"] j with
        | .error e => .error e
        | .ok fs =>
          match strOf "type OTHER" "name" fs with
          | .ok n => .ok (.other n)
          | .error e => .error e
      | some (.str k) =>
        match membersOf ("type " ++ k) ["kind"] j with
        | .error e => .error e
        | .ok _ =>
          match ColType.ofSimpleName? k with
          | some t => .ok t
          | none => .error ("type: unknown kind " ++ k)
      | _ => .error "type: member kind is missing or not a text"
    | _ => .error "type: not an object"

/-- 意味: 受け渡しの形式の JSON の値から、列を読む。 -/
def Column.ofJson (j : Json) : Except String Column := do
  let what := "column"
  let pseudo := (j.get? "pseudo").isSome
  let fs ← membersOf what (["name", "type", "mode", "params", "collation"] ++ if pseudo then ["pseudo"] else []) j
  if pseudo && (match fs.lookup "pseudo" with | some (.bool true) => false | _ => true) then .error "column: member pseudo is not true"
  let name ← strOf what "name" fs
  let type ← match fs.lookup "type" with
    | some tj => ColType.ofJson maxDepth tj
    | none => .error "column: member type is missing"
  let mode ← modeOf what fs
  let params ← (← arrOf what "params" fs).mapM fun p =>
    match p with
    | .num t =>
      match natOfText? t with
      | some n => pure n
      | none => .error ("column " ++ name ++ ": a parameter is not a decimal natural number")
    | _ => .error ("column " ++ name ++ ": a parameter is not a number")
  let collation ← match fs.lookup "collation" with
    | some .null => pure none
    | some (.str s) => pure (some s)
    | _ => .error ("column " ++ name ++ ": member collation is neither null nor a text")
  pure { name, type, mode, params, collation, pseudo }

/-- 意味: 受け渡しの形式の JSON の値から、消えうる行を読む。 -/
def Expiry.ofJson : Json → Except String Expiry
  | .bool true => .ok .anyRow
  | .obj m => do
    let fs ← membersOf "expires" ["column", "unit", "ms"] (.obj m)
    let column ← strOf "expires" "column" fs
    let unit ← match PartitionUnit.ofName? (← strOf "expires" "unit" fs) with
      | some u => pure u
      | none => .error "expires: unknown unit"
    match fs.lookup "ms" with
    | some (.num t) => match natOfText? t with
      | some ms => pure (.partitions column unit ms)
      | none => .error "expires: ms is not a decimal natural number"
    | _ => .error "expires: ms is not a number"
  | _ => .error "table: member expires is neither true nor an object"

/-- 意味: 受け渡しの形式の JSON の値から、テーブルの宣言を読む。 -/
def Table.ofJson (j : Json) : Except String Table := do
  let written := j.get? "expires"
  let outside := j.get? "external"
  let fs ← membersOf "table" (["table", "columns"] ++ (if written.isSome then ["expires"] else []) ++ if outside.isSome then ["external"] else []) j
  let external ← match outside with
    | none => pure false
    | some (.bool true) => pure true
    | some _ => .error "table: member external is not true"
  let expires ← match written with
    | none => pure .never
    | some v => Expiry.ofJson v
  let table ← strOf "table" "table" fs
  let columns ← (← arrOf "table" "columns" fs).mapM Column.ofJson
  pure { table, columns, expires, external }

/-- 意味: 受け渡しの文書（`flowtract-schemas/1`）から、宣言の一覧を読む。形式の名前が違う文書、
この形式に無い項目、欠けた項目、種類の違う値は拒否する。宣言が形として正しいか
（`Schema.wellFormed`）は、ここでは見ない。

例: `{"schema":"flowtract-schemas/1","tables":[]}` は、空の一覧。 -/
def ofJson (j : Json) : Except String (List Table) := do
  let fs ← membersOf "schemas" ["schema", "tables"] j
  let name ← strOf "schemas" "schema" fs
  if name ≠ schemasFormat then .error ("schemas: unknown format " ++ name)
  else (← arrOf "schemas" "tables" fs).mapM Table.ofJson

/-! ## Examples (checked by the kernel)

A declaration with every kind of content — plain types, a parameter, a collation, a
repeated column, nested STRUCT and RANGE, an unknown type name — is read back unchanged
from the document `toJson` writes. -/

/-- 例に使う宣言。 -/
def exampleTables : List Table :=
  [ { table := "p.raw.orders"
      columns :=
        [ { name := "order_id", type := .int64, mode := .required },
          { name := "note", type := .string, params := [10], collation := some "und:ci" },
          { name := "tags", type := .string, mode := .repeated },
          { name := "price", type := .numeric, params := [10, 2] },
          { name := "address"
            type := .struct [.mk "city" .string .nullable,
              .mk "geo" (.struct [.mk "lat" .float64 .required]) .nullable,
              .mk "valid" (.range .date) .nullable] },
          { name := "x", type := .other "FUTURETYPE" },
          { name := "_PARTITIONTIME", type := .timestamp, pseudo := true } ] },
    { table := "p.raw.empty", columns := [], expires := .anyRow },
    { table := "p.raw.visits", columns := [{ name := "day", type := .date }], expires := .partitions "day" .day 2592000000 },
    { table := "p.raw.rates", columns := [{ name := "rate", type := .numeric }], external := true } ]

/-- The result is the value `x`. -/
def isOk {α : Type} [DecidableEq α] (r : Except String α) (x : α) : Bool :=
  match r with
  | .ok y => decide (y = x)
  | .error _ => false

/-- The result is the refusal with the text `e`. -/
def isError {α : Type} (r : Except String α) (e : String) : Bool :=
  match r with
  | .ok _ => false
  | .error e' => e' == e

/-- 題名: 例: さまざまな内容を含むスキーマの宣言は、JSON に書いて読み戻すと元のとおりになる -/
theorem example_roundtrip : isOk (ofJson (toJson exampleTables)) exampleTables = true := by
  decide +kernel

/-- 題名: 例: 未知の形式名・未知の項目・tables の欠落・未知の型の種類を持つスキーマの JSON は断られる -/
theorem example_refusals :
    isError (ofJson (.obj [("schema", .str "flowtract-schemas/2"), ("tables", .arr [])]))
        "schemas: unknown format flowtract-schemas/2" = true
      ∧ isError (ofJson (.obj [("schema", .str schemasFormat), ("tables", .arr []), ("x", .null)]))
        "schemas: unknown member x" = true
      ∧ isError (ofJson (.obj [("schema", .str schemasFormat)]))
        "schemas: member tables is missing" = true
      ∧ isError (ColType.ofJson maxDepth (.obj [("kind", .str "INT65")]))
        "type: unknown kind INT65" = true
      ∧ isError (ColType.ofJson maxDepth (.obj [("kind", .str "INT64"), ("element", .null)]))
        "type INT64: unknown member element" = true := by
  decide +kernel

end Flowtract.Schema
