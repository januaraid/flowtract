import Flowtract.Schema.Json
import Flowtract.Schema.Nested

/-!
# Flowtract.Schema.Import — from BigQuery table metadata to a Lean declaration

The schema of an external input table is declared in Lean and maintained there (eighth
directive §3). So that nobody has to copy a schema by hand or by free transcription, this
module converts the metadata of a table, as BigQuery writes it (`bq show --format=json
project:dataset.table`, the `Table` resource of the BigQuery API), into a
`Flowtract.Schema.Table`, and renders declarations as the Lean source text of one
constant. The conversion is deterministic and takes its input as a value: **nothing here
connects to anything**; who obtains the metadata, and how, is outside Flowtract. The other form of the metadata, the rows of `INFORMATION_SCHEMA.COLUMNS`, is read by
`Flowtract.Assess.Metadata`, for the diagnosis and for the declaration alike.

## What is read from a table resource

| Member | Treatment |
|---|---|
| `tableReference` (`projectId`, `datasetId`, `tableId`; no other member) | consumed: the table name `projectId.datasetId.tableId` |
| `schema` (`fields`; no other member) | consumed |
| `type` | consumed: must be present and `TABLE`. A view, a materialized view, an external table and a snapshot (`VIEW`, `MATERIALIZED_VIEW`, `EXTERNAL`, `SNAPSHOT`, any other value) are refused: what a query sees of them was not examined. A resource that does not state its kind is refused as well: the kind is never assumed |
| `kind`, `etag`, `id`, `selfLink`, `location`, `description`, `friendlyName`, `labels`, `creationTime`, `lastModifiedTime` | ignored: identification and administration of the table; says nothing about its columns |
| `expirationTime` | the table is deleted as a whole at that time. For a wildcard table this is a loss of rows, because its tables go one after the other: `expires := .anyRow`. For another table it is not carried into the declaration; that the table is read before that time is among the premises of every reading (`Adapter.outsidePremises`) |
| `numBytes`, `numLongTermBytes`, `numRows`, `numActiveLogicalBytes`, `numLongTermLogicalBytes`, `numTotalLogicalBytes`, `numActivePhysicalBytes`, `numLongTermPhysicalBytes`, `numTimeTravelPhysicalBytes`, `numTotalPhysicalBytes`, `numCurrentPhysicalBytes`, `numPartitions` | ignored: sizes of the stored data; a declaration is about the shape, never about the rows |
| `timePartitioning` | `type` and `field` consumed: a table partitioned by the time of ingestion (no `field`) gets the pseudo column `_PARTITIONTIME`, and `_PARTITIONDATE` where the partitions are days (partitioned-tables: the other partitions have none). Both can be NULL: they are, for rows still in the streaming buffer. With `expirationMs` the declaration gets `expires := .partitions` with the column (`_PARTITIONTIME` without a `field`), the unit and the number; `.anyRow` where one of them is not understood, and for a wildcard table |
| `rangePartitioning`, `clustering`, `requirePartitionFilter` | ignored: storage layout |
| every other member | refused, by name |

**Wildcard tables.** `bq show` knows no wildcard. The resource of the newest of the tables, with a `tableId` that ends with `*` written into it, becomes
the declaration of the wildcard table (`Table.forWildcard`): with the pseudo column `_TABLE_SUFFIX`, and with every REQUIRED column, and every
REQUIRED field inside a STRUCT, NULLABLE, because an older table can lack it or can have it without that mode.

A view, a materialized view, an external table and a table with constraints carry
members that are not in this table and are therefore refused: what they mean for the
columns a query sees was not examined.

## What is read from a field of the schema

| Member | Treatment |
|---|---|
| `name` | consumed |
| `type` | consumed (`typeOfName`): the standard names and the legacy names `INTEGER`, `FLOAT`, `BOOLEAN`, `RECORD`; any other name becomes `ColType.other` with the name as written — never a similar known type |
| `mode` | consumed; absent means NULLABLE (the documented default of the API) |
| `fields` | consumed for `RECORD` / `STRUCT`; refused on any other type |
| `rangeElementType` (`type`; no other member) | consumed for `RANGE`; refused on any other type |
| `maxLength`; `precision`, `scale` | consumed as the type parameters (`[maxLength]`; `[precision]` or `[precision, scale]`), a decimal number written as a number or as a text; refused inside a STRUCT (a declared STRUCT field has no place for them) |
| `timestampPrecision` | consumed for `TIMESTAMP`, as the type parameter (documented values: 6, the default, and 12); refused on any other type. Inside a STRUCT more than 6 digits make a type of its own (`inside`) |
| `collation` | consumed; refused inside a STRUCT (no place for it) |
| `description` | ignored: documentation (it is not carried into the declaration) |
| `policyTags` | ignored: access control of the column; the shape of the table does not depend on it |
| `defaultValueExpression`, `roundingMode` and every other member | refused, by name |

A JSON document with a repeated key must not arrive here: the value type keeps the first
(`Flowtract.Adapter.Json`); rejecting it is the business of whoever parses the bytes.

`render` writes the declaration with every default left out (`mode := .nullable`,
`params := []`, `collation := none`, `pseudo := false`, `expires := .never`). That the rendered text elaborates to the value it
was rendered from is not proved; it is checked for the fixture declarations by building
them and reading them back.
-/

namespace Flowtract.Schema

open Flowtract.Adapter (Json)

/-- 意味: BigQuery のメタデータに書かれた型の名前から、宣言の型（入れ子の中身を持たないもの）。
`RECORD`・`STRUCT`・`RANGE` は中身が要るので、ここでは扱わない。古い名前 `FLOAT` と、
型の別名（`typeAliases`）は、対応する標準の型にする。知らない名前は、書かれたまま `other` にする。

例: `INTEGER` は INT64。`FOO` は `other "FOO"`。 -/
def typeOfName (s : String) : ColType :=
  if s = "FLOAT" then .float64 else ((aliased? s).or (ColType.ofSimpleName? s)).getD (.other s)

/-- 題名: 型の別名は、宣言でも、その型として読む

変数:
* `x` — 別名と、その型。例: `INTEGER` と INT64 -/
theorem typeOfName_alias : ∀ x ∈ typeAliases, typeOfName x.name = x.type := by decide +kernel

/-- The first member of the object that is not in `known`. -/
def unknownMember (known : List String) (j : Json) : Option String :=
  j.keys.find? fun k => !known.contains k

/-- A decimal natural number written as a JSON number or as a text. -/
def natOfJson? : Json → Option Nat
  | .num t => natOfText? t
  | .str t => natOfText? t
  | _ => none

/-- The members of a schema field that are consumed or ignored (see the table above). -/
def fieldMembers : List String :=
  ["name", "type", "mode", "fields", "rangeElementType", "maxLength", "precision", "scale", "timestampPrecision",
    "collation", "description", "policyTags"]

/-- What a schema field says besides its name: type, mode, parameters, collation. -/
structure FieldParts where
  name : String
  type : ColType
  mode : Mode
  params : List Nat
  collation : Option String

/-- A declaration has no place for the parameter of a type inside a STRUCT or a RANGE. For a length or a precision that is a limit less to know; a
TIMESTAMP with more than 6 digits is another set of values.

意味: STRUCT の項目か RANGE の要素の型 `t` に、型の引数 `ps` があるときの、宣言に書く型。マイクロ秒より細かい TIMESTAMP は、知らない型とする。 -/
def inside (t : ColType) (ps : List Nat) : ColType :=
  if t == .timestamp && ps.any (6 < ·) then .other ("TIMESTAMP(" ++ ", ".intercalate (ps.map toString) ++ ")") else t

/-- The type parameters a field states. -/
def paramsOf (what : String) (j : Json) : Except String (List Nat) :=
  let num (k : String) : Except String (Option Nat) :=
    match j.get? k with
    | none => .ok none
    | some v =>
      match natOfJson? v with
      | some n => .ok (some n)
      | none => .error (what ++ ": member " ++ k ++ " is not a decimal natural number")
  if (j.get? "timestampPrecision").isSome then
    if j.getStr? "type" ≠ some "TIMESTAMP" then .error (what ++ ": member timestampPrecision on a type that is not TIMESTAMP")
    else if ["maxLength", "precision", "scale"].any fun k => (j.get? k).isSome then
      .error (what ++ ": timestampPrecision is stated together with a parameter of another type")
    else (num "timestampPrecision").map Option.toList
  else
  match num "maxLength", num "precision", num "scale" with
  | .ok none, .ok none, .ok none => .ok []
  | .ok (some n), .ok none, .ok none => .ok [n]
  | .ok none, .ok (some p), .ok none => .ok [p]
  | .ok none, .ok (some p), .ok (some s) => .ok [p, s]
  | .ok _, .ok _, .ok _ =>
    .error (what ++ ": maxLength, precision and scale are stated in a combination that has no meaning")
  | .error e, _, _ => .error e
  | _, .error e, _ => .error e
  | _, _, .error e => .error e

/-- 意味: スキーマの項目 1 つから、名前・型・モード・型の引数・照合順序を読む。`fuel` は入れ子の
深さの残り。表にない項目、種類の違う値、型に合わない入れ子は拒否する。 -/
def fieldOfJson : (fuel : Nat) → Json → Except String FieldParts
  | 0, _ => .error "schema field: nested too deeply"
  | fuel + 1, j =>
    if !j.isObj then .error "schema field: not an object"
    else
      match j.getStr? "name" with
      | none => .error "schema field: member name is missing or not a text"
      | some name =>
        let what := "schema field " ++ name
        match unknownMember fieldMembers j with
        | some k => .error (what ++ ": member " ++ k ++ " is not supported")
        | none =>
          match j.getStr? "type" with
          | none => .error (what ++ ": member type is missing or not a text")
          | some tn =>
            let mode : Except String Mode :=
              match j.get? "mode" with
              | none => .ok .nullable
              | some (.str m) =>
                match Mode.ofName? m with
                | some x => .ok x
                | none => .error (what ++ ": unknown mode " ++ m)
              | some _ => .error (what ++ ": member mode is not a text")
            let collation : Except String (Option String) :=
              match j.get? "collation" with
              | none => .ok none
              | some (.str c) => .ok (if c = "" then none else some c)
              | some _ => .error (what ++ ": member collation is not a text")
            let nested : Except String (List Field) :=
              match j.get? "fields" with
              | some (.arr xs) =>
                xs.mapM fun x =>
                  match fieldOfJson fuel x with
                  | .error e => .error e
                  | .ok p =>
                    if (p.params.isEmpty || p.type == .timestamp) && p.collation.isNone then .ok (Field.mk p.name (inside p.type p.params) p.mode)
                    else .error (what ++ ": field " ++ p.name ++
                      " of the STRUCT has a type parameter or a collation, which a declaration cannot state there")
              | some _ => .error (what ++ ": member fields is not an array")
              | none => .error (what ++ ": a " ++ tn ++ " without member fields")
            let type : Except String ColType :=
              if tn = "RECORD" || tn = "STRUCT" then
                if (j.get? "rangeElementType").isSome then
                  .error (what ++ ": member rangeElementType on a type that is not RANGE")
                else nested.map ColType.struct
              else if (j.get? "fields").isSome then
                .error (what ++ ": member fields on a type that is not RECORD or STRUCT")
              else if tn = "RANGE" then
                match j.get? "rangeElementType" with
                | some e =>
                  match unknownMember ["type"] e, e.getStr? "type" with
                  | none, some en =>
                    if en = "RECORD" || en = "STRUCT" || en = "RANGE" then
                      .error (what ++ ": element type " ++ en ++ " of a RANGE is not supported")
                    else .ok (.range (typeOfName en))
                  | _, _ => .error (what ++ ": member rangeElementType is not an object with exactly the member type")
                | none => .error (what ++ ": a RANGE without member rangeElementType")
              else if (j.get? "rangeElementType").isSome then
                .error (what ++ ": member rangeElementType on a type that is not RANGE")
              else .ok (typeOfName tn)
            match type, mode, paramsOf what j, collation with
            | .ok t, .ok m, .ok ps, .ok c => .ok ⟨name, t, m, ps, c⟩
            | .error e, _, _, _ => .error e
            | _, .error e, _, _ => .error e
            | _, _, .error e, _ => .error e
            | _, _, _, .error e => .error e

/-- The members of a table resource that are ignored (see the table above). -/
def ignoredTableMembers : List String :=
  ["kind", "etag", "id", "selfLink", "location", "description", "friendlyName", "labels",
    "creationTime", "lastModifiedTime", "expirationTime",
    "numBytes", "numLongTermBytes", "numRows", "numActiveLogicalBytes", "numLongTermLogicalBytes",
    "numTotalLogicalBytes", "numActivePhysicalBytes", "numLongTermPhysicalBytes",
    "numTimeTravelPhysicalBytes", "numTotalPhysicalBytes", "numCurrentPhysicalBytes",
    "numPartitions",
    "rangePartitioning", "clustering", "requirePartitionFilter"]

/-- 意味: 取り込み時刻で分割したテーブルの疑似列。`timePartitioning` に `field` が無いことが、取り込み時刻での分割を表す。 -/
def partitionColumns (j : Json) : Except String (List Column) :=
  match j.get? "timePartitioning" with
  | none => .ok []
  | some p =>
    match p.getStr? "type", p.get? "field" with
    | some _, some (.str _) => .ok []
    | some k, none =>
      .ok ({ name := "_PARTITIONTIME", type := .timestamp, pseudo := true } ::
        if k = "DAY" then [{ name := "_PARTITIONDATE", type := .date, pseudo := true }] else [])
    | _, _ => .error "table metadata: timePartitioning: member type is missing, or type or field is not a text"

/-- 意味: 列の、REQUIRED のモードを、STRUCT の中のものも含めて、NULLABLE にしたもの。 -/
def Column.optional (c : Column) : Column :=
  { c with type := c.type.optional, mode := if c.mode = .required then .nullable else c.mode }

/-- 意味: メタデータ `j` の、名前が `name` のテーブルの、期限で消えうる行。分割の期限（`timePartitioning` の `expirationMs`）があるか、ワイルドカードの
名前で、その 1 つのテーブルに期限（`expirationTime`）があるとき。後の場合は、名前の合うテーブルが、古いものから 1 つずつ消える。ワイルドカードの
名前では、メタデータが最も新しいテーブルのものだけなので、どの行も消えうるとする。 -/
def rowsExpire (name : String) (j : Json) : Expiry :=
  let kept := (j.get? "timePartitioning").bind (·.get? "expirationMs")
  if name.toList.getLast? == some '*' then
    if kept.isSome || (j.get? "expirationTime").isSome then .anyRow else .never
  else match kept with
    | none => .never
    | some v =>
      let ms := match v with
        | .str s | .num s => natOfText? s
        | _ => none
      match (((j.get? "timePartitioning").bind (·.getStr? "type")).bind PartitionUnit.ofName?), ms with
      | some u, some ms => .partitions ((((j.get? "timePartitioning").bind (·.getStr? "field"))).getD "_PARTITIONTIME") u ms
      | _, _ => .anyRow

/-- 意味: 名前が `*` で終わる宣言なら、ワイルドカードテーブルの宣言にする。どのテーブルの行かを表す疑似列 `_TABLE_SUFFIX` を加え、REQUIRED の列と
STRUCT の中の REQUIRED の項目を NULLABLE にする。古いテーブルに無い列は、その行では NULL になり、古いテーブルでは REQUIRED でないこともあるからである。REPEATED の列は、どのテーブルにも有ることを前提とする（`Translate.pseudoStatement`）。 -/
def Table.forWildcard (t : Table) : Table :=
  if t.wildcard then
    { t with columns := (t.columns.filter (·.name ≠ "_TABLE_SUFFIX")).map Column.optional ++
        [{ name := "_TABLE_SUFFIX", type := .string, mode := .required, pseudo := true }] }
  else t

/-- 題名: メタデータから作ったワイルドカードテーブルの宣言では、`_TABLE_SUFFIX` のほかに REQUIRED の列は無く、どの列の STRUCT の中にも、どの深さにも、REQUIRED の項目は無い

変数:
* `t` — メタデータのとおりの宣言。例: `p.raw.events_*`
* `c` — 作った宣言の列。例: `address` -/
theorem Table.forWildcard_required (t : Table) (h : t.wildcard = true) :
    ∀ c ∈ t.forWildcard.columns, c.name ≠ "_TABLE_SUFFIX" → c.mode ≠ .required ∧ c.type.requiredPaths = [] := by
  intro c hc hn
  rw [Table.forWildcard, ite_eq_left h] at hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc
    refine ⟨?_, d.type.optional_paths⟩
    show (if d.mode = .required then Mode.nullable else d.mode) ≠ .required
    split
    · exact nofun
    · assumption
  · have he := List.mem_singleton.1 hc
    subst he
    exact absurd rfl hn

/-- What the importer takes, said where something else was given. -/
def expectedMetadata : String :=
  "expected is the whole table resource, an object with the members tableReference, schema and type (or an array of such objects): the output of `bq show --format=json <project>:<dataset>.<table>`, without the option --schema; or the rows of INFORMATION_SCHEMA.COLUMNS as a JSON array, each with table_catalog, table_schema, table_name, column_name, ordinal_position, is_nullable, data_type and collation_name"

/-- 意味: テーブルの資源でなく、列の一覧だけ（`bq show --schema` の出力）の要素、または `fields` だけの
スキーマに見えるか。テーブルの名前と種類が書かれていないので、宣言にはできない。

例: `{"name": "id", "type": "INTEGER"}` は当たる。 -/
def looksLikeSchemaOnly (j : Json) : Bool :=
  (j.get? "tableReference").isNone &&
    (((j.get? "name").isSome && (j.get? "type").isSome) || (j.get? "fields").isSome)

/-- 意味: BigQuery のテーブルのメタデータ（`bq show --format=json` の出力の JSON の値）から、
テーブルの宣言を作る。読む項目・読まない理由を述べた項目・拒否する項目は、冒頭の表のとおり。
どこにも接続しない。

例: `tableReference` が（`p`、`raw`、`orders`）で、`schema.fields` に `order_id`（`INTEGER`）が
あるメタデータは、テーブル `p.raw.orders` と INT64 の列 `order_id` の宣言になる。 -/
def ofBigQueryTableJson (j : Json) : Except String Table :=
  if !j.isObj then .error ("table metadata: not an object; " ++ expectedMetadata)
  else if looksLikeSchemaOnly j then
    .error ("table metadata: this is a list of columns only (as `bq show --schema` prints it); it says neither which table it is nor of which kind, so no declaration is made from it; " ++ expectedMetadata)
  else
    match unknownMember (["tableReference", "schema", "type", "timePartitioning"] ++ ignoredTableMembers) j with
    | some k => .error ("table metadata: member " ++ k ++ " is not supported")
    | none =>
      match j.get? "tableReference", j.get? "schema" with
      | some r, some s =>
        match j.getStr? "type" with
        | none => .error ("table metadata: member type is missing or not a text (the kind of the resource must be stated, and must be TABLE); " ++ expectedMetadata)
        | some kind =>
        if kind ≠ "TABLE" then
          .error ("table metadata: a resource of type " ++ kind ++ " is not supported (only TABLE)")
        else
        match unknownMember ["projectId", "datasetId", "tableId"] r,
            r.getStr? "projectId", r.getStr? "datasetId", r.getStr? "tableId" with
        | none, some p, some d, some t =>
          match unknownMember ["fields"] s, s.get? "fields" with
          | none, some (.arr fs) =>
            match fs.mapM (fieldOfJson maxDepth), partitionColumns j with
            | .error e, _ | _, .error e => .error e
            | .ok parts, .ok pseudo =>
              .ok (Table.forWildcard
                { table := p ++ "." ++ d ++ "." ++ t
                  columns := parts.map (fun x =>
                    { name := x.name, type := x.type, mode := x.mode, params := x.params,
                      collation := x.collation }) ++ pseudo
                  expires := rowsExpire t j })
          | some k, _ => .error ("table metadata: schema: member " ++ k ++ " is not supported")
          | none, _ => .error "table metadata: schema: member fields is missing or not an array"
        | some k, _, _, _ => .error ("table metadata: tableReference: member " ++ k ++ " is not supported")
        | none, _, _, _ =>
          .error "table metadata: tableReference: projectId, datasetId and tableId must be texts"
      | none, _ => .error ("table metadata: member tableReference is missing; " ++ expectedMetadata)
      | _, none => .error ("table metadata: member schema is missing; " ++ expectedMetadata)

/-! ## Rendering a declaration as Lean source -/

/-- 意味: 文字列を、Lean の文字列リテラルとして書いたもの。 -/
def leanStr (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c = '"' then "\\\"" else if c = '\\' then "\\\\" else if c = '\n' then "\\n"
    else if c = '\r' then "\\r" else if c = '\t' then "\\t" else String.singleton c) ++ "\""

/-- 意味: モードを、Lean の式として書いたもの。 -/
def Mode.lean : Mode → String
  | .nullable => ".nullable"
  | .required => ".required"
  | .repeated => ".repeated"

mutual
/-- 意味: 型を、Lean の式として書いたもの（必要なら括弧で囲む）。 -/
def ColType.lean : ColType → String
  | .bool => ".bool"
  | .int64 => ".int64"
  | .float64 => ".float64"
  | .numeric => ".numeric"
  | .bignumeric => ".bignumeric"
  | .string => ".string"
  | .bytes => ".bytes"
  | .date => ".date"
  | .time => ".time"
  | .datetime => ".datetime"
  | .timestamp => ".timestamp"
  | .interval => ".interval"
  | .json => ".json"
  | .geography => ".geography"
  | .range e => "(.range " ++ e.lean ++ ")"
  | .struct fs => "(.struct [" ++ Field.leanList fs ++ "])"
  | .other n => "(.other " ++ leanStr n ++ ")"
/-- 意味: STRUCT の項目の並びを、Lean の式として `, ` で区切って書いたもの。 -/
def Field.leanList : List Field → String
  | [] => ""
  | [.mk n t m] => ".mk " ++ leanStr n ++ " " ++ t.lean ++ " " ++ m.lean
  | .mk n t m :: f :: rest =>
    ".mk " ++ leanStr n ++ " " ++ t.lean ++ " " ++ m.lean ++ ", " ++ Field.leanList (f :: rest)
end

/-- 意味: 列を、Lean の構造体の式として書いたもの。既定値（NULLABLE、引数なし、照合順序なし、疑似列でない）は
書かない。 -/
def Column.lean (c : Column) : String :=
  "{ name := " ++ leanStr c.name ++ ", type := " ++ c.type.lean ++
    (if c.mode = .nullable then "" else ", mode := " ++ c.mode.lean) ++
    (if c.params.isEmpty then "" else
      ", params := [" ++ ", ".intercalate (c.params.map toString) ++ "]") ++
    (match c.collation with
      | some s => ", collation := some " ++ leanStr s
      | none => "") ++ (if c.pseudo then ", pseudo := true" else "") ++ " }"

/-- 意味: 消えうる行を、Lean の式として書いたもの。 -/
def Expiry.lean : Expiry → String
  | .never => ".never"
  | .anyRow => ".anyRow"
  | .partitions c u ms => ".partitions " ++ leanStr c ++ " ." ++ u.name.toLower ++ " " ++ toString ms

/-- 意味: テーブルの宣言を、Lean の構造体の式として書いたもの（列ごとに 1 行）。`expires` は、消えうる行があるときだけ書く。 -/
def Table.lean (t : Table) : String :=
  "  { table := " ++ leanStr t.table ++ "\n    columns := [" ++
    (if t.columns.isEmpty then "" else
      "\n      " ++ ",\n      ".intercalate (t.columns.map Column.lean)) ++ " ]" ++ (if t.expires.loses then "\n    expires := " ++ t.expires.lean else "") ++ " }"

/-- 意味: 生成したソース `text` が、Lean の既定の上限では読み切れないおそれのある大きさか。全体が 20,000 文字を超えるか、
1,500 文字を超える行がある。

Lean の既定の再帰の深さ（512）は、おおよそ 250 個を超える要素の並びや、同じ深さの入れ子で尽きる。計算時間の既定の上限は、100 個ほどのテーブルのモデルで
尽きる。どちらも値は実測による。足りなくても、Lean がエラーで終わるだけで、判定は変わらない。 -/
def largeSource (text : String) : Bool :=
  text.length > 20000 || (text.splitOn "\n").any (·.length > 1500)

/-- 意味: Lean の 2 つの上限の設定の行。大きいモデルについての証明のモジュールにも、同じ行を書く。 -/
def limitLines : String := "set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n"

/-- The options a large generated module begins with.

意味: 大きい生成ソースの定義の前に書く、Lean の 2 つの上限の設定。小さいソースには何も書かないので、小さいソースの文字は変わらない。
2 つとも、Lean が項を組み立てるときの手間の上限であり、項の意味も、カーネルの検査も変えない。時間は、Flowtract の実行の制限時間が別に抑える。 -/
def largeOptions (text : String) : String :=
  if largeSource text then
    "-- This module is large. The two options raise limits of Lean on the work of reading a definition. They change neither\n" ++
    "-- what is defined nor what the Lean kernel checks.\n" ++ limitLines
  else ""

/-- 意味: 宣言の一覧を、定数 `constant` を定義する Lean のソースとして書いたもの。同じ一覧からは
常に同じ文字になる。`constant` は、利用者が決める定数の名前（書かれたまま置く）。

例: 定数名 `Shop.inputs` と `raw.orders` の宣言から、`def Shop.inputs : List Flowtract.Schema.Table :=`
で始まる定義ができる。 -/
def render (constant : String) (ts : List Table) : String :=
  let list := (if ts.isEmpty then "" else "\n" ++ ",\n".intercalate (ts.map Table.lean)) ++ " ]\n"
  "import Flowtract.Schema\n\n" ++ largeOptions list ++
  "/-- Declared schemas of external input tables (`Flowtract.Schema.Table`). Rendered from table\n" ++
  "metadata by a deterministic conversion; that the real tables have these schemas is an\n" ++
  "outside premise, confirmed outside Flowtract. -/\n" ++
  "def " ++ constant ++ " : List Flowtract.Schema.Table := [" ++ list

/-! ## Examples (checked by the kernel) -/

/-- 例に使うメタデータ（架空）。古い型名、入れ子、型の引数、既定のモードを含む。 -/
def exampleMetadata : Json :=
  .obj [("kind", .str "bigquery#table"), ("type", .str "TABLE"), ("numRows", .str "3"),
    ("tableReference", .obj [("projectId", .str "p"), ("datasetId", .str "raw"),
      ("tableId", .str "orders")]),
    ("schema", .obj [("fields", .arr [
      .obj [("name", .str "order_id"), ("type", .str "INTEGER"), ("mode", .str "REQUIRED")],
      .obj [("name", .str "note"), ("type", .str "STRING"), ("maxLength", .str "10"),
        ("description", .str "free text")],
      .obj [("name", .str "price"), ("type", .str "NUMERIC"), ("precision", .str "10"),
        ("scale", .str "2")],
      .obj [("name", .str "address"), ("type", .str "RECORD"), ("mode", .str "REPEATED"),
        ("fields", .arr [.obj [("name", .str "city"), ("type", .str "STRING")]])],
      .obj [("name", .str "valid"), ("type", .str "RANGE"),
        ("rangeElementType", .obj [("type", .str "DATE")])],
      .obj [("name", .str "x"), ("type", .str "FUTURETYPE")]])])]

/-- 題名: 例: 古い型名・入れ子・型の引数・既定のモード・未知の型名を含む BigQuery のメタデータが、期待どおりの宣言に取り込まれる -/
theorem example_import :
    isOk (ofBigQueryTableJson exampleMetadata)
      { table := "p.raw.orders"
        columns :=
          [ { name := "order_id", type := .int64, mode := .required },
            { name := "note", type := .string, params := [10] },
            { name := "price", type := .numeric, params := [10, 2] },
            { name := "address", type := .struct [.mk "city" .string .nullable], mode := .repeated },
            { name := "valid", type := .range .date },
            { name := "x", type := .other "FUTURETYPE" } ] } = true := by
  decide +kernel

/-- 題名: 例: 取り込み時刻で日ごとに分割したテーブルのメタデータの名前を `*` で終わらせたものは、疑似列 `_PARTITIONTIME`・`_PARTITIONDATE`・`_TABLE_SUFFIX` を持つ宣言になる -/
theorem example_import_pseudo :
    isOk (ofBigQueryTableJson (.obj [("type", .str "TABLE"), ("timePartitioning", .obj [("type", .str "DAY")]),
        ("tableReference", .obj [("projectId", .str "p"), ("datasetId", .str "raw"), ("tableId", .str "events_*")]),
        ("schema", .obj [("fields", .arr [.obj [("name", .str "id"), ("type", .str "INTEGER"), ("mode", .str "REQUIRED")]])])]))
      { table := "p.raw.events_*"
        columns := [{ name := "id", type := .int64 }, { name := "_PARTITIONTIME", type := .timestamp, pseudo := true },
          { name := "_PARTITIONDATE", type := .date, pseudo := true }, { name := "_TABLE_SUFFIX", type := .string, mode := .required, pseudo := true }] } = true := by
  decide +kernel

/-- 題名: 例: 分割の期限を持つテーブルのメタデータは、どの分割がいつから消えうるかを述べる宣言になる -/
theorem example_import_expires :
    isOk (ofBigQueryTableJson (.obj [("type", .str "TABLE"),
        ("timePartitioning", .obj [("type", .str "DAY"), ("field", .str "day"), ("expirationMs", .str "2592000000")]),
        ("tableReference", .obj [("projectId", .str "p"), ("datasetId", .str "raw"), ("tableId", .str "visits")]),
        ("schema", .obj [("fields", .arr [.obj [("name", .str "day"), ("type", .str "DATE")]])])]))
      { table := "p.raw.visits", columns := [{ name := "day", type := .date }], expires := .partitions "day" .day 2592000000 } = true := by
  decide +kernel

/-- 題名: 例: 列の一覧だけが与えられたら、項目の拒否でなく、テーブルの資源を求める理由で断る -/
theorem example_import_schema_only :
    ofBigQueryTableJson (.obj [("mode", .str "REQUIRED"), ("name", .str "id"), ("type", .str "INTEGER")]) =
      .error ("table metadata: this is a list of columns only (as `bq show --schema` prints it); it says neither which table it is nor of which kind, so no declaration is made from it; " ++ expectedMetadata) := rfl

/-- 題名: 例: 未対応の項目、TABLE 以外の種類や種類の記載が無いこと、既定値の式、STRUCT 内の型の引数などを持つメタデータは、理由を付けて断られる

Metadata with a member the importer has no rule for (`view`), a resource of a kind other
than TABLE, a resource that does not state its kind, a field with a default value
expression, a field with member `fields` on a type that is not RECORD or STRUCT, and a
type parameter inside a STRUCT are refused, each with its reason. -/
theorem example_import_refusals :
    isError (ofBigQueryTableJson (.obj [("view", .obj []), ("tableReference", .null),
        ("schema", .null)])) "table metadata: member view is not supported" = true
      ∧ isError (ofBigQueryTableJson (.obj [("type", .str "VIEW"), ("tableReference", .null),
        ("schema", .null)])) "table metadata: a resource of type VIEW is not supported (only TABLE)" = true
      ∧ isError (ofBigQueryTableJson (.obj [("tableReference", .null), ("schema", .null)]))
        ("table metadata: member type is missing or not a text (the kind of the resource must be stated, and must be TABLE); " ++ expectedMetadata) = true
      ∧ isError (fieldOfJson maxDepth (.obj [("name", .str "a"), ("type", .str "INT64"),
          ("defaultValueExpression", .str "1")]))
        "schema field a: member defaultValueExpression is not supported" = true
      ∧ isError (fieldOfJson maxDepth (.obj [("name", .str "a"), ("type", .str "INT64"),
          ("fields", .arr [])]))
        "schema field a: member fields on a type that is not RECORD or STRUCT" = true
      ∧ isError (fieldOfJson maxDepth (.obj [("name", .str "a"), ("type", .str "RECORD"),
          ("fields", .arr [.obj [("name", .str "b"), ("type", .str "STRING"),
            ("maxLength", .num "5")]])]))
        "schema field a: field b of the STRUCT has a type parameter or a collation, which a declaration cannot state there" = true := by
  decide +kernel

end Flowtract.Schema
