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
| `type` | consumed: must be present and one of `kinds`. What a query sees of a view, a materialized view and an external table are the columns of `schema`; no mode REQUIRED is taken from them (`Column.optional`). An external table is declared as one (`external := true`), with the pseudo column `_FILE_NAME` where the documentation gives it one (`fileColumns`). A resource that does not state its kind is refused: the kind is never assumed |
| the members of `tableMembers` with `.idle` (administration, sizes, storage layout, access, replicas, staleness, keys, the definition of a view, …) | ignored, each with its ground there |
| `expirationTime` | the table is deleted as a whole at that time. For a wildcard table this is a loss of rows, because its tables go one after the other: `expires := .anyRow`. For another table it is not carried into the declaration; that the table is read before that time is among the premises of every reading (`Adapter.outsidePremises`) |
| `timePartitioning` | `type` and `field` consumed: a table partitioned by the time of ingestion (no `field`) gets the pseudo column `_PARTITIONTIME`, and `_PARTITIONDATE` where the partitions are days (partitioned-tables: the other partitions have none). Both can be NULL: they are, for rows still in the streaming buffer. With `expirationMs` the declaration gets `expires := .partitions` with the column (`_PARTITIONTIME` without a `field`), the unit and the number; `.anyRow` where one of them is not understood, and for a wildcard table |
| `externalDataConfiguration` | `sourceFormat` consumed (`namesFiles`), and `schema` where the resource itself has none (`columnsOf`): with autodetection BigQuery finds the columns, and writes them into the resource. Of the other members, each documented one is in `sourceMembers`: `.idle` with its ground, or looked at by `notesOfSource`. One that is not there gives a note, not a refusal: it says how the rows are read, and the columns are stated apart |
| `isCaseInsensitive` | false ignored; true refused: two spellings of a name are then one table, and Flowtract takes them for two |
| `model` | refused: the resource is a model and has no columns |
| every other member | refused, by name: it is in no documentation Flowtract was made with |

The list of the members is that of the public description of the REST API (`Table`, `TableFieldSchema`; revision 20261203). A member that says something a
declaration has no place for, but that can matter, is not dropped without a word: `notesOfTable`.

**Wildcard tables.** `bq show` knows no wildcard. The resource of the newest of the tables, with a `tableId` that ends with `*` written into it, becomes
the declaration of the wildcard table (`Table.forWildcard`): with the pseudo column `_TABLE_SUFFIX`, and with every REQUIRED column, and every
REQUIRED field inside a STRUCT, NULLABLE, because an older table can lack it or can have it without that mode.

## What is read from a field of the schema

| Member | Treatment |
|---|---|
| `name` | consumed |
| `type` | consumed (`typeOfName`): the standard names and the legacy names `INTEGER`, `FLOAT`, `BOOLEAN`, `RECORD`; any other name becomes `ColType.other` with the name as written — never a similar known type |
| `mode` | consumed; absent means NULLABLE (the documented default of the API) |
| `fields` | consumed for `RECORD` / `STRUCT`; refused on any other type |
| `rangeElementType` (`type`; no other member) | consumed for `RANGE`; refused on any other type |
| `maxLength`; `precision`, `scale` | consumed as the type parameters (`[maxLength]`; `[precision]` or `[precision, scale]`), a decimal number written as a number or as a text. A field inside a STRUCT has no place for them: a note (`notesOfTable`) |
| `timestampPrecision` | consumed for `TIMESTAMP`, as the type parameter (documented values: 6, the default, and 12); refused on any other type. Inside a STRUCT more than 6 digits make a type of its own (`inside`) |
| `collation` | consumed. Inside a STRUCT a collated text makes a type of its own (`collated`), so that a statement that reads the table is refused as one with a collated column is |
| the members of `fieldMembers` with `.idle` (documentation, access control, what a statement that writes gives a column) | ignored, each with its ground there |
| every other member | refused, by name |

A JSON document with a repeated key must not arrive here: the value type keeps the first
(`Flowtract.Adapter.Json`); rejecting it is the business of whoever parses the bytes.

`render` writes the declaration with every default left out (`mode := .nullable`,
`params := []`, `collation := none`, `pseudo := false`, `expires := .never`, `external := false`). That the rendered text elaborates to the value it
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

/-- 意味: メタデータの項目の扱い。読むか、宣言に効かないので読まないか（その根拠を持つ）。どちらでもない項目は断る。 -/
inductive Member where
  | read
  | idle (ground : String)
  deriving DecidableEq

private def written : String := "what a statement that writes the table gives the column; the rows that are read do not depend on it. A statement of the project that relies on it says so among its outside premises"
private def access : String := "who may read the values, and whether they are masked: access rights are confirmed outside"

/-- 意味: スキーマの項目の、公式の一覧にある項目のすべてと、その扱い。 -/
def fieldMembers : List (String × Member) :=
  [("name", .read), ("type", .read), ("mode", .read), ("fields", .read), ("rangeElementType", .read), ("maxLength", .read), ("precision", .read),
    ("scale", .read), ("timestampPrecision", .read), ("collation", .read),
    ("description", .idle "documentation"), ("categories", .idle "deprecated; says nothing about the values"),
    ("policyTags", .idle access), ("dataPolicies", .idle access), ("dataPolicyList", .idle access), ("dataGovernanceTagsInfo", .idle access),
    ("defaultValueExpression", .idle written), ("roundingMode", .idle written), ("generatedColumn", .idle written),
    ("foreignTypeDefinition", .idle "the name of the type in another system; the type is FOREIGN, which has no meaning here")]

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

/-- A collation changes which texts are equal, and a declared field of a STRUCT has no place for it.

意味: STRUCT の項目の型 `t` に照合順序 `c` があるときの、宣言に書く型。値の意味を持たない、知らない型とする。 -/
def collated (t : ColType) : Option String → ColType
  | none => t
  | some c => .other (t.text ++ " COLLATE '" ++ c ++ "'")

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
        match unknownMember (fieldMembers.map (·.1)) j with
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
                    .ok (Field.mk p.name (collated (inside p.type p.params) p.collation) p.mode)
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

/-- 意味: 宣言を作れるテーブルの資源の種類（`type`）。 -/
def kinds : List String := ["TABLE", "SNAPSHOT", "VIEW", "MATERIALIZED_VIEW", "EXTERNAL"]

/-- 意味: 列の REQUIRED と、取り込み時刻の疑似列を、メタデータのとおりに宣言に入れてよい種類か。ビューと外部テーブルでは、行がその制約を守ることを BigQuery が保証しない。 -/
def storesRows (kind : String) : Bool := kind = "TABLE" || kind = "SNAPSHOT"

private def administration : String := "identification and administration of the table; says nothing about its columns"
private def size : String := "sizes of the stored data; a declaration is about the shape, never about the rows"
private def layout : String := "storage layout"
private def definition : String := "where the rows come from; the columns a query sees are those of schema. That the rows of an input do not change while the pipeline runs is an outside premise"

/-- 意味: テーブルの資源の、公式の一覧にある項目のすべてと、その扱い。大文字と小文字を区別しないこと（`isCaseInsensitive`）とモデル（`model`）は、値によって断る（`refusedMember?`）。 -/
def tableMembers : List (String × Member) :=
  [("tableReference", .read), ("schema", .read), ("type", .read), ("timePartitioning", .read), ("expirationTime", .read), ("externalDataConfiguration", .read), ("requirePartitionFilter", .read)] ++
  (["kind", "etag", "id", "selfLink", "location", "description", "friendlyName", "labels", "resourceTags", "creationTime", "lastModifiedTime", "policyMember"].map (·, .idle administration)) ++
  (["numBytes", "numLongTermBytes", "numRows", "numPhysicalBytes", "numActiveLogicalBytes", "numLongTermLogicalBytes", "numTotalLogicalBytes", "numActivePhysicalBytes",
    "numLongTermPhysicalBytes", "numTimeTravelPhysicalBytes", "numTotalPhysicalBytes", "numCurrentPhysicalBytes", "numPartitions"].map (·, .idle size)) ++
  (["rangePartitioning", "clustering", "partitionDefinition", "managedTableType", "biglakeConfiguration", "externalCatalogTableOptions"].map (·, .idle layout)) ++
  (["view", "materializedView", "materializedViewStatus", "snapshotDefinition", "cloneDefinition", "tableReplicationInfo"].map (·, .idle definition)) ++
  [("replicas", .idle "copies of the table; a query reads the same rows"),
    ("encryptionConfiguration", .idle "how the data are stored; a query reads the same values"),
    ("restrictions", .idle "where data may be copied or exported to: access rights are confirmed outside"),
    ("streamingBuffer", .idle "rows that arrived a short time ago. A query reads them; the pseudo column _PARTITIONTIME of such a row is NULL, which a declaration always allows"),
    ("maxStaleness", .idle "how old the rows a query reads may be. A declaration says nothing about which rows there are"),
    ("defaultCollation", .idle "the collation of columns that are added later; that of a column that is there stands at the column"),
    ("defaultRoundingMode", .idle "the rounding mode of columns that are added later; that of a column that is there stands at the column"),
    ("tableConstraints", .idle "PRIMARY KEY and FOREIGN KEY, which BigQuery does not enforce: never a premise. A proof that needs uniqueness states it as an assumption"),
    ("isCaseInsensitive", .read), ("model", .read)]

/-- 意味: 資源を断る理由になる、項目の値。無ければ「なし」。 -/
def refusedMember? (j : Json) : Option String :=
  if (j.get? "model").isSome then some "member model: this is a model, which has no columns a query reads and needs no metadata; a call that uses it needs an external contract"
  else match j.get? "isCaseInsensitive" with
    | none | some (.bool false) => none
    | some _ => some "member isCaseInsensitive: two spellings of the name are then one table, and Flowtract takes them for two"

/-- 意味: 取り込み時刻で分割したテーブルの疑似列。`timePartitioning` に `field` が無いことが、取り込み時刻での分割を表す。ビューと外部テーブルには無い。 -/
def partitionColumns (j : Json) : Except String (List Column) :=
  if !(j.getStr? "type").all storesRows then .ok [] else
  match j.get? "timePartitioning" with
  | none => .ok []
  | some p =>
    match p.getStr? "type", p.get? "field" with
    | some _, some (.str _) => .ok []
    | some k, none =>
      .ok ({ name := "_PARTITIONTIME", type := .timestamp, pseudo := true } ::
        if k = "DAY" then [{ name := "_PARTITIONDATE", type := .date, pseudo := true }] else [])
    | _, _ => .error "table metadata: timePartitioning: member type is missing, or type or field is not a text"

private def parsing : String := "how a file is read into the columns. Which values there are is open in every goal; that every row fits the columns is an outside premise"
private def whereFrom : String := "where the rows are read from, and with which access. That they can be read is an outside premise"
private def found : String := "how BigQuery finds the columns; those it found are stated"

/-- What the importer takes, said where something else was given. -/
def expectedMetadata : String :=
  "expected is the whole table resource, an object with the members tableReference, schema and type (or an array of such objects): the output of `bq show --format=json <project>:<dataset>.<table>`, without the option --schema; or the rows of INFORMATION_SCHEMA.COLUMNS as a JSON array, each with table_catalog, table_schema, table_name, column_name, ordinal_position, is_nullable, data_type and collation_name"

/-- 意味: JSON の値 `j` の項目 `k` が、真であると書かれていること。 -/
def says (j : Json) (k : String) : Bool :=
  match j.get? k with
  | some (.bool true) => true
  | _ => false

/-- **Every member of the description of an external source** (`ExternalDataConfiguration` of the REST API), with what a declaration makes of it. None of them changes the columns, which
are stated apart.

意味: 外部のソースの説明（`externalDataConfiguration`）の、公式の一覧にある項目のすべてと、その扱い。読む項目は、疑似列（`namesFiles`）、列（`columnsOf`）、注記（`notesOfSource`）に使う。 -/
def sourceMembers : List (String × Member) :=
  (["sourceFormat", "schema", "maxBadRecords", "ignoreUnknownValues", "hivePartitioningOptions"].map (·, .read)) ++
  (["csvOptions", "jsonOptions", "avroOptions", "parquetOptions", "googleSheetsOptions", "bigtableOptions", "compression", "jsonExtension", "decimalTargetTypes",
    "timeZone", "dateFormat", "datetimeFormat", "timeFormat", "timestampFormat"].map (·, .idle parsing)) ++
  (["sourceUris", "fileSetSpecType", "connectionId", "objectMetadata"].map (·, .idle whereFrom)) ++
  (["autodetect", "referenceFileSchemaUri"].map (·, .idle found)) ++
  [("metadataCacheMode", .idle "how old the list of the files a query reads may be. A declaration says nothing about which rows there are")]

/-- The documentation gives the pseudo column to tables over files of Cloud Storage, Drive, Amazon S3 and Azure Blob Storage. For Bigtable, for backups of Datastore, for object tables
and for the table formats that keep metadata of their own it names none.

意味: ファイルの形式のうち、疑似列 `_FILE_NAME` を持つもの。API と SQL での書き方のどちらも入る。 -/
def namingFormats : List String := ["AVRO", "CSV", "GOOGLE_SHEETS", "JSON", "NEWLINE_DELIMITED_JSON", "ORC", "PARQUET"]

/-- 意味: 外部のソースの説明が述べる、ファイルの形式。 -/
def sourceFormat? (j : Json) : Option String := (j.get? "externalDataConfiguration").bind (·.getStr? "sourceFormat")

/-- 意味: テーブルの資源 `j` が、疑似列 `_FILE_NAME` を持つ外部テーブルであること。 -/
def namesFiles (j : Json) : Bool :=
  j.getStr? "type" == some "EXTERNAL" && (sourceFormat? j).any fun s => namingFormats.contains s.toUpper

/-- 意味: 外部テーブルの疑似列。行を読んだファイルのパスを持つ `_FILE_NAME` だけで、形式がそれを持つときに限る（`namesFiles`）。NULL にならないとは仮定しない。 -/
def fileColumns (j : Json) : List Column := if namesFiles j then [{ name := "_FILE_NAME", type := .string, pseudo := true }] else []

/-- 意味: 外部のソースの説明にある、知らない項目。 -/
def unknownSource (j : Json) : List String :=
  ((j.get? "externalDataConfiguration").getD (.obj [])).keys.filter fun k => !(sourceMembers.map (·.1)).contains k

/-- 意味: テーブルの資源 `j` の、列を述べる項目。`schema` か、それが無い外部テーブルでは、外部のソースの説明の中の `schema`。後のものには、ファイルのパスから取る分割の列が
入らないので、分割の列の説明（`hivePartitioningOptions`）があれば使わない。知らない項目があるときも、それが列を足しうるので使わない。 -/
def columnsOf (j : Json) : Option Json :=
  (j.get? "schema").or <| (j.get? "externalDataConfiguration").bind fun c =>
    if (c.get? "hivePartitioningOptions").isSome || !(unknownSource j).isEmpty then none else c.get? "schema"

/-- 意味: 列を述べないメタデータを断る理由。外部テーブルの列は、利用者が宣言できることを述べる。 -/
def columnsMissing (j : Json) : String :=
  if j.getStr? "type" == some "EXTERNAL" then
    if (j.get? "schema").isNone && !(unknownSource j).isEmpty then
      "table metadata: member schema is missing, and externalDataConfiguration has members this version does not know (" ++ ", ".intercalate (unknownSource j) ++
        "), so that its own schema can leave out columns. Declare the table in the Lean project by hand, with external := true and the columns that a query of it shows, in their order"
    else "table metadata: member schema is missing or without fields: BigQuery finds the columns of this external table by itself, and the metadata do not state them. Declare the table in the Lean project by hand, with external := true and the columns that a query of it shows, in their order"
  else "table metadata: member schema is missing; " ++ expectedMetadata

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

/-- 意味: メタデータから読んだ `t` から作る宣言。外部テーブルなら、REQUIRED を STRUCT の中のものも含めて NULLABLE にし、名前が `*` で終われば断る。ワイルドカードは、
外部テーブルを読めないからである。ほかのテーブルなら `Table.forWildcard`。 -/
def Table.declared (t : Table) : Except String Table :=
  if t.external then
    if t.wildcard then .error "table metadata: the name of an external table ends with *: a wildcard does not read external tables"
    else .ok { t with columns := t.columns.map Column.optional }
  else .ok t.forWildcard

/-- 題名: 外部テーブルのメタデータから作った宣言は、外部テーブルであると述べ、REQUIRED を STRUCT の中にも持たない

変数:
* `t` — メタデータから読んだもの。例: Google スプレッドシートを読む `p.raw.rates`
* `d` — 作った宣言 -/
theorem Table.declared_external {t d : Table} (h : t.declared = .ok d) :
    d.external = t.external ∧ (t.external = true → d.columns = t.columns.map Column.optional ∧ ∀ c ∈ d.columns, c.mode ≠ .required ∧ c.type.requiredPaths = []) := by
  unfold Table.declared at h
  split at h
  · split at h
    · cases h
    · cases h
      refine ⟨rfl, fun _ => ⟨rfl, fun c hc => ?_⟩⟩
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
      refine ⟨?_, x.type.optional_paths⟩
      show (if x.mode = .required then Mode.nullable else x.mode) ≠ .required
      split
      · exact nofun
      · assumption
  · rename_i he
    cases h
    refine ⟨?_, fun e => absurd e he⟩
    unfold Table.forWildcard
    split <;> rfl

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
  else if (j.get? "modelReference").isSome then .error "table metadata: this is a model, which has no columns a query reads and needs no metadata; a call that uses it needs an external contract"
  else if looksLikeSchemaOnly j then
    .error ("table metadata: this is a list of columns only (as `bq show --schema` prints it); it says neither which table it is nor of which kind, so no declaration is made from it; " ++ expectedMetadata)
  else
    match (unknownMember (tableMembers.map (·.1)) j).map (fun k => "member " ++ k ++ " is not supported") |>.or (refusedMember? j) with
    | some e => .error ("table metadata: " ++ e)
    | none =>
      match j.get? "tableReference", columnsOf j with
      | some r, some s =>
        match j.getStr? "type" with
        | none => .error ("table metadata: member type is missing or not a text (the kind of the resource must be stated: " ++ ", ".intercalate kinds ++ "); " ++ expectedMetadata)
        | some kind =>
        if !kinds.contains kind then
          .error ("table metadata: a resource of type " ++ kind ++ " is not supported (only " ++ ", ".intercalate kinds ++ ")")
        else
        match unknownMember ["projectId", "datasetId", "tableId"] r,
            r.getStr? "projectId", r.getStr? "datasetId", r.getStr? "tableId" with
        | none, some p, some d, some t =>
          match unknownMember ["fields"] s, s.get? "fields" with
          | none, some (.arr fs) =>
            match fs.mapM (fieldOfJson maxDepth), partitionColumns j with
            | .error e, _ | _, .error e => .error e
            | .ok parts, .ok pseudo =>
              Table.declared
                { table := p ++ "." ++ d ++ "." ++ t
                  columns := (parts.map (fun x =>
                    ({ name := x.name, type := x.type, mode := x.mode, params := x.params,
                       collation := x.collation } : Column))).map (if storesRows kind then id else Column.optional) ++ pseudo ++ fileColumns j
                  expires := rowsExpire t j
                  external := kind = "EXTERNAL" }
          | some k, _ => .error ("table metadata: schema: member " ++ k ++ " is not supported")
          | none, _ => .error (if kind = "EXTERNAL" then columnsMissing j else "table metadata: schema: member fields is missing or not an array")
        | some k, _, _, _ => .error ("table metadata: tableReference: member " ++ k ++ " is not supported")
        | none, _, _, _ =>
          .error "table metadata: tableReference: projectId, datasetId and tableId must be texts"
      | none, _ => .error ("table metadata: member tableReference is missing; " ++ expectedMetadata)
      | _, none => .error (columnsMissing j)

/-! ## What a declaration has no place for -/

/-- 意味: 項目 `j`（名前の前の部分は `at_`）と、その中の項目のうち、`p` に当てはまるものの名前。例: `address.city`。 -/
def fieldsWhere (p : (nested : Bool) → Json → Bool) : (fuel : Nat) → (at_ : String) → Json → List String
  | 0, _, _ => []
  | fuel + 1, at_, j =>
    let name := at_ ++ (j.getStr? "name").getD "?"
    (if p (at_ != "") j then [name] else []) ++ match j.get? "fields" with
      | some (.arr xs) => xs.flatMap (fieldsWhere p fuel (name ++ "."))
      | _ => []

/-- 意味: 疑似列 `_FILE_NAME` を持つと知られていない外部テーブルについての注記。`format` は、メタデータが述べる形式。 -/
def noFileName (format : Option String) : String :=
  "no pseudo column _FILE_NAME is declared: " ++ (match format with
    | some s => "the documentation names none for the format " ++ s
    | none => "the metadata do not state the format of the files") ++ ". A query that reads it is refused"

/-- 意味: 外部テーブルの資源 `j` が、行の読み方について述べることのうち、確かめるべきもの。 -/
def notesOfSource (j : Json) : List String :=
  let c := (j.get? "externalDataConfiguration").getD (.obj [])
  let drops := (if ((c.get? "maxBadRecords").bind natOfJson?).any (0 < ·) then ["maxBadRecords"] else []) ++
    if says c "ignoreUnknownValues" then ["ignoreUnknownValues"] else []
  ["this is an external table. A query that reads it fails where a file does not fit the columns, or cannot be read; a declaration does not say that. Confirm that the files can be read with these columns"] ++
  (if namesFiles j then [] else [noFileName (sourceFormat? j)]) ++
  (if drops.isEmpty then [] else [", ".intercalate drops ++ ": rows that cannot be read, or values that no column takes, can be left out without an error. No proof says anything about what is left out"]) ++
  match unknownSource j with
  | [] => []
  | ks => ["externalDataConfiguration has members this version does not know (" ++ ", ".intercalate ks ++ "). Confirm that they say nothing about the columns or about which rows are read"]

/-- 意味: 分割の列で絞らない問い合わせが失敗するように設定されていること。テーブルの設定か、外部のソースの分割の設定。 -/
def demandsFilter (j : Json) : Bool :=
  says j "requirePartitionFilter" ||
    ((j.get? "externalDataConfiguration").bind (·.get? "hivePartitioningOptions")).any (says · "requirePartitionFilter")

/-- 意味: 入力がビューであるときの注記。 -/
def viewNote : String := "this is a view. Its rows count as an input that stays the same during a run: confirm that it reads no table that the pipeline itself writes"

/-- **Nothing that can matter is dropped without a word.** A note is no refusal: whoever makes the declaration sees what it does not say.

意味: テーブルの資源 `j` が述べるのに、宣言には書く所の無いことのうち、列を読む問い合わせのほかのところで効きうるもの。 -/
def notesOfTable (j : Json) : List String :=
  let fields := match (columnsOf j).bind (·.get? "fields") with | some (.arr xs) => xs | _ => []
  let stated (k : String) (x : Json) : Bool := match x.get? k with
    | none | some .null | some (.str "") | some (.arr []) | some (.obj []) => false
    | _ => true
  let note (p : Bool → Json → Bool) (text : String) : List String :=
    match fields.flatMap (fieldsWhere p maxDepth "") with
    | [] => []
    | ns => [", ".intercalate ns ++ ": " ++ text]
  note (fun nested x => nested && ["maxLength", "precision", "scale"].any (stated · x))
      "a length or a precision inside a STRUCT. It matters only for a statement of the project that writes the table: such a statement can fail or round where the declaration shows no limit" ++
  note (fun _ x => stated "defaultValueExpression" x || stated "generatedColumn" x)
      "a default or a generated value. It matters only for a statement of the project that writes the table and gives this column no value" ++
  note (fun _ x => stated "roundingMode" x && x.getStr? "roundingMode" != some "ROUNDING_MODE_UNSPECIFIED")
      "a rounding mode of the column. It matters only for a statement of the project that writes the table" ++
  note (fun _ x => ["policyTags", "dataPolicies", "dataPolicyList", "dataGovernanceTagsInfo"].any (stated · x))
      "access control of the column. Confirm that the account that runs the pipeline reads the values themselves: a masked value can be NULL also in a REQUIRED column" ++
  (match j.getStr? "type" with
    | some "VIEW" | some "MATERIALIZED_VIEW" => [viewNote]
    | some "EXTERNAL" => notesOfSource j
    | _ => []) ++
  if demandsFilter j then ["a query that reads it without a condition on its partition columns fails. Confirm that every statement of the pipeline that reads it has one"] else []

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

/-- 意味: テーブルの宣言を、Lean の構造体の式として書いたもの（列ごとに 1 行）。`expires` は、消えうる行があるときだけ、`external` は、外部テーブルのときだけ書く。 -/
def Table.lean (t : Table) : String :=
  "  { table := " ++ leanStr t.table ++ "\n    columns := [" ++
    (if t.columns.isEmpty then "" else
      "\n      " ++ ",\n      ".intercalate (t.columns.map Column.lean)) ++ " ]" ++ (if t.expires.loses then "\n    expires := " ++ t.expires.lean else "") ++
    (if t.external then "\n    external := true" else "") ++ " }"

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
常に同じ文字になる。`constant` は、利用者が決める定数の名前（書かれたまま置く）。`notes` は、注釈として添える、宣言に書く所の無いこと。

例: 定数名 `Shop.inputs` と `raw.orders` の宣言から、`def Shop.inputs : List Flowtract.Schema.Table :=`
で始まる定義ができる。 -/
def render (constant : String) (ts : List Table) (notes : List (String × String) := []) : String :=
  let list := (if ts.isEmpty then "" else "\n" ++ ",\n".intercalate (ts.map Table.lean)) ++ " ]\n"
  let line (s : String) : String := String.ofList (s.toList.map fun c => if c = '\n' || c = '\r' then ' ' else c)
  "import Flowtract.Schema\n\n" ++ largeOptions list ++
  (if notes.isEmpty then "" else "-- What the metadata say and a declaration has no place for:\n" ++
    String.join (notes.map fun n => "-- " ++ line (n.1 ++ ": " ++ n.2) ++ "\n") ++ "\n") ++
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

/-- **What the metadata of an external table become.**

題名: 外部テーブルのメタデータから作った宣言は、外部テーブルであると述べ、REQUIRED を STRUCT の中にも持たず、疑似列は、形式がそれを持つときの `_FILE_NAME` だけである。ほかの種類からは、外部テーブルの宣言はできない

変数:
* `j` — テーブルの資源のメタデータ。例: Google スプレッドシートを読む `p.raw.rates`
* `t` — 作った宣言 -/
theorem ofBigQuery_external {j : Json} {t : Table} (h : ofBigQueryTableJson j = .ok t) :
    (t.external = true ↔ j.getStr? "type" = some "EXTERNAL") ∧
      (t.external = true → (∀ c ∈ t.columns, c.mode ≠ .required ∧ c.type.requiredPaths = []) ∧ t.columns.filter (·.pseudo) = fileColumns j) := by
  unfold ofBigQueryTableJson at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · split at h; · cases h
    rename_i kind hk
    split at h; · cases h
    split at h
    · split at h
      · split at h
        · cases h
        · cases h
        · rename_i ps _ hq
          obtain ⟨he, hc⟩ := Table.declared_external h
          refine ⟨by rw [he, hk]; simp, fun e => ?_⟩
          rw [he] at e
          have ek : kind = "EXTERNAL" := by simpa using e
          subst ek
          have hps : ps = [] := by
            have hs : storesRows "EXTERNAL" = false := by decide +kernel
            unfold partitionColumns at hq
            rw [hk] at hq
            simpa [hs] using hq.symm
          subst hps
          obtain ⟨hm, ho⟩ := hc e
          refine ⟨ho, ?_⟩
          rw [hm, List.append_nil, List.map_append, List.filter_append, List.filter_eq_nil_iff.2, List.nil_append]
          · unfold fileColumns
            split <;> rfl
          · intro c hc
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
            obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
            split <;> exact Bool.false_ne_true
      · cases h
      · cases h
    · cases h
    · cases h
  · cases h
  · cases h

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

/-- **The presence of a documented member is never the reason of a refusal**: only an unknown member, or one of the two values `refusedMember?` names, is.

題名: 公式の一覧にある項目は、あるだけでは断る理由にならない。断るのは、モデルであることと、名前の大文字と小文字を区別しないことだけである

変数:
* `j` — テーブルの資源のメタデータ。どの項目も `tableMembers` にあり、モデルでなく、名前の大文字と小文字を区別しないとも書かれていないもの -/
theorem documented_accepted (j : Json) (h : ∀ k ∈ j.keys, k ∈ tableMembers.map (·.1)) (hm : j.get? "model" = none)
    (hc : j.get? "isCaseInsensitive" = none ∨ j.get? "isCaseInsensitive" = some (.bool false)) :
    (unknownMember (tableMembers.map (·.1)) j).isNone = true ∧ refusedMember? j = none := by
  constructor
  · unfold unknownMember
    rw [Option.isNone_iff_eq_none, List.find?_eq_none]
    intro k hk
    simpa using h k hk
  · unfold refusedMember?
    rcases hc with hc | hc <;> simp [hm, hc]

/-- 題名: 例: 知らない項目、モデル、種類の記載が無いこと、RECORD でない型の中の項目は、理由を付けて断られる -/
theorem example_import_refusals :
    isError (ofBigQueryTableJson (.obj [("futureMember", .obj []), ("tableReference", .null),
        ("schema", .null)])) "table metadata: member futureMember is not supported" = true
      ∧ isError (ofBigQueryTableJson (.obj [("tableReference", .null), ("schema", .null)]))
        ("table metadata: member type is missing or not a text (the kind of the resource must be stated: TABLE, SNAPSHOT, VIEW, MATERIALIZED_VIEW, EXTERNAL); " ++ expectedMetadata) = true
      ∧ isError (fieldOfJson maxDepth (.obj [("name", .str "a"), ("type", .str "INT64"),
          ("fields", .arr [])]))
        "schema field a: member fields on a type that is not RECORD or STRUCT" = true := by
  decide +kernel

end Flowtract.Schema
