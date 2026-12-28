import Flowtract.Whole.SentDbt

/-!
# Flowtract.Whole.SentDbtEntry — the settings of an entry of the manifest

From an entry of `manifest.json` to what dbt holds of the node (`Settings`), read with the rules of dbt and with nothing Flowtract computes. The JSON getters are the only functions used. A setting whose effect is not stated here gives the name of a case that is not covered, never
a guess. Sources are cited as in `Whole.SentDbt`.

**Not read here:** the settings of a materialized view; whether the file of a seed has rows (it is taken to have some, which `Settings.ofEntry` says); hooks before their Jinja is evaluated, for which the evaluation is a parameter.
-/

namespace Flowtract.Whole.Dbt

open Adapter (Json)

/-- 意味: ここに書いていない場合の名前か、値。 -/
abbrev Read := Except String

/-- 意味: 設定の値。書かれていないか null なら「なし」。 -/
def setting (e : Json) (k : String) : Option Json := (((e.get? "config").bind (·.get? k))).filter (!·.isNull)

/-- 意味: 設定の値で、文字列のもの。空の文字列は「なし」。ほかの型なら、書いていない場合。 -/
def textSetting (e : Json) (k : String) : Read (Option String) :=
  match setting e k with
  | none => .ok none
  | some (.str s) => .ok (if s.isEmpty then none else some s)
  | some _ => .error ("config." ++ k ++ " is no text")

/-- 意味: 設定の値で、文字列の一覧のもの。書かれていなければ空。 -/
def listSetting (e : Json) (k : String) : Read (List String) :=
  match setting e k with
  | none => .ok []
  | some v => match v.strs? with
    | some l => .ok l
    | none => .error ("config." ++ k ++ " is no list of texts")

/-- 意味: 設定の値で、1 つの文字列か、文字列の一覧のもの。 -/
def oneOrMore (e : Json) (k : String) : Read (List String) :=
  match setting e k with
  | some (.str s) => .ok [s]
  | _ => listSetting e k

/-- 意味: 値を、Jinja が書くとおりに書いたもの。数、真偽値、文字列だけ。 -/
def jinja : Json → Option String
  | .str s => some s
  | .num t => some t
  | .bool b => some (if b then "True" else "False")
  | _ => none

/-- 意味: 数 `n` を、`{0:04x}` の書式で、16 進の 4 桁に書いたもの。65536 より小さい数に使う。 -/
def hex4 (n : Nat) : String := String.ofList ([n / 4096, n / 256 % 16, n / 16 % 16, n % 16].map fun k => "0123456789abcdef".toList.getD k '?')

/-- 意味: `json.dumps` が書く 1 文字（CPython 3.13、`Lib/json/encoder.py` の `ESCAPE_DCT` と `py_encode_basestring_ascii`）。空白から `~` までの文字のほかは、`\u` と 16 進の 4 桁で書き、U+FFFF より後ろの文字は、2 つに分けて書く。 -/
def escapedChar (c : Char) : String :=
  if c = '\\' then "\\\\" else if c = '"' then "\\\"" else if c.toNat = 8 then "\\b" else if c.toNat = 12 then "\\f" else if c = '\n' then "\\n" else if c = '\r' then "\\r" else if c = '\t' then "\\t"
  else if ' ' ≤ c ∧ c ≤ '~' then String.singleton c
  else if c.toNat < 0x10000 then "\\u" ++ hex4 c.toNat
  else "\\u" ++ hex4 (0xd800 + (c.toNat - 0x10000) / 1024 % 1024) ++ "\\u" ++ hex4 (0xdc00 + (c.toNat - 0x10000) % 1024)

/-- 意味: `sql_escape` が書く文字列（dbt/adapters/bigquery/utility.py:42-45）。`json.dumps` の、両端の引用符を除いたもの。 -/
def escaped (s : String) : String := String.join (s.toList.map escapedChar)

#guard escaped "a\"b\\\n注\x7f😀" == "a\\\"b\\\\\\n\\u6ce8\\u007f\\ud83d\\ude00"

/-- 意味: Python が、単引用符の中に、そのまま書く文字（CPython 3.13、`Objects/unicodeobject.c` の `unicode_repr`）。ASCII の、引用符と `\` のほかの印字できる文字と、印字できる文字だけからなる、次の範囲の文字。
ラテン文字とギリシャ文字（U+00A1 から。U+00AD を除く）、キリル文字、ヘブライ文字、アラビア文字、デーバナーガリー、タイ文字、日本語の記号とかな、漢字、ハングル。印字できるほかの文字は、ここには挙げない。 -/
def printedAlone (c : Char) : Bool :=
  (' ' ≤ c && c ≤ '~' && c != '\'' && c != '\\') ||
    [(0xa1, 0xac), (0xae, 0x377), (0x400, 0x52f), (0x5d0, 0x5ea), (0x621, 0x64a), (0x904, 0x939), (0xe01, 0xe3a), (0x1e00, 0x1eff), (0x3001, 0x303f), (0x3041, 0x3096), (0x3099, 0x30ff), (0x4e00, 0x9fef), (0xac00, 0xd7a3)].any
      fun r => decide (r.1 ≤ c.toNat) && decide (c.toNat ≤ r.2)

/-- 意味: Python が、名前と値の組の一覧を書いたもの。`printedAlone` でない文字を含むものは「なし」。 -/
def pythonPairs (l : List (String × Json)) : Option String := do
  let one (s : String) : Option String := if s.toList.all printedAlone then some ("'" ++ s ++ "'") else none
  let ps ← l.mapM fun kv => do some ("(" ++ (← one kv.1) ++ ", " ++ (← kv.2.str?.bind one) ++ ")")
  some ("[" ++ ", ".intercalate ps ++ "]")

#guard pythonPairs [("部署", .str "営業")] == some "[('部署', '営業')]"
#guard pythonPairs [("team", .str "a\u00adb")] == none

/-- 意味: 値が無ければ、書いていない場合 `why`。 -/
def need {α : Type} (why : String) : Option α → Read α
  | some a => .ok a
  | none => .error why

/-- 意味: 値が、Python の真であること。空でない文字列は、`"false"` でも真である。書かれていなければ、偽。 -/
def truthy : Option Json → Bool
  | none | some .null | some (.bool false) | some (.str "") | some (.arr []) | some (.obj []) => false
  | some (.num n) => (n.toList.takeWhile fun c => c != 'e' && c != 'E').any fun c => '1' ≤ c && c ≤ '9'
  | some _ => true

/-- 意味: `persist_docs` の `relation` か `columns` が、Python の真であること（dbt-core `context/providers.py`:638-650）。 -/
def persists (e : Json) (k : String) : Bool := truthy ((setting e "persist_docs").bind (·.get? k))

/-- 意味: 設定 `k` の値を、Jinja が書くとおりに書いたもの。書かれていなければ「なし」。 -/
def valueOf (e : Json) (k : String) : Read (Option String) :=
  match setting e k with
  | none => .ok none
  | some v => (need ("config." ++ k) (jinja v)).map some

/-- 意味: `persist_docs.relation` が真のときに、`OPTIONS` に書く説明（IMPL:1285-1287）。 -/
def describedOf (e : Json) : Option String :=
  (if persists e "relation" then e.getStr? "description" else none).map fun d => "\"\"\"" ++ escaped d ++ "\"\"\""

/-- 意味: 設定 `k` のオブジェクトの、名前と値。 -/
def fieldsOf (e : Json) (k : String) : List (String × Json) := ((setting e k).map Json.fields).getD []

/-- 意味: テーブルのラベル。`labels_from_meta` が真なら `{**meta, **labels}`（IMPL:1289-1293）。 -/
def labelled (e : Json) : List (String × Json) :=
  if truthy (setting e "labels_from_meta") then
    ((fieldsOf e "meta").map fun kv => ((fieldsOf e "labels").find? (·.1 == kv.1)).getD kv) ++ (fieldsOf e "labels").filter fun kv => !(fieldsOf e "meta").any (·.1 == kv.1)
  else fieldsOf e "labels"

/-- 意味: 名前と値の組の一覧 `l` を値とする設定 `k`。空なら、書かない。 -/
def listedAs (k : String) (l : List (String × Json)) : Read (List (String × String)) :=
  if l.isEmpty then .ok [] else (need (k ++ " with other letters or values") (pythonPairs l)).map fun t => [(k, t)]

/-- 意味: `require_partition_filter`。`partition_by` があるときだけ、書かれる（IMPL:1318-1322）。 -/
def filterOf (e : Json) : Read (Option String) := if (setting e "partition_by").isSome then valueOf e "require_partition_filter" else .ok none

/-- **The options of a table or a view** (IMPL:1275-1348), in the order dbt writes them.

意味: テーブルかビューを作る文の `OPTIONS` の、名前と値の組。`temporary` は、途中のテーブルであること。 -/
def optionsOf (e : Json) (isView temporary : Bool) : Read (List (String × String)) := do
  let hours ← valueOf e "hours_to_expiration"
  let description := describedOf e
  let labels ← listedAs "labels" (labelled e)
  let tags ← listedAs "tags" (fieldsOf e "resource_tags")
  let common := (if temporary then [] else (hours.map fun h => ("expiration_timestamp", "TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL " ++ h ++ " hour)")).toList) ++
    (description.map ("description", ·)).toList ++ labels ++ tags
  if isView then return common
  let key ← valueOf e "kms_key_name"
  let key := (key.map fun k => ("kms_key_name", "'" ++ k ++ "'")).toList
  if temporary then return common ++ key ++ [("expiration_timestamp", "TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL 12 hour)")]
  let filter ← filterOf e
  let days ← valueOf e "partition_expiration_days"
  let change ← valueOf e "enable_change_history"
  return common ++ key ++ (filter.map ("require_partition_filter", ·)).toList ++ (days.map ("partition_expiration_days", ·)).toList ++ (change.map ("enable_change_history", ·)).toList

/-- 意味: 整数の範囲。3 つの数でなければ、書いていない場合。 -/
def rangeOf (p : Json) : Read (Option (String × String × String)) :=
  match (p.get? "range").filter (!·.isNull) with
  | none => .ok none
  | some r => match r.get? "start", r.get? "end", r.get? "interval" with
    | some (.num a), some (.num b), some (.num c) => .ok (some (a, b, c))
    | _, _, _ => .error "config.partition_by.range with something other than three numbers"

/-- 意味: 分割の宣言（PART:105-116）と、取り込み時刻での分割であること。文字列の値は小文字にする。 -/
def partitionOf (e : Json) : Read (Option Partition × Bool) := do
  let some p := setting e "partition_by" | return (none, false)
  let field ← need "config.partition_by without field" (p.getStr? "field")
  let flag (k : String) : Bool := (p.get? k).bind Json.bool? == some true
  let range ← rangeOf p
  return (some { field := field.toLower, dataType := ((p.getStr? "data_type").getD "date").toLower, granularity := ((p.getStr? "granularity").getD "day").toLower, range, copies := flag "copy_partitions" }, flag "time_ingestion_partitioning")

/-- 意味: 空でない文字列の項目。 -/
def nonempty (x : Json) (k : String) : Option String := (x.getStr? k).filter (!·.isEmpty)

/-- 意味: 文字列の一覧の項目。無ければ空。 -/
def names (x : Json) (k : String) : List String := ((x.get? k).bind Json.strs?).getD []

/-- 意味: 項目 `constraints` の並び。 -/
def constraints (x : Json) : List Json := ((x.get? "constraints").bind Json.items?).getD []

/-- 意味: 両端の空白を除いた文字列。 -/
def trimmed (s : String) : String := String.ofList ((s.toList.reverse.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace)

/-- 意味: 列に書かれた制約の、列の宣言に足す文字列。BigQuery で書かれない種類（`unique`、`check`）は空。 -/
def besideColumn (x : Json) : Read (List String) :=
  let expression := (x.getStr? "expression").getD ""
  match x.getStr? "type" with
  | some "not_null" => .ok [trimmed ("not null " ++ expression)]
  | some "primary_key" => .ok [trimmed ("primary key " ++ expression) ++ " not enforced"]
  | some "foreign_key" => match nonempty x "to", names x "to_columns" with
    | some t, c :: cs => .ok ["references " ++ t ++ " (" ++ ", ".intercalate (c :: cs) ++ ") not enforced"]
    | _, _ => .ok (if expression.isEmpty then [] else ["references " ++ expression ++ " not enforced"])
  | some "unique" | some "check" => .ok []
  | _ => .error "a constraint of the project"

/-- 意味: 契約の列一つ。名前と型と、列の宣言。列の中に列のあるものは、書いていない場合。制約は、`keep` が真のものだけを書く。 -/
def columnOf (keep : Json → Bool) (kv : String × Json) : Read ((String × String) × String) := do
  let name := (kv.2.getStr? "name").getD kv.1
  let type ← need "a column of a contract without data_type" (kv.2.getStr? "data_type")
  if name.contains '.' || type.toLower.startsWith "struct<" then .error "a nested column in a contract"
  else do
    let name := if (kv.2.get? "quote").bind Json.bool? == some true then "`" ++ name ++ "`" else name
    let parts ← ((constraints kv.2).filter keep).mapM besideColumn
    return ((name, type), " ".intercalate ((name ++ " " ++ type) :: parts.flatten))

/-- 意味: モデルに書かれた制約の、列の後に置く文字列。 -/
def afterColumns (x : Json) : Read (List String) :=
  let start := ((nonempty x "name").map fun n => "constraint " ++ n ++ " ").getD ""
  let over := "(" ++ ", ".intercalate (names x "columns") ++ ")"
  match x.getStr? "type" with
  | some "primary_key" => .ok [start ++ "primary key" ++ ((nonempty x "expression").map (" " ++ ·)).getD "" ++ " " ++ over ++ " not enforced"]
  | some "foreign_key" => match nonempty x "to", names x "to_columns" with
    | some t, c :: cs => .ok [start ++ "foreign key " ++ over ++ " references " ++ t ++ " (" ++ ", ".intercalate (c :: cs) ++ ") not enforced"]
    | _, _ => .ok (((nonempty x "expression").map fun s => start ++ "foreign key " ++ over ++ " references " ++ s ++ " not enforced").toList)
  | some "unique" | some "check" => .ok []
  | _ => .error "a constraint of the project"

/-- 意味: テーブルを作る文の括弧の中に書かれるもの。左は列、右は全体。制約は、`keep` が真のものだけを書く。 -/
def declaredWith (keep : Json → Bool) (e : Json) : Read (List ((String × String) × String) × List String) := do
  let columns ← (((e.get? "columns").map Json.fields).getD []).mapM (columnOf keep)
  let model ← ((constraints e).filter keep).mapM afterColumns
  return (columns, columns.map (·.2) ++ model.flatten)

/-- 意味: ほかのテーブルを参照しない制約であること。 -/
def unreferring (x : Json) : Bool := x.getStr? "type" != some "foreign_key"

/-- 意味: 強制される契約（IMPL:1502-1544、dbt-adapters の base/impl.py:1891-2024）。 -/
def contractOf (e : Json) : Read (Option Contract) :=
  if ((setting e "contract").bind (·.get? "enforced")).bind Json.bool? != some true then .ok none
  else do
    let all ← declaredWith (fun _ => true) e
    let bare ← declaredWith unreferring e
    return some { columns := all.1.map (·.1), declared := all.2, bare := bare.2, selected := all.1.map (·.1.1) }

/-- 意味: 引用符なしで書いた、英字と数字と `_` だけの列の名前であること。`check_cols` の名前を、dbt は、それを選ぶ問い合わせの結果の列の名前から取る（strategies.sql:111-120）。この形なら、同じ名前になる。 -/
def plainColumn (s : String) : Bool := match s.toList with
  | [] => false
  | c :: r => (c.isAlpha || c == '_') && r.all fun x => x.isAlphanum || x == '_'

/-- 意味: 方法の設定。左は、行の更新時刻の式、右は、比べる列（`check` のとき）。`at_` は `updated_at`（GL/materializations/snapshots/strategies.sql:51-190）。 -/
def comparing (e : Json) (at_ : Option String) : Read (String × Option (Option (List String))) :=
  match setting e "strategy" with
    | some (.str "timestamp") => (need "a snapshot without updated_at" at_).map fun a => (a, none)
    | some (.str "check") => match setting e "check_cols" with
      | some (.str "all") => .ok (at_.getD clock, some none)
      | _ => match listSetting e "check_cols" with
        | .ok l => if l.all plainColumn then .ok (at_.getD clock, some (some l)) else .error "check_cols with more than plain names: dbt takes the names from the result of a query"
        | .error why => .error why
    | _ => .error "a snapshot with a strategy of the project"

/-- 意味: クエリの返さなくなった行の扱い。`ignore`、`invalidate`、`new_record` のどれか（GL/materializations/snapshots/helpers.sql:1-35）。 -/
def removing (e : Json) : Read String := match (setting e "hard_deletes"), (setting e "invalidate_hard_deletes").bind Json.bool? with
  | some (.str s), none => .ok s
  | none, some true => .ok "invalidate"
  | none, _ => .ok "ignore"
  | _, _ => .error "hard_deletes beside invalidate_hard_deletes"

/-- 意味: `snapshot` の設定（GL/materializations/snapshots/strategies.sql:51-190、helpers.sql:1-35）。 -/
def snapshotOf (e : Json) : Read SnapshotSettings := do
  let isList := ((setting e "unique_key").bind Json.items?).isSome
  let keys ← oneOrMore e "unique_key"
  if keys.isEmpty then throw "a snapshot without unique_key"
  let at_ ← textSetting e "updated_at"
  let (updatedAt, check) ← comparing e at_
  let deletes ← removing e
  let names := (setting e "snapshot_meta_column_names").getD .null
  let named (k : String) : String := ((names.getStr? k).filter (!·.isEmpty)).getD k
  return { keys, isList, updatedAt, check, invalidates := deletes == "invalidate", recordsDeletes := deletes == "new_record", currentEnd := ← textSetting e "dbt_valid_to_current",
           validFrom := named "dbt_valid_from", validTo := named "dbt_valid_to", scdId := named "dbt_scd_id", updatedColumn := named "dbt_updated_at", isDeleted := named "dbt_is_deleted" }

/-- 意味: `name` の、最後の引用符の前に、`x` を足したもの。例: `` `p`.`d`.`t` `` は `` `p`.`d`.`t__dbt_tmp` ``。 -/
def named (name x : String) : String := String.ofList (name.toList.dropLast) ++ x ++ "`"

/-- 意味: Python の `str.strip` が取り除く文字。 -/
def isSpace (c : Char) : Bool :=
  c.isWhitespace || [0x0B, 0x0C, 0x1C, 0x1D, 0x1E, 0x1F, 0x85, 0xA0, 0x1680, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000].contains c.toNat || (0x2000 ≤ c.toNat && c.toNat ≤ 0x200A)

/-- 意味: 文字列の両端から、Python の空白を取り除いたもの。Jinja の `trim`。 -/
def strip (s : String) : String := String.ofList ((s.toList.dropWhile isSpace).reverse.dropWhile isSpace).reverse

#guard strip " \u3000select 1;\u00a0\n" == "select 1;"

/-- 意味: フックの一覧。`render` は、Jinja を評価すること。前後の空白は `trim` で除く（global_project/macros/materializations/hooks.sql:8）。 -/
def hooksOf (e : Json) (k : String) (render : String → String) : List Hook :=
  (((setting e k).bind Json.items?).getD []).map fun h => ⟨strip (render ((h.getStr? "sql").getD "")), (h.get? "transaction").bind Json.bool? != some false⟩

/-- 意味: ノードの種類。 -/
def kindOf (e : Json) : Read Kind :=
  match e.getStr? "resource_type", setting e "materialized" with
  | some "seed", _ => .ok .seed
  | some "snapshot", _ => .ok .snapshot
  | some "model", some (.str "table") => .ok .table
  | some "model", some (.str "view") => .ok .view
  | some "model", some (.str "incremental") => .ok .incremental
  | some "model", some (.str "ephemeral") => .ok .ephemeral
  | some "model", some (.str "materialized_view") => .ok .materializedView
  | _, _ => .error "a materialization of the project, or no model, seed or snapshot"

/-- 意味: 記録が、ここに書いた範囲にあること。そうでなければ、書いていない場合の名前。 -/
def covered (e : Json) (kind : Kind) : Read Unit :=
  if (e.getStr? "language").getD "sql" != "sql" then .error "a Python model"
  else match ["catalog_name", "table_format", "file_format", "storage_uri", "catalog"].find? fun k => (setting e k).isSome with
  | some k => .error ("config." ++ k ++ ": another catalog than that of BigQuery")
  | none =>
    if kind == .materializedView then .error "the settings of a materialized view"
    else if kind == .view && ((setting e "enable_change_history").bind Json.bool?) == some true then .error "enable_change_history of a view, with which dbt stops"
    else .ok ()

/-- 意味: 更新の方式。書かれていないか、空の文字列なら `merge`。 -/
def strategyOf (e : Json) (kind : Kind) : Read Strategy :=
  match setting e "incremental_strategy" with
  | none | some (.str "") | some (.str "merge") => .ok .merge
  | some (.str "insert_overwrite") => .ok .insertOverwrite
  | some (.str "microbatch") => .ok .microbatch
  | some _ => if kind == .incremental then .error "an incremental_strategy dbt refuses" else .ok .merge

/-- 意味: 更新のキー。 -/
def keyOf (e : Json) : Read Key :=
  match setting e "unique_key" with
  | none | some (.str "") => .ok .none
  | some (.str s) => .ok (.text s)
  | some _ => (listSetting e "unique_key").map fun l => if l.isEmpty then .none else .listed l

/-- 意味: 更新先を絞る条件。`predicates` が空なら `incremental_predicates`。 -/
def predicatesOf (e : Json) : Read (List String) := do
  let first ← listSetting e "predicates"
  if first.isEmpty then listSetting e "incremental_predicates" else .ok first

/-- 意味: 権限の宣言。 -/
def grantsOf (e : Json) : Read (List (String × List String)) :=
  (((setting e "grants").map Json.fields).getD []).mapM fun kv => match kv.2 with
    | .str s => .ok (kv.1, [s])
    | v => (need "config.grants" v.strs?).map fun l => (kv.1, l)

/-- 意味: 列が変わったときにすること。dbt の知らない値は `ignore` になる。 -/
def onChangeOf (e : Json) : OnChange :=
  match setting e "on_schema_change" with
  | some (.str "append_new_columns") => .append
  | some (.str "sync_all_columns") => .sync
  | some (.str "fail") => .fail
  | _ => .ignore

/-- **The settings of an entry.** A seed is taken to have rows.

意味: `manifest.json` のノードの記録 `e` から、dbt の持つ設定を読むこと。`render` は、フックの Jinja を評価すること。種のファイルには、行があるとみなす。 -/
def Settings.ofEntry (e : Json) (render : String → String) : Read Settings := do
  let this ← need "an entry without relation_name" (((e.getStr? "relation_name").filter fun s => s.endsWith "`"))
  let kind ← kindOf e
  covered e kind
  let parts ← partitionOf e
  let strategy ← strategyOf e kind
  let key ← keyOf e
  let predicates ← predicatesOf e
  let updateColumns ← listSetting e "merge_update_columns"
  let excludeColumns ← listSetting e "merge_exclude_columns"
  let partitions ← listSetting e "partitions"
  let cluster ← oneOrMore e "cluster_by"
  let header ← textSetting e "sql_header"
  let contract ← contractOf e
  let options ← optionsOf e (kind == .view) false
  let tempOptions ← optionsOf e (kind == .view) true
  let grants ← grantsOf e
  let snapshot ← if kind == .snapshot then (snapshotOf e).map some else .ok none
  return { kind, this, temp := named this "__dbt_tmp", header, fullRefresh := (setting e "full_refresh").bind Json.bool?, partition := parts.1, ingestion := parts.2
           cluster, options, tempOptions, contract, requireFilter := (setting e "require_partition_filter").bind Json.bool? == some true
           pre := hooksOf e "pre-hook" render, post := hooksOf e "post-hook" render, grants, docs := persists e "columns", strategy, key, predicates
           updateColumns, excludeColumns, onChange := onChangeOf e, partitions, snapshot }

/-- 意味: 記録に書かれた、コンパイルされたクエリ。 -/
def codeOf (e : Json) : String := (e.getStr? "compiled_code").getD ""

/-- **What dbt sends for a node of the three compile results.** `creation`, `update` and `refresh` are its entry in the result compiled without the table, with it, and with the flag; the run compiles the project itself, and what it compiles is what the result of the same state holds (an outside premise).

意味: 3 つのコンパイル結果の、同じノードの記録から、倉庫が `w` のときに dbt のすること。`source` は、クエリの列。 -/
def answer (creation update refresh : Json) (render : String → String) (w : World) (source : List String) : Answer :=
  match Settings.ofEntry creation render with
  | .error why => .uncovered why
  | .ok s =>
    let e := if w.flag then refresh else if s.kind == .incremental && w.stands == .table && !refreshes s w then update else creation
    match Settings.ofEntry e render with
    | .error why => .uncovered why
    | .ok s => sends s w source (codeOf e)

end Flowtract.Whole.Dbt
