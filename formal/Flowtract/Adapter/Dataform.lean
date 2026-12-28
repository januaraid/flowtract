import Flowtract.Adapter.Library
import Flowtract.Adapter.Option
import Flowtract.Adapter.Refused
import Flowtract.Studied

/-!
# Flowtract.Adapter.Dataform — reading the compile result of Dataform

The artifact is the JSON document that `dataform compile --json` writes (examined:
Dataform core 3.2.1). It is one document: every table has its creation query (`query`)
and, if it is incremental, its incremental query (`incrementalQuery`); `dependencyTargets`
is the union of the dependencies of both queries and of the operations around them. The
document has no format version; the only identification of its form is
`dataformCoreVersion`.

`read` is the reading rule. It is a total function from the JSON value to a `Reading`:

* **Names.** A table is named `database.schema.name` from its `target` — the object the
  warehouse holds and the compiled SQL refers to (not `canonicalTarget`). A node has no
  aliases: the artifact does not say what a shorter name would mean.
* **Kinds.** `type` and `enumType` must agree. `table`, `view` and `incremental` are the
  supported kinds; a table of another type is carried as kind `other` with the type as
  written. Operations are carried as kind `operation`, assertions as `other "assertion"`,
  with their names and dependencies, so that nothing a table depends on is dropped. An
  operation is a supported kind: its statements are read by the conversion, which refuses what it cannot
  read; an assertion never is. The one exception is a disabled operation that declares no output: a run sends
  nothing for it, so it is no node, and what depends on it takes over its dependencies
  (`isStep`, `readDeps`). Declarations are the declared sources, and so are disabled tables and disabled
  incremental tables: no run writes them, and what reads them reads the rows that are there (`isResting`).
  That is a fact to confirm, always listed. A disabled view stays an unsupported node: its rows are computed when it is read.
* **Keys.** Every key of a table of a supported kind is classified by `commonFields` /
  `incrementalFields`, every key of the document by `topFields`, of `projectConfig` by
  `projectFields`, of a declaration by `declarationFields`, and the keys of the objects
  inside a table or declaration by `targetFields` (`target`, `canonicalTarget`, the entries
  of `dependencyTargets`), `descriptorFields` (`actionDescriptor`) and `columnFields` (the
  entries of its `columns`) (`Flowtract.Adapter.Policy`). An unknown key or a feature that
  is used makes the table — or, outside tables, the artifact — unsupported. A key that
  only an incremental table can have (`incrementalQuery`, `uniqueKey`, `protected`, …) on
  a table that is not incremental is an unknown key there.
* **Compilation at run time (JiT).** A table whose SQL is produced only when it runs
  (`jitCode`, or `actionDescriptor.compilationMode` = `ACTION_COMPILATION_MODE_JIT`) has
  no `query` in the compile result: there is no SQL to verify, and none is guessed from `jitCode`.
  A plain table with `jitCode`, the mode and no `query` (`isJitTable`) is a table made by a program
  (`RawNode.external`: the code, `jitData` and `projectConfig`, `jitText`): what its rows are is for an external contract
  to say (`Flowtract.Translate.queryOf`), and without one the conversion refuses it. Every key is classified (`jitFields`); a key
  next to `jitCode` that the compiler does not permit there (`query`, `preOps`, `postOps`, `where`) is an unknown key. Every other
  table compiled at run time (a view, an incremental table, a mode without code) is carried as a node of
  kind `other` with the name `jitKind` — outside the supported range (`kindOf`, `jit_unsupported`).
* **Versions.** No version is refused for its number alone. The document has no format
  version, so what guards the reading is the classification of every key: a document of
  another core version is read when every key is known and well-formed, with the warning
  "compatibility assumed, not confirmed" (`warnings`). One rule of the tool depends on the version: up to
  1.4.8 it runs `preOps` and `postOps` around an update instead; an incremental table of such a document
  whose two pairs of lists differ is refused (`operationsByVersion`). Anything the rules do not know is
  unsupported or unusable as for the examined version. Confirmed with a real artifact is
  3.2.1 only. (That the number alone decides nothing is the owner's decision; that a
  document of another major version is treated like one of another patch version is the
  implementer's judgement, not approved.)
* **Update.** The declaration of the update of an incremental table is mapped by
  `dataformUpdate` and `dataformFullRefresh` (`Flowtract.Adapter.Update`).
* **Full refresh.** `dataform compile` has no full-refresh setting: the compile result is
  the same whether the next run is a full refresh or not, and it holds both queries. A
  run with `--full-refresh` rebuilds an incremental table from `query` (the creation
  query); this is what the model takes as the full refresh. Statements run around the
  query (`preOps`, `postOps`, …) are delivered per kind of run (`runsOf`): a full refresh sends
  those of the creation.
* **Unusable (exit code 3)**: the document is not an object, `graphErrors` is not empty
  (the compiler reported errors: the document does not describe a pipeline that compiles),
  a key that is read has an unexpected type or a required one is missing, `type` and `enumType` disagree, a name is missing, a `query` or
  `incrementalQuery` that is empty or only white space (treated as missing SQL).
  **Unsupported (exit code 4)**: everything the document says well-formedly that the
  formal semantics does not cover.

Columns are not in the artifact: they are reported as not delivered.

**What the closure of a target does not see.** The dependencies read here are the declared
dependencies of each action's own definition. An operation, or a pre/post operation of
another table, can write a table it is not a declared dependency of; the SQL of such
actions is not analysed in E1, so which tables they write is not known. For a named
target the report lists every action outside the target's closure that is not a
supported table, and the SQL the others run beside their query
(`Flowtract.Adapter.outsideUnanalysed`), as information; the target is not
refused for it. That nothing outside the closure writes the tables of the closure is an
outside premise of every verification result (`Flowtract.TrustBoundary`). Statements that
are part of the processing of a table of the closure itself (`preOps`, `postOps`,
`incrementalPreOps`, `incrementalPostOps`) are delivered with that table, word for word and in
their order (`RawNode.runs`, `sends_written`). The translation converts them with the query, as one script; a statement it does not
support makes the target unsupported. Around a logical view only statements that change neither rows nor columns are passed over, and that
they succeed is a stated premise (`Flowtract.Translate.step_view_statements`). None is set aside silently.
-/

namespace Flowtract.Adapter.Dataform

open Flowtract Flowtract.Adapter Flowtract.Dependency

/-- The core versions whose artifacts were examined when the rules were written.

意味: 読み取りの規則を作るときに、実際の成果物を調べた Dataform Core の版の一覧。これ以外の版の
文書は、構造を解釈できる限り読み取り、「互換性を仮定しているが、確認していない」と警告する。 -/
def confirmedVersions : List String := [Studied.Product.dataform.version]

/-- 意味: `target` の形のオブジェクト（`database`、`schema`、`name`）から作る名前。3 つとも文字列で
あるときだけ決まる。 -/
def targetName (t : Json) : Option String :=
  match t.getStr? "database", t.getStr? "schema", t.getStr? "name" with
  | some d, some s, some n => some (qualified d s n)
  | _, _, _ => none

/-- 意味: `target` の形のオブジェクトの 3 つの部分のうち、そのままつないで逆引用符の間に書けない文字列（空、`.`、逆引用符、`\` など）の一覧。`name` は、テーブルの名前の部分に
求めること（`partOk` か、読むだけのテーブルでは `readPartOk`）。 -/
def badParts (name : String → Bool) (t : Json) : List String :=
  (["database", "schema"].filterMap t.getStr?).filter (!partOk ·) ++ (t.getStr? "name").toList.filter (!name ·)

/-- A target without a project. The tool writes it when the project names no default project; the
run then uses the project of the credentials, which the artifact does not say.

意味: `target` の形のオブジェクトが、プロジェクト（`database`）だけを欠くとき、残りの 2 つの部分をつないだ名前。
そうでなければ「なし」。

例: `{"schema": "mart", "name": "t"}` では `mart.t`。 -/
def nameWithoutProject (t : Json) : Option String :=
  match (t.get? "database").getD .null, t.getStr? "schema", t.getStr? "name" with
  | .null, some s, some n => some (s ++ "." ++ n)
  | _, _, _ => none

/-- 意味: `target` の形のオブジェクトであること（型の検査）。プロジェクトだけを欠くものも通し、そのことは、
理由を述べて別に報告する（`projectProblems`）。 -/
def isTarget (t : Json) : Bool := (targetName t).isSome || (nameWithoutProject t).isSome

/-- 意味: `target` の形のオブジェクトの配列であること（型の検査）。 -/
def isTargets (j : Json) : Bool :=
  match j.items? with
  | some xs => xs.all isTarget
  | none => false

/-- 意味: アクションの名前（`target` から）。決まらなければ空（そのとき成果物は「使えない」）。 -/
def nameOf (a : Json) : String := ((a.get? "target").bind targetName).getD ""

/-- 意味: アクションの宣言された依存先の名前の一覧（`dependencyTargets` から、書かれた順）。 -/
def depsOf (a : Json) : List String :=
  (((a.get? "dependencyTargets").bind Json.items?).getD []).filterMap targetName

/-! ## The tables of keys -/

/-- Keys of a `target` object (also `canonicalTarget` and the entries of
`dependencyTargets`). Any other key would be a part of a name that the rules do not know.

意味: 名前を表すオブジェクト（`target`、`canonicalTarget`、`dependencyTargets` の要素）のキーの表。
これ以外のキーは、規則が知らない、名前の一部でありうる。 -/
def targetFields : List Field :=
  [ { key := "database", cls := .read, shape := isStr, record := true },
    { key := "schema", cls := .read, shape := isStr, record := true },
    { key := "name", cls := .read, shape := isStr, record := true },
    { key := "includeDependentAssertions", cls := .noEffect
      why := "already expanded: the assertions meant are listed as further dependencies" },
    { key := "targetType", cls := .feature [.str "TARGET_TYPE_UNSPECIFIED"]
      why := "whether a lakehouse table behaves like a native table cannot be determined from the compile result" } ]

/-- Keys of an entry of `actionDescriptor.columns`.

意味: 列の記述（`actionDescriptor.columns` の要素）のキーの表。 -/
def columnFields : List Field :=
  [ { key := "path", cls := .noEffect, record := true },
    { key := "description", cls := .noEffect, why := "a text attached to the column after the run" },
    { key := "displayName", cls := .noEffect, why := "a text attached to the column after the run" },
    { key := "tags", cls := .noEffect, why := "a text attached to the column after the run" },
    { key := "bigqueryPolicyTags", cls := .premise [.arr []]
        "The account that runs the pipeline may read the column unmasked: the policy tags of a column change what other queries are allowed to see, not the rows that are stored."
      why := "column access control: the stored rows are unchanged, a reader can be refused or see masked values" } ]

/-- Keys of `actionDescriptor`.

意味: `actionDescriptor` のキーの表。説明、ラベル、ジョブの設定だけで、行を変えるものは無い。 -/
def descriptorFields : List Field :=
  [ { key := "description", cls := .noEffect, why := "a text attached to the table after the run" },
    { key := "columns", cls := .read, shape := isArr, record := true },
    { key := "bigqueryLabels", cls := .noEffect, why := "labels attached to the table and the job" },
    { key := "metadata", cls := .noEffect, why := "texts written to the data catalog after the run" },
    { key := "compilationMode", cls := .feature
        [.str "ACTION_COMPILATION_MODE_UNSPECIFIED", .str "ACTION_COMPILATION_MODE_AOT"]
      why := "with compilation at run time the compile result has no SQL" },
    { key := "reservation", cls := .noEffect
      why := "the slots the job uses; that the job can start is an outside premise of every run" },
    { key := "jobLabels", cls := .noEffect
      why := "labels attached to the job; more than the 64 BigQuery allows are refused" } ]

/-- The keys of `actionDescriptor` of a table made by a program: its mode is no refused setting there; it says what `jitCode` says.

意味: 実行時にプログラムがクエリを作るテーブルの、`actionDescriptor` のキーの表。`compilationMode` は、断る設定ではなく、テーブルをプログラムが作ることを表すものとして挙げる。 -/
def programDescriptorFields : List Field :=
  descriptorFields.map fun f => if f.key == "compilationMode" then { key := f.key, cls := .read, shape := isStr, why := "the program in jitCode makes the query of the table when it runs" } else f

/-- Options of `bigquery.additionalOptions`, which are copied into the `OPTIONS` of the statement
that creates the table.

意味: `bigquery.additionalOptions` に書ける、テーブルのオプションの表。`keeps` は、テーブルが実行をまたいで行を保つこと。これ以外のオプションは、効果を
決めていないので断る。 -/
def optionFields (keeps : Bool) : List Field :=
  [ { key := "description", cls := .noEffect, why := "a text attached to the table" },
    { key := "friendly_name", cls := .noEffect, why := "a text attached to the table" },
    { key := "labels", cls := .noEffect, why := "labels attached to the table" },
    { key := "enable_change_history", cls := if keeps then .premise [.str "false", .str "FALSE", .bool false] historyPremise else .noEffect
      why := "keeps a history of changes beside the table; its rows are unchanged, but UPDATE, DELETE and MERGE over rows that were streamed recently fail" },
    { key := "kms_key_name", cls := .premise []
        "The account that runs the pipeline may use the encryption key."
      why := "the rows are unchanged; without access to the key the job fails" },
    { key := "require_partition_filter", cls := .premise [.str "false"] filterPremise
      why := "the rows are unchanged; a reader without a filter on the partitioning column fails" },
    { key := "expiration_timestamp", cls := .premise [] tableExpiryPremise
      why := "the rows are unchanged until the table is deleted as a whole" },
    { key := "partition_expiration_days", cls := .premise [] partitionExpiryPremise
      why := "rows of partitions older than the limit can disappear at any time, also those the run itself writes: the formal model allows that they are gone" },
    { key := "default_rounding_mode", cls := .feature (["ROUND_HALF_EVEN", "ROUND_HALF_AWAY_FROM_ZERO"].flatMap fun m => [.str ("'" ++ m ++ "'"), .str ("\"" ++ m ++ "\"")])
      why := "the documentation names two modes; with one of them the option is in the creating statement that the formal model reads, and decides how values are rounded that are written to columns with a precision" },
    { key := "max_staleness", cls := .feature []
      why := "a reader can see rows older than the last change" } ]

/-- Options of `bigquery.additionalOptions` of a materialized view, which has a list of its own in BigQuery
("materialized_view_option_list"). An option of a table that is none of a view makes the creating statement fail.

意味: マテリアライズドビューの `bigquery.additionalOptions` に書ける、オプションの表。 -/
def materializedOptionFields : List Field :=
  [ { key := "description", cls := .noEffect, why := "a text attached to the view" },
    { key := "friendly_name", cls := .noEffect, why := "a text attached to the view" },
    { key := "labels", cls := .noEffect, why := "labels attached to the view" },
    { key := "kms_key_name", cls := .premise []
        "The account that runs the pipeline may use the encryption key."
      why := "the rows are unchanged; without access to the key the job fails" },
    { key := "enable_refresh", cls := .noEffect
      why := "decides whether BigQuery refreshes by itself; a read without max_staleness shows the present rows either way" },
    { key := "refresh_interval_minutes", cls := .noEffect
      why := "decides how often BigQuery refreshes; a read without max_staleness shows the present rows either way" },
    { key := "max_staleness", cls := .read, shape := isStr
      why := "a reader may see rows older than the base tables" },
    { key := "allow_non_incremental_definition", cls := .read, shape := isStr
      why := "BigQuery accepts more queries, and a reader may see rows older than the base tables" },
    { key := "expiration_timestamp", cls := .premise [] tableExpiryPremise
      why := "what the view shows is unchanged until it is deleted as a whole" },
    { key := "require_partition_filter", cls := .feature [], why := "no option of a materialized view: the statement fails" },
    { key := "partition_expiration_days", cls := .feature [], why := "no option of a materialized view: the statement fails" },
    { key := "default_rounding_mode", cls := .feature [], why := "no option of a materialized view: the statement fails" },
    { key := "enable_change_history", cls := .feature [], why := "no option of a materialized view: the statement fails" } ]

/-- Options of `bigquery.additionalOptions` of a logical view, which has a list of its own in BigQuery ("view_option_list"). The tool writes the options into
`create or replace view` as well.

意味: 論理ビューの `bigquery.additionalOptions` に書ける、オプションの表。テーブルのオプションでも、ビューに無いものは、ビューを作る文を失敗させる。 -/
def viewOptionFields : List Field :=
  [ { key := "description", cls := .noEffect, why := "a text attached to the view" },
    { key := "friendly_name", cls := .noEffect, why := "a text attached to the view" },
    { key := "labels", cls := .noEffect, why := "labels attached to the view" },
    { key := "expiration_timestamp", cls := .premise [] tableExpiryPremise
      why := "what the view shows is unchanged until it is deleted as a whole" } ] ++
  viewLacks.map fun k => { key := k, cls := .feature [], why := "no option of a logical view: the statement fails" }

/-- Keys of `bigquery`, for a table with (`partitioned`) or without `partitionBy`.

意味: `bigquery` のキーの表。`partitioned` は `partitionBy` があるかどうかで、パーティションの有効期限と
絞り込みの必須化は、`partitionBy` があるときだけツールが送る。 -/
def bigqueryFields (partitioned : Bool) : List Field :=
  [ { key := "partitionBy", cls := .premise [.str ""]
        "An existing table of this name has the same partitioning as declared here: BigQuery refuses to replace a table by one with another partitioning, and the run fails."
      shape := isStr
      why := "how the rows are laid out; with INSERT_OVERWRITE it also decides which rows are replaced (part of the update statement)" },
    { key := "clusterBy", cls := .premise [.arr []]
        "An existing table of this name has the same clustering as declared here; otherwise replacing it can fail."
      shape := isStrs
      why := "how the rows are laid out; the rows are unchanged" },
    { key := "updatePartitionFilter", cls := .read, shape := isStr
      why := "part of the update statement: a row of the table outside the filter is not matched" },
    { key := "incrementalPredicates", cls := .read, shape := isStrs
      why := "part of the update statement: a row of the table outside the conditions is not matched" },
    { key := "partitionExpirationDays", cls := if partitioned then .premise [] partitionExpiryPremise else .noEffect
      why := if partitioned then
          "rows of partitions older than the limit can disappear at any time, also those the run itself writes: the formal model allows that they are gone"
        else "not sent: the table declares no partitioning" },
    { key := "requirePartitionFilter", cls := if partitioned then .premise [.bool false] filterPremise else .noEffect
      why := if partitioned then "the rows are unchanged; a reader without a filter on the partitioning column fails"
        else "not sent: the table declares no partitioning" },
    { key := "additionalOptions", cls := .read, shape := Json.isObj, record := true },
    { key := "labels", cls := .noEffect, why := "labels attached to the table" },
    { key := "preserveGovernanceControls", cls := .noEffect
      why := "not used by the command line tool; the managed service fills a new table with the same query and swaps the names" },
    { key := "connection", cls := .feature [.str ""]
      why := "an Iceberg table: the command line tool and the managed service create different things" },
    { key := "tableFormat", cls := .feature [.str "TABLE_FORMAT_UNSPECIFIED"]
      why := "an Iceberg table: the command line tool and the managed service create different things" },
    { key := "fileFormat", cls := .feature [.str "FILE_FORMAT_UNSPECIFIED"]
      why := "an Iceberg table: the command line tool and the managed service create different things" },
    { key := "storageUri", cls := .feature [.str ""]
      why := "an Iceberg table: the command line tool and the managed service create different things" } ]

/-- 意味: アクションの `bigquery` の値（無ければ空のオブジェクト）。 -/
def bigqueryOf (a : Json) : Json := (a.get? "bigquery").getD (.obj [])

/-- 意味: パーティションの式が書かれていること。 -/
def partitioned (a : Json) : Bool := ((bigqueryOf a).getStr? "partitionBy").any (· ≠ "")

/-- 意味: `bigquery.additionalOptions` の値のうち、一つの値として読めないものと、そのオプションが受け付ける種類の値でないもの（`optionFits`）。ツールは、書かれた文字列をそのまま文に
書くので、引用符の無い `orders of the shop` は、文字列にならない。 -/
def optionProblems (options : Json) : List (String × String) :=
  options.fields.filterMap fun kv =>
    match kv.2.str? with
    | some s => if optionFits kv.1 s then
          if kv.1 == "description" && (GoogleSql.Lex.lex s.toList).any (fun p => p.kind == .text && p.value?.any fun v => GoogleSql.descriptionTooLong false (String.ofList v)) then
            some ("longer than the 16,384 characters BigQuery allows for a description: bigquery.additionalOptions." ++ kv.1, kv.2.render)
          else none
        else if optionValue s then some ("not " ++ ((optionKinds.lookup kv.1).map (·.form)).getD "a value of the option" ++
          " (Dataform writes the text into OPTIONS as it is; this value is refused by BigQuery, or its form is not read here): bigquery.additionalOptions." ++ kv.1, kv.2.render)
        else some ("not a plain value: bigquery.additionalOptions." ++ kv.1, kv.2.render)
    | none => some ("not a text: bigquery.additionalOptions." ++ kv.1, kv.2.render)

/-- Whether a table is declared as a materialized view (`materialized: true`).

意味: テーブルが、マテリアライズドビューとして宣言されていること（`materialized` が true）。 -/
def isMaterializedView (t : Json) : Bool :=
  match t.get? "materialized" with
  | some (.bool true) => true
  | _ => false

/-- 意味: アクションの `bigquery.additionalOptions` に使うオプションの表。マテリアライズドビューと論理ビューでは、テーブルとは別の表。 -/
def optionsOf (a : Json) : List Field := if isMaterializedView a then materializedOptionFields else
  if a.get? "type" matches some (.str "view") then viewOptionFields else optionFields (a.get? "type" matches some (.str "incremental"))

/-- What the objects inside an action declare that is refused: unknown keys and refused settings of
`target`, `canonicalTarget`, the entries of `dependencyTargets`, `actionDescriptor`, the entries
of its `columns`, `bigquery` and its `additionalOptions`.

意味: アクション（テーブルや宣言）の中のオブジェクトについて、キーの表に照らして、対応範囲の外にある
理由を挙げる。

例: `actionDescriptor` に知らないキー `futureKey` があれば、
（`unknown key: actionDescriptor.futureKey`、その値）。 -/
def nestedUnsupported (a : Json) : List (String × String) :=
  classifyAt targetFields "" a "target" ++ classifyAt targetFields "" a "canonicalTarget" ++
  classifyItems targetFields "" a "dependencyTargets" ++
  classifyAt descriptorFields "" a "actionDescriptor" ++
  classifyItems columnFields "actionDescriptor." ((a.get? "actionDescriptor").getD (.obj []))
    "columns" ++
  classifyAt (bigqueryFields (partitioned a)) "" a "bigquery" ++
  classifyAt (optionsOf a) "bigquery." (bigqueryOf a) "additionalOptions" ++
  optionProblems (((bigqueryOf a).get? "additionalOptions").getD (.obj []))

/-- Keys of every table of a supported kind.

意味: 対応している種別のテーブル（`tables` の要素）に共通のキーの表。どのキーを読むか、どのキーは
効果が無いか、どのキーは断るか（既定値以外のとき）を定める。表に無いキーは、知らないキーである。 -/
def commonFields : List Field :=
  [ { key := "type", cls := .read, shape := isStr, required := true, record := true },
    { key := "enumType", cls := .read, shape := isStr, required := true, record := true },
    { key := "target", cls := .read, shape := isTarget, required := true, record := true },
    -- The name before a schema suffix or table prefix is applied; the object that is
    -- written and that the compiled SQL refers to is `target`. Its keys are still checked
    -- (`nestedUnsupported`): an unknown one would be a form of name the rules do not know.
    { key := "canonicalTarget", cls := .noEffect, shape := Json.isObj, record := true },
    { key := "query", cls := .read, shape := isStr, required := true, record := true },
    { key := "dependencyTargets", cls := .read, shape := isTargets, record := true },
    { key := "disabled", cls := .feature [.bool false]
      why := "a disabled action is not run: the table is not produced from this query" },
    { key := "bigquery", cls := .read, shape := Json.isObj, record := true },
    { key := "preOps", cls := .read, shape := isStrs
      why := "SQL sent before the statement that writes the table, in the same script" },
    { key := "postOps", cls := .read, shape := isStrs
      why := "SQL sent after the statement that writes the table, in the same script" },
    { key := "materialized", cls := .feature [.bool false]
      why := "only an action of the type view can be a materialized view" },
    { key := "hermeticity", cls := .noEffect, why := "not used when the action is run" },
    { key := "fileName", cls := .noEffect, record := true },
    { key := "tags", cls := .noEffect, why := "only selects which actions a run includes" },
    { key := "actionDescriptor", cls := .read, shape := Json.isObj, record := true } ]

/-- Keys of an incremental table: the common ones and the declaration of the update.

意味: 増分テーブルのキーの表。共通のキーに、更新の宣言を加えたもの。 -/
def incrementalFields : List Field :=
  commonFields ++
  [ { key := "incrementalQuery", cls := .read, shape := isStr, record := true },
    { key := "incrementalStrategy", cls := .read, shape := isStr, why := "the method of the update statement" },
    { key := "uniqueKey", cls := .read, why := "the key of the update statement" },
    { key := "where", cls := .read, shape := isStr
      why := "the condition put around the incremental query" },
    { key := "protected", cls := .read, shape := isBool, carried := .execution
      why := "a full refresh does not rebuild the table" },
    { key := "onSchemaChange", cls := .premise [.str "IGNORE"]
        "The columns of the existing table are those of the query. Otherwise the tool fails (FAIL) or adds and removes columns of the table (EXTEND, SYNCHRONIZE), and the state after the run is another one."
      shape := isStr
      why := "without a difference of the columns the update is the same as with IGNORE, except that its conditions see no variable of the script" },
    { key := "incrementalPreOps", cls := .read, shape := isStrs
      why := "SQL sent before the update statement, in the same script" },
    { key := "incrementalPostOps", cls := .read, shape := isStrs
      why := "SQL sent after the update statement, in the same script" } ]

/-- Keys of a table that is not incremental: the common ones, and the ones of an incremental table
that the compiler can write there although nothing reads them.

意味: 増分テーブルでないテーブルとビューのキーの表。`where` は、書かれていても使われない。 -/
def plainFields : List Field :=
  commonFields ++
  [ { key := "where", cls := .noEffect, why := "not used: the table is not incremental" } ]

/-- 意味: マテリアライズドビューのキーの表。`materialized` は、断る設定ではなく、種別を決める宣言として読む。 -/
def materializedFields : List Field :=
  plainFields.map fun f =>
    if f.key == "materialized" then
      { f with cls := .read, shape := isBool, why := "the view is a materialized view: BigQuery keeps the rows of its query and refreshes them" }
    else f

/-- Keys of a table whose query is made by a program when it runs. The compiler permits neither SQL around the query nor a query
beside `jitCode`; such a key is unknown here.

意味: 実行時にコンパイルされるテーブルのキーの表。共通のキーから、コンパイル済みの SQL を持つものを除き、`jitCode` を加えたもの。 -/
def jitFields : List Field :=
  (commonFields.filter fun f => !["query", "preOps", "postOps"].contains f.key) ++
  [ { key := "jitCode", cls := .read, shape := isStr, required := true, record := true } ]

/-- Keys of an operation.

意味: 操作（`operations` の要素）のキーの表。 -/
def operationFields : List Field :=
  [ { key := "target", cls := .read, shape := isTarget, required := true, record := true },
    { key := "canonicalTarget", cls := .noEffect, shape := Json.isObj, record := true },
    { key := "queries", cls := .read, shape := isStrs, record := true },
    { key := "hasOutput", cls := .read, shape := isBool, carried := .execution
      why := "the script is declared to create the table of its target" },
    { key := "dependencyTargets", cls := .read, shape := isTargets, record := true },
    { key := "disabled", cls := .feature [.bool false]
      why := "a disabled action is not run: the table is not produced by this script" },
    { key := "hermeticity", cls := .noEffect, why := "not used when the action is run" },
    { key := "fileName", cls := .noEffect, record := true },
    { key := "tags", cls := .noEffect, why := "only selects which actions a run includes" },
    { key := "actionDescriptor", cls := .read, shape := Json.isObj, record := true } ]

/-- Keys of the document.

意味: コンパイル結果の文書の最上位のキーの表。 -/
def topFields : List Field :=
  [ { key := "tables", cls := .read, shape := isArr, record := true },
    { key := "operations", cls := .read, shape := isArr, record := true },
    { key := "assertions", cls := .read, shape := isArr, record := true },
    { key := "declarations", cls := .read, shape := isArr, record := true },
    -- Not run by an ordinary run; an action can name one as a dependency (`testNames`).
    { key := "tests", cls := .read, shape := isArr, record := true },
    { key := "notebooks", cls := .read, shape := isArr, record := true },
    { key := "dataPreparations", cls := .read, shape := isArr, record := true },
    { key := "propertyGraphs", cls := .read, shape := isArr, record := true },
    { key := "projectConfig", cls := .read, shape := Json.isObj, required := true, record := true },
    { key := "graphErrors", cls := .read, shape := Json.isObj, record := true },
    { key := "dataformCoreVersion", cls := .read, shape := isStr, required := true, record := true },
    -- The list of the targets of the actions above; the actions themselves are read.
    { key := "targets", cls := .noEffect, record := true },
    -- Only handed to the programs that run later; it is part of the text of such a table (`jitText`), and the others are refused.
    { key := "jitData", cls := .noEffect, record := true } ]

/-- Keys of `projectConfig`.

意味: `projectConfig` のキーの表。どれも、コンパイル結果の名前と SQL に反映済みか、行に影響しない。 -/
def projectFields : List Field :=
  [ { key := "warehouse", cls := .read, shape := isStr, required := true, record := true },
    { key := "defaultSchema", cls := .noEffect, why := "already in the names of the compile result" },
    { key := "assertionSchema", cls := .noEffect, why := "already in the names of the compile result" },
    { key := "defaultDatabase", cls := .noEffect, why := "already in the names of the compile result" },
    { key := "databaseSuffix", cls := .noEffect, why := "already in the names of the compile result" },
    { key := "schemaSuffix", cls := .noEffect, why := "already in the names of the compile result" },
    { key := "tablePrefix", cls := .noEffect, why := "already in the names of the compile result" },
    { key := "builtinAssertionNamePrefix", cls := .noEffect, why := "already in the names of the compile result" },
    { key := "vars", cls := .noEffect, why := "already in the compiled SQL" },
    { key := "defaultLocation", cls := .noEffect
      why := "where the jobs run; that they can start is an outside premise of every run" },
    { key := "defaultReservation", cls := .noEffect
      why := "the slots the jobs use; that they can start is an outside premise of every run" },
    { key := "defaultJobLabels", cls := .noEffect, why := "labels attached to the jobs" },
    { key := "disableAssertions", cls := .noEffect, why := "assertions are never used as a premise" },
    { key := "includeTestsInCompiledGraph", cls := .noEffect
      why := "adds tests to the compile result; a dependency on a test only orders the run" },
    { key := "preserveGovernanceControls", cls := .noEffect
      why := "not used by the command line tool; the managed service fills a new table with the same query and swaps the names" },
    { key := "lineageEnabled", cls := .noEffect, why := "sends lineage events only" },
    { key := "defaultIcebergConfig", cls := .noEffect, why := "already in the settings of each table" },
    { key := "defaultLakehouseConfig", cls := .noEffect, why := "already in the names of the compile result" },
    { key := "defaultNotebookRuntimeOptions", cls := .noEffect, why := "concerns notebooks only" } ]

/-- Keys of a declaration (a declared source).

意味: 宣言（外から受け取る入力として宣言されたソース）のキーの表。 -/
def declarationFields : List Field :=
  [ { key := "target", cls := .read, shape := isTarget, required := true, record := true },
    { key := "canonicalTarget", cls := .noEffect, shape := Json.isObj, record := true },
    { key := "fileName", cls := .noEffect, record := true },
    { key := "tags", cls := .noEffect, why := "only selects which actions a run includes" },
    { key := "actionDescriptor", cls := .read, shape := Json.isObj, record := true } ]

/-- 意味: Dataform の読み取りが使う、すべてのキーの表。 -/
def allFields : List (List Field) :=
  [targetFields, columnFields, descriptorFields, programDescriptorFields, optionFields true, optionFields false, materializedOptionFields, viewOptionFields, bigqueryFields true, bigqueryFields false,
    plainFields, materializedFields, incrementalFields, jitFields, operationFields, topFields, projectFields, declarationFields]

/-- 題名: Dataform のどのキーの表でも、同じキーは一度だけ現れ、受け入れる・断る設定には必ず理由がある

したがって、どの設定も分類は一つに決まる（`one_class`）。

変数:
* `table` — キーの表。例: 増分テーブルのキーの表
* `f` — その中の、キー一つの定義。例: `tags` の定義 -/
theorem settings_classified : ∀ table ∈ allFields,
    (table.map (·.key)).Nodup ∧ ∀ f ∈ table, f.record = true ∨ f.why ≠ "" := by
  decide +kernel

/-- **No read member without a type.** The value of `uniqueKey` is judged by `DeclaredKey.ofJson`, which refuses every form but a text and a list of texts.

題名: Dataform のどのキーの表でも、規則が値を読むキーは、違う型の値を断る。例外は `uniqueKey` だけで、その形は別の関数が確かめる

変数:
* `table` — キーの表。例: 列の記述のキーの表
* `f` — その中の、キー一つの定義。例: `path` の定義 -/
theorem read_typed : ∀ table ∈ allFields, ∀ f ∈ table, f.typed = true ∨ f.key = "uniqueKey" := by
  decide +kernel

/-! ## Tables -/

/-- 意味: `type` と `enumType` の対応。 -/
def typePairs : List (String × String × NodeKind) :=
  [("table", "TABLE", .table), ("view", "VIEW", .view), ("incremental", "INCREMENTAL", .incremental)]

/-- 意味: 実行時にコンパイルされるテーブルを運ぶ種別（「その他」）の名前。 -/
def jitKind : String :=
  "table compiled at run time (JiT): the compile result has no SQL for it"

/-- Whether a table is compiled at run time: it carries `jitCode`, or its
`actionDescriptor.compilationMode` says so.

意味: テーブルが、実行時にコンパイルされるもの（JiT）であること。`jitCode` を持つ、または
`actionDescriptor.compilationMode` が `ACTION_COMPILATION_MODE_JIT` である。こうしたテーブルの SQL は、
実行のときに初めて作られ、コンパイル結果には無い（`query` が無い）。 -/
def isJit (t : Json) : Bool :=
  (t.get? "jitCode").isSome ||
    ((t.get? "actionDescriptor").bind (·.getStr? "compilationMode")) ==
      some "ACTION_COMPILATION_MODE_JIT"

/-- A plain table whose query a program makes when it runs, in the one form the compiler writes: `type` and `enumType` say table,
`jitCode` is there, the mode says so, and there is no `query`. Every other form is left to `isJit`.

意味: 実行時にプログラムがクエリを作る、通常のテーブルであること。`jitCode` があり、`compilationMode` がそう述べ、`query` が無い。
ビュー、増分テーブル、この形から外れたものは含まない。 -/
def isJitTable (t : Json) : Bool :=
  isJit t && ((t.getStr? "jitCode").any (!blankText ·) &&
    ((((t.get? "actionDescriptor").bind (·.getStr? "compilationMode")) == some "ACTION_COMPILATION_MODE_JIT") &&
      ((t.getStr? "type" == some "table") && ((t.getStr? "enumType" == some "TABLE") && (t.get? "query").isNone))))

/-- The kind of a table: a supported kind only if `type` and `enumType` both name it and the
table is not compiled at run time; any other type is carried as written. A view with `materialized: true` is a
**materialized view**. On another type `materialized: true` is a refused setting (`commonFields`).

意味: テーブルの種別。実行時にコンパイルされるテーブル（`isJit`）は、`type` が何であっても
「その他」（名前は `jitKind`）。それ以外は、`type` と `enumType` の両方が同じ対応している種別を指すときだけ、その種別。
ビューのうち、`materialized` が true のものは「マテリアライズドビュー」（ビュー以外に書かれた `materialized` は、断る設定）。
それ以外は、当てはめずに「その他」（`type` に書かれた名前。無ければ `enumType`、どちらも無ければ
`unknown`）。 -/
def kindOf (t : Json) : NodeKind :=
  if isJit t then .other jitKind else
  match t.getStr? "type", t.getStr? "enumType" with
  | some ty, some en =>
    match typePairs.find? (fun p => p.1 == ty && p.2.1 == en) with
    | some p => if p.2.2 = .view ∧ isMaterializedView t then .materializedView else p.2.2
    | none => .other ty
  | some ty, none => .other ty
  | none, some en => .other en
  | none, none => .other "unknown"

/-- 意味: `type` と `enumType` が、対応している別々の種別を指していること（食い違い）。 -/
def typeConflict (t : Json) : Bool :=
  match t.getStr? "type", t.getStr? "enumType" with
  | some ty, some en =>
    typePairs.any (·.1 == ty) && typePairs.any (·.2.1 == en) &&
      !typePairs.any (fun p => p.1 == ty && p.2.1 == en)
  | _, _ => false

/-- 意味: テーブルの種別に応じたキーの表。 -/
def fieldsFor (k : NodeKind) : List Field :=
  if k = .incremental then incrementalFields else if k = .materializedView then materializedFields else plainFields

/-- 意味: アクションの、名前 `k` の文字列の一覧（無ければ空）。 -/
def textsOf (t : Json) (k : String) : List String := ((t.get? k).bind Json.strs?).getD []

/-- 意味: 空でない文字列の値。 -/
def nonempty (t : Json) (k : String) : Option String := (t.getStr? k).filter (· ≠ "")

/-- 意味: 増分テーブルの、更新の文を書くもとになる宣言。更新先を絞る条件は、方法がそれを使うとき（キーが
あるか、`INSERT_OVERWRITE`）だけ持つ。 -/
def statementOf (t : Json) : UpdateStatement :=
  let strategy := t.getStr? "incrementalStrategy"
  let key := DeclaredKey.ofJson (t.get? "uniqueKey")
  let filtered := strategy = some "INSERT_OVERWRITE" || !(key == .absent || key == .columns [])
  dataformStatement strategy key (nonempty (bigqueryOf t) "partitionBy")
    { method := .insert
      condition := nonempty t "where"
      partitionFilter := if filtered then nonempty (bigqueryOf t) "updatePartitionFilter" else none
      predicates := if filtered then textsOf (bigqueryOf t) "incrementalPredicates" else []
      compared := (t.getStr? "onSchemaChange").any (· ≠ "IGNORE") }

/-- 意味: 増分テーブルの更新の宣言（成果物から読んだもの）。 -/
def incrementalOf (t : Json) : RawIncremental :=
  let strategy := t.getStr? "incrementalStrategy"
  let key := DeclaredKey.ofJson (t.get? "uniqueKey")
  { query := t.getStr? "incrementalQuery", strategy := strategy, uniqueKey := key
    update := (dataformUpdate strategy key).settled (statementOf t)
    fullRefresh := dataformFullRefresh ((t.get? "protected").bind Json.bool?)
    statement := statementOf t }

/-- 意味: 送る SQL の一覧。空白だけのものは、ツールが送らないので除く。順序は書かれたまま。 -/
def sent (texts : List String) : List String := texts.filter (!blankText ·)

/-- The one script job of a table.

意味: テーブルの実行で送る一つのジョブ（スクリプト）。前処理、本体の文、後処理の順。 -/
def scriptJob (before after : List String) : List Piece :=
  (sent before).map (.sql .before) ++ [.main] ++ (sent after).map (.sql .after)

/-- What the tool sends for a table, per run.

意味: テーブルの実行の種類ごとに送るもの。作成と全件更新では `preOps` と `postOps`、既存の増分テーブルの
更新では `incrementalPreOps` と `incrementalPostOps` を、本体の文の前後に置く。 -/
def runsOf (t : Json) : Runs :=
  let creation := [scriptJob (textsOf t "preOps") (textsOf t "postOps")]
  if kindOf t = .incremental then
    { create := creation, refresh := creation
      incremental := [scriptJob (textsOf t "incrementalPreOps") (textsOf t "incrementalPostOps")] }
  else Runs.always creation

/-- 意味: 前後に送る SQL のうち、注釈や引用符が閉じないまま終わるもの。続く文を飲み込むので、部分に
分けて扱えない。 -/
def openTexts (r : Runs) : List (String × String) :=
  (r.sqls.filter (!wholeText ·.2)).map fun x => ("SQL with an unterminated comment or quotation: " ++ x.1.name, Json.quote x.2)

/-- **SQL without a statement** (Dataform CLI 3.2.1, `createOperationTasks`, `concatenateQueries`, `terminateStatements`). The tool leaves out blank texts only. It joins the texts of a node to one job, puts no semicolon behind a text of
comments, and takes no semicolon away. So a text of comments is harmless beside a statement, and fails where the job holds nothing else; the job of a table always holds the statement of the table.

意味: 送る SQL のうち、実行がいつも失敗するもの。注釈のほかに `;` しか無い文字列と、本体の文の無いジョブで、どの文字列も文を含まないもの。 -/
def idleTexts (r : Runs) : List (String × String) :=
  ((r.sqls.filter (emptyStatement ·.2)).map fun x => ("SQL with a semicolon and no statement: " ++ x.1.name, Json.quote x.2)) ++
    ((r.create ++ r.refresh ++ r.incremental).filter fun job => !job.isEmpty && job.all fun | .main => false | .sql _ s => noStatement s).map fun _ =>
      ("SQL that holds only comments", "BigQuery refuses a job without a statement; remove the action or write a statement into it")

/-- 題名: Dataform の、断る理由の無いノードでは、本体の文の無いどのジョブにも、文を含む文字列がある

変数:
* `r` — ノードの送るジョブ。例: 操作の SQL 2 つを 1 つにつないだもの
* `job` — その中の 1 つのジョブ -/
theorem idle_free {r : Runs} (h : idleTexts r = []) {path : RunPath} {job : List Piece} (hj : job ∈ r.on path) (hne : job ≠ []) : .main ∈ job ∨ ∃ role s, .sql role s ∈ job ∧ noStatement s = false := by
  have h2 := List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).2
  have hm : job ∈ r.create ++ r.refresh ++ r.incremental := by
    simp only [List.mem_append]
    cases path
    · exact .inl (.inl hj)
    · exact .inl (.inr hj)
    · exact .inr hj
  have h3 := List.filter_eq_nil_iff.1 h2 job hm
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, hne, not_false_eq_true, true_and, List.all_eq_true, Classical.not_forall] at h3
  obtain ⟨p, hp, h4⟩ := h3
  cases p with
  | main => exact .inl hp
  | sql role s => exact .inr ⟨role, s, hp, by simpa using h4⟩

/-- JavaScript's `trim`, by which the tool decides what it leaves out, removes more characters than `blankText`, such as U+00A0. No SQL consists of characters outside visible ASCII alone, so such a text is
refused and it need not be said which characters `trim` knows.

意味: 空白だけの文字列ではないが、目に見える ASCII の文字を 1 つも含まない文字列。例: U+00A0 だけのもの。 -/
def oddBlank (s : String) : Bool := !blankText s && s.toList.all fun c => c.toNat ≤ 0x20 || 0x7f ≤ c.toNat

/-- 意味: `keys` に書かれた SQL のうち、`oddBlank` のもの。 -/
def oddTexts (o : Json) (keys : List String) : List (String × String) :=
  keys.flatMap fun k => ((textsOf o k).filter oddBlank).map fun s => ("SQL without any visible ASCII character, which the tool may leave out: " ++ k, Json.quote s)

theorem odd_free {o : Json} {keys : List String} (h : oddTexts o keys = []) {k s : String} (hk : k ∈ keys) (hs : s ∈ textsOf o k) : oddBlank s = false := by
  unfold oddTexts at h
  have h1 := List.map_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 h k hk)
  simpa using List.filter_eq_nil_iff.1 h1 s hs

/-- 意味: テーブルの前後に送る SQL の書かれるキー。 -/
def aroundKeys : List String := ["preOps", "postOps", "incrementalPreOps", "incrementalPostOps"]

/-! ### What is written into the statements of the tool

`partitionBy` and the entries of `clusterBy` are written into the creating statement as they are
(`Flowtract.Adapter.clauseWords`). -/

/-- 意味: 負の数の符号を、後の数とつないだもの。 -/
def signedWords : List String → List String
  | "-" :: n :: r => ("-" ++ n) :: signedWords r
  | w :: r => w :: signedWords r
  | [] => []

/-- 意味: 語が、整数であること（符号は先頭に一つまで）。 -/
def isInteger (word : String) : Bool :=
  let digits := match word.toList with
    | '-' :: r => r
    | l => l
  !digits.isEmpty && digits.all Char.isDigit

/-- 意味: `GENERATE_ARRAY(` の後が、2 つか 3 つの整数と、2 つの閉じ括弧だけであること。 -/
def isRange (words : List String) : Bool :=
  match signedWords words with
  | [a, ",", b, ")", ")"] => isInteger a && isInteger b
  | [a, ",", b, ",", i, ")", ")"] => isInteger a && isInteger b && isInteger i
  | _ => false

/-- 意味: `partitionBy` の文字列が、BigQuery の文書にある分割の式の形（`GoogleSql.partitionForms`）のどれかなら、分割に使う列の名前と、時刻の単位（整数の範囲の分割では「なし」）。
そうでなければ「なし」。

例: `DATE(ts)` は `ts` と日。`DATE(ts) OPTIONS(partition_expiration_days=30)` は「なし」。 -/
def partitionBy? (text : String) : Option (String × Option Schema.PartitionUnit) :=
  let arg (f : Option String) : Option GoogleSql.PartitionArg := (GoogleSql.partitionForm? f).map (·.arg)
  match clauseWords false [] text.toList with
  | some [c] => if arg none == some .alone then (clauseColumn c).map (·, some .day) else none
  | some [f, "(", c, ")"] => if arg (some f) == some .alone then (clauseColumn c).map (·, some .day) else none
  | some [f, "(", c, ",", u, ")"] =>
    match arg (some f), Schema.PartitionUnit.ofName? u with
    | some (.unit us), some u => if us.contains u then (clauseColumn c).map (·, some u) else none
    | _, _ => none
  | some (f :: "(" :: c :: "," :: g :: "(" :: rest) =>
    if arg (some f) == some .range && g.toLower == "generate_array" && isRange rest then (clauseColumn c).map (·, none) else none
  | _ => none

/-- 意味: `partitionBy` の文字列が、整数の範囲で分ける式なら、書かれた始まり、終わり、幅（書かれていなければ 1）。そうでなければ「なし」。 -/
def rangeWritten? (text : String) : Option (String × String × String) :=
  match clauseWords false [] text.toList with
  | some (_ :: "(" :: _ :: "," :: _ :: "(" :: rest) =>
    if !isRange rest then none else
    match signedWords rest with
    | [a, ",", b, ")", ")"] => some (a, b, "1")
    | [a, ",", b, ",", i, ")", ")"] => some (a, b, i)
    | _ => none
  | _ => none

/-- 意味: `partitionColumn` が読む分割の式が、列に受け付ける型。 -/
def partitionTypes (text : String) : List String :=
  let types (f : Option String) := ((GoogleSql.partitionForm? f).map (·.types)).getD []
  match clauseWords false [] text.toList with
  | some [_] => types none
  | some (f :: _) => types (some f)
  | _ => []

/-- 意味: `partitionBy` の文字列が、BigQuery の文書にある分割の式の形のどれかなら、分割に使う列の名前。そうでなければ「なし」。 -/
def partitionColumn (text : String) : Option String := (partitionBy? text).map (·.1)

/-- 意味: 分割の式として読めない文字列を断る理由。取り込みの時刻の疑似列が書かれていれば、クエリから作るテーブルには使えないことを述べる。 -/
def partitionProblem (text : String) : String :=
  if ((clauseWords false [] text.toList).getD []).any fun w => GoogleSql.isIngestionColumn (w.replace "`" "") then
    "bigquery.partitionBy " ++ GoogleSql.ingestedForms.rule
  else "bigquery.partitionBy is none of the partition expressions that the documentation of BigQuery lists for a table made from a query: " ++ GoogleSql.partitionTexts

/-- 意味: テーブルを作る文に書かれる句のうち、決まった形で読めないもの。 -/
def clauseProblems (t : Json) : List (String × String) :=
  (((bigqueryOf t).getStr? "partitionBy").toList.filter fun s => s != "" && (partitionColumn s).isNone).map
    (fun s => (partitionProblem s, Json.quote s)) ++
  clusterProblems "bigquery.clusterBy" (textsOf (bigqueryOf t) "clusterBy")

/-- 意味: テーブルを作る文の、`partition by` と `cluster by` が挙げる列。論理ビューでは空（どちらかが書かれたビューは断る。`materializedProblems`）。 -/
def layoutOf (t : Json) : List LayoutColumn :=
  if kindOf t = .view then []
  else (((bigqueryOf t).getStr? "partitionBy").bind fun s => (partitionBy? s).map fun p => (⟨p.1, partitionTypes s, some p.2.isSome⟩ : LayoutColumn)).toList ++
    clusterColumns (textsOf (bigqueryOf t) "clusterBy")

/-- 意味: テーブルを作る文の `OPTIONS` に書かれる設定の、名前と値の文字列。ツールの書く順。受け付けない値のもの（`optionProblems` などが断る）は除く。
分割の期限と、絞り込みの必須化は、分割の式があるときだけ送られる。 -/
def writtenOptions (t : Json) : List (String × String) :=
  (if partitioned t then
    (match (bigqueryOf t).get? "partitionExpirationDays" with | some (.num d) => if positiveText d then [("partition_expiration_days", d)] else [] | _ => []) ++
      (if ((bigqueryOf t).get? "requirePartitionFilter").bind Json.bool? == some true then [("require_partition_filter", "true")] else []) else []) ++
  (((bigqueryOf t).get? "additionalOptions").getD (.obj [])).fields.filterMap fun kv =>
    match kv.2.str? with
    | some v => if (optionKinds.lookup kv.1).isSome && optionFits kv.1 v then some (kv.1, v) else none
    | none => none

/-- 意味: テーブルを作る文の、分割とクラスタ化の句。設定に書かれたままの文字列で書く。断られるもの（`clauseProblems` など）は除く。論理ビューでは空（どちらかが書かれたビューは断る。`materializedProblems`）。 -/
def clausesOf (t : Json) : String :=
  if kindOf t = .view then ""
  else storedAs ((((bigqueryOf t).getStr? "partitionBy").filter fun s => (partitionColumn s).isSome).map ("partition by " ++ ·))
    ((textsOf (bigqueryOf t) "clusterBy").filter fun s => (clauseColumns s).isSome)

/-- 意味: テーブルを読むクエリに、パーティションの列での絞り込みが必須であること。 -/
def requiresFilter (t : Json) : Bool :=
  (premisesIn (bigqueryFields (partitioned t)) "" (bigqueryOf t)).any (·.1 == "requirePartitionFilter") ||
  (premisesIn (optionFields false) "" (((bigqueryOf t).get? "additionalOptions").getD (.obj []))).any (·.1 == "require_partition_filter")

/-- 意味: テーブルを作る文に書かれる分割の期限の日数。`partitionExpirationDays` は、分割の式があるときだけ送られる。書かれていなければ空。 -/
def expirationDays (t : Json) : List Json :=
  let options := ((bigqueryOf t).get? "additionalOptions").getD (.obj [])
  ((bigqueryOf t).fields.filter fun kv => kv.1 == "partitionExpirationDays" && partitioned t).map (·.2) ++
    (options.fields.filter (·.1 == "partition_expiration_days")).map (·.2)

/-- 意味: 分割と合わない設定についての報告。`partitionBy` の無いテーブルの `additionalOptions` に、絞り込みの必須化（`require_partition_filter`）が真と書かれていることと、日付か時刻で分割しない
テーブルに、分割の期限が書かれていること。ツールは設定をそのまま文に書き、BigQuery は、テーブルを作るその文を拒む（どちらも 2026-12-26 に観察した）。論理ビューの設定は `materializedProblems` と `viewOptionFields` が断る。 -/
def unpartitionedOptions (t : Json) : List (String × String) :=
  (match partitioned t, ((bigqueryOf t).get? "additionalOptions").bind (·.getStr? "require_partition_filter") with
  | false, some v => if v.toLower == "true" then
      [("bigquery.additionalOptions.require_partition_filter for a table without bigquery.partitionBy: BigQuery refuses the statement that creates the table", v)] else []
  | _, _ => []) ++
  if kindOf t = .view ∨ (((bigqueryOf t).getStr? "partitionBy").bind partitionBy?).any (·.2.isSome) then [] else
    (expirationDays t).map fun v => ("a partition expiration (bigquery.partitionExpirationDays, or partition_expiration_days of bigquery.additionalOptions) for a table that bigquery.partitionBy does not partition by a date or a time: BigQuery refuses the statement that creates the table", v.render)

/-- The `MERGE` of the tool compares the keys only; unlike dbt it adds no condition on the partitions.
On a table that requires a filter the author has to give one. With `INSERT_OVERWRITE` the condition is `<partitionBy> IN UNNEST(…)`. BigQuery was seen to refuse it for `DATETIME_TRUNC`
(by day on 2026-12-26, by hour, month and year on 2026-12-27) and for `RANGE_BUCKET` (2026-12-27), one statement each. The other forms of `partitionBy` stay with the premise (`filterPremise`).

意味: 絞り込みが必須の増分テーブルを、パーティションの条件を書かずに `MERGE` で更新する宣言と、`DATETIME_TRUNC` か `RANGE_BUCKET` で分割したテーブルを、ほかの条件を書かずに
`INSERT_OVERWRITE` で更新する宣言についての報告。BigQuery は、ツールの文を、絞り込みの無い文として拒むので、既存のテーブルの更新は失敗する。 -/
def filterProblems (t : Json) : List (String × String) :=
  if kindOf t = .incremental then
    match statementOf t with
    | .dataform { method := .merge keys, partitionFilter := none, predicates, .. } =>
      if requiresFilter t && predicates.all blankText then
        [("a partition filter is required, and the MERGE of the tool has none: set bigquery.updatePartitionFilter or bigquery.incrementalPredicates",
          ", ".intercalate keys)]
      else []
    | .dataform { method := .overwrite text, partitionFilter := none, predicates, .. } =>
      if requiresFilter t && predicates.all blankText &&
          ["datetime_trunc", "range_bucket"].contains ((((clauseWords false [] text.toList).getD []).headD "").toLower) then
        [("a partition filter is required, and BigQuery was seen to refuse the MERGE of the tool for INSERT_OVERWRITE with a partition by DATETIME_TRUNC or RANGE_BUCKET, because its condition on the partitioning column is no partition filter: "
            ++ "set bigquery.updatePartitionFilter (the column comes first, because the tool writes the table before this text, as in: d >= DATETIME '2026-01-01') or bigquery.incrementalPredicates (as in: DATE(d) >= DATE '2026-01-01'), or leave the required filter out. Such a condition narrows the rows that are deleted, not those that are inserted: it has to hold for every row of the partitions the query gives, otherwise old rows stay beside the new ones",
          text ++ " IN UNNEST(dataform_partitions_for_replacement)")]
      else []
    | _ => []
  else []

/-- 意味: 一つのジョブか、一つのテーブルに付けられる名札の数の上限（BigQuery）。 -/
def jobLabelLimit : Nat := 64

/-- 意味: アクションのテーブルと列の説明のうち、BigQuery が許す長さを超えるもの。ツールは、作成の後に API で付け、付けられなければアクションは失敗になる。 -/
def descriptionProblems (a : Json) : List (String × String) :=
  let d := (a.get? "actionDescriptor").getD (.obj [])
  let long (column : Bool) (loc limit : String) (e : Json) := ((e.getStr? "description").toList.filter (GoogleSql.descriptionTooLong column)).map fun s =>
    ("a description longer than the " ++ limit ++ " characters BigQuery allows: " ++ loc, toString s.length)
  long false "actionDescriptor.description" "16,384" d ++
    (((d.get? "columns").bind Json.items?).getD []).flatMap (long true "actionDescriptor.columns" "1,024")

/-- 意味: アクションのジョブに付く名札が上限を超えることと、`bigqueryLabels` のうち、キーか値が BigQuery の許さないもの（`labelText`）。ツールは、`jobLabels` が
空なら `bigqueryLabels` をどのジョブにも付け、テーブルには API でいつも付ける。どちらかが失敗すれば、アクションは失敗になる。上限を超えるアクションが
あれば実行を始めない。`jobLabels` の文字は、ツールがコンパイルのときに調べる。 -/
def labelProblems (a : Json) : List (String × String) :=
  descriptionProblems a ++
  let labels (key : String) := (((a.get? "actionDescriptor").bind (·.get? key)).getD (.obj [])).fields
  (if (labels "bigqueryLabels").length ≤ jobLabelLimit then []
  else [("more labels on a table, or on a job, than the 64 BigQuery allows (actionDescriptor.bigqueryLabels)", toString (labels "bigqueryLabels").length)]) ++
  (if (labels "jobLabels").length ≤ jobLabelLimit then []
  else [("more labels on a job than the 64 BigQuery allows (actionDescriptor.jobLabels)", toString (labels "jobLabels").length)]) ++
  ((labels "bigqueryLabels").filter fun kv => !(GoogleSql.labelText true kv.1 && kv.2.str?.any (GoogleSql.labelText false))).map fun kv =>
    ("a label (bigquery.labels) that BigQuery does not allow, so that the action fails: " ++ GoogleSql.labelRule ++ ": " ++ kv.1, kv.2.render)

/-- 意味: 意味の分かっている `onSchemaChange` の値。 -/
def schemaPolicies : List String := ["IGNORE", "FAIL", "EXTEND", "SYNCHRONIZE"]

/-- 意味: 知らない `onSchemaChange` の値についての報告。 -/
def policyProblems (t : Json) : List (String × String) :=
  ((t.getStr? "onSchemaChange").toList.filter fun s => !schemaPolicies.contains s).map (("unknown value of onSchemaChange", Json.quote ·))

/-- The tool writes the clauses and the options of `bigquery` into the creating statement of every kind of action (`createOrReplace`), and the compiler lets
`publish(…, {type: "view"}).bigquery({partitionBy: …})` pass.

意味: ビューとマテリアライズドビューに書かれた設定のうち、その種別には無い句かオプションとして送られ、文を失敗させるもの。論理ビューでは `partitionBy` と `clusterBy`、マテリアライズドビューでは、分割の
あるときの `requirePartitionFilter` と `partitionExpirationDays`。

例: `partitionBy: "d"` と書かれた論理ビューでは、`partitionBy` の 1 つ。 -/
def materializedProblems (t : Json) : List (String × String) :=
  if kindOf t = .view then
    (((bigqueryOf t).getStr? "partitionBy").toList.filter (· ≠ "")).map (fun s => Never.viewPartition.on (Json.quote s)) ++
      if (textsOf (bigqueryOf t) "clusterBy").isEmpty then [] else [Never.viewCluster.on (", ".intercalate (textsOf (bigqueryOf t) "clusterBy"))]
  else if kindOf t = .materializedView ∧ partitioned t then
    (if ((bigqueryOf t).get? "requirePartitionFilter").bind Json.bool? = some true then [Never.materializedFilter.on "true"] else []) ++
      match (bigqueryOf t).get? "partitionExpirationDays" with
      | none | some .null | some (.num "0") => []
      | some v => [Never.materializedExpiration.on v.render]
  else []

/-- 意味: 増分テーブルの宣言のうち、ツールが更新の文にそのまま書き入れる文字列。書かれた設定の名前と組にして並べる。
`where` と `updatePartitionFilter` には、ツールが直後に書く改行を付ける。 -/
def writtenTexts (t : Json) : List (String × String) :=
  if kindOf t = .incremental then
    (match DeclaredKey.ofJson (t.get? "uniqueKey") with
      | .text s => [("uniqueKey", s)]
      | .columns names => names.map ("uniqueKey", ·)
      | _ => []) ++
    (nonempty t "where").toList.map (fun s => ("where", s ++ "\n")) ++
    (nonempty (bigqueryOf t) "updatePartitionFilter").toList.map (fun s => ("bigquery.updatePartitionFilter", s ++ "\n")) ++
    ((textsOf (bigqueryOf t) "incrementalPredicates").filter (!blankText ·)).map ("bigquery.incrementalPredicates", ·)
  else []

/-- The tool writes `partitionExpirationDays` and `requirePartitionFilter` into `OPTIONS`, and the entries of `additionalOptions` behind them. BigQuery refuses an option that stands there twice
(observed 2026-12-26 for a description).

意味: 分割のあるテーブルで、テーブルを作る文の `OPTIONS` に 2 度書かれる設定。 -/
def doubledOptions (t : Json) : List (String × String) :=
  if !partitioned t || kindOf t = .view then [] else
    let options := ((bigqueryOf t).get? "additionalOptions").getD (.obj [])
    [("partitionExpirationDays", "partition_expiration_days"), ("requirePartitionFilter", "require_partition_filter")].filterMap fun (a, b) =>
      if ((bigqueryOf t).get? a).any (fun | .null | .bool false | .num "0" => false | _ => true) && (options.get? b).isSome then
        some ("an option that stands twice in the statement creating the table, which BigQuery refuses: bigquery." ++ a ++ " and bigquery.additionalOptions." ++ b, b) else none

/-- 意味: テーブルを作る文の `OPTIONS` に書かれる `partitionExpirationDays` と `requirePartitionFilter` のうち、数でないものと、負の数と、真偽値でないもの。`partitionBy` に書かれた整数の
範囲のうち、BigQuery がどの実行でも受け付けないもの（`rangeProblem`）。 -/
def plainProblems (t : Json) : List (String × String) :=
  (((bigqueryOf t).getStr? "partitionBy").toList.filterMap fun s => (rangeWritten? s).bind fun (a, b, i) => (rangeTextProblem a b i).map fun why =>
    ("bigquery.partitionBy with a range that BigQuery refuses (" ++ why ++ ")", Json.quote s)) ++
  (bigqueryOf t).fields.filterMap fun kv =>
    match kv.1, kv.2 with
    | "partitionExpirationDays", .num d => if d.startsWith "-" && partitioned t then some ("bigquery.partitionExpirationDays is negative: BigQuery refuses the statement that creates the table", d) else none
    | "requirePartitionFilter", .bool _ => none
    | "partitionExpirationDays", v => some ("bigquery.partitionExpirationDays is not a number", v.render)
    | "requirePartitionFilter", v => some ("bigquery.requirePartitionFilter is neither true nor false", v.render)
    | _, _ => none

/-- 意味: 列の記述（`actionDescriptor.columns`）の一覧。 -/
def describedColumns (t : Json) : List Json := (((t.get? "actionDescriptor").bind (·.get? "columns")).bind Json.items?).getD []

/-- 意味: マテリアライズドビューの、列の記述（説明、ポリシータグなど）。ツールは、ビューを作った後に、挙げられたどの列にも説明（書かれていなければ空の説明）を付けたスキーマを送り、BigQuery はそれを断る。 -/
def describedProblems (t : Json) : List (String × String) :=
  if kindOf t = .materializedView ∧ describedColumns t ≠ [] then [Never.materializedColumns.on (toString (describedColumns t).length ++ " columns")] else []

/-- 意味: テーブルに書かれた値から、ツールの送る文かジョブが、宣言と違うことをするか、失敗すると分かるものと、意味の分からない値。 -/
def valueProblems (t : Json) : List (String × String) := clauseProblems t ++ unpartitionedOptions t ++ filterProblems t ++ labelProblems t ++ policyProblems t ++
  (materializedProblems t ++ (doubledOptions t ++ plainProblems t ++ describedProblems t ++ (oddTexts t aroundKeys ++ oddTexts (bigqueryOf t) ["incrementalPredicates"])) ++ placedProblems (writtenTexts t))

/-- 題名: 断られないマテリアライズドビューには、列の記述が無い

変数:
* `t` — `tables` の要素。例: `materialized` が真の要素 -/
theorem columns_fit {t : Json} (h : valueProblems t = []) (hk : kindOf t = .materializedView) : describedColumns t = [] := by
  have h1 : describedProblems t = [] := by
    simp only [valueProblems, List.append_eq_nil_iff] at h
    exact h.2.1.2.1.2
  unfold describedProblems at h1
  split at h1
  · cases h1
  · rename_i e
    exact Classical.byContradiction fun hn => e ⟨hk, hn⟩

/-- 題名: 断られない論理ビューには、`partitionBy` も `clusterBy` も無く、断られないマテリアライズドビューには、分割の期限も、絞り込みの必須化も無い

CREATE VIEW には分割の句が無く、マテリアライズドビューには、これらのオプションが無い。書かれたまま送られれば、作成の文は、どの実行でも失敗する。

変数:
* `t` — `tables` の要素。例: `type` が `view` の要素 -/
theorem layout_fits {t : Json} (h : valueProblems t = []) :
    (kindOf t = .view → (∀ s, (bigqueryOf t).getStr? "partitionBy" = some s → s = "") ∧ textsOf (bigqueryOf t) "clusterBy" = []) ∧
    (kindOf t = .materializedView → partitioned t = true → ((bigqueryOf t).get? "requirePartitionFilter").bind Json.bool? ≠ some true ∧
      ∀ v, (bigqueryOf t).get? "partitionExpirationDays" = some v → v = .null ∨ v = .num "0") := by
  have h1 : materializedProblems t = [] := by
    simp only [valueProblems, List.append_eq_nil_iff] at h
    exact h.2.1.1
  unfold materializedProblems at h1
  refine ⟨fun hk => ?_, fun hk hp => ?_⟩
  · rw [ite_eq_left hk, List.append_eq_nil_iff] at h1
    refine ⟨fun s hs => ?_, ?_⟩
    · have := h1.1
      rw [hs] at this
      simpa using this
    · have := h1.2
      split at this
      · rename_i e; exact List.isEmpty_iff.1 e
      · cases this
  · rw [ite_eq_right (by rw [hk]; decide), ite_eq_left ⟨hk, hp⟩, List.append_eq_nil_iff] at h1
    refine ⟨fun e => (by
      have := h1.1
      rw [ite_eq_left e] at this
      exact absurd this (List.cons_ne_nil _ _)), fun v hv => ?_⟩
    have := h1.2
    rw [hv] at this
    split at this <;> simp_all

/-- Both options permit rows older than the base tables. That every run makes the view anew bounds nothing: the documentation does not say
that a reader sees no content from before the creation.

意味: マテリアライズドビューが、どの時点の行を返してよいと宣言されているか。 -/
def servesOf (t : Json) : Freshness :=
  let on (key : String) := (((bigqueryOf t).get? "additionalOptions").bind (·.getStr? key)).any (·.toLower != "false")
  if kindOf t = .materializedView ∧ (on "max_staleness" ∨ on "allow_non_incremental_definition") then
    if partitioned t then .olderByPartition else .older
  else .current

/-- 意味: 名前の部分に、そのままつなげない文字列を持つアクションについての報告。依存先が BigQuery のメタデータのビュー（`Schema.metadataNameOk`）なら、部分の中の
`.` を受け付ける。例: `schema` が `raw.INFORMATION_SCHEMA` の宣言。 -/
def namePartProblems (a : Json) : List (String × String) :=
  let own := (a.get? "target").map (badParts partOk) |>.getD []
  let deps := (((a.get? "dependencyTargets").bind Json.items?).getD []).flatMap fun t =>
    let bad := badParts readPartOk t
    if bad.isEmpty || (targetName t).any Flowtract.Schema.metadataNameOk then [] else bad
  (own ++ deps).map fun p => ("name part that cannot be joined with dots and put between backquotes as it is", Json.quote p)

/-- 題名: Dataform のアクションの名前に報告が無ければ、ツールが逆引用符で囲んで文に書いた名前は、読み取った名前そのものを表す

変数:
* `a` — アクション
* `t` — その `target`
* `d`、`s`、`n` — `target` に書かれたデータベース、スキーマ、テーブルの名前 -/
theorem target_denotes {a t : Json} {d s n : String} (h : namePartProblems a = []) (ht : a.get? "target" = some t)
    (hd : t.getStr? "database" = some d) (hs : t.getStr? "schema" = some s) (hn : t.getStr? "name" = some n) :
    (partOk d = true ∧ partOk s = true ∧ partOk n = true) ∧ nameOf a = qualified d s n ∧
      (GoogleSql.Lex.lex (backquoted (nameOf a)).toList).map (·.denotes?) = [some (nameOf a)] := by
  have h1 : badParts partOk t = [] := by
    have := (List.append_eq_nil_iff.1 (List.map_eq_nil_iff.1 h)).1
    simpa [ht] using this
  simp only [badParts, List.filterMap_cons, List.filterMap_nil, hd, hs, hn, Option.toList, List.append_eq_nil_iff, List.filter_eq_nil_iff,
    List.mem_cons, List.not_mem_nil, or_false, Bool.not_eq_true', Bool.not_eq_false, forall_eq_or_imp, forall_eq] at h1
  obtain ⟨⟨pd, ps⟩, pn⟩ := h1
  have e : nameOf a = qualified d s n := by simp [nameOf, ht, targetName, hd, hs, hn]
  exact ⟨⟨pd, ps, pn⟩, e, by rw [e]; exact quoted_denotes (qualified_chars pd ps (by simp [readPartOk, pn]))⟩

/-- 意味: テーブルを作る文が設定する期限で、どの行が消えうるか。日数が 2 か所に書かれているか、分割の式か日数が読めなければ、どの行も消えうる。 -/
def expiryOf (t : Json) : Schema.Expiry :=
  match expirationDays t with
  | [] => .never
  | [.num d] | [.str d] => .ofDays ((((bigqueryOf t).getStr? "partitionBy").bind partitionBy?).bind fun p => p.2.map (p.1, ·)) (some d)
  | _ => .anyRow

/-- 意味: 文字の並び `w` が、もう一方の並びの中に、続けて現れること。 -/
def containsChars (w : List Char) : List Char → Bool
  | [] => w.isEmpty
  | c :: s => w.isPrefixOf (c :: s) || containsChars w s

/-- What is said where a disabled table has a partition expiration, and what to do. -/
def restingExpiryText : String :=
  "a partition expiration on a disabled table: a run does not write the table, but an earlier run may have set the expiration, which then still deletes rows, and nothing compares it with the declared schema. Enable the table, or remove the action, list the table in declarations and state the expiration in its declared schema (expires)"

/-- 意味: 無効なテーブルに書かれた、分割の期限の設定。設定の値と、クエリの前後に送る SQL のうち `partition_expiration` を含むもの。以前の実行が期限を設定していれば、無効にした後も、
行は消え続ける。SQL は解析せず、文字の並びだけを見る。オプションの名前は文にそのまま書かれるので、直接に設定する文は、どれも含まれる。文を文字列から組み立てて送るもの
（`EXECUTE IMMEDIATE`）は、含まれないことがある。注釈の中にだけある言葉でも含まれ、そのテーブルは断られる（安全側）。無効でなければ空。

例: `postOps` に `ALTER TABLE … SET OPTIONS (partition_expiration_days = 30)` を書いた無効なテーブルでは、その文。 -/
def restingExpiry (t : Json) : List (String × String) :=
  if (t.get? "disabled").bind Json.bool? = some true then
    ((expirationDays t).map Json.render ++ (["preOps", "postOps", "incrementalPreOps", "incrementalPostOps"].flatMap (textsOf t)).filter fun s =>
      containsChars "partition_expiration".toList (s.toList.map Char.toLower)).map (restingExpiryText, ·)
  else []

example : (restingExpiry (.obj [("disabled", .bool true), ("postOps", .arr [.str "ALTER TABLE t SET OPTIONS (Partition_Expiration_Days = 30)", .str "SELECT 1"])])).length = 1 ∧
    restingExpiry (.obj [("postOps", .arr [.str "ALTER TABLE t SET OPTIONS (partition_expiration_days = 30)"])]) = [] := by decide +kernel

/-- The node read from one entry of `tables`.

意味: `tables` の要素一つから読み取ったノード。名前は `target` から、種別は `type` と `enumType`
から、依存先は `dependencyTargets` から、作成のクエリは `query` そのもの。増分テーブルなら更新の
宣言を持つ。対応している種別のテーブルでは、前後に送る SQL を持ち、テーブルのキーと、その中の
オブジェクトのキーを表に照らして、対応範囲の外にある理由を挙げる（それ以外の種別は、種別そのものが
理由になる）。 -/
def tableNode (t : Json) : RawNode :=
  let kind := kindOf t
  { name := nameOf t, kind := kind, aliases := [], declaredDeps := depsOf t
    compiledSql := t.getStr? "query"
    incremental := if kind = .incremental then some (incrementalOf t) else none
    relation := backquoted (nameOf t)
    runs := if supportedNodeKind kind then runsOf t else {}
    expires := if kind = .view then .never else expiryOf t
    layout := layoutOf t
    clauses := clausesOf t
    options := if kindOf t = .view then [] else writtenOptions t
    filterOn := if requiresFilter t then ((bigqueryOf t).getStr? "partitionBy").bind partitionColumn else none
    rounds := (((bigqueryOf t).get? "additionalOptions").bind (·.get? "default_rounding_mode")).isSome
    serves := servesOf t
    declaredUnsupported :=
      if supportedNodeKind kind then
        classify (fieldsFor kind) "" t ++ nestedUnsupported t ++ (openTexts (runsOf t) ++ idleTexts (runsOf t)) ++ (namePartProblems t ++ (valueProblems t ++ restingExpiry t))
      else [] }

/-- 意味: 操作（`operations` の要素）から読み取ったノード。種別は「操作」で、SQL は一つのジョブとして
送る順に持つ。コンパイル済みの SQL は、その文字列を `;` と改行でつないだもので、1 つのクエリではない。`hasOutput` が真なら、対象のテーブルを作ると
宣言されているので、その名前を持つ。本当に作るかどうかは、SQL を解析するまで分からない（`Flowtract.Translate.operationStep`）。 -/
def operationNode (a : Json) : RawNode :=
  let texts := (sent (textsOf a "queries")).map (Piece.sql .operation)
  let runs := Runs.always (if texts.isEmpty then [] else [texts])
  { name := nameOf a, kind := .operation, aliases := [], declaredDeps := depsOf a
    compiledSql := some (";\n".intercalate (sent (textsOf a "queries")))
    relation := if (a.get? "hasOutput").bind Json.bool? = some true then backquoted (nameOf a) else ""
    runs := runs
    declaredUnsupported :=
      classify operationFields "" a ++ nestedUnsupported a ++ (openTexts runs ++ idleTexts runs) ++ namePartProblems a ++ labelProblems a ++ oddTexts a ["queries"] }

/-- 題名: Dataform のテーブルと、出力を宣言した操作について、送る文にテーブルの名前として書く文字列は、読み取った名前を逆引用符で囲んだものである

変数:
* `t` — `tables` の要素
* `a` — `operations` の要素 -/
theorem relation_written (t a : Json) : (tableNode t).relation = backquoted (nameOf t) ∧
    ((a.get? "hasOutput").bind Json.bool? = some true → (operationNode a).relation = backquoted (nameOf a)) :=
  ⟨rfl, fun h => ite_eq_left h⟩

/-- 意味: アサーション（`assertions` の要素）から読み取ったノード。名前と依存先だけを持ち、種別は
「その他（assertion）」。 -/
def assertionNode (a : Json) : RawNode :=
  { name := nameOf a, kind := .other "assertion", aliases := [], declaredDeps := depsOf a
    compiledSql := none }

/-- The sections of actions that are not tables, operations or assertions and that can own a table
or object other actions name, with the kind their nodes get.

意味: テーブル・操作・アサーションのほかに、ほかのアクションが名前で指せるものを持つ節と、そのノードの
種別の名前。どれも対応していない種別で、それを読むテーブルだけが対応範囲の外になる。 -/
def otherSections : List (String × String) :=
  [("notebooks", "notebook"), ("dataPreparations", "data preparation"), ("propertyGraphs", "property graph")]

/-- 意味: ノートブック・データ準備・プロパティグラフの要素から読み取ったノード。データ準備は複数の
テーブルを作りうるので、`target` と `targets` の名前ごとに一つ。 -/
def otherNodes (kind : String) (a : Json) : List RawNode :=
  (((a.get? "target").toList ++ ((a.get? "targets").bind Json.items?).getD []).filterMap targetName).eraseDups.map
    fun name => { name, kind := .other kind, aliases := [], declaredDeps := depsOf a, compiledSql := none }

/-- 意味: 文書の、名前 `k` の配列の要素（無ければ空）。 -/
def entries (j : Json) (k : String) : List Json := ((j.get? k).bind Json.items?).getD []

/-- 意味: テーブルを作らない依存先の名前の一覧。アサーションと単体テスト（コンパイル結果に含める設定の
とき、テストされるアクションの依存先に書かれる）。 -/
def orderingNames (j : Json) : List String := (entries j "assertions" ++ entries j "tests").map nameOf

/-- An ordinary run runs no unit test and waits for none; a disabled assertion has nothing to run and
counts as a success.

意味: 失敗すると、依存するアクションが実行されないアサーションの名前の一覧。無効にされたアサーションと単体テストは、
ふつうの実行で動かず、何も止めないので、含まない。 -/
def stoppingNames (j : Json) : List String :=
  ((entries j "assertions").filter fun a => !((a.get? "disabled").getD .null).same (.bool true)).map nameOf

/-- 意味: 宣言（ソース）一つについての、対応範囲の外にある理由。 -/
def declarationProblems (d : Json) : List (String × String) :=
  (classify declarationFields "" d ++ nestedUnsupported d).map fun f => ("declaration " ++ nameOf d ++ ": " ++ f.1, f.2)

/-- 意味: 依存先 `ds` にある宣言についての、対応範囲の外にある理由。宣言の欠陥は、それに依存するノードの
理由になる。 -/
def sourceProblems (j : Json) (ds : List String) : List (String × String) :=
  ((entries j "declarations").filter fun d => ds.contains (nameOf d)).flatMap declarationProblems

/-! ## Disabled operations

The tool sends nothing for a disabled action and counts it as a success. What depends on it still waits
for what the disabled action depends on. A disabled operation without an output is therefore
no node; its dependencies are handed to the actions that depend on it. A disabled table is an external input
(`isResting`). A disabled view or operation with an output stays a node with its reason: the object may be a view, whose
rows depend on tables the run writes. -/

/-- Its own SQL and job labels are not looked at: neither is sent.

意味: 操作 `a` が、無効にされ、テーブルを作るとは宣言されておらず、キーと名前について、ほかに対応範囲の外にある理由を持たないこと。
送られない SQL とジョブの名札は、調べない。

例: `disabled: true` だけを書いた `op_purge` は真。`hasOutput: true` もあれば偽。 -/
def disabledStep (a : Json) : Bool :=
  (a.get? "disabled").bind Json.bool? == some true && (a.get? "hasOutput").bind Json.bool? != some true &&
    (classify operationFields "" a ++ nestedUnsupported a ++ namePartProblems a).all (·.1 == "disabled")

/-- 意味: 文書のすべてのアクションと宣言の名前の一覧。同じ名前が 2 度あれば、2 度現れる。 -/
def allNames (j : Json) : List String :=
  (entries j "tables" ++ entries j "operations" ++ entries j "assertions" ++ entries j "declarations" ++ entries j "tests").map nameOf ++
    otherSections.flatMap fun s => (entries j s.1).flatMap fun a => (otherNodes s.2 a).map (·.name)

/-- The name has to be unique, so that no other action is lost with it.

意味: 操作 `a` を、ノードにせずに、その依存先だけを引き継ぐこと。何も送らない無効な操作で、その名前が文書に
一度だけ現れるときに限る。 -/
def isStep (j a : Json) : Bool := disabledStep a && (allNames j).count (nameOf a) == 1

/-- 意味: 依存先を引き継ぐ無効な操作の、名前と依存先の一覧。 -/
def steps (j : Json) : List (String × List String) :=
  ((entries j "operations").filter (isStep j)).map fun a => (nameOf a, depsOf a)

/-- 意味: 名前の一覧 `ds` にある無効な操作を、一度だけ、その依存先に置き換えたもの。 -/
def passRound (ss : List (String × List String)) (ds : List String) : List String :=
  (ds.flatMap fun d => (ss.lookup d).getD [d]).eraseDups

/-- 意味: 名前の一覧にある無効な操作を、無くなるまで、多くて `n` 回、その依存先に置き換えたもの。無効な操作が
無ければ、書かれたままである。循環していれば操作の名前が残り、どのノードの名前でもないので、受け付けられない。

例: `op_purge` が `raw.events` に依存する無効な操作なら、`[op_purge, raw.orders]` は `[raw.events, raw.orders]`。 -/
def passOn (ss : List (String × List String)) : Nat → List String → List String
  | 0, ds => ds
  | n + 1, ds => if ds.any fun d => (ss.lookup d).isSome then passOn ss n (passRound ss ds) else ds

/-- 意味: アクションの依存先の名前の一覧。`dependencyTargets` に書かれた無効な操作は、その依存先に置き換える。 -/
def readDeps (j a : Json) : List String := passOn (steps j) (steps j).length (depsOf a)

/-- A disabled table whose other settings are all known: one that lets rows disappear, or a key no rule knows, keeps the refusal, because
the table may have been made with it.

意味: `tables` の要素が、無効にされたテーブルか増分テーブルで、キーと名前について、ほかに対応範囲の外にある理由を持たず、分割の期限の設定も無いこと（`restingExpiry`）。ビュー、
マテリアライズドビュー、実行時にコンパイルされるテーブルは含まない。

例: `disabled: true` だけを書いたテーブルは真。同じことを書いたビューは偽。 -/
def restingTable (t : Json) : Bool :=
  (t.get? "disabled").bind Json.bool? == some true && (kindOf t == .table || kindOf t == .incremental) &&
    (classify (fieldsFor (kindOf t)) "" t ++ nestedUnsupported t ++ namePartProblems t).all (·.1 == "disabled") && (restingExpiry t).isEmpty

/-- 意味: テーブル `t` を、ノードではなく、実行の前からある行のまま読まれる入力テーブルとすること。無効なテーブル（`restingTable`）で、その名前が
文書に一度だけ現れるときに限る。 -/
def isResting (j t : Json) : Bool := restingTable t && (allNames j).count (nameOf t) == 1

/-- 意味: 入力テーブルとして読む、無効なテーブルの名前の一覧。 -/
def restingNames (j : Json) : List String := ((entries j "tables").filter (isResting j)).map nameOf

/-- What has to be confirmed about a disabled table. It is listed for each one.

意味: 無効なテーブルを入力テーブルとして読むときに、外で確認する事実の警告。 -/
def restingWarning (name : String) : Warning :=
  { code := "disabled_table_is_input", subject := name, node := name
    confirm := "This table is declared disabled, so a run does not write it, and what reads it reads the rows that are there. It is an input table: what a requirement needs of its rows is stated as an assumption. To be confirmed outside Flowtract: the object exists, it is a table and not a view, and it has the declared schema. Its rows may change between two statements of a run; what is assumed of them has to hold whenever a statement reads them. The processing that makes its rows is no part of what is verified: its query in the compile result is not used and says nothing about them. If the table has a partition expiration (from an earlier run, a statement of another action, such as an operation or the postOps of another table, a default of its dataset, or a change by hand), rows go on being deleted by age: state it in the declared schema (expires)." }

/-- What an action waits for once the disabled operations are passed through.

意味: 書かれた依存先 `ds` から、無効な操作 `ss` を通って届く名前。書かれた依存先はどれも届き、届いた無効な操作の
依存先も届く。 -/
inductive Handed (ss : List (String × List String)) (ds : List String) : String → Prop where
  | own {x : String} (h : x ∈ ds) : Handed ss ds x
  | through {s x : String} {more : List String} (hs : Handed ss ds s) (hl : ss.lookup s = some more) (hx : x ∈ more) :
      Handed ss ds x

/-- 題名: 無効な操作に依存しないアクションの依存先は、書かれたままである

変数:
* `ss` — 無効な操作の名前と依存先の一覧。例: `op_purge` と `[raw.events]`
* `n` — 置き換えの回数の上限。例: 無効な操作の数
* `ds` — 書かれた依存先の一覧。例: `[raw.orders]` -/
theorem passOn_none (ss : List (String × List String)) (n : Nat) (ds : List String)
    (h : ∀ d ∈ ds, ss.lookup d = none) : passOn ss n ds = ds := by
  cases n with
  | zero => rfl
  | succ n =>
    have h' : (ds.any fun d => (ss.lookup d).isSome) = false := by
      rw [List.any_eq_false]
      intro d hd
      simp [h d hd]
    simp [passOn, h']

private theorem handed_round_back {ss : List (String × List String)} {ds : List String} {x : String}
    (h : Handed ss (passRound ss ds) x) : Handed ss ds x := by
  induction h with
  | @own x h =>
    obtain ⟨d, hd, hx⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 h)
    cases hl : ss.lookup d with
    | none =>
      have hxd : x = d := by simpa [hl] using hx
      rw [hxd]
      exact .own hd
    | some more => exact .through (.own hd) hl (by simpa [hl] using hx)
  | through _ hl hx ih => exact .through ih hl hx

private theorem handed_round {ss : List (String × List String)} {ds : List String} {x : String}
    (h : Handed ss ds x) : Handed ss (passRound ss ds) x ∨ (x ∈ ds ∧ ∃ more, ss.lookup x = some more) := by
  induction h with
  | @own x h =>
    cases hl : ss.lookup x with
    | none => exact .inl (.own (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨x, h, by simp [hl]⟩)))
    | some more => exact .inr ⟨h, more, rfl⟩
  | @through s x more _ hl hx ih =>
    rcases ih with ih | ⟨hs, -⟩
    · exact .inl (.through ih hl hx)
    · exact .inl (.own (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, by simpa [hl] using hx⟩)))

private theorem handed_own {ss : List (String × List String)} {ds : List String} {x : String}
    (h : ∀ d ∈ ds, ss.lookup d = none) (hx : Handed ss ds x) : x ∈ ds := by
  induction hx with
  | own h => exact h
  | through _ hl _ ih => rw [h _ ih] at hl; cases hl

/-- 題名: 無効な操作が残らなければ、置き換えた依存先は、書かれた依存先から無効な操作を通って届く名前のうち、無効な操作でないもののすべてである

変数:
* `ss` — 無効な操作の名前と依存先の一覧。例: `op_purge` と `[raw.events]`
* `n` — 置き換えの回数の上限。例: 無効な操作の数
* `ds` — 書かれた依存先の一覧。例: `[op_purge]`
* `x` — 名前。例: `raw.events` -/
theorem passOn_exact (ss : List (String × List String)) (n : Nat) (ds : List String)
    (h : ∀ d ∈ passOn ss n ds, ss.lookup d = none) (x : String) :
    x ∈ passOn ss n ds ↔ Handed ss ds x ∧ ss.lookup x = none := by
  induction n generalizing ds with
  | zero => exact ⟨fun hx => ⟨.own hx, h x hx⟩, fun hx => handed_own h hx.1⟩
  | succ n ih =>
    have hs : passOn ss (n + 1) ds = if (ds.any fun d => (ss.lookup d).isSome) = true then passOn ss n (passRound ss ds) else ds := rfl
    by_cases hc : (ds.any fun d => (ss.lookup d).isSome) = true
    · rw [ite_eq_left hc] at hs
      rw [hs] at h ⊢
      refine (ih _ h).trans ⟨fun hx => ⟨handed_round_back hx.1, hx.2⟩, fun hx => ⟨?_, hx.2⟩⟩
      rcases handed_round hx.1 with h1 | ⟨-, more, h1⟩
      · exact h1
      · rw [hx.2] at h1; cases h1
    · rw [ite_eq_right hc] at hs
      rw [hs] at h ⊢
      exact ⟨fun hx => ⟨.own hx, h x hx⟩, fun hx => handed_own h hx.1⟩

/-- 意味: 文書に書かれたツールの版。 -/
def version (j : Json) : String := (j.getStr? "dataformCoreVersion").getD ""

/-- 意味: 文字列の先頭にある、点で区切られた数の並び。`n` は読みかけの数。

例: `1.4.9-beta` は 1、4、9。 -/
def leadingNumbers (n : Nat) : List Char → List Nat
  | [] => [n]
  | c :: r =>
    if c.isDigit then leadingNumbers (10 * n + (c.toNat - 48)) r
    else if c == '.' then n :: leadingNumbers 0 r else [n]

/-- Whether the tool runs `incrementalPreOps` and `incrementalPostOps` for a document of this core
version. Up to 1.4.8 it runs `preOps` and `postOps` around an update instead.

意味: この版の文書について、既存のテーブルの更新の前後に `incrementalPreOps` と `incrementalPostOps` を実行すること。1.4.8 までの
版では、更新の前後にも `preOps` と `postOps` を実行する。版が数として読めなければ偽。 -/
def usesUpdateOperations (v : String) : Bool :=
  match leadingNumbers 0 v.toList with
  | a :: b :: c :: _ => decide (1 < a) || (a == 1 && (decide (4 < b) || (b == 4 && decide (8 < c))))
  | _ => false

/-- 意味: 更新の前後に `preOps` と `postOps` を実行する版の文書で、増分テーブルに、それと違う `incrementalPreOps` か
`incrementalPostOps` が書かれていることの報告。版だけを理由にはしない。2 つの一覧が同じなら、読み取った内容が正しい。 -/
def operationsByVersion (j t : Json) : List (String × String) :=
  if kindOf t != .incremental || usesUpdateOperations (version j) ||
      (sent (textsOf t "preOps") == sent (textsOf t "incrementalPreOps") &&
        sent (textsOf t "postOps") == sent (textsOf t "incrementalPostOps")) then []
  else [("incrementalPreOps, incrementalPostOps: for a document of core version 1.4.8 or older the tool runs preOps and postOps around an update instead",
    ((t.get? "incrementalPreOps").getD .null).render ++ " " ++ ((t.get? "incrementalPostOps").getD .null).render)]

/-! ## Tables made by a program -/

/-- 意味: 要素の種別に応じたキーの表。 -/
def fieldsOf (t : Json) : List Field := if isJitTable t then jitFields else fieldsFor (kindOf t)

/-- What the compile result says about the program: the code, the data handed to every such program, and the configuration of the
project, which the program can read as well.

意味: 実行時にテーブルのクエリを作るプログラムの、成果物から分かる全体。コード、渡されるデータ（`jitData`）、プロジェクトの設定。 -/
def jitText (j t : Json) : String :=
  (Json.obj [("language", .str "javascript"), ("jitCode", (t.get? "jitCode").getD .null), ("jitData", (j.get? "jitData").getD .null),
    ("projectConfig", (j.get? "projectConfig").getD .null)]).render

/-- 意味: プログラムがクエリを作るテーブルの、対応範囲の外にある理由。キー、中のオブジェクトのキー、値、値の型を、ほかのテーブルと同じ
規則で確かめる。`compilationMode` が JIT であることは、理由にしない。 -/
def jitReasons (t : Json) : List (String × String) :=
  classify jitFields "" t ++ ((nestedUnsupported t).filter fun x => x.1 != "actionDescriptor.compilationMode") ++
  (namePartProblems t ++ valueProblems t) ++
  (shapeProblems jitFields "table" t ++ shapeProblems (bigqueryFields (partitioned t)) "bigquery" (bigqueryOf t)).map
    ("a key of a table compiled at run time is missing or has an unexpected form", ·)

/-- The node of a table made by a program: a table without SQL, with the program in its place. Another node is left as it is.

意味: 実行時にプログラムがクエリを作るテーブルなら、ノードの種別をテーブルにし、プログラムを持たせ、対応範囲の外にある理由を加えたもの。
ほかのテーブルでは、何も変えない。 -/
def atRun (j t : Json) (n : RawNode) : RawNode :=
  { n with
    kind := if isJitTable t then .table else n.kind
    external := if isJitTable t then some (jitText j t) else n.external
    runs := if isJitTable t then Runs.always [[.main]] else n.runs
    declaredUnsupported := if isJitTable t then jitReasons t ++ n.declaredUnsupported else n.declaredUnsupported }

/-- 意味: テーブルを読み取ったノードの種別。プログラムがクエリを作るテーブルはテーブル、ほかは宣言された種別（`kindOf`）。 -/
def tableKind (t : Json) : NodeKind := if isJitTable t then .table else kindOf t

theorem jitTable_kind (t : Json) (h : isJitTable t = true) : kindOf t = .other jitKind := by
  simp only [isJitTable, Bool.and_eq_true] at h
  simp [kindOf, h.1]

theorem jitTable_no_sql (t : Json) (h : isJitTable t = true) : t.getStr? "query" = none := by
  simp only [isJitTable, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  simp [Json.getStr?, h.2.2.2.2.2]

theorem tableKind_incremental (t : Json) : tableKind t = .incremental ↔ kindOf t = .incremental := by
  unfold tableKind
  by_cases hj : isJitTable t = true
  · rw [ite_eq_left hj, jitTable_kind t hj]
    constructor <;> nofun
  · rw [ite_eq_right hj]

/-- 題名: プログラムがクエリを作る通常のテーブルでなければ、宣言から読み取ったノードは変わらない

変数:
* `j` — コンパイル結果の文書
* `t` — `tables` の要素。例: 実行時にコンパイルされるビュー
* `n` — 宣言から読み取ったノード -/
theorem atRun_other (j t : Json) (n : RawNode) (h : isJitTable t = false) : atRun j t n = n := by
  unfold atRun
  simp only [h, Bool.false_eq_true, ite_false]

/-- 題名: 実行時にコンパイルされる Dataform のテーブルのノードには、規則に合わないキーと値が、すべて対応範囲外の理由として付く

変数:
* `j` — コンパイル結果の文書
* `t` — `tables` の要素。例: `jitCode` を持つテーブル
* `n` — 宣言から読み取ったノード
* `x` — 理由の一つ。例: （`unknown key: preOps`、その値） -/
theorem atRun_reasons (j t : Json) (n : RawNode) (h : isJitTable t = true) :
    ∀ x ∈ jitReasons t, x ∈ (atRun j t n).unsupported := fun x hx => by
  have hd : (atRun j t n).declaredUnsupported = jitReasons t ++ n.declaredUnsupported := ite_eq_left h
  unfold RawNode.unsupported
  rw [hd]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hx))

/-- 題名: 規則の知らないキーか、使われている機能のキーを持つ、実行時にコンパイルされる Dataform のテーブルは、対応範囲外の理由を持つ

変数:
* `j` — コンパイル結果の文書
* `t` — `tables` の要素。例: `jitCode` と `preOps` を持つテーブル
* `n` — 宣言から読み取ったノード
* `k` — そのキー。例: `preOps`
* `v` — その値
* `f` — キーの表にある、そのキーの定義（あれば）
* `defaults` — 機能が使われていないことを表す値の一覧。例: `false` -/
theorem jit_key_unsupported (j t : Json) (n : RawNode) (h : isJitTable t = true) (k : String) (v : Json) (hkv : (k, v) ∈ t.fields)
    (hu : findField jitFields k = none ∨
      ∃ f defaults, findField jitFields k = some f ∧ f.cls = .feature defaults ∧ defaults.any v.same = false) :
    (atRun j t n).unsupported ≠ [] := by
  intro hnil
  have hc : classify jitFields "" t = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
    have hm : x ∈ jitReasons t := by
      simp only [jitReasons, List.mem_append, hx, true_or]
    have hr := atRun_reasons j t n h x hm
    rw [hnil] at hr
    cases hr
  obtain ⟨f, hf, hdef⟩ := classify_nil _ _ _ hc k v hkv
  rcases hu with hnone | ⟨f', defaults, hf', hcls, hany⟩
  · rw [hnone] at hf
    cases hf
  · rw [hf'] at hf
    cases hf
    rw [hdef defaults hcls] at hany
    cases hany

/-- 意味: 文書から読み取ったノードの一覧。入力テーブルとして読む無効なもの（`isResting`）を除くテーブル、操作、アサーション、そのほかの節の順。テーブルと操作は、
アサーションと単体テストを読む依存から除き、失敗すると止まるアサーションを順序だけの依存として持つ。依存する宣言の欠陥と、
版によって前後に送る SQL が違うことを、理由に加える。何も送らない無効な操作（`isStep`）はノードにせず、どのアクションも、その
依存先を引き継ぐ。 -/
def nodes (j : Json) : List RawNode :=
  let ss := steps j
  ((entries j "tables").filter fun t => !isResting j t).map (fun t =>
      let ds := passOn ss ss.length (depsOf t)
      atRun j t ((((tableNode t).dependingOn ds).orderedBy (orderingNames j) (stoppingNames j)).withReasons
        (sourceProblems j ds ++ operationsByVersion j t))) ++
    ((entries j "operations").filter fun a => !isStep j a).map (fun a =>
      let ds := passOn ss ss.length (depsOf a)
      (((operationNode a).dependingOn ds).orderedBy (orderingNames j) (stoppingNames j)).withReasons (sourceProblems j ds)) ++
    (entries j "assertions").map (fun a => (assertionNode a).dependingOn (passOn ss ss.length (depsOf a))) ++
    otherSections.flatMap fun s => (entries j s.1).flatMap fun a =>
      (otherNodes s.2 a).map (·.dependingOn (passOn ss ss.length (depsOf a)))

/-- **Only what Dataform is known to send statements for is read as something Flowtract supports.** An assertion, a notebook, a data preparation, a property graph and a table of another
type are nodes of kind `other`.

題名: 対応する種別で読み取られる Dataform のノードは、型が table・view・incremental のどれかである（または実行時にコンパイルされる）テーブルか、操作である

変数:
* `j` — コンパイル結果。例: `dataform compile --json` の出力
* `n` — 読み取ったノード。例: 種別「テーブル」のノード -/
theorem supported_kinds (j : Json) (n : RawNode) (hn : n ∈ nodes j) (h : supportedNodeKind n.kind = true) :
    (∃ t ∈ entries j "tables", n.name = nameOf t ∧
      (isJitTable t = true ∨ ∃ p ∈ typePairs, t.getStr? "type" = some p.1 ∧ t.getStr? "enumType" = some p.2.1)) ∨
    ∃ a ∈ entries j "operations", n.name = nameOf a ∧ n.kind = .operation := by
  unfold nodes at hn
  dsimp only at hn
  rcases List.mem_append.1 hn with hn | hn
  · rcases List.mem_append.1 hn with hn | hn
    · rcases List.mem_append.1 hn with hn | hn
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hn
        refine .inl ⟨t, (List.mem_filter.1 ht).1, rfl, ?_⟩
        by_cases hp : isJitTable t = true
        · exact .inl hp
        change supportedNodeKind (if isJitTable t then .table else kindOf t) = true at h
        rw [ite_eq_right hp] at h
        unfold kindOf at h
        split at h
        · cases h
        · split at h
          · rename_i ty en hty hen
            split at h
            · rename_i p hf
              have hq := List.find?_some hf
              simp only [Bool.and_eq_true, beq_iff_eq] at hq
              exact .inr ⟨p, List.mem_of_find?_eq_some hf, by rw [hty, hq.1], by rw [hen, hq.2]⟩
            · cases h
          all_goals cases h
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
        exact .inr ⟨a, (List.mem_filter.1 ha).1, rfl, rfl⟩
    · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hn
      cases h
  · obtain ⟨s, _, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨a, _, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
    unfold otherNodes at hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    cases h

/-- 意味: アクション一つに宣言された設定の一覧。`fields` は、アクションの種類に応じたキーの表。 -/
def actionSettings (fields : List Field) (t : Json) : List DeclaredSetting :=
  settingsIn fields "" t ++
  settingsIn (bigqueryFields (partitioned t)) "bigquery." (bigqueryOf t) ++
  settingsIn (optionsOf t) "bigquery.additionalOptions." (((bigqueryOf t).get? "additionalOptions").getD (.obj [])) ++
  settingsIn (if isJitTable t then programDescriptorFields else descriptorFields) "actionDescriptor." ((t.get? "actionDescriptor").getD (.obj [])) ++
  ((((t.get? "actionDescriptor").bind (·.get? "columns")).bind Json.items?).getD []).flatMap
    (settingsIn columnFields "actionDescriptor.columns.")

/-- 意味: 名前 `name` のテーブルか操作に宣言された設定の一覧。ほかの種類のアクションでは空。 -/
def settingsOf (j : Json) (name : String) : List DeclaredSetting :=
  match (entries j "tables").find? (nameOf · == name) with
  | some t => actionSettings (fieldsOf t) t
  | none => (((entries j "operations").find? (nameOf · == name)).map (actionSettings operationFields)).getD []

/-- 意味: アクション一つの設定が伴う、外で確認する事実の一覧。`fields` は、アクションの種類に応じたキーの表。 -/
def actionPremises (fields : List Field) (t : Json) : List (String × String) :=
  premisesIn fields "" t ++
  premisesIn (bigqueryFields (partitioned t)) "bigquery." (bigqueryOf t) ++
  premisesIn (optionsOf t) "bigquery.additionalOptions." (((bigqueryOf t).get? "additionalOptions").getD (.obj [])) ++
  ((((t.get? "actionDescriptor").bind (·.get? "columns")).bind Json.items?).getD []).flatMap
    (premisesIn columnFields "actionDescriptor.columns.")

/-- What was not confirmed about the statement that creates a materialized view.

After the creation the tool sets the description and the labels in one call, with the schema as it has read it (`cli/api/dbadapters/bigquery.ts`, `setMetadata`, `addDescriptionToMetadata`). It writes into a field of the schema only where the action lists the
column, and such a view is refused (`columns_fit`). BigQuery accepts the call with the unchanged schema (observed 2026-12-29, one run), so there is nothing to confirm about it.

意味: マテリアライズドビューを作る文について、外で確認する事実。 -/
def materializedPremises (t : Json) : List (String × String) :=
  if kindOf t = .materializedView then
    [("materialized", "No object of another kind (a logical view, a table) exists under this name when the pipeline runs; whether BigQuery replaces it by a materialized view was not confirmed. BigQuery accepts the query for a materialized view.")]
  else []

/-- The documentation of column-level security names tables only and leaves open what happens to a tag on a column of a view.

意味: ポリシータグの付いた列の記述を持つ論理ビューについて、外で確認する事実。 -/
def viewPremises (t : Json) : List (String × String) :=
  if kindOf t = .view ∧ (describedColumns t).any (fun c => !(textsOf c "bigqueryPolicyTags").isEmpty) = true then
    [("actionDescriptor.columns.bigqueryPolicyTags", "BigQuery accepts policy tags on the columns of this view, which Dataform sets through the API after it has made the view; if it refuses them, the action fails and what waits for it does not run.")]
  else []

/-- 意味: テーブル一つの設定が伴う、外で確認する事実の一覧。 -/
def tablePremises (t : Json) : List (String × String) := actionPremises (fieldsOf t) t ++ materializedPremises t ++ viewPremises t ++
  (((bigqueryOf t).get? "additionalOptions").getD (.obj [])).fields.flatMap fun kv => (kv.2.str?).toList.flatMap (computedPremises ("bigquery.additionalOptions." ++ kv.1) kv.1)

/-- 意味: 操作一つの設定が伴う、外で確認する事実の一覧。 -/
def operationPremises (a : Json) : List (String × String) := actionPremises operationFields a

/-- 意味: 宣言（ソース）一つの設定が伴う、外で確認する事実の一覧。 -/
def declarationPremises (d : Json) : List (String × String) := actionPremises declarationFields d

/-- 意味: 文書から読み取った入力テーブルの名前の一覧。`declarations` の要素と、無効なテーブル（`restingNames`）。 -/
def sources (j : Json) : List String := (entries j "declarations").map nameOf ++ restingNames j

/-- 意味: 読むクエリに絞り込みが必須であるテーブルの名前の一覧。 -/
def filteredTables (j : Json) : List String := ((entries j "tables").filter requiresFilter).map nameOf

/-- 意味: 絞り込みが必須のテーブルに依存するテーブルと操作の、一つずつについての警告。 -/
def filterWarnings (j : Json) : List Warning :=
  let ss := steps j
  let filtered := filteredTables j
  (entries j "tables" ++ entries j "operations").flatMap fun a =>
    ((passOn ss ss.length (depsOf a)).filter filtered.contains).map (filterReader (nameOf a))

/-- 意味: アクション一つの、名前と依存先についての形の欠陥。 -/
def actionProblems (label : String) (a : Json) : List String :=
  shapeProblems
    [ { key := "target", cls := .read, shape := isTarget, required := true },
      { key := "dependencyTargets", cls := .read, shape := isTargets } ]
    (label ++ " " ++ nameOf a) a

/-- 意味: `graphErrors` の中の誤りの一覧（どの種類の誤りも合わせて）。 -/
def graphErrorItems (g : Json) : List Json := g.fields.flatMap fun kv => (kv.2.items?).getD []

/-- 意味: 誤り 1 つについて書く文。誤りのあるファイル（プロジェクトの中の相対パスのときだけ）、アクションの名前、
誤りの文の最初の行。スタックトレースと絶対パスは書かない（実行した環境のパスを含みうる）。

例: `definitions/a.sqlx: Could not resolve "x"`。 -/
def graphErrorText (e : Json) : Option String :=
  let file := (e.getStr? "fileName").filter fun f => !(f.startsWith "/" || f.startsWith "\\" || f.contains ':')
  let action := match e.get? "actionTarget" with
    | some t => (t.getStr? "name").map fun n =>
        ".".intercalate ((t.getStr? "database").toList ++ (t.getStr? "schema").toList ++ [n])
    | none => e.getStr? "actionName"
  match file.toList ++ (action.map ("action " ++ ·)).toList ++ ((e.getStr? "message").map firstLine).toList with
  | [] => none
  | parts => some (": ".intercalate parts)

/-- 意味: コンパイラが誤りを報告していることを伝える文。誤りの件数、それぞれの誤り（`graphErrorText`）、次にすること。
`graphErrors` に中身があるのに誤りが 1 つも書かれていないときは、そう述べる。

例: `the compiler reported 1 error(s) (graphErrors is not empty): definitions/a.sqlx: Could not resolve "x"; …`。 -/
def graphErrorsMessage (g : Json) : String :=
  if (graphErrorItems g).isEmpty then
    "graphErrors of the compile result is not empty, although it lists no error; a compile result without errors has an empty object there. Give the unmodified output of `dataform compile --json`"
  else
    "the compiler reported " ++ toString (graphErrorItems g).length ++ " error(s) (graphErrors is not empty)" ++
      (match (graphErrorItems g).filterMap graphErrorText with
        | [] => ""
        | ms => ": " ++ "; ".intercalate ms) ++
      "; repair the project until `dataform compile` reports no error, and give the new result"

/-- 意味: SQL として読むキー `key` の値が、空か空白だけであることの報告。増分クエリが空なら、Dataform は、更新でも `query` を送る（`incrementalQuery || query`）。書かれていないクエリは補わないので、そのことを述べる。 -/
def blankSql (t : Json) (key : String) : List String :=
  match t.getStr? key with
  | some s => if blank s then ["table " ++ nameOf t ++ ": " ++ key ++ " is empty" ++
      (if key == "incrementalQuery" then ". Dataform then sends query in an update too; Flowtract supplies no query that is not written: give the unmodified output of the compiler, or write the query as incrementalQuery" else "")] else []
  | none => []

/-- 意味: アクションの `target` と `dependencyTargets` のうち、プロジェクトを欠くものの名前の一覧。 -/
def withoutProject (j : Json) : List String :=
  (entries j "tables" ++ entries j "operations" ++ entries j "assertions" ++ entries j "declarations").flatMap fun a =>
    ((a.get? "target").toList ++ ((a.get? "dependencyTargets").bind Json.items?).getD []).filterMap nameWithoutProject

/-- 意味: プロジェクトを欠く名前があることの報告。文書全体で一つ。最初の名前と、直し方を述べる。 -/
def projectProblems (j : Json) : List String :=
  match withoutProject j with
  | [] => []
  | n :: _ =>
    ["the compile result names no project for " ++ n ++
      " (and for every other target without `database`): the run would take the project of the credentials, which the compile result does not say. Set defaultProject in workflow_settings.yaml (defaultDatabase in dataform.json), compile again, and give the new result"]

/-- The reasons for which the document is unusable.

意味: 文書が「使えない」理由の一覧。文書がオブジェクトでない、`graphErrors` が空でない
（コンパイラが誤りを報告している）、名前にプロジェクトが無い、読み取るキーの型が違う・必須の
キーが無い、`type` と `enumType` が食い違う、対応している種別のテーブルのクエリ（`query`、
`incrementalQuery`）が空か空白だけである（SQL が無いものとして扱う）。 -/
def malformed (j : Json) : List String :=
  if !j.isObj then ["the compile result is not a JSON object"] else
  shapeProblems topFields "compile result" j ++
  (if !namesVersion (version j) then
    ["the compile result names no tool version (dataformCoreVersion is missing or has no digit): the tool version is the provenance of the artifact"]
   else []) ++
  (match j.get? "graphErrors" with
    | some g => if g.fields.isEmpty then [] else [graphErrorsMessage g]
    | none => []) ++
  shapeProblems projectFields "projectConfig" ((j.get? "projectConfig").getD (.obj [])) ++
  (entries j "tables").flatMap (fun t =>
    actionProblems "table" t ++
    (if supportedNodeKind (kindOf t) then
      shapeProblems (fieldsFor (kindOf t)) ("table " ++ nameOf t) t ++
      shapeProblems (bigqueryFields (partitioned t)) ("table " ++ nameOf t ++ ": bigquery") (bigqueryOf t) ++
      blankSql t "query" ++ blankSql t "incrementalQuery" else []) ++
    (if typeConflict t then
      ["table " ++ nameOf t ++ ": type and enumType name different kinds"] else [])) ++
  (entries j "operations").flatMap (fun a =>
    actionProblems "operation" a ++ shapeProblems operationFields ("operation " ++ nameOf a) a) ++
  (entries j "assertions").flatMap (actionProblems "assertion") ++
  ((entries j "declarations").flatMap fun d =>
    shapeProblems declarationFields ("declaration " ++ nameOf d) d) ++
  projectProblems j

/-- What the document declares, outside the actions, that is refused.

意味: 文書が、アクションの外で宣言している、受け入れられないものの一覧。文書と `projectConfig` の、
知らないキー。これらは、どのノードにも帰せられないので、成果物全体が対応範囲の外になる。 -/
def unsupported (j : Json) : List (String × String × String) :=
  (classify topFields "" j).map (fun f => ("", f.1, f.2)) ++
  (classify projectFields "projectConfig." ((j.get? "projectConfig").getD (.obj []))).map
    (fun f => ("", f.1, f.2))

/-- 意味: この読み取りに当てはまる注記。 -/
def notes (j : Json) : List String :=
  [ "The compile result is read as the caller supplied it; that it is the unmodified output of `dataform compile --json` for the project that is run is not checked.",
    "Declared dependencies are `dependencyTargets` as written. That every table the SQL reads is among them is checked when the SQL is analysed, not here.",
    "Columns are not part of the compile result: not delivered.",
    "A table declared `protected` is taken as never rebuilt (a run with --full-refresh still runs its incremental statement); a run with --override-protected rebuilds it and is outside the model.",
    "A full refresh is modelled as running the creation query (`query`). The compile result does not depend on the run flag --full-refresh.",
    "Dependencies are those of each action's own definition. Statements of other actions (operations, pre/post operations of other tables) that write a table are not analysed here and are not part of that table's closure, unless the table depends on the action; an operation of the closure is analysed when the SQL is translated. That nothing outside the closure of a verified table (such an action, another project, a manual change) writes the tables of the closure is an outside premise, not checked.",
    "A table compiled at run time (JiT: jitCode, compilationMode JIT) has no SQL in the compile result, and none is derived from jitCode. A plain table is carried with its code; the conversion needs an external contract that says what its rows are. A view or an incremental table compiled at run time is an unsupported node." ] ++
  (match (entries j "operations").filter (isStep j) with
    | [] => []
    | as =>
      [ "Disabled operations that declare no output are no nodes: a run sends nothing for them, and what depends on them waits for their dependencies instead. Left out: " ++
          ", ".intercalate (as.map nameOf) ++ "." ]) ++
  (if confirmedVersions.contains (version j) then [] else
    [ "VERSION NOT CONFIRMED: tool version " ++ version j ++ " is not the examined version (" ++ Studied.Product.dataform.version ++ "). The compile result was read on the assumption that it has the same form and meaning; this was not checked." ])

/-- 意味: この読み取りの警告。ツールの版が調べた版でないことと、テーブル・操作・宣言の設定と、入力として読む無効なテーブルが伴う、外で確認する事実。 -/
def warnings (j : Json) : List Warning :=
  (if confirmedVersions.contains (version j) then [] else
    [ { code := "version_not_confirmed", subject := "dataform " ++ version j
        confirm := "The document has the structure the reading rules know (every key classified), but this Dataform core version is not the examined one (" ++ Studied.Product.dataform.version ++ "). To be confirmed outside Flowtract: this version writes the compile result with the same meaning and runs the same statements as the examined version." } ]) ++
  (((entries j "tables").flatMap fun t => settingWarnings (nameOf t) (tablePremises t)) ++
    (((entries j "operations").flatMap fun a => settingWarnings (nameOf a) (operationPremises a)) ++
      (((entries j "declarations").flatMap fun d => settingWarnings (nameOf d) (declarationPremises d)) ++
        (filterWarnings j ++ (restingNames j).map restingWarning))))

/-- 意味: 要素のうち、無効にされていないもの。無効なものは、何も送らない。 -/
def running (es : List Json) : List Json := es.filter fun a => !((a.get? "disabled").getD .null).same (.bool true)

/-- 意味: 要素 `a` の実行するものが、SQL の文字列 `texts` からはすべては分からないこと。文字列が無いか、実行時にコンパイルされるか、キーの表 `fields` に無いキーを持つ。 -/
def unseenIn (fields : List Field) (texts : List String) (a : Json) : Bool :=
  !texts.any (!blankText ·) || isJit a || a.fields.any fun kv => (findField fields kv.1).isNone

/-- 意味: アサーションのキーのうち、問い合わせのほかに何かを実行させるものでないと分かっているもの。 -/
def assertionKeys : List String :=
  ["target", "canonicalTarget", "query", "dependencyTargets", "disabled", "hermeticity", "fileName", "tags", "actionDescriptor", "parentAction"]

/-- 意味: 要素 `a` の実行するものが SQL の文字列からすべては分からないとき、その理由（`Writer.unseen`）。 -/
def unseenWhy (a : Json) : String := if isJit a then "are compiled at run time" else "have no statements in the artifact, or a key that Flowtract does not know"

/-- 意味: 要素 `a` の書く文字列のうち、ツールが自分の文の中へ、そのまま書き入れるもの。問い合わせ、増分更新の問い合わせ、更新の条件とキー、分割とクラスタの式。 -/
def placedTexts (a : Json) : List String :=
  ["query", "incrementalQuery"].filterMap a.getStr? ++ (writtenTexts a).map (·.2) ++ ((bigqueryOf a).getStr? "partitionBy").toList ++ textsOf (bigqueryOf a) "clusterBy"

/-- **Every action that can run statements is searched, or is named as one whose statements are not all seen, or changes nothing but what it makes itself.**
The last are a table, a view, an assertion and a property graph of which every text that the tool puts into its own statement is part of that one statement. Where such a text has a `;`, what follows is a statement of its own and is searched (`severalAmong`).

意味: 成果物の要素のそれぞれが送る SQL。テーブルとビューの前後の文と、操作の文。テーブル、ビュー、アサーションの問い合わせなどと、プロパティグラフの本体（`graphBody`）は、2 つ以上の文に分かれるときだけ持つ（`placedTexts`、`severalAmong`）。実行時にコンパイルされるもの、知らないキーを持つもの、文の無い操作、ほかの種別のテーブル、ノートブック、データ準備は、
何を実行するかが、ここからはすべては分からない。無効なものと、自分のもののほかに何も書かないアサーションとプロパティグラフは、含まない。 -/
def writers (j : Json) : List Writer :=
  (running (entries j "tables")).map (fun t =>
      { name := nameOf t, texts := ["preOps", "postOps", "incrementalPreOps", "incrementalPostOps"].flatMap (textsOf t) ++ severalAmong (placedTexts t)
        hidden := !supportedNodeKind (kindOf t) || unseenIn (fieldsFor (kindOf t)) (t.getStr? "query").toList t
        unseen := if unseenIn (fieldsFor (kindOf t)) (t.getStr? "query").toList t then [unseenWhy t] else if supportedNodeKind (kindOf t) then [] else ["have a kind that Flowtract does not read"] }) ++
    (running (entries j "operations")).map (fun a => { name := nameOf a, texts := textsOf a "queries", hidden := unseenIn operationFields (textsOf a "queries") a, unseen := if unseenIn operationFields (textsOf a "queries") a then [unseenWhy a] else [] }) ++
    (((running (entries j "assertions")).map fun a =>
      let unseen := !((a.getStr? "query").any (!blankText ·)) || isJit a || a.fields.any fun kv => !assertionKeys.contains kv.1
      { name := nameOf a, texts := severalAmong (placedTexts a), hidden := unseen, unseen := if unseen then [unseenWhy a] else [] : Writer }).filter fun w => w.hidden || w.texts != []) ++
    (((running (entries j "propertyGraphs")).map fun a => { name := nameOf a, texts := severalAmong (a.getStr? "graphBody").toList, hidden := false : Writer }).filter (·.texts != [])) ++
    [("notebooks", "notebook"), ("dataPreparations", "data preparation")].flatMap fun s => (running (entries j s.1)).flatMap fun a =>
      (otherNodes s.2 a).map fun n => { name := n.name, texts := [], hidden := true, unseen := ["are notebooks or data preparations"] }

/-- What is disabled runs nothing and waits for nothing, so no order is taken from it.

意味: 成果物のアクションの順序。無効でないアクションのそれぞれについて、`dependencyTargets` に書かれた依存先と、それ自身の名前の組。 -/
def order (j : Json) : List (String × String) :=
  ["tables", "operations", "assertions", "propertyGraphs", "notebooks", "dataPreparations"].flatMap fun s => (running (entries j s)).flatMap fun a => (depsOf a).map (·, nameOf a)

/-- 題名: 無効でないテーブル、ビュー、アサーションの問い合わせが 2 つ以上の文に分かれるなら、その問い合わせは、要素の送る SQL として調べられる

変数:
* `s` — 成果物の節。`tables` か `assertions`
* `a` — 節の要素
* `q` — 要素の問い合わせ -/
theorem several_searched {j a : Json} {s q : String} (hs : s = "tables" ∨ s = "assertions") (ha : a ∈ running (entries j s)) (hq : a.getStr? "query" = some q) (h : q ∈ severalAmong [q]) :
    ∃ w ∈ writers j, w.name = nameOf a ∧ q ∈ w.texts := by
  have h1 : q ∈ severalAmong (placedTexts a) := by
    simp only [severalAmong, List.mem_filter] at h ⊢
    exact ⟨by simp [placedTexts, hq], h.2⟩
  rcases hs with rfl | rfl
  · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩)))), rfl, List.mem_append_right _ h1⟩
  · refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_map.2 ⟨a, ha, rfl⟩, ?_⟩))), rfl, h1⟩
    have : severalAmong (placedTexts a) ≠ [] := List.ne_nil_of_mem h1
    simp [this]

/-- What stands behind a `;` in the query of an assertion is searched. -/
example : (writers (.obj [("assertions", .arr [.obj [("query", .str "select 1; delete from x where true")], .obj [("query", .str "select ';'")]])])).map (·.texts) = [["select 1; delete from x where true"]] := by decide +kernel

/-- The tool writes the body of a property graph as it stands behind the name of the graph. -/
example : (writers (.obj [("propertyGraphs", .arr [.obj [("graphBody", .str "NODE TABLES (a); delete from x where true")], .obj [("graphBody", .str "NODE TABLES (a)")]])])).map (·.texts) = [["NODE TABLES (a); delete from x where true"]] := by decide +kernel

/-- An assertion with a query of one statement runs nothing else; with a key that is not known, it is named. -/
example : (writers (.obj [("assertions", .arr ([[("query", .str "select 1")], [("query", .str "select 1"), ("preOps", .arr [.str "x"])]].map .obj))])).map (·.hidden) = [true] := by decide +kernel

/-- An operation compiled at run time, one with an unknown key and one without statements are not seen; an ordinary one is. -/
example : (writers (.obj [("operations", .arr ([[("jitCode", .str "x")], [("queries", .arr [.str "select 1"]), ("later", .str "x")], [], [("queries", .arr [.str "select 1"])]].map .obj))])).map (·.hidden) =
    [true, true, true, false] := by decide +kernel

/-- The reading of a Dataform compile result.

意味: Dataform のコンパイル結果（JSON の値）の読み取り。ノード、ソース、実行先
（`projectConfig.warehouse`）、ツールの版（`dataformCoreVersion`）、使えない理由、成果物全体に
ついて対応範囲の外にある理由を作る。

例: テーブル 19 個、操作 2 個、アサーション 3 個、宣言 3 個の文書から、ノード 24 個とソース 3 個。 -/
def read (j : Json) : Reading :=
  { extraction := ⟨.dataform, ("dataform", version j), ⟨nodes j, sources j⟩⟩
    warehouse := (((j.get? "projectConfig").bind (·.getStr? "warehouse"))).getD ""
    formatVersion := ""
    versionConfirmed := confirmedVersions.contains (version j)
    malformed := malformed j
    unsupported := unsupported j
    info := (nodes j).map fun n =>
      { name := n.name, id := n.name, columns := none
        settings := settingsOf j n.name }
    sameBranches := []
    notes := notes j
    warnings := warnings j
    restingTables := restingNames j
    writers := writers j
    order := order j }

/-! ## What the rule guarantees -/

/-- Two different entries of the same name are counted twice. -/
theorem two_of_ne {α : Type} (f : α → String) {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (h : a ≠ b) (e : f a = f b) :
    2 ≤ (l.map f).count (f b) := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [List.map_cons, List.count_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · have hb' : b ∈ l := (List.mem_cons.1 hb).resolve_left (Ne.symm h)
      have : 0 < (l.map f).count (f b) := List.count_pos_iff.2 (List.mem_map.2 ⟨b, hb', rfl⟩)
      simp only [e, beq_self_eq_true, ↓reduceIte]
      omega
    · rcases List.mem_cons.1 hb with rfl | hb''
      · have : 0 < (l.map f).count (f b) := List.count_pos_iff.2 (List.mem_map.2 ⟨a, ha', e⟩)
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · have := ih ha' hb''
        omega

/-- A disabled table that is read as an input has a query or is incremental; one compiled at run time is a node, and `disabled` is a reason. -/
theorem jitTable_not_resting (j t : Json) (h : isJitTable t = true) : isResting j t = false := by
  simp [isResting, restingTable, jitTable_kind t h]

/-- 題名: 実行時にコンパイルされる Dataform の通常のテーブルは、SQL を持たず、プログラムを持つテーブルとして読み取られ、規則に合わない宣言はすべて理由になる

**A plain table compiled at run time is read as a table without SQL that has its program.** No query is made from the program, and every
declaration the rules do not accept is a reason for refusal.

変数:
* `j` — コンパイル結果の文書
* `t` — その `tables` の要素。例: `jitCode` を持つテーブル
* `n` — 対応する、読み取ったノード
* `x` — 対応範囲の外にある理由の一つ -/
theorem jit_table_read (j t : Json) (ht : t ∈ entries j "tables") (h : isJitTable t = true) :
    ∃ n ∈ (read j).extraction.content.nodes, n.name = nameOf t ∧ n.kind = .table ∧ n.compiledSql = none ∧
      n.external = some (jitText j t) ∧ ∀ x ∈ jitReasons t, x ∈ n.unsupported := by
  refine ⟨atRun j t ((((tableNode t).dependingOn (readDeps j t)).orderedBy (orderingNames j) (stoppingNames j)).withReasons
      (sourceProblems j (readDeps j t) ++ operationsByVersion j t)),
    ?_, rfl, ite_eq_left h, jitTable_no_sql t h, ite_eq_left h, atRun_reasons j t _ h⟩
  show _ ∈ nodes j
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simp [jitTable_not_resting j t h]⟩, rfl⟩)))

/-- 題名: Dataform の文書の、入力として読む無効なテーブルを除くどのテーブルも、作成のクエリ・依存先・増分クエリ・更新の宣言を書かれたとおりに持つノードとして読み取られる

**Every table of the document is read, and what is read is what is written.** For each
entry of `tables` that is no disabled table read as an input (`resting_read`) the reading has a node whose creation query is the entry's `query`,
whose declared dependencies are its `dependencyTargets` without assertions and unit tests (the
assertions that can stop it are kept apart: they fix the order of the run only), and — if it is incremental —
whose incremental query is its `incrementalQuery` and whose update is what the mapping
rule gives for its `incrementalStrategy`, `uniqueKey` and the other parts of its update
statement (`statementOf`). No query is taken from another
key, and the creation query is never used as the incremental one.

**文書の `tables` の、入力テーブルとして読む無効なもの（`isResting`）でないどの要素についても、読み取り結果にノードがあり、その作成のクエリは要素の
`query` そのもの、宣言された依存先は `dependencyTargets` からアサーションと単体テストを除いたものである（除いたもののうち、無効にされて
いないアサーションは、順序だけの依存として別に持つ。何も送らない無効な操作は、その依存先に置き換える: `steps_handed_over`）。** 増分テーブルなら、
増分クエリは `incrementalQuery` そのもの、更新は、書かれた `incrementalStrategy` と `uniqueKey` に
対応づけの規則を当て、更新の文のほかの宣言を反映したもの、全件更新を許すかどうかは `protected` から決めたものである。全件更新の
クエリは別に持たない（Dataform の全件更新は、作成のクエリを使う）。種別は、実行時にコンパイルされる通常のテーブルでは
テーブル、ほかでは宣言から決まるもの（`kindOf`）である（`tableKind`）。ほかの
キーからクエリを取ることも、作成のクエリを増分クエリとして使うこともない。

変数:
* `j` — コンパイル結果の文書。例: `dataform compile --json` の出力
* `t` — その `tables` の要素。例: テーブル `mart.orders_current`
* `n` — 対応する、読み取ったノード。例: 読み取った `flowtract-fixture.mart.orders_current`
* `inc` — そのノードの増分更新の宣言。例: キー `order_id` の宣言 -/
theorem table_read (j : Json) (t : Json) (ht : t ∈ entries j "tables") (hr : isResting j t = false) :
    ∃ n ∈ (read j).extraction.content.nodes,
      n.name = nameOf t ∧ n.kind = tableKind t ∧ n.compiledSql = t.getStr? "query" ∧
      n.declaredDeps = (readDeps j t).filter (¬ (orderingNames j).contains ·) ∧
      n.ordering = (readDeps j t).filter (stoppingNames j).contains ∧
      (n.kind ≠ .incremental → n.incremental = none) ∧
      (n.kind = .incremental → ∃ inc, n.incremental = some inc ∧
        inc.query = t.getStr? "incrementalQuery" ∧
        inc.strategy = t.getStr? "incrementalStrategy" ∧
        inc.uniqueKey = DeclaredKey.ofJson (t.get? "uniqueKey") ∧
        inc.update = (dataformUpdate inc.strategy inc.uniqueKey).settled inc.statement ∧
        inc.statement = statementOf t ∧
        inc.fullRefresh = dataformFullRefresh ((t.get? "protected").bind Json.bool?) ∧
        inc.refresh = none) := by
  refine ⟨atRun j t ((((tableNode t).dependingOn (readDeps j t)).orderedBy (orderingNames j) (stoppingNames j)).withReasons
      (sourceProblems j (readDeps j t) ++ operationsByVersion j t)),
    ?_, rfl, rfl, rfl, rfl, rfl, fun hk => ?_, fun hk => ?_⟩
  · show _ ∈ nodes j
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simp [hr]⟩, rfl⟩)))
  · have hk' : kindOf t ≠ .incremental := fun h => hk ((tableKind_incremental t).2 h)
    show (tableNode t).incremental = none
    simp [tableNode, hk']
  · have hk' : kindOf t = .incremental := (tableKind_incremental t).1 hk
    have hi : (tableNode t).incremental = some (incrementalOf t) := by simp [tableNode, hk']
    exact ⟨incrementalOf t, hi, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem expiryOf_loses {t : Json} {v : Json} (h : v ∈ expirationDays t) : (expiryOf t).loses = true := by
  unfold expiryOf
  split
  · rename_i h0; rw [h0] at h; cases h
  · exact ofDays_loses ..
  · exact ofDays_loses ..
  · rfl

/-- **No partition expiration is accepted and then forgotten**: the counterpart of `Flowtract.Adapter.Dbt.expiry_carried`. A disabled table with the setting
is no input table (`restingTable`), since nothing would compare its declared schema with the setting.

題名: 分割の期限の前提が挙がる Dataform のテーブルからは、行が消える期限を持つノードか、行を保存しないビューのノードが読み取られる

前提の文は、行が消えることが形式モデルに入っていると述べる。この定理は、そのためにモデルが要るものを、ノードが持つことを述べる。期限は、`partitionExpirationDays` に書いても、
`additionalOptions` に書いてもよい。実行時にプログラムがクエリを作るテーブルでも成り立つ。無効にされたテーブルに期限が書かれていれば、入力テーブルとは読まず、理由の付いたノードになる。

述べていないこと: どの行が消えうるか。これは `expiryOf` が決め、分割か日数が読めなければ、どの行も消えうるとする。

変数:
* `j` — コンパイル結果の文書。例: `dataform compile --json` の出力
* `t` — `tables` の要素。例: `partitionExpirationDays` を 30 としたテーブル
* `n` — 読み取ったノード -/
theorem expiry_carried (j t : Json) (ht : t ∈ entries j "tables")
    (hx : ("bigquery." ++ "partitionExpirationDays", partitionExpiryPremise) ∈ premisesIn (bigqueryFields (partitioned t)) "bigquery." (bigqueryOf t) ∨
      ("bigquery.additionalOptions." ++ "partition_expiration_days", partitionExpiryPremise) ∈
        premisesIn (optionsOf t) "bigquery.additionalOptions." (((bigqueryOf t).get? "additionalOptions").getD (.obj []))) :
    ∃ n ∈ (read j).extraction.content.nodes, n.name = nameOf t ∧ (n.expires.loses = true ∨ n.kind = .view) := by
  obtain ⟨v, hv⟩ : ∃ v, v ∈ expirationDays t := by
    rcases hx with hx | hx
    · obtain ⟨kv, h1, h2, g, ds, h3, h4, -⟩ := premise_from hx
      have hp : partitioned t = true := by
        cases hp : partitioned t with
        | true => rfl
        | false => rw [hp] at h3; cases h3; cases h4
      exact ⟨kv.2, List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨h1, by simp [h2, hp]⟩))⟩
    · obtain ⟨kv, h1, h2, -⟩ := premise_from hx
      exact ⟨kv.2, List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨h1, by simp [h2]⟩))⟩
  have hr : isResting j t = false := by
    have : (expirationDays t).isEmpty = false := by cases h : expirationDays t with
      | nil => rw [h] at hv; cases hv
      | cons => rfl
    by_cases hd : (t.get? "disabled").bind Json.bool? = some true
    · have : (restingExpiry t).isEmpty = false := by
        cases h : expirationDays t with
        | nil => rw [h] at this; cases this
        | cons => simp [restingExpiry, hd, h]
      simp [isResting, restingTable, this]
    · simp [isResting, restingTable, hd]
  refine ⟨atRun j t ((((tableNode t).dependingOn (readDeps j t)).orderedBy (orderingNames j) (stoppingNames j)).withReasons
      (sourceProblems j (readDeps j t) ++ operationsByVersion j t)), ?_, rfl, ?_⟩
  · show _ ∈ nodes j
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simp [hr]⟩, rfl⟩)))
  · show (ite (kindOf t = .view) Schema.Expiry.never (expiryOf t)).loses = true ∨ tableKind t = .view
    by_cases hk : kindOf t = .view
    · right
      unfold tableKind
      cases hjit : isJitTable t with
      | false => exact hk
      | true => rw [jitTable_kind t hjit] at hk; cases hk
    · rw [ite_eq_right hk]; exact .inl (expiryOf_loses hv)

/-- **A disabled table with a partition expiration is refused, and the reason says so.** The setting is looked for in the options and in the SQL around the query.

題名: 分割の期限の設定が書かれた、無効な Dataform のテーブルは、入力テーブルとは読まれず、期限のことを理由に挙げて断られるノードになる

述べていないこと: 書かれていない期限があるか。`EXECUTE IMMEDIATE` が組み立てる文、データセットの既定の期限、ほかの処理（同じプロジェクトの操作や、ほかの表の前後に送る SQL を含む）が設定した期限は、ここでは調べない。外で確認する事実として、警告が挙げる。

変数:
* `j` — コンパイル結果の文書。例: `dataform compile --json` の出力
* `t` — `tables` の要素。例: `disabled: true` と、期限を設定する `postOps` を書いたテーブル
* `n` — 読み取ったノード
* `x` — 期限の設定についての理由。例: `restingExpiryText` と、その文 -/
theorem resting_expiry_refused (j t : Json) (ht : t ∈ entries j "tables") (hk : kindOf t = .table ∨ kindOf t = .incremental)
    (hx : restingExpiry t ≠ []) :
    ∃ n ∈ (read j).extraction.content.nodes, n.name = nameOf t ∧ ∀ x ∈ restingExpiry t, x ∈ n.unsupported := by
  have hr : isResting j t = false := by
    simp [isResting, restingTable, hx]
  refine ⟨atRun j t ((((tableNode t).dependingOn (readDeps j t)).orderedBy (orderingNames j) (stoppingNames j)).withReasons
      (sourceProblems j (readDeps j t) ++ operationsByVersion j t)), ?_, rfl, fun x h => ?_⟩
  · show _ ∈ nodes j
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simp [hr]⟩, rfl⟩)))
  · have hj : isJitTable t = false := by
      cases h' : isJitTable t with
      | false => rfl
      | true => have := jitTable_kind t h'; rcases hk with hk | hk <;> rw [hk] at this <;> cases this
    rw [atRun_other _ _ _ hj]
    have hs : supportedNodeKind (kindOf t) = true := by rcases hk with hk | hk <;> rw [hk] <;> rfl
    have : x ∈ (tableNode t).declaredUnsupported := by simp [tableNode, hs, h]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ this))

/-- 題名: 無効にされた Dataform のテーブルを入力として読むのは、テーブルか増分テーブルのときに限り、その名前は入力の一覧にあって、行について外で確認する事実が必ず警告に挙がり、そのクエリはどのノードにもならない

**A disabled table is an input, never silently one.** It is no view, its name is among the external inputs, the fact about its rows is
listed, and no node has its name, so nothing is concluded from its query.

変数:
* `j` — コンパイル結果の文書。例: `dataform compile --json` の出力
* `t` — `tables` の要素。例: `disabled: true` を書いたテーブル `mart.rates`
* `w` — その警告。例: 種類 `disabled_table_is_input` の警告
* `n` — 読み取ったノード。例: `mart.rates` を読むテーブルのノード -/
theorem resting_read (j t : Json) (ht : t ∈ entries j "tables") (h : isResting j t = true) :
    (t.get? "disabled").bind Json.bool? = some true ∧ (kindOf t = .table ∨ kindOf t = .incremental) ∧
      nameOf t ∈ (read j).extraction.content.sources ∧ nameOf t ∈ (read j).restingTables ∧
      (∃ w ∈ (read j).warnings, w.code = "disabled_table_is_input" ∧ w.node = nameOf t) ∧
      ∀ n ∈ (read j).extraction.content.nodes, n.name ≠ nameOf t := by
  have hm : nameOf t ∈ restingNames j := List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, h⟩, rfl⟩
  have h' := h
  simp only [isResting, restingTable, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h'
  obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, h3⟩ := h'
  refine ⟨h1, h2, List.mem_append_right _ hm, hm, ⟨restingWarning (nameOf t), ?_, rfl, rfl⟩, fun n hn e => ?_⟩
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩)))))
  · -- The name occurs once, and that is the table itself.
    have one : ((entries j "tables").map nameOf).count (nameOf t) + ((entries j "operations").map nameOf).count (nameOf t) +
        ((entries j "assertions").map nameOf).count (nameOf t) + ((entries j "declarations").map nameOf).count (nameOf t) +
        ((entries j "tests").map nameOf).count (nameOf t) +
        (otherSections.flatMap fun s => (entries j s.1).flatMap fun a => (otherNodes s.2 a).map (·.name)).count (nameOf t) = 1 := by
      simpa only [allNames, List.map_append, List.count_append] using h3
    have ha : 0 < ((entries j "tables").map nameOf).count (nameOf t) := List.count_pos_iff.2 (List.mem_map.2 ⟨t, ht, rfl⟩)
    have hn' : n ∈ nodes j := hn
    rcases List.mem_append.1 hn' with hn' | hn'
    · rcases List.mem_append.1 hn' with hn' | hn'
      · rcases List.mem_append.1 hn' with hn' | hn'
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hn'
          obtain ⟨hu, hr⟩ := List.mem_filter.1 hu
          have e' : nameOf u = nameOf t := e
          by_cases hut : u = t
          · rw [hut, h] at hr; cases hr
          · have := two_of_ne nameOf hu ht hut e'
            omega
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hn'
          have : 0 < ((entries j "operations").map nameOf).count (nameOf t) :=
            List.count_pos_iff.2 (List.mem_map.2 ⟨u, (List.mem_filter.1 hu).1, e⟩)
          omega
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hn'
        have : 0 < ((entries j "assertions").map nameOf).count (nameOf t) := List.count_pos_iff.2 (List.mem_map.2 ⟨u, hu, e⟩)
        omega
    · obtain ⟨s, hs, hn'⟩ := List.mem_flatMap.1 hn'
      obtain ⟨u, hu, hn'⟩ := List.mem_flatMap.1 hn'
      obtain ⟨m, hm', rfl⟩ := List.mem_map.1 hn'
      have : 0 < (otherSections.flatMap fun s => (entries j s.1).flatMap fun a => (otherNodes s.2 a).map (·.name)).count (nameOf t) :=
        List.count_pos_iff.2 (List.mem_flatMap.2 ⟨s, hs, List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨m, hm', e⟩⟩⟩)
      omega

/-- 題名: Dataform のノードに、規則に無いキーか、既定値以外の値を持つ意味の無い機能のキーがあれば、そのノードは対応範囲外の理由を持つ

**A table with a key the rules do not know, or with a feature that is used, is never
read as supported.** Its node is outside the supported range — by its kind, or because the
key is reported — so no verification that has it in the closure is established
(`unsupported_node_rejected`).

**規則が知らないキーを持つテーブル、または意味を定めていない機能が使われているテーブルは、
対応しているノードとして読み取られることはない。** そのノードには、対応範囲の外にある理由が
必ず付く（種別が対応していないか、そのキーが報告される）。したがって、それを依存閉包に含む検証は
成立しない。

変数:
* `t` — `tables` の要素。例: 実行しないと宣言されたテーブル
* `k` — そのキー。例: `disabled`
* `v` — その値。例: `true`
* `f` — キーの表にある、そのキーの定義（あれば）。例: 既定値 `false` の機能
* `defaults` — 機能が使われていないことを表す値の一覧。例: `false` -/
theorem table_unknown_or_feature_unsupported (t : Json) (k : String) (v : Json)
    (hkv : (k, v) ∈ t.fields)
    (h : findField (fieldsFor (kindOf t)) k = none ∨
      ∃ f defaults, findField (fieldsFor (kindOf t)) k = some f ∧ f.cls = .feature defaults ∧
        defaults.any v.same = false) :
    (tableNode t).unsupported ≠ [] := by
  intro hnil
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨hkind, hdecl⟩, -⟩ := hnil
  have hs : supportedNodeKind (kindOf t) = true := by
    cases hsk : supportedNodeKind (kindOf t) with
    | true => rfl
    | false => simp [tableNode, hsk] at hkind
  have hc : classify (fieldsFor (kindOf t)) "" t = [] := by
    simp only [tableNode, hs, ↓reduceIte, List.append_eq_nil_iff] at hdecl
    exact hdecl.1.1.1
  obtain ⟨f, hf, hdef⟩ := classify_nil _ _ _ hc k v hkv
  rcases h with hnone | ⟨f', defaults, hf', hcls, hany⟩
  · rw [hnone] at hf
    cases hf
  · rw [hf'] at hf
    cases hf
    rw [hdef defaults hcls] at hany
    cases hany

/-- 題名: Dataform のノードの入れ子の部分に対応範囲外のものがあれば、そのノードは対応範囲外の理由を持つ

**A table with anything reported about the objects inside it is never read as
supported.**

**テーブルの中のオブジェクト（`target`、`canonicalTarget`、`dependencyTargets` の要素、
`actionDescriptor` とその `columns` の要素）について、対応範囲の外にある理由が一つでも挙がる
テーブルは、対応しているノードとして読み取られることはない。** 規則が知らないキー（実行時に
コンパイルする設定 `actionDescriptor.compilationMode` など）は、入れ子の中にあっても読み飛ばされ
ない（`classifyAt_unknown`）。

変数:
* `t` — `tables` の要素。例: `actionDescriptor` に `compilationMode: "JIT"` を持つテーブル -/
theorem table_nested_unsupported (t : Json) (h : nestedUnsupported t ≠ []) :
    (tableNode t).unsupported ≠ [] := by
  intro hnil
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨hkind, hdecl⟩, -⟩ := hnil
  have hs : supportedNodeKind (kindOf t) = true := by
    cases hsk : supportedNodeKind (kindOf t) with
    | true => rfl
    | false => simp [tableNode, hsk] at hkind
  simp only [tableNode, hs, ↓reduceIte, List.append_eq_nil_iff] at hdecl
  exact h hdecl.1.1.2

/-- 補助定理: 書かれた値についての報告（`valueProblems`）が一つでもあるテーブルは、対応範囲外の理由を持つ。 -/
theorem table_value_unsupported (t : Json) (h : valueProblems t ≠ []) : (tableNode t).unsupported ≠ [] := by
  intro hnil
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨hkind, hdecl⟩, -⟩ := hnil
  have hs : supportedNodeKind (kindOf t) = true := by
    cases hsk : supportedNodeKind (kindOf t) with
    | true => rfl
    | false => simp [tableNode, hsk] at hkind
  simp only [tableNode, hs, ↓reduceIte, List.append_eq_nil_iff] at hdecl
  exact h hdecl.2.2.1

/-- 題名: 分割の式か列の名前の並びとして読めない文字列を `partitionBy` か `clusterBy` に持つ Dataform のテーブルは、対応範囲外の理由を持つ

**What is written into the creating statement is read, or the table is refused.** The tool writes both texts into
`CREATE OR REPLACE TABLE` as they are; a text with more than the expression could set an option there, or replace the query.

**`partitionBy` が BigQuery の文書にある分割の式の形でないか、`clusterBy` の要素が列の名前（`,` で区切った並びを含む）でないテーブルは、対応している
ノードとして読み取られない。** ツールは、どちらの文字列も、テーブルを作る文にそのまま書き込む。

変数:
* `t` — `tables` の要素。例: 分割のあるテーブル
* `s` — 書かれた文字列。例: `DATE(ts) OPTIONS(partition_expiration_days=30)` -/
theorem clause_text_unsupported (t : Json) (s : String)
    (h : ((bigqueryOf t).getStr? "partitionBy" = some s ∧ s ≠ "" ∧ partitionColumn s = none) ∨
      (s ∈ textsOf (bigqueryOf t) "clusterBy" ∧ clauseColumns s = none)) :
    (tableNode t).unsupported ≠ [] := by
  refine table_value_unsupported t fun hnil => ?_
  simp only [valueProblems, clauseProblems, clusterProblems, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hnil
  obtain ⟨⟨⟨⟨⟨⟨hp, hc, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hnil
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact hp s (by simp [h1]) (by simp [h2, h3])
  · exact hc.1 s h1 (by simp [h2])

/-- 題名: `additionalOptions` に、そのオプションが受け付けない値を持つ Dataform のテーブルは、対応範囲外の理由を持つ

1 つの値として読めない文字列（`optionValue`）も、この中に入る。

変数:
* `t` — `tables` の要素
* `o` — その `bigquery.additionalOptions` の値
* `k` — オプションの名前。例: `friendly_name`
* `s` — 書かれた文字列。例: `1) as select 2 --` -/
theorem option_text_unsupported (t o : Json) (k s : String) (ho : (bigqueryOf t).get? "additionalOptions" = some o) (hk : (k, .str s) ∈ o.fields)
    (hs : optionFits k s = false) : (tableNode t).unsupported ≠ [] := by
  refine table_nested_unsupported t fun hnil => ?_
  have hp : optionProblems o ≠ [] := by
    intro h
    have := List.filterMap_eq_nil_iff.1 h _ hk
    simp only [Json.str?, hs, Bool.false_eq_true, ite_false] at this
    split at this <;> cases this
  unfold nestedUnsupported at hnil
  have h1 := (List.append_eq_nil_iff.1 hnil).2
  rw [ho] at h1
  exact hp h1

/-- 題名: 更新の文に書き入れる場所を終わらせうる文字列を持つ Dataform の増分テーブルは、対応範囲外の理由を持つ

変数:
* `t` — `tables` の要素。例: 増分テーブル
* `x` — 書かれた設定の名前と文字列。例: `where` と `1 = 1) as x; drop table y --` -/
theorem written_text_unsupported (t : Json) (x : String × String) (h : x ∈ writtenTexts t) (hx : GoogleSql.Lex.standsAlone x.2 = false) :
    (tableNode t).unsupported ≠ [] := by
  refine table_value_unsupported t fun hnil => ?_
  unfold valueProblems at hnil
  have h1 := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 hnil).2).2
  unfold placedProblems at h1
  have h2 := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 h1) x h
  simp [hx] at h2

/-- 題名: 知らない値の `onSchemaChange` を持つ Dataform のテーブルは、対応範囲外の理由を持つ

変数:
* `t` — `tables` の要素。例: 増分テーブル
* `s` — 書かれた値。例: `RECREATE` -/
theorem schema_policy_unsupported (t : Json) (s : String) (h : t.getStr? "onSchemaChange" = some s) (hs : s ∉ schemaPolicies) :
    (tableNode t).unsupported ≠ [] := by
  refine table_value_unsupported t fun hnil => hs ?_
  unfold valueProblems at hnil
  have h1 := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 hnil).1).2
  unfold policyProblems at h1
  have h2 := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 h1) s (by simp [h])
  simpa using h2

/-- 意味: テーブルの中の、規則がキーを調べるオブジェクトの一覧（キーの表と値の組）。`target`、
`canonicalTarget`、`dependencyTargets` の要素、`actionDescriptor`、その `columns` の要素。

例: `target` と、`dependencyTargets` に 2 つの依存先を持つテーブルでは、3 つ。 -/
def nestedObjects (t : Json) : List (List Field × Json) :=
  ((t.get? "target").toList ++ (t.get? "canonicalTarget").toList).map (targetFields, ·) ++
  (((t.get? "dependencyTargets").bind Json.items?).getD []).map (targetFields, ·) ++
  (t.get? "actionDescriptor").toList.map (descriptorFields, ·) ++
  ((((t.get? "actionDescriptor").bind (·.get? "columns")).bind Json.items?).getD []).map
    (columnFields, ·) ++
  (t.get? "bigquery").toList.map (bigqueryFields (partitioned t), ·) ++
  ((bigqueryOf t).get? "additionalOptions").toList.map (optionsOf t, ·)

/-- 題名: Dataform のテーブルの中のどのオブジェクトに、知らないキー、使われている機能のキー、型の違う値があっても、そのノードは対応範囲外の理由を持つ

**テーブルの `target`、`canonicalTarget`、`dependencyTargets` の要素、`actionDescriptor`、その
`columns` の要素のどれかに、規則が知らないキーか、既定値以外の値を持つ機能のキーか、キーの表の期待と違う型の値があれば、その
テーブルは、対応しているノードとして読み取られない。** オブジェクトでない値も、必須のキーが無いときも同じである。

変数:
* `t` — `tables` の要素。例: `dependencyTargets` の要素にキー `region` を持つテーブル
* `table` — その中のオブジェクトのキーの表。例: `target` のキーの表
* `v` — その中のオブジェクト。例: `{"database": …, "region": "eu"}` -/
theorem table_nested_key_unsupported (t : Json) (table : List Field) (v : Json)
    (hv : (table, v) ∈ nestedObjects t) (h : Unaccepted table v) :
    (tableNode t).unsupported ≠ [] := by
  apply table_nested_unsupported
  intro hnil
  simp only [nestedUnsupported, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, -⟩ := hnil
  have at_ : ∀ (tb : List Field) (pre : String) (p : Json) (key : String), classifyAt tb pre p key = [] →
      v ∈ (p.get? key).toList → Unaccepted tb v → False := by
    intro tb pre p key hc hm hu
    cases hg : p.get? key with
    | none => simp [hg] at hm
    | some w =>
      have : v = w := by simpa [hg] using hm
      subst this
      exact classifyObject_unaccepted tb _ v hu (by simpa [classifyAt, hg] using hc)
  have items_ : ∀ (tb : List Field) (pre : String) (p : Json) (key : String),
      classifyItems tb pre p key = [] →
      v ∈ ((p.get? key).bind Json.items?).getD [] → Unaccepted tb v → False := by
    intro tb pre p key hc hm hu
    cases hg : p.get? key with
    | none => simp [hg] at hm
    | some w =>
      cases w with
      | arr xs =>
        have hm' : v ∈ xs := by simpa [hg, Json.items?] using hm
        simp only [classifyItems, hg, List.flatMap_eq_nil_iff] at hc
        exact classifyObject_unaccepted tb _ v hu (hc v hm')
      | _ => simp [hg, Json.items?] at hm
  simp only [nestedObjects, List.mem_append, List.mem_map, Prod.mk.injEq] at hv
  rcases hv with ((((⟨w, hw, rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩) | ⟨w, hw, rfl, rfl⟩) | ⟨w, hw, rfl, rfl⟩) |
    ⟨w, hw, rfl, rfl⟩) | ⟨w, hw, rfl, rfl⟩
  · rcases hw with hw | hw
    · exact at_ _ _ _ _ h1 hw h
    · exact at_ _ _ _ _ h2 hw h
  · exact items_ _ _ _ _ h3 hw h
  · exact at_ _ _ _ _ h4 hw h
  · refine items_ _ _ _ _ h5 ?_ h
    cases hd : t.get? "actionDescriptor" with
    | none => simp [hd] at hw
    | some d => simpa [hd] using hw
  · exact at_ _ _ _ _ h6 hw h
  · exact at_ _ _ _ _ h7 hw h

/-- 題名: Dataform の文書の操作・アサーション・そのほかの節の要素はノードとして、宣言はソースとして、どれも読み取られる

**Every operation, assertion, notebook, data preparation, property graph and declaration of the
document is read.** Together with `table_read`: no entry of a section of actions a run executes is
dropped. The only entries of these sections without a node are the disabled operations for which a run sends
nothing (`isStep`, `step_disabled`).

**文書の `operations`・`assertions`・`notebooks`・`dataPreparations`・`propertyGraphs` のどの要素に
ついても、読み取り結果に、その名前のノードがあり、`declarations` のどの要素の名前も、宣言された
ソースにある。** 例外は、何も送らない無効な操作で、ノードにならず、その依存先を、それに依存するアクションが引き継ぐ。操作の依存先からは、アサーションと単体テストを除き、無効にされていないアサーションを、順序だけの依存として別に持つ。操作のほかの
ノードの種別は、対応している種別ではない。単体テスト（`tests`）は、ふつうの実行では実行されないので、ノードにならない。

変数:
* `j` — コンパイル結果の文書。例: `dataform compile --json` の出力
* `a` — 節の要素。例: 操作 `op_purge_old_events`
* `n` — 対応する、読み取ったノード。例: 種別「操作」のノード
* `s` — そのほかの節の名前と種別の名前。例: `notebooks` と `notebook`
* `x` — その要素が挙げる対象。例: ノートブックの `target` -/
theorem actions_read (j : Json) :
    (∀ a ∈ entries j "operations", isStep j a = false → ∃ n ∈ (read j).extraction.content.nodes,
      n.name = nameOf a ∧ n.kind = .operation ∧
      n.declaredDeps = (readDeps j a).filter (¬ (orderingNames j).contains ·) ∧
      n.ordering = (readDeps j a).filter (stoppingNames j).contains) ∧
    (∀ a ∈ entries j "assertions", ∃ n ∈ (read j).extraction.content.nodes,
      n.name = nameOf a ∧ n.kind = .other "assertion" ∧ n.declaredDeps = readDeps j a) ∧
    (∀ s ∈ otherSections, ∀ a ∈ entries j s.1, ∀ x ∈ (a.get? "target").toList, ∀ name, targetName x = some name →
      ∃ n ∈ (read j).extraction.content.nodes, n.name = name ∧ n.kind = .other s.2 ∧ n.declaredDeps = readDeps j a) ∧
    ∀ a ∈ entries j "declarations", nameOf a ∈ (read j).extraction.content.sources := by
  refine ⟨fun a ha hs => ⟨(((operationNode a).dependingOn (readDeps j a)).orderedBy (orderingNames j) (stoppingNames j)).withReasons
        (sourceProblems j (readDeps j a)), ?_, rfl, rfl, rfl, rfl⟩,
    fun a ha => ⟨(assertionNode a).dependingOn (readDeps j a), ?_, rfl, rfl, rfl⟩, fun s hs a ha x hx name hn => ?_, fun a ha => ?_⟩
  · show _ ∈ nodes j
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simp [hs]⟩, rfl⟩)))
  · show _ ∈ nodes j
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩))
  · refine ⟨{ name, kind := .other s.2, aliases := [], declaredDeps := readDeps j a, compiledSql := none }, ?_, rfl, rfl, rfl⟩
    show _ ∈ nodes j
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hs, List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨_, List.mem_map.2 ⟨name, ?_, rfl⟩, rfl⟩⟩⟩)
    exact List.mem_eraseDups.2 (List.mem_filterMap.2 ⟨x, List.mem_append_left _ hx, hn⟩)
  · show nameOf a ∈ sources j
    exact List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩)

/-- 題名: ノードにしない Dataform の操作は、無効にされ、テーブルを作ると宣言されておらず、キーと名前について、ほかに対応範囲外の理由を持たないものに限る

変数:
* `j` — コンパイル結果の文書。例: `dataform compile --json` の出力
* `a` — `operations` の要素。例: `disabled: true` を書いた `op_purge`
* `x` — その操作のキーと名前についての、対応範囲外の理由。例: `disabled` と `true` -/
theorem step_disabled (j a : Json) (h : isStep j a = true) :
    (a.get? "disabled").bind Json.bool? = some true ∧ (a.get? "hasOutput").bind Json.bool? ≠ some true ∧
      ∀ x ∈ classify operationFields "" a ++ nestedUnsupported a ++ namePartProblems a, x.1 = "disabled" := by
  simp only [isStep, disabledStep, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
  exact ⟨by simpa using h1, by simpa using h2, fun x hx => by simpa using List.all_eq_true.1 h3 x hx⟩

/-- 題名: Dataform のアクションの依存先に無効な操作が残らなければ、依存先は、書かれた依存先から無効な操作を通って届く名前のうち、無効な操作でないもののすべてである

**No order is lost with a disabled operation.** Where a name of a disabled operation is left (a cycle), no node and no source has
it, and the document is rejected (`dangling_dependency_rejected`).

変数:
* `j` — コンパイル結果の文書。例: `dataform compile --json` の出力
* `a` — アクション。例: `op_purge` に依存するテーブル
* `x` — 名前。例: `op_purge` が依存する `raw.events` -/
theorem steps_handed_over (j a : Json) (h : ∀ d ∈ readDeps j a, (steps j).lookup d = none) (x : String) :
    x ∈ readDeps j a ↔ Handed (steps j) (depsOf a) x ∧ (steps j).lookup x = none :=
  passOn_exact _ _ _ h x

/-- 題名: 規則に合わない宣言に依存する Dataform のテーブルと操作は、対応範囲外の理由を持つ

宣言（ソース）の知らないキーなどは、それを読むアクションの理由になる。読まないアクションには影響しない。

変数:
* `j` — コンパイル結果の文書。例: `dataform compile --json` の出力
* `d` — 宣言。例: 知らないキー `region` を持つ `raw.orders`
* `ds` — `tables` か `operations` の要素の依存先の一覧。例: `[raw.orders]`
* `n` — もとのノード。例: そのテーブルのノード -/
theorem declaration_unsupported (j d : Json) (ds : List String) (hd : d ∈ entries j "declarations")
    (ht : nameOf d ∈ ds) (h : declarationProblems d ≠ []) (n : RawNode) :
    (n.withReasons (sourceProblems j ds)).unsupported ≠ [] := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
  refine List.ne_nil_of_mem ((RawNode.withReasons_unsupported _ n x).2 (.inr ?_))
  exact List.mem_flatMap.2 ⟨d, List.mem_filter.2 ⟨hd, by simpa using ht⟩, hx⟩

/-- 題名: Dataform のノードが送る SQL は、成果物に書かれた文字列そのもので、書かれた順のまま、本体の文の前後に置かれる

**What is sent around the query is what is written, in the order written**: only blank texts are
left out, as the tool does; a creation takes `preOps` and `postOps`, an update of an existing table
`incrementalPreOps` and `incrementalPostOps`; an operation is one job of its `queries`.

変数:
* `t` — `tables` の要素。例: `preOps` を持つ増分テーブル
* `a` — `operations` の要素。例: `queries` を 2 つ持つ操作 -/
theorem sends_written (t a : Json) (ht : supportedNodeKind (kindOf t) = true) :
    (tableNode t).runs.create = [((textsOf t "preOps").filter (!blankText ·)).map (.sql .before) ++ [.main] ++
        ((textsOf t "postOps").filter (!blankText ·)).map (.sql .after)] ∧
    (tableNode t).runs.refresh = (tableNode t).runs.create ∧
    (kindOf t ≠ .incremental → (tableNode t).runs.incremental = (tableNode t).runs.create) ∧
    (kindOf t = .incremental → (tableNode t).runs.incremental =
      [((textsOf t "incrementalPreOps").filter (!blankText ·)).map (.sql .before) ++ [.main] ++
        ((textsOf t "incrementalPostOps").filter (!blankText ·)).map (.sql .after)]) ∧
    ∀ path, ((operationNode a).runs.on path).flatten =
      ((textsOf a "queries").filter (!blankText ·)).map (.sql .operation) := by
  have hr : (tableNode t).runs = runsOf t := by simp [tableNode, ht]
  rw [hr]
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_, fun path => ?_⟩
  · unfold runsOf; split <;> rfl
  · unfold runsOf; split <;> rfl
  · simp [runsOf, h, Runs.always]
  · simp [runsOf, h, scriptJob, sent]
  · have : (operationNode a).runs.on path = (operationNode a).runs.create := by cases path <;> rfl
    rw [this]
    have one : ∀ l : List Piece, (if l.isEmpty then [] else [l]).flatten = l := by
      intro l; cases l <;> simp
    exact one _

/-- 題名: 確認する事実を伴う Dataform のテーブルの設定は、必ず、そのテーブルについての警告になる

変数:
* `j` — コンパイル結果の文書。例: `dataform compile --json` の出力
* `t` — `tables` の要素。例: `partitionBy` を持つテーブル
* `x` — 設定のキーと、確認する事実。例: `bigquery.partitionBy` と、既存のテーブルの分割が同じであること
* `w` — その警告。例: 種類 `setting_premise` の警告 -/
theorem premise_warned (j t : Json) (ht : t ∈ entries j "tables") (x : String × String) (hx : x ∈ tablePremises t) :
    ∃ w ∈ (read j).warnings, w.node = nameOf t ∧ w.confirm = x.2 := by
  refine ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨x, hx, rfl⟩⟩)), rfl, rfl⟩

/-- 題名: 確認する事実を伴う Dataform の操作と宣言の設定は、必ず、その操作か宣言についての警告になる

変数:
* `j` — コンパイル結果の文書。例: `dataform compile --json` の出力
* `a` — `operations` か `declarations` の要素。例: 列にポリシータグの付いたソースの宣言
* `x` — 設定のキーと、確認する事実。例: `actionDescriptor.columns.bigqueryPolicyTags` と、列をそのまま読めること
* `w` — その警告。例: 種類 `setting_premise` の警告 -/
theorem action_premise_warned (j a : Json) (x : String × String)
    (h : (a ∈ entries j "operations" ∧ x ∈ operationPremises a) ∨ (a ∈ entries j "declarations" ∧ x ∈ declarationPremises a)) :
    ∃ w ∈ (read j).warnings, w.node = nameOf a ∧ w.confirm = x.2 := by
  rcases h with ⟨ha, hx⟩ | ⟨ha, hx⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨x, hx, rfl⟩⟩))), rfl, rfl⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨x, hx, rfl⟩⟩)))), rfl, rfl⟩

/-- 題名: 絞り込みが必須の Dataform のテーブルに依存するテーブルと操作には、どれを読むかを述べた警告が必ず付く

変数:
* `j` — コンパイル結果の文書。例: `dataform compile --json` の出力
* `t` — 絞り込みが必須のテーブル。例: `requirePartitionFilter` を持つ `mart.events`
* `a` — それに依存するテーブルか操作。例: `mart.daily`
* `w` — その警告。例: 対象が `p.mart.daily: reads p.mart.events` の警告 -/
theorem filter_reader_warned (j t a : Json) (ht : t ∈ entries j "tables") (hr : requiresFilter t = true)
    (ha : a ∈ entries j "tables" ∨ a ∈ entries j "operations") (hd : nameOf t ∈ readDeps j a) :
    ∃ w ∈ (read j).warnings, w.node = nameOf a ∧ w.subject = nameOf a ++ ": reads " ++ nameOf t := by
  have hf : (filteredTables j).contains (nameOf t) = true :=
    List.contains_iff_mem.2 (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, hr⟩, rfl⟩)
  exact ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨a, List.mem_append.2 ha, List.mem_map.2 ⟨nameOf t, List.mem_filter.2 ⟨hd, hf⟩, rfl⟩⟩))))), rfl, rfl⟩

/-- 題名: コンパイラが誤りを報告している Dataform の文書は、使えないとされる

**A document in which the compiler reported errors is unusable.**

**コンパイラが誤りを報告している文書（`graphErrors` が空でない）は、「使えない」とされる。**

変数:
* `j` — コンパイル結果の文書（オブジェクト）。例: 参照先の無いテーブルを含むプロジェクトの出力
* `g` — その `graphErrors` の値。例: `compilationErrors` の一覧を持つオブジェクト -/
theorem graph_errors_unusable (j : Json) (g : Json) (hg : j.get? "graphErrors" = some g)
    (hne : g.fields.isEmpty = false) : (read j).malformed ≠ [] := by
  show malformed j ≠ []
  unfold malformed
  split
  · simp
  · simp [hg, hne]

/-- 題名: 名前にプロジェクトの無い Dataform の文書は、使えないとされる

変数:
* `j` — コンパイル結果の文書。例: 既定のプロジェクトを設定していないプロジェクトの出力 -/
theorem project_missing_unusable (j : Json) (h : withoutProject j ≠ []) : (read j).malformed ≠ [] := by
  show malformed j ≠ []
  unfold malformed
  split
  · simp
  · intro hnil
    have hp : projectProblems j = [] := (List.append_eq_nil_iff.1 hnil).2
    cases hw : withoutProject j with
    | nil => exact h hw
    | cons n ns => simp [projectProblems, hw] at hp

/-- 題名: 調べた版でない Dataform の文書の読み取りは、版を確認したとは報告されず、版が未確認であることの警告が必ず付く

**A document of a core version that was not examined is always read with the warning
"compatibility assumed, not confirmed".** No version is refused for its number alone, and
none but the examined one is read without the warning.

**ツールの版が、調べた版（3.2.1）でない文書の読み取りには、版が確認されていないことの警告
（`version_not_confirmed`）が必ずあり、「版を確認した」とは報告されない。** 版の番号だけを理由に
文書を拒否することはしない（知らないキー・形の違いは、キーの表が別に拒否する）。確認していない版を
確認した版として報告することもない。

変数:
* `j` — コンパイル結果の文書。例: `dataformCoreVersion` が `3.3.0` の文書
* `w` — その警告。例: 対象が `dataform 3.3.0` の警告 -/
theorem unconfirmed_version_warned (j : Json) (h : confirmedVersions.contains (version j) = false) :
    (read j).versionConfirmed = false ∧
      ∃ w ∈ (read j).warnings, w.code = "version_not_confirmed" := by
  refine ⟨h, ?_⟩
  show ∃ w ∈ warnings j, _
  unfold warnings
  rw [h]
  exact ⟨_, List.mem_append_left _ (List.mem_singleton.2 rfl), rfl⟩

/-- 題名: Dataform の実行時にコンパイルされるテーブルは、更新の宣言を持たない対応範囲外のノードとして読み取られ、SQL を jitCode から作らない

**What the declaration of a table compiled at run time gives is never a supported node, and no SQL is read for it
from `jitCode`.** The one form that becomes a table afterwards, with its program and without SQL, is `isJitTable` (`jit_table_read`).

**実行時にコンパイルされるテーブル（`isJit`）の宣言だけからは、対応しているノードは作られない。** 通常のテーブルだけは、この後で、
プログラムを持つテーブルに直される（`atRun`、`jit_table_read`）。宣言から読み取った時点の種別は「その他」（実行時にコンパイルされる、という名前）で、対応範囲の外にある理由が必ず付き、
更新の宣言を持たず、作成のクエリは `query` に書かれたもの（無ければ「なし」）のままである:
`jitCode` から SQL を作ることはしない。

変数:
* `t` — `tables` の要素。例: `jitCode` を持ち `query` を持たないテーブル -/
theorem jit_unsupported (t : Json) (h : isJit t = true) :
    (tableNode t).kind = .other jitKind ∧ (tableNode t).unsupported ≠ [] ∧
      (tableNode t).incremental = none ∧ (tableNode t).compiledSql = t.getStr? "query" := by
  have hk : kindOf t = .other jitKind := by simp [kindOf, h]
  refine ⟨hk, ?_, by simp [tableNode, hk], rfl⟩
  simp [RawNode.unsupported, tableNode, hk, supportedNodeKind]

/-- 意味: 文書のツールの版（`dataformCoreVersion`）の値だけを `v` に置き換えたもの。そのキーが無ければ、
何も変えない。

例: 版が `3.2.1` の文書から、版だけが `3.3.0` の文書。 -/
def withVersion (j : Json) (v : String) : Json :=
  match j with
  | .obj fs => .obj (fs.map fun kv =>
      if kv.1 = "dataformCoreVersion" then (kv.1, .str v) else kv)
  | j => j

theorem withVersion_get (j : Json) (v k : String) : (withVersion j v).get? k =
    if k = "dataformCoreVersion" then (j.get? k).map fun _ => .str v else j.get? k := by
  cases j with
  | obj fs =>
    simp only [withVersion, Json.get?, Json.fields]
    induction fs with
    | nil => simp
    | cons kv fs ih =>
      obtain ⟨a, x⟩ := kv
      simp only [List.map_cons, List.lookup_cons]
      by_cases ha : a = "dataformCoreVersion"
      · subst ha
        by_cases hk : k = "dataformCoreVersion"
        · simp [hk]
        · have hb : (k == "dataformCoreVersion") = false := by simpa using hk
          simp only [↓reduceIte, List.lookup_cons, hb, hk] at ih ⊢
          exact ih
      · simp only [ha, ↓reduceIte, List.lookup_cons]
        cases hb : k == a with
        | false => exact ih
        | true =>
          have hka : k = a := by simpa using hb
          have hk : k ≠ "dataformCoreVersion" := fun h => ha (hka ▸ h)
          simp [hk]
  | _ => simp [withVersion, Json.get?, Json.fields]

theorem withVersion_entries (j : Json) (v k : String) (hk : k ≠ "dataformCoreVersion") :
    entries (withVersion j v) k = entries j k := by
  simp [entries, withVersion_get, hk]

theorem withVersion_classify (j : Json) (v : String) :
    classify topFields "" (withVersion j v) = classify topFields "" j := by
  cases j with
  | obj fs =>
    simp only [withVersion, classify, Json.fields, List.flatMap_map]
    congr 1
    funext kv
    by_cases hk : kv.1 = "dataformCoreVersion"
    · simp [hk, classifyKey, findField, topFields]
    · simp [hk]
  | _ => rfl

theorem version_named (j : Json) (h : malformed j = []) : namesVersion (version j) = true := by
  cases hn : namesVersion (version j) with
  | true => rfl
  | false => cases hj : j.isObj <;> simp [malformed, hj, hn] at h

theorem withVersion_version (j : Json) (v : String) (hn : namesVersion (version j) = true) :
    version (withVersion j v) = v := by
  cases hg : j.get? "dataformCoreVersion" with
  | none => simp [version, Json.getStr?, hg, namesVersion] at hn
  | some x => simp [version, Json.getStr?, withVersion_get, hg, Json.str?]

/-- 題名: 受け付けられる Dataform の文書は、ツールの版の値だけを、数字を含むほかの値に変えても受け付けられ、ツールが更新の前後に送る SQL の選び方が同じ版の間では、読み取る内容も変わらない

**使えない理由の無い文書のツールの版の値を、数字を含むほかのどの値に変えても、使えない理由は無いまま
で、成果物の全体について対応範囲外のものも変わらない。読み取ったノードとソースも、2 つの版がどちらも 1.4.8 より後か、どちらもそうでなければ、
変わらない。** 1.4.8 までの版では、ツールが更新の前後に `preOps` と `postOps` を送る。その境をまたぐと、2 組の一覧が違う増分テーブルに、
対応範囲外の理由が付くか、無くなる（`operationsByVersion`）。版の番号の値だけを理由に文書を拒否することは無い。版が確かめたものでなければ、警告が付く
（`unconfirmed_version_warned`）。

変数:
* `j` — コンパイル結果の文書。例: 版が `3.2.1` の文書
* `v` — 別の版の値。例: `3.3.0` -/
theorem version_alone_accepted (j : Json) (v : String) (hv : namesVersion v = true)
    (h : (read j).malformed = []) :
    (read (withVersion j v)).malformed = [] ∧
      (read (withVersion j v)).unsupported = (read j).unsupported ∧
      (usesUpdateOperations v = usesUpdateOperations (version j) →
        (read (withVersion j v)).extraction.content = (read j).extraction.content) := by
  have e1 := withVersion_entries j v "tables" (by decide)
  have e2 := withVersion_entries j v "operations" (by decide)
  have e3 := withVersion_entries j v "assertions" (by decide)
  have e4 := withVersion_entries j v "declarations" (by decide)
  have e5 := withVersion_entries j v "tests" (by decide)
  have e6 := withVersion_entries j v "notebooks" (by decide)
  have e7 := withVersion_entries j v "dataPreparations" (by decide)
  have e8 := withVersion_entries j v "propertyGraphs" (by decide)
  have e9 : projectProblems (withVersion j v) = projectProblems j := by
    simp only [projectProblems, withoutProject, e1, e2, e3, e4]
  have g1 : (withVersion j v).get? "projectConfig" = j.get? "projectConfig" := by
    simp [withVersion_get]
  have g2 : (withVersion j v).get? "graphErrors" = j.get? "graphErrors" := by
    simp [withVersion_get]
  refine ⟨?_, ?_, ?_⟩
  · show malformed (withVersion j v) = []
    have h : malformed j = [] := h
    have ho : j.isObj = true := by
      cases hj : j.isObj with
      | true => rfl
      | false => simp [malformed, hj] at h
    have ho' : (withVersion j v).isObj = true := by
      cases j <;> simp_all [Json.isObj, withVersion]
    unfold malformed at h ⊢
    simp only [ho, ho', Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_eq_nil_iff,
      e1, e2, e3, e4, e9, g1, g2] at h ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    · simp only [shapeProblems, List.flatMap_eq_nil_iff] at h1 ⊢
      intro f hf
      have := h1 f hf
      rw [withVersion_get]
      by_cases hk : f.key = "dataformCoreVersion"
      · have hs : f.shape (.str v) = true := by
          simp only [topFields, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | (exact absurd hk (by decide)) | rfl
        simp only [hk, ↓reduceIte] at this ⊢
        cases hg : j.get? "dataformCoreVersion" with
        | none => simpa [hg] using this
        | some x => simp [hs]
      · simpa [hk] using this
    · have hver : version (withVersion j v) = v := by
        have hn : namesVersion (version j) = true := by
          cases hn : namesVersion (version j) with
          | true => rfl
          | false => simp [hn] at h2
        cases hg : j.get? "dataformCoreVersion" with
        | none => simp [version, Json.getStr?, hg, namesVersion] at hn
        | some x => simp [version, Json.getStr?, withVersion_get, hg, Json.str?]
      simp [hver, hv]
  · show unsupported (withVersion j v) = unsupported j
    simp only [unsupported, withVersion_classify, g1]
  · intro hu
    have hv' : version (withVersion j v) = v := withVersion_version j v (version_named j h)
    have e0 : ∀ t, operationsByVersion (withVersion j v) t = operationsByVersion j t := fun t => by
      simp only [operationsByVersion, hv', hu]
    show (⟨nodes (withVersion j v), sources (withVersion j v)⟩ : Content) = ⟨nodes j, sources j⟩
    have hn : allNames (withVersion j v) = allNames j := by
      simp only [allNames, otherSections, List.flatMap_cons, List.flatMap_nil, e1, e2, e3, e4, e5, e6, e7, e8]
    have hi : isStep (withVersion j v) = isStep j := by
      funext a
      simp only [isStep, hn]
    have hst : steps (withVersion j v) = steps j := by
      unfold steps
      rw [hi, e2]
    have hr : isResting (withVersion j v) = isResting j := by
      funext a
      simp only [isResting, hn]
    have e10 : ∀ t n, atRun (withVersion j v) t n = atRun j t n := fun t n => by
      have hx : jitText (withVersion j v) t = jitText j t := by simp [jitText, withVersion_get]
      simp only [atRun, hx]
    simp only [nodes, hst, hi, hr, sources, restingNames, orderingNames, stoppingNames, sourceProblems, e0, e10, otherSections, List.flatMap_cons, List.flatMap_nil,
      e1, e2, e3, e4, e5, e6, e7, e8]

end Flowtract.Adapter.Dataform
