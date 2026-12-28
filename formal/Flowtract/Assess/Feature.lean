import Flowtract.Adapter.Read
import Flowtract.Assess.Vocabulary
import Flowtract.GoogleSql.PlainWords

/-!
# Flowtract.Assess.Feature — the closed type of what an assessment names

What an assessment finds in a pipeline is named by a value of `Feature`. The type is
**closed**: its values are positions in the fixed lists of `Flowtract.Assess.Vocabulary`,
the keys of the reading rules of Dataform and dbt (`Flowtract.Adapter`), and a few
enumerations. No constructor carries a text. A name that is found in a pipeline and is in no
list becomes "function defined by a user", "another setting" and so on, and the name is gone. A summary
that is built from features therefore cannot contain a name, a literal, a comment or a path
of the user, whatever the SQL contains (`Flowtract.Assess.Summary`).
-/

namespace Flowtract.Assess

/-- 意味: 決まった語の一覧 `table` の中の 1 語。一覧の中の位置だけを持ち、文字は持たない。 -/
structure Word (table : List String) where
  place : Fin table.length
  deriving DecidableEq

/-- 意味: 語の文字。一覧から引く。 -/
def Word.text {table : List String} (w : Word table) : String := table.get w.place

/-- 意味: 文字 `s` の、一覧の中の位置。一覧に無ければ「なし」。 -/
def Word.find? (table : List String) (s : String) : Option (Word table) :=
  (table.finIdxOf? s).map Word.mk

/-- 題名: 語の文字は、必ず一覧の中にある -/
theorem Word.text_mem {table : List String} (w : Word table) : w.text ∈ table :=
  List.get_mem table w.place

/-- 意味: すべての語。一覧の順。 -/
def Word.all (table : List String) : List (Word table) := (List.finRange table.length).map Word.mk

theorem Word.mem_all {table : List String} (w : Word table) : w ∈ Word.all table :=
  List.mem_map.2 ⟨w.place, List.mem_finRange _, rfl⟩

/-- 意味: ノードの種類。成果物の読み取り（`Adapter`）が付けた種別を、決まった種類に分けたもの。 -/
inductive NodeSort where
  | table | view | incremental
  /-- A dbt model that is incremental and whose further compile results were not given. -/
  | incrementalIncomplete
  | materializedView
  /-- A Dataform table compiled at run time. -/
  | compiledAtRunTime
  | snapshot | ephemeral | pythonModel | operation | test | otherSort
  deriving DecidableEq, Repr

namespace NodeSort

def all : List NodeSort :=
  [.table, .view, .incremental, .incrementalIncomplete, .materializedView, .compiledAtRunTime,
    .snapshot, .ephemeral, .pythonModel, .operation, .test, .otherSort]

def name : NodeSort → String
  | .table => "table"
  | .view => "view"
  | .incremental => "incremental table"
  | .incrementalIncomplete => "incremental model without its further compile results"
  | .materializedView => "materialized view"
  | .compiledAtRunTime => "table compiled at run time"
  | .snapshot => "snapshot"
  | .ephemeral => "ephemeral model"
  | .pythonModel => "python model"
  | .operation => "operation"
  | .test => "test or assertion"
  | .otherSort => "other"

/-- 意味: 読み取ったノードの種別から、種類を決める。知らない種別は「その他」。 -/
def of (k : Dependency.NodeKind) : NodeSort :=
  match k with
  | .table => .table
  | .view => .view
  | .incremental => .incremental
  | .materializedView => .materializedView
  | .operation => .operation
  | .other s =>
    if Adapter.missingResultKind (.other s) then .incrementalIncomplete
    else if s = Adapter.Dataform.jitKind then .compiledAtRunTime
    else if s = "snapshot" then .snapshot
    else if s = "model/ephemeral/sql" then .ephemeral
    else if s.startsWith "model/" && s.endsWith "/python" then .pythonModel
    else if s = "assertion" ∨ s = "test" ∨ s = "unit_tests" then .test
    else .otherSort

/-- 意味: このノードが、ほかの処理や人が読むテーブルやビューを作るものか。操作・テスト・分析用の
項目などは偽。最終テーブルの一覧を作るときに使う。 -/
def buildsRelation : NodeSort → Bool
  | .operation | .test | .otherSort | .ephemeral => false
  | _ => true

theorem mem_all (s : NodeSort) : s ∈ all := by cases s <;> decide

end NodeSort

/-- 意味: 構文・関数・型の名前では表せない、妨げの種類。 -/
inductive Matter where
  /-- An external input table without a schema. -/
  | missingSchema
  /-- A table the SQL reads and the project does not know. -/
  | unknownTable
  /-- The output columns of an upstream node are not known. -/
  | upstreamColumns
  /-- The query was examined with columns that the given metadata state for a table of the project, because its SQL does not show them. -/
  | assumedColumns
  /-- The query was examined with columns that rest on the types a statement of the project writes for a function without a contract. -/
  | statedColumns
  /-- A compile result of dbt that is needed was not given. -/
  | missingCompileResult
  /-- The node has no compiled SQL. -/
  | missingSql
  /-- The analyzer rejects the statement. -/
  | rejected
  /-- The name of the node is used by more than one node. -/
  | duplicateNode
  /-- The node declares a dependency that is neither a node nor a declared source. -/
  | undeclaredDependency
  /-- The name of the node is also the name of a declared source. -/
  | nodeAndSource
  /-- The declaration of an incremental update is incomplete, or on a node of another kind. -/
  | updateDeclaration
  /-- The node depends on itself, directly or through other nodes. -/
  | dependencyCycle
  /-- The node depends on a node with a defect in the artifact. -/
  | defectiveDependency
  /-- An operation makes a declared input table with other columns than are declared. -/
  | wrongDeclaration
  /-- The SQL reads a table that is not among the declared dependencies, and none of the following says why. -/
  | dependencies
  /-- The SQL reads a table that the project makes only after the node. -/
  | previousRead
  /-- The SQL reads a table of the project, and no declared order says which of the two nodes runs first. -/
  | unorderedRead
  /-- The query that creates a table reads it, and an earlier statement of the node makes it. -/
  | ownTableMade
  /-- The table of the node is read before anything is seen to make it. -/
  | ownTableAbsent
  /-- The table of the node is read, and what the artifact shows does not tell whether something makes it first. -/
  | ownTableUnsure
  /-- The SQL reads a view in which BigQuery describes tables or jobs. -/
  | metadataView
  /-- The kind of the node has no meaning in the model. -/
  | nodeKind
  /-- The incremental update of a node could not be converted. -/
  | incrementalUpdate
  /-- The tool sends other SQL beside the query of the node, or a column is declared NOT NULL. -/
  | surroundingSql
  /-- The declared update method has no meaning in the model. -/
  | updateMethod
  /-- A setting of the whole artifact has no meaning in the model. -/
  | artifact
  /-- A type the analyzer cannot be given in a catalog. -/
  | unknownType
  /-- The conversion refuses the statement or the target for a reason of its own. -/
  | conversion
  /-- The conversion finds the input of the target unusable. -/
  | unusableInput
  /-- A model that no external contract of the project names. -/
  | missingContract
  /-- A call that differs from the external contract of its function. -/
  | contractMismatch
  /-- A declaration (of a contract) that the analyzer cannot be given. -/
  | declaration
  /-- The list of the declared contracts cannot be used, so that no query at all is analysed. -/
  | contractList
  /-- The table given to an external table function has columns the declaration cannot take. -/
  | externalTableColumns
  /-- The name of a table, or of an external function or model, is not written as it is declared. -/
  | spelling
  /-- A constant that is not written in an accepted form. -/
  | constantForm
  /-- An operation on types for which no meaning is defined. -/
  | typeOperation
  /-- A name or type of an output column that cannot be stored. -/
  | outputColumn
  /-- A statement nested deeper than the reader follows. -/
  | nesting
  /-- A statement larger than Flowtract follows once its common table expressions are in place. -/
  | size
  /-- A statement of a kind, or on a table, that Flowtract does not follow. -/
  | statement
  /-- `SAFE.` before a function whose meaning only a contract can give. -/
  | safeCall
  /-- A part of a dbt microbatch model that no artifact shows or no rule covers. -/
  | microbatch
  /-- A part of an analysed statement whose inside was not examined for every obstacle. -/
  | notExamined
  /-- Flowtract itself could not do its work on this part. -/
  | toolFailure
  deriving DecidableEq, Repr

namespace Matter

def all : List Matter :=
  [.missingSchema, .unknownTable, .upstreamColumns, .assumedColumns, .statedColumns, .missingCompileResult, .missingSql, .rejected,
    .duplicateNode, .undeclaredDependency, .nodeAndSource, .updateDeclaration, .dependencyCycle, .defectiveDependency, .wrongDeclaration,
    .dependencies, .previousRead, .unorderedRead, .ownTableMade, .ownTableAbsent, .ownTableUnsure, .metadataView, .nodeKind, .incrementalUpdate, .surroundingSql, .updateMethod, .artifact, .unknownType, .conversion, .unusableInput,
    .missingContract, .contractMismatch, .declaration, .contractList, .externalTableColumns, .spelling, .constantForm,
    .typeOperation, .outputColumn, .nesting, .size, .statement, .safeCall, .microbatch, .notExamined, .toolFailure]

def name : Matter → String
  | .missingSchema => "schema of an external input table not given"
  | .unknownTable => "table that is neither a node nor a declared source"
  | .upstreamColumns => "output columns of an upstream node not known"
  | .assumedColumns => "examined with assumed columns of a table of the project"
  | .statedColumns => "examined with columns that rest on a function without an external contract"
  | .missingCompileResult => "compile result not given"
  | .missingSql => "no compiled SQL"
  | .rejected => "statement rejected by the analyzer"
  | .duplicateNode => "name used by more than one node"
  | .undeclaredDependency => "dependency on something that is neither a node nor a declared source"
  | .nodeAndSource => "name of both a node and a declared source"
  | .updateDeclaration => "incomplete or unusable declaration of an incremental update"
  | .dependencyCycle => "dependency cycle"
  | .defectiveDependency => "dependency on a node with a defect"
  | .wrongDeclaration => "declared columns that differ from those an operation makes"
  | .dependencies => "table read, or function of the project called, without a declared dependency"
  | .previousRead => "read of a table that the project makes only after the node"
  | .unorderedRead => "read of a table of the project without a declared order"
  | .ownTableMade => "creation query that reads its own table after an earlier statement made it"
  | .ownTableAbsent => "read of the node's own table that nothing is seen to make first"
  | .ownTableUnsure => "read of the node's own table that something else may make first"
  | .metadataView => "view in which BigQuery describes tables or jobs (INFORMATION_SCHEMA)"
  | .nodeKind => "kind of node without a formal meaning"
  | .incrementalUpdate => "incremental update"
  | .surroundingSql => "SQL sent before or after the query, or a column declared NOT NULL"
  | .updateMethod => "update method without a formal meaning"
  | .artifact => "setting of the whole project"
  | .unknownType => "column type unknown to the analyzer"
  | .conversion => "refused by the conversion as a whole"
  | .unusableInput => "input found unusable by the conversion"
  | .missingContract => "model or program without an external contract"
  | .contractMismatch => "call that differs from its external contract"
  | .declaration => "declaration the analyzer cannot be given"
  | .contractList => "external contracts of the project that cannot be used as they are declared"
  | .externalTableColumns => "columns of a table given to an external table function"
  | .spelling => "name of a table, external function or model not written as declared"
  | .constantForm => "constant in a form that is not accepted"
  | .typeOperation => "operation on types without a defined meaning"
  | .outputColumn => "output column that cannot be stored under its name or type"
  | .nesting => "statement nested deeper than the reader follows"
  | .size => "statement too large with its common table expressions in place"
  | .statement => "statement of a kind, or on a table, that is not followed"
  | .safeCall => "SAFE. before a function whose meaning an external contract, or a definition in SQL, gives"
  | .microbatch => "part of a dbt microbatch model that is not known or not supported"
  | .notExamined => "part of a statement that was not examined in full"
  | .toolFailure => "failure of the tool"

theorem mem_all (m : Matter) : m ∈ all := by cases m <;> decide

end Matter

/-- 意味: 読み取りの規則の表のうち、「意味を定めていない機能」のキーの名前。 -/
def featureKeys (pre : String) (table : List Adapter.Field) : List String :=
  table.filterMap fun f =>
    match f.cls with
    | .feature _ => some (pre ++ f.key)
    | _ => none

/-- 意味: 設定の名前の一覧。Dataform と dbt の成果物の読み取り規則の表そのものから作る（この一覧の
ために書き写した名前は無い）。 -/
def settingNames : List String :=
  (featureKeys "" Adapter.Dataform.topFields ++
    featureKeys "projectConfig." Adapter.Dataform.projectFields ++
    featureKeys "" (Adapter.Dataform.fieldsFor .incremental) ++
    featureKeys "" (Adapter.Dataform.fieldsFor .table) ++ featureKeys "" Adapter.Dataform.jitFields ++
    featureKeys "" (Adapter.Dataform.fieldsFor .materializedView) ++
    featureKeys "" Adapter.Dbt.topFields ++ featureKeys "metadata." Adapter.Dbt.metadataFields ++
    featureKeys "" Adapter.Dbt.nodeFields ++
    featureKeys "config." (Adapter.Dbt.withLater (Adapter.Dbt.configFields .incremental)) ++
    featureKeys "config." (Adapter.Dbt.withLater (Adapter.Dbt.configFields .table)) ++
    featureKeys "config." (Adapter.Dbt.withLater (Adapter.Dbt.configFields .materializedView)) ++
    featureKeys "bigquery." (Adapter.Dataform.bigqueryFields true) ++ featureKeys "bigquery." (Adapter.Dataform.bigqueryFields false) ++
    featureKeys "config.partition_by." Adapter.Dbt.partitionFields ++ featureKeys "config.contract." Adapter.Dbt.contractFields).eraseDups

/-- 意味: 数える構文の名前の全体。 -/
def allConstructNames : List String := constructNames ++ extraConstructNames

/-- What an assessment can name. Closed: no constructor carries a text.

意味: 診断が名指しできるもの。決まった一覧の中の語か、決まった種類だけからなる。どの構成子も文字を
持たない。一覧に無い名前は「そのほかの関数」などになり、名前は失われる。

例: `JOIN` は「構文 `join_scan`」。社内で定義した関数 `my_dataset.my_fn` は「利用者が定義した関数」。 -/
inductive Feature where
  | matter (m : Matter)
  | construct (w : Word allConstructNames)
  | function (w : Word functionNames)
  | operator (w : Word operatorNames)
  | type (w : Word typeNames)
  | setting (w : Word settingNames)
  /-- A kind of statement that no construct names. -/
  | statement (w : Word statementNames)
  /-- An option of the signature of a called function that the conversion has no rule for. -/
  | signatureOption (w : Word signatureOptionNames)
  /-- A function that is named by a path which is not one of the public names: a function
  the user or somebody else defined. -/
  | userFunction
  /-- A function named by one word that neither the analyzer nor the public names know: defined
  by the user (`CREATE TEMP FUNCTION`), or newer than the lists. -/
  | unknownFunction
  | otherConstruct
  /-- A function the analyzer knows and the list of names does not. -/
  | otherFunction
  | otherType
  | otherSetting
  deriving DecidableEq

namespace Feature

def all : List Feature :=
  Matter.all.map .matter ++ (Word.all _).map .construct ++ (Word.all _).map .function ++
    (Word.all _).map .operator ++ (Word.all _).map .type ++ (Word.all _).map .setting ++ (Word.all _).map .statement ++
    (Word.all _).map .signatureOption ++
    [.userFunction, .unknownFunction, .otherConstruct, .otherFunction, .otherType, .otherSetting]

/-- 意味: 名前（種類と語）。決まった文字だけからなる。 -/
def name : Feature → String
  | .matter m => m.name
  | .construct w => "construct " ++ w.text
  | .function w => "function " ++ w.text
  | .operator w => "operator " ++ w.text
  | .type w => "type " ++ w.text
  | .setting w => "setting " ++ w.text
  | .statement w => "statement " ++ w.text
  | .signatureOption w => "signature option " ++ w.text
  | .userFunction => "function defined by a user"
  | .unknownFunction => "function neither the analyzer nor the public names know"
  | .otherConstruct => "another construct"
  | .otherFunction => "function known to the analyzer, without a name in this list"
  | .otherType => "another type"
  | .otherSetting => "another setting"

/-- 意味: SQL を書く人が使う言葉（決まった対応表 `plainWords` にあれば）。 -/
def words : Feature → Option String
  | .construct w =>
    match w.text with
    | "pseudo_column" => some "_PARTITIONTIME, _PARTITIONDATE, _TABLE_SUFFIX or _FILE_NAME"
    | "having_modifier" => some "HAVING MAX or HAVING MIN in an aggregate"
    | "null_handling_modifier" => some "IGNORE NULLS or RESPECT NULLS"
    | "recursive" => some "WITH RECURSIVE"
    | "lambda" => some "a function written as an argument, e -> ..., or another argument that is no value"
    | "format" => some "CAST with FORMAT"
    | "is_value_table" => some "SELECT AS STRUCT or SELECT AS VALUE"
    | _ => GoogleSql.plainWords.lookup ("resolved_" ++ w.text ++ "_node")
  | .operator w => GoogleSql.plainWords.lookup ("GoogleSQL:$" ++ w.text)
  | .type w => if w.text = "ENUM" then some "a keyword as an argument, such as the date part DAY" else none
  | .signatureOption _ => some "a property of the signature of a function the query calls"
  | _ => none

/-- 題名: 診断が名指しできるものは、決まった有限の一覧で尽くされる -/
theorem mem_all (f : Feature) : f ∈ all := by
  unfold all
  cases f <;> simp [Matter.mem_all, Word.mem_all]

/-! ## Looking a found name up

These functions take a text that was found in a pipeline and return a feature. The text is
compared with the lists and does not get into the result. -/

/-- 意味: 先頭が `p` なら、それを除いた残り。 -/
def after? (p s : String) : Option String :=
  if p.toList.isPrefixOf s.toList then some (String.ofList (s.toList.drop p.toList.length)) else none

/-- 意味: 解析器のノードの種類の名前から、`resolved_` と `_node` を除く。 -/
def armCore (arm : String) : String :=
  match after? "resolved_" arm with
  | none => arm
  | some rest => String.ofList ((after? "edon_" (String.ofList rest.toList.reverse)).getD
      (String.ofList rest.toList.reverse)).toList.reverse

/-- 意味: ASCII の小文字を大文字にする。 -/
def upper (s : String) : String := String.ofList (s.toList.map Char.toUpper)

/-- 意味: 解析器の答えのノードの種類の名前から。 -/
def ofArm (arm : String) : Feature :=
  -- the analyzer names some kinds by their base as well (`aggregate_scan_base`): one construct, one name
  let core := armCore arm
  let plain := ((after? "esab_" (String.ofList core.toList.reverse)).map fun r => String.ofList r.toList.reverse).getD core
  match (Word.find? allConstructNames plain).or (Word.find? allConstructNames core) with
  | some w => .construct w
  | none => .otherConstruct

/-- The name of a message in the form the kinds have: `ResolvedWindowFrame` is `window_frame`. -/
def snake : Bool → List Char → List Char
  | _, [] => []
  | low, c :: cs => (if low && c.isUpper then ['_'] else []) ++ c.toLower :: snake c.isLower cs

/-- 意味: 解析器の答えのメッセージの名前（`ResolvedWindowFrame` など）から。 -/
def ofMessage (m : String) : Feature :=
  let m := (after? "googlesql." m).getD m
  let m := (after? "Resolved" m).getD m
  let m := ((after? "otorP" (String.ofList m.toList.reverse)).map fun r => String.ofList r.toList.reverse).getD m
  ofArm (String.ofList (snake false m.toList))

/-- 意味: 型の名前から。解析器の `DOUBLE` は `FLOAT64`。 -/
def ofType (kind : String) : Feature :=
  match Word.find? typeNames (if kind = "DOUBLE" then "FLOAT64" else kind) with
  | some w => .type w
  | none => .otherType

/-- 意味: 関数の名前を、`SAFE.` を除いて一覧で引く。大文字と小文字は区別しない。 -/
def function? (name : String) : Option Feature :=
  let name := upper name
  (Word.find? functionNames ((after? "SAFE." name).getD name)).map .function

/-- 意味: SQL に書かれた関数の名前から。大文字と小文字は区別しない。一覧は、解析器が知る関数の名前をすべて
含む。一覧に無く、`.` を含む名前は、利用者が定義した関数とみなす。`.` を含まない名前は、利用者が定義した
関数か、一覧より新しい関数であり、どちらかは分からない。 -/
def ofSqlFunction (name : String) : Feature :=
  match function? name with
  | some f => f
  | none => if ((after? "SAFE." (upper name)).getD name).toList.contains '.' then .userFunction else .unknownFunction

/-- 意味: 解析器の答えの関数の名前（`GoogleSQL:` で始まる組み込みの関数、`$` で始まる演算子）から。
組み込みの関数でなければ、利用者が定義した関数とする。 -/
def ofAnalyzerFunction (name : String) : Feature :=
  match after? "GoogleSQL:$" name, after? "GoogleSQL:" name with
  | some op, _ =>
    match Word.find? operatorNames op with
    | some w => .operator w
    | none => .otherFunction
  | none, some fn => (function? fn).getD .otherFunction
  | none, none => .userFunction

/-- 意味: シグネチャの選択肢の名前から。 -/
def ofSignatureOption (name : String) : Feature :=
  match Word.find? signatureOptionNames name with
  | some w => .signatureOption w
  | none => .otherConstruct

/-- 意味: 成果物の読み取りが挙げた理由の名前から。 -/
def ofSetting (name : String) : Feature :=
  if name = "node kind" then .matter .nodeKind
  else if name = "update method" then .matter .updateMethod
  else match Word.find? settingNames name with
    | some w => .setting w
    | none => if (name.splitOn "microbatch").length > 1 then .matter .microbatch else .otherSetting

end Feature

end Flowtract.Assess
