import Flowtract.Adapter.Dataform
import Flowtract.Adapter.Dbt

/-!
# Flowtract.Adapter.Grounds — on what the classification of the settings rests

Every key of an artifact is classified with a reason (`Field.why`). Here stands where the keys and what they do were read: per table of keys, the file of the studied version (`Studied`) that names them, and the page of
BigQuery for options the tool passes on. All keys were found in these files (2026-12-28, a search for the names). That the reason follows from them, and that no other place reads the key, people judge.
A new table without an entry does not build (`dataform_all`, `dbt_all`).

The same for the statements a tool sends (`UpdateStatement`, `Role`, `Piece`): the lists go through all constructors, so that a new one does not build without its grounds. What BigQuery allows in a name, a label or a
clause and is copied from a page stands in `copiedLists` and `copiedRules`; those two are lists, and a rule that is left out of them is found by reading only.
-/

namespace Flowtract.Adapter

/-- 意味: Dataform core の、調べた版のファイル。 -/
def Dataform.file (f : String) : Ground := .source f Studied.Product.dataform.text

/-- 意味: Dataform のキーの表と、その根拠。 -/
def Dataform.settingGrounds : List (Grounded (List Field)) :=
  let core := Dataform.file "core.proto"
  let options (list : String) := .states list :: [Dataform.file "configs.proto (additional_options)"]
  [{ rule := targetFields, grounds := [core] }, { rule := columnFields, grounds := [core] }, { rule := descriptorFields, grounds := [core] },
    { rule := programDescriptorFields, grounds := [core, Dataform.file "jit.proto"] },
    { rule := optionFields true, grounds := options "data-definition-language#table_option_list" }, { rule := optionFields false, grounds := options "data-definition-language#table_option_list" },
    { rule := materializedOptionFields, grounds := options "data-definition-language#materialized_view_option_list" }, { rule := viewOptionFields, grounds := options "data-definition-language#view_option_list" },
    { rule := bigqueryFields true, grounds := [core] }, { rule := bigqueryFields false, grounds := [core] }, { rule := plainFields, grounds := [core] },
    { rule := materializedFields, grounds := [core] }, { rule := incrementalFields, grounds := [core] }, { rule := jitFields, grounds := [core, Dataform.file "jit.proto"] },
    { rule := operationFields, grounds := [core] }, { rule := topFields, grounds := [core] }, { rule := projectFields, grounds := [core] }, { rule := declarationFields, grounds := [core] }]

/-- 題名: Dataform のどのキーの表にも、分類の根拠が書いてある -/
theorem Dataform.dataform_all : Dataform.settingGrounds.map (·.rule) = Dataform.allFields := rfl

/-- 意味: dbt のキーの表と、その根拠。 -/
def Dbt.settingGrounds : List (Grounded (List Field)) :=
  let core (f : String) : Ground := .source f Studied.Product.dbtCore.text
  let nodes := [core "contracts/graph/nodes.py", core "artifacts/resources/v1/components.py"]
  let written := core "jsonschemas/project/latest.json"
  let bq : Ground := .source "adapters/bigquery/impl.py" Studied.Product.dbtBigquery.text
  let python : Ground := .source "include/global_project/macros/python_model/python.sql" Studied.Product.dbtAdapters.text
  -- the names that dbt 2 defines, in the tables where a project can write them (`Dbt.laterFields`)
  let later : Ground := .conservative "a name that dbt 2 defines, which no studied file reads: what it does to the table was not studied. In an artifact of dbt 2 a value is refused; in one of dbt 1, which defines no such name, it is a key of the project, and a warning names it"
  [{ rule := nodeFields, grounds := core "contracts/graph/nodes.py" :: [core "artifacts/resources/v1/components.py"] },
    { rule := withLater (configFields .table), grounds := [written, bq, later] }, { rule := withLater (configFields .view), grounds := [written, bq, later] }, { rule := withLater (configFields .materializedView), grounds := [written, bq, later] },
    { rule := withLater (configFields .incremental), grounds := [written, bq, later] }, { rule := withLater (configFields (.other "model/table/python")), grounds := [written, bq, python, later] },
    { rule := contractFields, grounds := [written] }, { rule := hookFields, grounds := [written] }, { rule := partitionFields, grounds := [written, bq] },
    { rule := topFields, grounds := [core "artifacts/schemas/manifest/v12/manifest.py", core "parser/manifest.py"] },
    { rule := metadataFields, grounds := [core "artifacts/schemas/manifest/v12/manifest.py", core "artifacts/schemas/base.py"] },
    { rule := sourceFields, grounds := [core "parser/sources.py", core "parser/manifest.py"] }, { rule := dependsOnFields, grounds := [core "compilation.py"] },
    { rule := withLater columnFields, grounds := [core "jsonschemas/resources/latest.json", core "parser/manifest.py", later] }, { rule := constraintFields, grounds := [core "jsonschemas/resources/latest.json"] }, { rule := seedFields, grounds := nodes },
    { rule := seedConfigFields, grounds := [written, bq] }, { rule := snapshotFields, grounds := [written, bq, core "artifacts/resources/v1/snapshot.py", later] }, { rule := functionFields, grounds := nodes },
    { rule := functionConfigFields, grounds := [written, bq] }]

/-- 題名: dbt のどのキーの表にも、分類の根拠が書いてある -/
theorem Dbt.dbt_all : Dbt.settingGrounds.map (·.rule) = Dbt.allFields := rfl

/-! ## The statements a tool sends -/

/-- 意味: Dataform の CLI の、調べた版のファイル。文を書く部分は、`bundle.js` の、名前 `part` のクラスか関数。 -/
def Dataform.cli (part : String) : Ground := .source ("bundle.js (" ++ part ++ ")") ("Dataform CLI " ++ Studied.Product.dataform.version)

/-- 意味: dbt-bigquery の、調べた版のマクロのファイル。 -/
def Dbt.macros (f : String) : Ground := .source ("include/bigquery/macros/" ++ f) Studied.Product.dbtBigquery.text

/-- 意味: dbt-adapters の、調べた版のマクロのファイル。 -/
def Dbt.sharedMacros (f : String) : Ground := .source ("include/global_project/macros/" ++ f) Studied.Product.dbtAdapters.text

/-- 意味: 本体の文の前後で送る SQL の、役割ごとの、送る順とジョブの根拠。 -/
def Role.grounds : Role → List Ground
  | .before | .after => [Dataform.cli "ExecutionSql.publishTasks, buildNonIncrementalTasks and buildIncrementalTasks; preOps and postOps", Dbt.sharedMacros "materializations/hooks.sql"]
  | .header => [Dbt.macros "adapters.sql (sql_header stands before the statement)"]
  | .declaration => [Dbt.macros "materializations/incremental_strategy/common.sql (declare_dbt_max_partition)"]
  | .operation => [Dataform.cli "ExecutionSql.createOperationTasks"]
  | .library => [.states "data-definition-language#create_function_statement (a function that is not temporary stays)", .conservative "no tool sends it with the node: it is put before the statements only to be read"]

/-- 題名: ノードのまわりで送る SQL のどの役割にも、根拠が書いてある -/
theorem Role.grounded (r : Role) : r.grounds ≠ [] := by cases r <;> exact List.cons_ne_nil _ _

/-- 意味: ノードが送る SQL の部分ごとの根拠。 -/
def Piece.grounds : Piece → List Ground
  | .main => [Dataform.cli "ExecutionSql.createOrReplace and createOrReplaceView", Dbt.macros "materializations/table.sql", Dbt.macros "materializations/view.sql", Dbt.macros "adapters.sql (create_table_as, create_view_as)"]
  | .sql role _ => role.grounds

/-- 題名: ノードが送る SQL のどの部分にも、根拠が書いてある -/
theorem Piece.grounded (p : Piece) : p.grounds ≠ [] := by
  cases p with
  | main => exact List.cons_ne_nil _ _
  | sql role _ => exact role.grounded

/-- 意味: Dataform が既存のテーブルを変える方法ごとの、送る文の根拠。 -/
def DataformMethod.grounds : DataformMethod → List Ground
  | .insert => [Dataform.cli "ExecutionSql.getIncrementalDmlStatement and insertInto"]
  | .merge _ => [Dataform.cli "ExecutionSql.getIncrementalDmlStatement and mergeInto"]
  | .overwrite _ => [Dataform.cli "ExecutionSql.getIncrementalDmlStatement and insertOverwrite"]

/-- 意味: dbt が既存のテーブルを変える方法ごとの、送る文の根拠。 -/
def DbtMethod.grounds : DbtMethod → List Ground
  | .merge _ => [Dbt.macros "materializations/incremental_strategy/merge.sql", Dbt.sharedMacros "materializations/models/incremental/merge.sql", Dbt.macros "materializations/incremental.sql"]
  | .overwriteDynamic _ | .overwriteStatic _ _ =>
    [Dbt.macros "materializations/incremental_strategy/insert_overwrite.sql", Dbt.macros "materializations/incremental_strategy/microbatch.sql", Dbt.macros "materializations/incremental.sql"]

/-- 意味: 更新の宣言の種類ごとの、送る文の根拠。文を正確に書けない宣言は、断る。 -/
def UpdateStatement.grounds : UpdateStatement → List Ground
  | .dataform d => d.method.grounds
  | .dbt d => d.method.grounds
  | .snapshot _ => [Dbt.macros "materializations/snapshot.sql", Dbt.sharedMacros "materializations/snapshots/snapshot.sql", Dbt.sharedMacros "materializations/snapshots/helpers.sql",
      Dbt.sharedMacros "materializations/snapshots/strategies.sql", Dbt.sharedMacros "materializations/snapshots/snapshot_merge.sql"]
  | .unknown _ => [.conservative "the statement cannot be written from the declaration, so the update is refused"]

/-- 題名: どの種類の更新の宣言にも、送る文の根拠が書いてある -/
theorem UpdateStatement.grounded (u : UpdateStatement) : u.grounds ≠ [] := by
  cases u with
  | dataform d => rcases d with ⟨m⟩; cases m <;> exact List.cons_ne_nil _ _
  | dbt d => rcases d with ⟨m⟩; cases m <;> exact List.cons_ne_nil _ _
  | _ => exact List.cons_ne_nil _ _

/-! ## What is copied from a page of BigQuery -/

/-- 意味: BigQuery の文書から写した一覧と、写したページ。 -/
def copiedLists : List (Grounded (List String)) :=
  [{ rule := GoogleSql.clusterTypes, grounds := [.states "clustered-tables#cluster_column_types"] },
    { rule := reservedWords, grounds := [.states "lexical#reserved_keywords"] },
    { rule := Schema.reservedPrefixes, grounds := [.states "schemas#column_names"] }]

/-- 意味: 名前やラベルとして書ける文字列についての、BigQuery の文書から写した規則と、その根拠。 -/
def copiedRules : List (Grounded (String → Bool)) :=
  [{ rule := GoogleSql.labelText true, grounds := [.states "labels-intro#requirements", .seen "14 statements CREATE TABLE … OPTIONS (labels = …), 2026-12-26", .conservative "which characters outside ASCII are no letters is not said: none is refused"] },
    { rule := GoogleSql.labelText false, grounds := [.states "labels-intro#requirements", .seen "14 statements CREATE TABLE … OPTIONS (labels = …), 2026-12-26"] },
    { rule := GoogleSql.keyText, grounds := [.states "customer-managed-encryption#key_resource_id (the form of the name)",
        .conservative "the page says that a version (/cryptoKeyVersions/) cannot be written, and BigQuery was seen to take one (2026-12-26): it is not refused"] },
    { rule := GoogleSql.tagText, grounds := [.states "tags (a key and a value are given by short names)", .conservative "which characters a short name excludes is said by the documentation of Resource Manager, not by a page of BigQuery"] },
    { rule := GoogleSql.tagKeyText, grounds := [.states "tags (a namespaced key name)", .seen "tags = [('env', 'prod')] was refused, 2026-12-26"] },
    { rule := Schema.columnName, grounds := [.states "schemas#column_names", .states "schemas#flexible-column-names", .conservative "a sign outside ASCII that the page does not name is not refused"] }]

end Flowtract.Adapter
