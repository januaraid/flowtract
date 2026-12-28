import Flowtract.Adapter.Dataform
import Flowtract.Adapter.Dbt

/-!
# Flowtract.Adapter.Grounds — on what the classification of the settings rests

Every key of an artifact is classified with a reason (`Field.why`). Here stands where the keys and what they do were read: per table of keys, the file of the studied version (`Studied`) that names them, and the page of
BigQuery for options the tool passes on. All keys were found in these files (2026-12-28, a search for the names). That the reason follows from them, and that no other place reads the key, people judge.
A new table without an entry does not build (`dataform_all`, `dbt_all`).
-/

namespace Flowtract.Adapter

/-- 意味: Dataform core の、調べた版のファイル。 -/
def Dataform.file (f : String) : Ground := .source f Studied.Product.dataform.text

/-- 意味: Dataform のキーの表と、その根拠。 -/
def Dataform.settingGrounds : List (Grounded (List Field)) :=
  let core := Dataform.file "core.proto"
  let options (list : String) := .states ("data-definition-language#" ++ list) :: [Dataform.file "configs.proto (additional_options)"]
  [{ rule := targetFields, grounds := [core] }, { rule := columnFields, grounds := [core] }, { rule := descriptorFields, grounds := [core] },
    { rule := programDescriptorFields, grounds := [core, Dataform.file "jit.proto"] },
    { rule := optionFields true, grounds := options "table_option_list" }, { rule := optionFields false, grounds := options "table_option_list" },
    { rule := materializedOptionFields, grounds := options "materialized_view_option_list" }, { rule := viewOptionFields, grounds := options "view_option_list" },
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

end Flowtract.Adapter
