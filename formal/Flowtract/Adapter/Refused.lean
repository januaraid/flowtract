import Flowtract.Studied

/-!
# Flowtract.Adapter.Refused — settings that the tool or BigQuery itself refuses

Some reasons for which the reading refuses a node are no gap of Flowtract: dbt stops before it sends a statement, or BigQuery refuses the
statement the tool writes. These reasons stand here once, each with who refuses and the ground. The reading takes the reason from here, and
the diagnosis finds the ground by the same reason, so that the two cannot drift apart. A reason that is not here says nothing about whether the
tool or BigQuery would accept the setting.
-/

namespace Flowtract.Adapter

/-- 意味: 書かれたとおりのものを受け付けない相手。 -/
inductive Refuser
  /-- BigQuery が、送られた文を断る。 -/
  | bigQuery
  /-- dbt が、文を送る前に止まる。 -/
  | dbt
  deriving DecidableEq, Repr

def Refuser.word : Refuser → String
  | .bigQuery => "BigQuery"
  | .dbt => "dbt"

/-- A setting that never works, whatever Flowtract supports.

意味: Flowtract の対応範囲によらず、受け付けられない設定。`reason` は、読み取りが断る理由の書き出し、`kinds` は当てはまるノードの種別（空なら、すべて）、
`by_` は受け付けない相手、`ground` はその根拠を述べた文、`grounds` はその文の根拠。 -/
structure Never where
  reason : String
  kinds : List String := []
  by_ : Refuser
  ground : String
  grounds : List Ground
  held : grounds ≠ [] := by exact List.cons_ne_nil _ _
  deriving DecidableEq

/-- 意味: 規則が、書かれた値について断る理由（名前と値）。 -/
def Never.on (n : Never) (value : String) : String × String := (n.reason, value)

namespace Never

/-- 意味: dbt の、調べた版のソースのファイル。`dbt/` からの場所。 -/
def dbt (file : String) (p : Studied.Product) : Ground := .source file p.text

/-- 意味: 種別 `kind` のノードのオプションを挙げている、公式文書の項目。 -/
def optionList (kind : String) : Ground :=
  .states ("data-definition-language#" ++ if kind = "materialized view" then "materialized_view_option_list" else "view_option_list")

def mergeColumns : Never :=
  { reason := "merge_update_columns together with merge_exclude_columns", kinds := ["incremental"], by_ := .dbt
    ground := "dbt accepts one of the two settings and stops with an error when both are written"
    grounds := [dbt "include/global_project/macros/materializations/models/incremental/column_helpers.sql (get_merge_update_columns)" .dbtAdapters] }
def clusterEmpty : Never :=
  { reason := "config.cluster_by is not a list with at least one column name: dbt writes a clause that BigQuery rejects", kinds := ["table", "incremental"], by_ := .bigQuery
    ground := "CLUSTER BY needs at least one column, and dbt writes the clause without one"
    grounds := [.states "data-definition-language#clustering_column_list", dbt "include/bigquery/macros/relations/cluster.sql" .dbtBigquery] }
def partitionEmpty : Never :=
  { reason := "config.partition_by is empty: dbt fails", kinds := ["table", "incremental"], by_ := .dbt
    ground := "dbt needs the member field of partition_by and stops without it"
    grounds := [dbt "adapters/bigquery/relation_configs/_partition.py (PartitionConfig.parse)" .dbtBigquery] }
def dateByHour : Never :=
  { reason := "config.partition_by: a column of type date cannot be partitioned by hour", by_ := .bigQuery
    ground := "a DATE has no hour; BigQuery partitions a DATE column by day, month or year"
    grounds := [.states "data-definition-language#partition_expression"] }
def batchGranularity : Never :=
  { reason := "config.partition_by.granularity of a microbatch model is not written or is not its batch_size: dbt stops", by_ := .dbt
    ground := "dbt compares the granularity of partition_by with batch_size and stops when they differ"
    grounds := [dbt "include/bigquery/macros/materializations/incremental_strategy/microbatch.sql" .dbtBigquery] }
def viewHistory : Never :=
  { reason := "config.enable_change_history", kinds := ["view"], by_ := .dbt
    ground := "dbt stops with the message that enable_change_history is not supported for views, before it sends a statement"
    grounds := [dbt "adapters/bigquery/impl.py (get_view_options)" .dbtBigquery] }
def materializedFilter : Never :=
  { reason := "bigquery.requirePartitionFilter is no option of a materialized view: the statement fails", by_ := .bigQuery
    ground := "the documented options of a materialized view do not contain require_partition_filter"
    grounds := [.states "data-definition-language#materialized_view_option_list", .seen "2026-12-29, one statement: CREATE MATERIALIZED VIEW with this option fails with Unknown option"] }

/-- After every build and refresh dbt sends the columns of the entry with their descriptions and policy tags as a schema, in one call; BigQuery refuses it for a materialized view, also where the added description is empty. -/
def materializedColumnDocs : Never :=
  { reason := "config.persist_docs.columns of a materialized view with described columns: dbt sends the descriptions and policy tags as a change of the schema after it has made or refreshed the view, BigQuery refuses it, and the model fails. Switch persist_docs.columns off for this model, or make the model a table"
    kinds := ["materialized view"], by_ := .bigQuery
    ground := "BigQuery refuses a change of the schema of a materialized view, and dbt makes one for the descriptions of columns"
    grounds := [.states "materialized-views-intro (limitations: descriptions for individual columns)", dbt "adapters/bigquery/impl.py (update_columns)" .dbtBigquery,
      .seen "2026-12-28, one call of tables.patch with a column description: Schema update for materialized views is not supported"] }

def materializedExpiration : Never :=
  { reason := "bigquery.partitionExpirationDays is no option of a materialized view: the statement fails. Remove it", kinds := ["materialized view"], by_ := .bigQuery
    ground := "the documented options of a materialized view do not contain partition_expiration_days, and the tool writes it into the statement"
    grounds := [optionList "materialized view", .source "cli/api/dbadapters/execution_sql.ts (createOrReplace)" Studied.Product.dataform.text,
      .seen "2026-12-29, one statement: CREATE MATERIALIZED VIEW with this option fails with Unknown option, and is accepted without it"] }

/-- After the run the tool sends the descriptions and policy tags of columns with the schema, in one call. For a materialized view BigQuery refuses it: the view is made, the action fails, and what waits for it does not run. -/
def materializedColumns : Never :=
  { reason := "an entry in actionDescriptor.columns on a materialized view, whatever it says of the column (a description, policy tags, or only tags or a display name): after it has made the view, the tool sends the schema with a description for every listed column, an empty one where none is written; BigQuery refuses the change of the schema, and the action fails. Leave the columns out, or make the action a table"
    kinds := ["materialized view"], by_ := .bigQuery
    ground := "BigQuery documents that single columns of a materialized view cannot have descriptions, and refuses the call that the tool makes"
    grounds := [.states "materialized-views-intro (limitations: descriptions for individual columns)", .source "cli/api/dbadapters/bigquery.ts (setMetadata)" Studied.Product.dataform.text,
      .seen "2026-12-29, one call each of tables.patch, with a column description and with an empty description on every column: Schema update for materialized views is not supported"] }

/-- 意味: 論理ビューに書かれた、行の置き方の設定 `key` の規則。`clause` は、それが文に加える句。 -/
def viewLayout (key clause : String) : Never :=
  { reason := "bigquery." ++ key ++ " on a view: the tool writes " ++ clause ++ " into CREATE VIEW, which has no such clause, and the statement fails. Remove it, or make the action a table or a materialized view"
    kinds := ["view"], by_ := .bigQuery
    ground := "the documented syntax of CREATE VIEW has no " ++ clause ++ ", and the tool writes it into the statement"
    grounds := [.states "data-definition-language#create_view_statement", .source "cli/api/dbadapters/execution_sql.ts (createOrReplace)" Studied.Product.dataform.text] }
def viewPartition : Never := viewLayout "partitionBy" "PARTITION BY"
def viewCluster : Never := viewLayout "clusterBy" "CLUSTER BY"

/-- 意味: ビューには無いオプションの規則。`key` は設定の書かれた場所。 -/
def option (key name : String) (kinds : List String) : Never :=
  { reason := key, kinds, by_ := .bigQuery
    ground := "the documented options of a " ++ " or a ".intercalate kinds ++ " do not contain " ++ name ++ ", and the tool writes it into the statement"
    grounds := .source "bundle.js (additionalOptions)" Studied.Product.dataform.text :: kinds.map optionList }

end Never

/-- 意味: テーブルかマテリアライズドビューのオプションのうち、論理ビューには無いもの。 -/
def viewLacks : List String :=
  ["enable_change_history", "kms_key_name", "require_partition_filter", "partition_expiration_days", "default_rounding_mode", "max_staleness",
    "enable_refresh", "refresh_interval_minutes", "allow_non_incremental_definition"]

/-- 意味: 受け付けられない設定の規則の一覧。 -/
def nevers : List Never :=
  [.mergeColumns, .clusterEmpty, .partitionEmpty, .dateByHour, .batchGranularity, .materializedFilter, .materializedExpiration, .materializedColumns, .materializedColumnDocs,
    .viewPartition, .viewCluster, .viewHistory] ++
  (["require_partition_filter", "partition_expiration_days", "default_rounding_mode", "enable_change_history"].map fun k =>
    .option ("bigquery.additionalOptions." ++ k) k ["materialized view"]) ++
  viewLacks.map fun k => .option ("bigquery.additionalOptions." ++ k) k ["view"]

end Flowtract.Adapter
