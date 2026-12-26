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
`by_` は受け付けない相手、`ground` はその根拠を述べた文。 -/
structure Never where
  reason : String
  kinds : List String := []
  by_ : Refuser
  ground : String
  deriving DecidableEq

/-- 意味: 規則が、書かれた値について断る理由（名前と値）。 -/
def Never.on (n : Never) (value : String) : String × String := (n.reason, value)

namespace Never

def mergeColumns : Never :=
  { reason := "merge_update_columns together with merge_exclude_columns", kinds := ["incremental"], by_ := .dbt
    ground := "dbt accepts one of the two settings and stops with an error when both are written" }
def clusterEmpty : Never :=
  { reason := "config.cluster_by is not a list with at least one column name: dbt writes a clause that BigQuery rejects", kinds := ["table", "incremental"], by_ := .bigQuery
    ground := "CLUSTER BY needs at least one column, and dbt writes the clause without one" }
def partitionEmpty : Never :=
  { reason := "config.partition_by is empty: dbt fails", kinds := ["table", "incremental"], by_ := .dbt
    ground := "dbt needs the member field of partition_by and stops without it" }
def dateByHour : Never :=
  { reason := "config.partition_by: a column of type date cannot be partitioned by hour", by_ := .bigQuery
    ground := "a DATE has no hour; BigQuery partitions a DATE column by day, month or year" }
def batchGranularity : Never :=
  { reason := "config.partition_by.granularity of a microbatch model is not written or is not its batch_size: dbt stops", by_ := .dbt
    ground := "dbt compares the granularity of partition_by with batch_size and stops when they differ" }
def viewHistory : Never :=
  { reason := "config.enable_change_history", kinds := ["view"], by_ := .dbt
    ground := "dbt stops with the message that enable_change_history is not supported for views, before it sends a statement" }
def materializedFilter : Never :=
  { reason := "bigquery.requirePartitionFilter is no option of a materialized view: the statement fails", by_ := .bigQuery
    ground := "the documented options of a materialized view do not contain require_partition_filter" }

/-- 意味: ビューには無いオプションの規則。`key` は設定の書かれた場所。 -/
def option (key name : String) (kinds : List String) : Never :=
  { reason := key, kinds, by_ := .bigQuery
    ground := "the documented options of a " ++ " or a ".intercalate kinds ++ " do not contain " ++ name ++ ", and the tool writes it into the statement" }

end Never

/-- 意味: テーブルかマテリアライズドビューのオプションのうち、論理ビューには無いもの。 -/
def viewLacks : List String :=
  ["enable_change_history", "kms_key_name", "require_partition_filter", "partition_expiration_days", "default_rounding_mode", "max_staleness",
    "enable_refresh", "refresh_interval_minutes", "allow_non_incremental_definition"]

/-- 意味: 受け付けられない設定の規則の一覧。 -/
def nevers : List Never :=
  [.mergeColumns, .clusterEmpty, .partitionEmpty, .dateByHour, .batchGranularity, .materializedFilter,
    .viewHistory] ++
  (["require_partition_filter", "partition_expiration_days", "default_rounding_mode", "enable_change_history"].map fun k =>
    .option ("bigquery.additionalOptions." ++ k) k ["materialized view"]) ++
  viewLacks.map fun k => .option ("bigquery.additionalOptions." ++ k) k ["view"]

end Flowtract.Adapter
