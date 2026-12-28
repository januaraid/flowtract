import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Flowtract.GoogleSql.Tree.Script.Grounds — why a statement may be passed over: the page that says so

That a statement changes neither a row nor a column, nor what a later statement does, is no theorem: it is what the documentation of BigQuery says, and it is trusted. Here stands
for every kind of statement and setting that is passed over which section of the documentation that is. The functions go by the forms of the statements that are read, so that a new
form does not compile without an entry.

How far the text was seen is part of the entry (`Seen`). On 2026-12-28 the pages could not be opened from the place of work; what a search engine quoted from them was read instead. That a
section exists was taken from the inventory of the reference (`research/googlesql-full/inventory/data/doc-syntax.json`). An entry with `Seen.section` has therefore still to be compared
with the text of its section.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 文書のどこまでを見たか。`excerpt` は、検索が引用した本文で、述べていることを確かめた。`section` は、節が在ることだけを確かめ、本文とは照らしていない。 -/
inductive Seen where
  | excerpt
  | «section»
  deriving DecidableEq, Repr

/-- 意味: 文か設定を読み飛ばしてよいとする根拠。文書のページ（`docs.cloud.google.com/bigquery/docs/` の後）、節、述べていること、どこまで見たか。 -/
structure Ground where
  page : String
  part : String
  states : String
  seen : Seen

/-- 意味: データ定義言語の文書のページ。 -/
def ddlPage : String := "reference/standard-sql/data-definition-language"

/-- 意味: 名前が `n` の設定を付ける文が、行にも列にも後の文にも関わらないとする根拠。読み飛ばさない設定には、無い。

`partition_expiration_days` の根拠は、値が NULL のときの、期限を無くすことについてのものである。値のある期限は、行を消すので、モデルに入れる（`Scope.fades`）。 -/
def settingGround (n : String) : Option Ground :=
  match n with
  | "description" => some ⟨ddlPage, "table_option_list, view_option_list, ALTER COLUMN SET OPTIONS statement", "a text that describes the table, the view or the column", .excerpt⟩
  | "friendly_name" => some ⟨ddlPage, "table_option_list, view_option_list", "the same as the property friendlyName of the table resource", .excerpt⟩
  | "labels" => some ⟨ddlPage, "table_option_list, view_option_list", "the same as the property labels of the table resource; setting it replaces the labels there are", .excerpt⟩
  | "enable_change_history" => some ⟨ddlPage, "table_option_list", "turns the change history of the table on or off; FALSE is the default, and TRUE has costs", .excerpt⟩
  | "partition_expiration_days" => some ⟨ddlPage, "table_option_list", "NULL: the partitions of the table do not expire", .section⟩
  | _ => none

/-- 意味: 宣言されたキーを強制しないことの根拠。 -/
def keyGround (part : String) (seen : Seen) : Ground :=
  ⟨ddlPage ++ ", primary-foreign-keys", part, "keys are declared NOT ENFORCED; BigQuery does not check them, and a query over data that violate them can give a wrong result", seen⟩

/-- 意味: ALTER の操作 1 つが、テーブルに在る行の値を変えないとする根拠。列を加える、消す、名前か型を変える操作は、文として残すので、無い。設定を付ける操作では、設定ごとの根拠。

既定の値と NOT NULL は、読み飛ばすのでなく、後の文を読むときに、列について分かっていることとして使う（`Scope.alterOf`）。 -/
def RawAction.grounds : RawAction → List (Option Ground)
  | .options os | .columnOptions _ _ os => os.map fun o => settingGround o.2.1
  | .add .. | .drop .. | .rename .. | .retype .. => []
  | .dropRequired .. => [some ⟨ddlPage, "ALTER COLUMN DROP NOT NULL statement", "removes the constraint NOT NULL from the column", .section⟩]
  | .setDefault .. => [some ⟨"default-values", "Specify default column values", "a default that is set on a column affects only rows inserted later; the rows there are stay as they are", .excerpt⟩]
  | .dropDefault .. => [some ⟨ddlPage, "ALTER COLUMN DROP DEFAULT statement", "removes the default of the column", .section⟩]
  | .addKey _ (.primary ..) _ => [some (keyGround "ALTER TABLE ADD PRIMARY KEY statement" .excerpt)]
  | .addKey _ (.foreign ..) _ => [some (keyGround "ALTER TABLE ADD FOREIGN KEY statement" .excerpt)]
  | .dropKey _ none => [some (keyGround "ALTER TABLE DROP PRIMARY KEY statement" .section)]
  | .dropKey _ (some _) => [some (keyGround "ALTER TABLE DROP CONSTRAINT statement" .section)]

/-- 意味: IF EXISTS と書かれた ALTER TABLE が、対象の無いときに何もしないとする根拠。 -/
def quietGround : Ground := ⟨ddlPage, "ALTER TABLE SET OPTIONS statement", "with IF EXISTS the statement has no effect when the table does not exist", .excerpt⟩

/-- 意味: GRANT が、権限のほかに何も変えないとする根拠。 -/
def grantGround : Ground := ⟨"reference/standard-sql/data-control-language", "GRANT statement", "grants roles to users on BigQuery resources (SCHEMA, TABLE, VIEW, EXTERNAL TABLE, PROJECT)", .excerpt⟩

/-- 意味: 与えてよい役割が、見える行と値を変える権限を含まないとする根拠。行のアクセス制御で絞られた行を見せる権限については、それを含む定義済みの役割が
`roles/bigquery.filteredDataViewer` だけだという引用を見た。`sightPermissions` のほかの権限と、役割ごとの権限の表の全体は、見ていない。 -/
def rolesGround : Ground := ⟨"access-control", "BigQuery predefined IAM roles", "lists the permissions of every predefined role", .section⟩

/-! Every setting that is passed over has a ground, and no setting that is refused has one but the expiration of partitions, of which only the value NULL is passed over. -/

#guard describingOptions.all fun n => (settingGround n).isSome
#guard (settings.filter fun s => s.later.isSome && (settingGround s.name).isSome).map (·.name) == ["partition_expiration_days"]

end Flowtract.GoogleSql.Tree
