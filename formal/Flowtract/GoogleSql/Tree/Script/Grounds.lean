import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Flowtract.GoogleSql.Tree.Script.Grounds — why a statement may be passed over: the page that says so

That a statement changes neither a row nor a column, nor what a later statement does, is no theorem: it is what the documentation of BigQuery says, and it is trusted. Here stands
for every kind of statement and setting that is passed over which section of the documentation that is. The functions go by the forms of the statements that are read, so that a new
form does not compile without an entry.

How far the text was seen is part of the entry (`Seen`). On 2026-12-28 the entries with `Seen.text` were read on the pages themselves; of the others the text was read as a search engine quotes it.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 文書のどこまでを見たか。`excerpt` は、検索が引用した本文で、述べていることを確かめた。`text` は、ページの節の本文で確かめた。 -/
inductive Seen where
  | excerpt
  | «text»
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

`partition_expiration_days` の根拠は、値が NULL のときの、テーブル自身の期限を無くすことについてのものである。値のある期限は、行を消すので、モデルに入れる（`Scope.fades`）。
その後に、データセットの既定の期限が効くかどうかを、文書のこの箇所は述べない。行が古さで消えないことは、外部で確認する前提（`Adapter`）に残る。 -/
def settingGround (n : String) : Option Ground :=
  match n with
  | "description" => some ⟨ddlPage, "table_option_list, view_option_list, ALTER COLUMN SET OPTIONS statement", "a text that describes the table, the view or the column", .excerpt⟩
  | "friendly_name" => some ⟨ddlPage, "table_option_list, view_option_list", "the same as the property friendlyName of the table resource", .excerpt⟩
  | "labels" => some ⟨ddlPage, "table_option_list, view_option_list", "the same as the property labels of the table resource; setting it replaces the labels there are", .excerpt⟩
  | "enable_change_history" => some ⟨ddlPage, "table_option_list", "turns the change history of the table on or off; FALSE is the default, and TRUE has costs", .excerpt⟩
  | "partition_expiration_days" => some ⟨"managing-partitioned-tables", "Update the partition expiration; the general rule in the DDL reference, ALTER TABLE SET OPTIONS statement",
      "NULL clears the table's own expiration of partitions; whether a default of the dataset applies then is not said there", .text⟩
  | _ => none

/-- 意味: 宣言されたキーを強制しないことの根拠。 -/
def keyGround (part : String) (seen : Seen) : Ground :=
  ⟨ddlPage ++ ", primary-foreign-keys", part, "keys are declared NOT ENFORCED; BigQuery does not check them, and a query over data that violate them can give a wrong result", seen⟩

/-- 意味: ALTER の操作 1 つが、テーブルに在る行の値を変えないとする根拠。列を加える、消す、名前か型を変える操作は、文として残すので、無い。設定を付ける操作では、設定ごとの根拠。

既定の値と NOT NULL は、読み飛ばすのでなく、後の文を読むときに、列について分かっていることとして使う（`Scope.alterOf`）。 -/
def RawAction.grounds : RawAction → List (Option Ground)
  | .options os | .columnOptions _ _ os => os.map fun o => settingGround o.2.1
  | .add .. | .drop .. | .rename .. | .retype .. => []
  | .dropRequired .. => [some ⟨ddlPage, "ALTER COLUMN DROP NOT NULL statement", "removes the constraint NOT NULL from the column; an error if there is none", .text⟩]
  | .setDefault .. => [some ⟨"default-values", "Specify default column values", "a default that is set on a column affects only rows inserted later; the rows there are stay as they are", .excerpt⟩]
  | .dropDefault .. => [some ⟨ddlPage, "ALTER COLUMN DROP DEFAULT statement", "removes the default of the column, which is the same as setting it to NULL; an error if there is none. Later rows without a value get NULL (`Scope.alterOf`)", .text⟩]
  | .addKey _ (.primary ..) _ => [some (keyGround "ALTER TABLE ADD PRIMARY KEY statement" .excerpt)]
  | .addKey _ (.foreign ..) _ => [some (keyGround "ALTER TABLE ADD FOREIGN KEY statement" .excerpt)]
  | .dropKey _ none => [some ⟨ddlPage, "ALTER TABLE DROP PRIMARY KEY statement", "drops the primary key of the table", .text⟩]
  | .dropKey _ (some _) => [some ⟨ddlPage, "ALTER TABLE DROP CONSTRAINT statement", "drops a constraint of the table, a foreign key for example", .text⟩]

/-- 意味: IF EXISTS と書かれた ALTER TABLE が、対象の無いときに何もしないとする根拠。 -/
def quietGround : Ground := ⟨ddlPage, "ALTER TABLE SET OPTIONS statement", "with IF EXISTS the statement has no effect when the table does not exist", .excerpt⟩

/-- 意味: GRANT が、権限のほかに何も変えないとする根拠。 -/
def grantGround : Ground := ⟨"reference/standard-sql/data-control-language", "GRANT statement", "grants roles to users on BigQuery resources (SCHEMA, TABLE, VIEW, EXTERNAL TABLE, PROJECT)", .excerpt⟩

/-- What was read for each role of `roleTable` on 2026-12-28: its description and the permissions of its entry.

* `dataViewer`, `dataEditor`: `bigquery.tables.getData`; nothing on row access policies or data policies.
* `dataOwner`: the same, and all permissions on row access policies but `overrideTimeTravelRestrictions` (create, delete, get, getIamPolicy, list, setIamPolicy, update) and all on data policies
  that manage them (attach, create, delete, get, getIamPolicy, list, setIamPolicy, update). It holds none of `sightPermissions`, so that giving it shows nobody another row; but **who has it can change
  these policies**, and with them what others and they themselves see. Such a change is an act of its own outside the closure.
* `user`: metadata, and jobs when given on a project; no `tables.getData`. `jobUser`, `readSessionUser`, `connectionUser` (get, getIamPolicy, list and use of connections), `connectionAdmin`, `metadataViewer`,
  `resourceViewer`, `resourceEditor`, `resourceAdmin`: none on policies and no `tables.getData`.
* `studioUser`: a combination of BigQuery Job User, BigQuery Read Session User, Dataform Code Creator, Notebook Runtime User and Dataproc Serverless Editor; none on policies, no `tables.getData`.

Not in the table, and refused: `filteredDataViewer`, whose one permission is `getFilteredData`; `admin` and `studioAdmin`, which hold `overrideTimeTravelRestrictions`. The documentation lists `maskedGet` and
`getRawData` for two roles of data policies only. `datacatalog.categories.fineGrainedGet` was in no entry of the roles in the table; the list of the roles that hold it was not read.

意味: 与えてよい役割が、見える行と値を変える権限（`sightPermissions`）を含まないとする根拠。`roleTable` の 13 の役割の、それぞれの項を読んだ。`dataOwner` は、それらの権限を含まないが、
行のアクセス制御とデータポリシーを変えられる。 -/
def rolesGround : Ground := ⟨"access-control", "BigQuery predefined IAM roles", "the entry of every role that may be given lists none of the permissions that show other rows or values", .text⟩

/-! Every setting that is passed over has a ground, and no setting that is refused has one but the expiration of partitions, of which only the value NULL is passed over. -/

#guard describingOptions.all fun n => (settingGround n).isSome
#guard (settings.filter fun s => s.later.isSome && (settingGround s.name).isSome).map (·.name) == ["partition_expiration_days"]

end Flowtract.GoogleSql.Tree
