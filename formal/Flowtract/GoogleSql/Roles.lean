/-!
# Flowtract.GoogleSql.Roles — the roles that a statement or a setting may give

One list for the statement GRANT of a script (`Tree.Scope`) and for the setting `grants` of dbt (`Flowtract.Adapter.Dbt`), which dbt sends as GRANT.
-/

namespace Flowtract.GoogleSql.Tree

/-- **The roles that may be given**: predefined roles of BigQuery that hold none of the permissions `rowAccessPolicies.getFilteredData`,
`rowAccessPolicies.overrideTimeTravelRestrictions`, `dataPolicies.maskedGet` and `dataPolicies.getRawData`, by the table of permissions in the documentation.
A role that is not listed is refused, also one that is new.

意味: 与えてよい役割の一覧。どれも、行のアクセス制御で絞られた行、行のアクセス制御のあるテーブルの過去の内容、列の保護を通した値を見せる権限を含まない。 -/
def plainRoles : List String :=
  ["dataViewer", "dataEditor", "dataOwner", "metadataViewer", "jobUser", "user", "readSessionUser", "connectionUser", "connectionAdmin",
    "resourceViewer", "resourceEditor", "resourceAdmin", "studioUser"].map ("roles/bigquery." ++ ·)

/-- 意味: GRANT を断る理由。`plainRoles` の役割だけを受け付ける。ほかの役割は、見える行と値を変えるか、変えないと分かっていないので断る。 -/
def grantReason (roles : List String) : Option String :=
  (roles.find? (!plainRoles.contains ·)).map fun r => r ++ ", which can change which rows and values a reader gets, or is not known here"

end Flowtract.GoogleSql.Tree
