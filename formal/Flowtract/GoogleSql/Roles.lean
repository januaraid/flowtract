/-!
# Flowtract.GoogleSql.Roles — the roles that a statement or a setting may give

One list for the statement GRANT of a script (`Tree.Scope`) and for the setting `grants` of dbt (`Flowtract.Adapter.Dbt`), which dbt sends as GRANT.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 見える行と値を変える権限。行のアクセス制御で絞られた行、行のアクセス制御のあるテーブルの過去の内容、列の保護を通した値、列の保護を通さない値を見せる。最後のものは、ポリシータグの付いた列を、隠さずに見せる。

This list is the one source: the refusal and the premise about an own role print it. -/
def sightPermissions : List String :=
  ["bigquery.rowAccessPolicies.getFilteredData", "bigquery.rowAccessPolicies.overrideTimeTravelRestrictions", "bigquery.dataPolicies.maskedGet",
    "bigquery.dataPolicies.getRawData", "datacatalog.categories.fineGrainedGet"]

/-- **The roles that may be given**: predefined roles of BigQuery that hold none of `sightPermissions`, by the table of permissions in the documentation.
A predefined role that is not listed is refused, also one that is new.

意味: 与えてよい役割の一覧。どれも、行のアクセス制御で絞られた行、行のアクセス制御のあるテーブルの過去の内容、列の保護を通した値を見せる権限を含まない。 -/
def plainRoles : List String :=
  ["dataViewer", "dataEditor", "dataOwner", "metadataViewer", "jobUser", "user", "readSessionUser", "connectionUser", "connectionAdmin",
    "resourceViewer", "resourceEditor", "resourceAdmin", "studioUser"].map ("roles/bigquery." ++ ·)

/-- 意味: 組織かプロジェクトが自分で定義した役割の名前（`projects/<プロジェクト>/roles/<役割>`、`organizations/<組織>/roles/<役割>`）であること。

例: `projects/my-project/roles/analyst`。 -/
def isOwnRole (role : String) : Bool :=
  match role.splitOn "/" with
  | [place, owner, "roles", name] => ["projects", "organizations"].contains place && owner != "" && name != ""
  | _ => false

#guard isOwnRole "projects/my-project/roles/analyst" && isOwnRole "organizations/123/roles/a" &&
  !["roles/bigquery.admin", "projects//roles/a", "projects/p/roles/", "folders/1/roles/a", "projects/p/roles/a/b"].any isOwnRole

/-- 意味: GRANT を断る理由。`plainRoles` の役割と、組織かプロジェクトが定義した役割（`rolesNotes`）だけを受け付ける。ほかの役割は、見える行と値を変えるか、変えないと分かっていないので断る。 -/
def grantReason (roles : List String) : Option String :=
  (roles.find? fun r => !plainRoles.contains r && !isOwnRole r).map fun r => r ++
    ", which holds one of the permissions " ++ ", ".intercalate sightPermissions ++ ", or is not known here: with one of them a reader can get other rows or values"

/-- What a role holds that the organisation or the project defines is in no artifact, and somebody who may read the role can look it up.

意味: `roles` のうち、組織かプロジェクトが定義した役割について、外で確かめること。無ければ空。 -/
def rolesNotes (roles : List String) : List String :=
  match roles.filter isOwnRole with
  | [] => []
  | own => ["The organisation or the project defines the roles [" ++ ", ".intercalate own ++ "] itself. Confirm outside that none of them holds one of the permissions " ++
      ", ".intercalate sightPermissions ++ ": with one of them a reader can get other rows or values."]

end Flowtract.GoogleSql.Tree
