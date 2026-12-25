/-!
# Flowtract.GoogleSql.Roles — rights that a statement or a setting gives

One rule for what is refused and one text for what is to be confirmed, for the statement GRANT of a script (`Tree.Scope`) and for the setting `grants` of dbt (`Flowtract.Adapter.Dbt`), which dbt sends as GRANT.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 見える行と値を変える権限。行のアクセス制御で絞られた行、行のアクセス制御のあるテーブルの過去の内容、列の保護を通した値、列の保護を通さない値を見せる。最後のものは、ポリシータグの付いた列を、隠さずに見せる。

This list is the one source: the refusal and the premise about an own role print it. -/
def sightPermissions : List String :=
  ["bigquery.rowAccessPolicies.getFilteredData", "bigquery.rowAccessPolicies.overrideTimeTravelRestrictions", "bigquery.dataPolicies.maskedGet",
    "bigquery.dataPolicies.getRawData", "datacatalog.categories.fineGrainedGet"]

/-- **The types of resource that a right is given on**, as the documentation of GRANT names them. The list there says "include", so that another type is refused because the
documentation does not name it, and not because BigQuery is known to refuse it.

意味: GRANT の文書が挙げる、権限を与える対象の種類。 -/
def grantKinds : List String := ["TABLE", "VIEW", "EXTERNAL TABLE", "SCHEMA", "PROJECT"]

/-- **The roles that may be given, and on what**: predefined roles of BigQuery that hold none of `sightPermissions`, by the table of permissions in the documentation, each with the
types of `grantKinds` at or above the lowest resource that the documentation names for it. A predefined role that is not listed is refused, also one that is new.

意味: 与えてよい役割と、それを与えられる対象の種類。どの役割も、行のアクセス制御で絞られた行、行のアクセス制御のあるテーブルの過去の内容、列の保護を通した値を見せる権限を含まない。

例: `roles/bigquery.jobUser` は、プロジェクトにだけ与えられる。 -/
def roleTable : List (String × List String) :=
  ((["dataViewer", "dataEditor", "dataOwner", "metadataViewer"].map (·, grantKinds)) ++ [("user", ["SCHEMA", "PROJECT"])] ++
    ["jobUser", "readSessionUser", "connectionUser", "connectionAdmin", "resourceViewer", "resourceEditor", "resourceAdmin", "studioUser"].map (·, ["PROJECT"])).map
    fun r => ("roles/bigquery." ++ r.1, r.2)

/-- 意味: 与えてよい、BigQuery が定めた役割の一覧（`roleTable`）。 -/
def plainRoles : List String := roleTable.map (·.1)

/-- 意味: 組織かプロジェクトが自分で定義した役割の名前（`projects/<プロジェクト>/roles/<役割>`、`organizations/<組織>/roles/<役割>`）であること。

例: `projects/my-project/roles/analyst`。 -/
def isOwnRole (role : String) : Bool :=
  match role.splitOn "/" with
  | [place, owner, "roles", name] => ["projects", "organizations"].contains place && owner != "" && name != ""
  | _ => false

#guard isOwnRole "projects/my-project/roles/analyst" && isOwnRole "organizations/123/roles/a" &&
  !["roles/bigquery.admin", "projects//roles/a", "projects/p/roles/", "folders/1/roles/a", "projects/p/roles/a/b"].any isOwnRole

/-- **One rule for both ways a right is given**, the statement of a script and the setting of dbt.

意味: 種類 `kind` の対象に役割 `roles` を与えることを断る理由と、その代わりに受け付けるもの。断らなければ「なし」。断るのは、文書が対象の種類を挙げていないとき、見える行と値を変えるか、
変えないと分かっていない役割のとき、文書がその役割を与える対象に、その種類が入らないとき。 -/
def grantRefusal (kind : String) (roles : List String) : Option (String × String) :=
  if !grantKinds.contains kind then
    some ("rights on " ++ kind ++ ": the documentation of GRANT names no such type of resource", ", ".intercalate grantKinds)
  else match roles.find? fun r => !plainRoles.contains r && !isOwnRole r with
    | some r => some (r ++ ", which holds one of the permissions " ++ ", ".intercalate sightPermissions ++
        ", or is not known here: with one of them a reader can get other rows or values",
        ", ".intercalate plainRoles ++ ", and roles that the organisation or the project defines")
    | none => roles.findSome? fun r => match roleTable.lookup r with
      | some kinds => if kinds.contains kind then none else
          some (r ++ " on " ++ kind ++ ": the documentation gives this role on other types of resource only", ", ".intercalate kinds)
      | none => none

#guard (grantRefusal "TABLE" ["roles/bigquery.dataViewer", "projects/p/roles/a"]).isNone && (grantRefusal "PROJECT" ["roles/bigquery.jobUser"]).isNone &&
  [("TABLE", "roles/bigquery.jobUser"), ("VIEW", "roles/bigquery.user"), ("TABLE", "roles/bigquery.admin"), ("MATERIALIZED VIEW", "roles/bigquery.dataViewer"),
    ("FUNCTION", "projects/p/roles/a")].all fun x => (grantRefusal x.1 [x.2]).isSome

/-- What a role holds that the organisation or the project defines is in no artifact, and somebody who may read the role can look it up.

意味: `roles` のうち、組織かプロジェクトが定義した役割について、外で確かめること。無ければ空。 -/
def rolesNotes (roles : List String) : List String :=
  match roles.filter isOwnRole with
  | [] => []
  | own => ["On the roles [" ++ ", ".intercalate own ++ "]: the organisation or the project defines them itself. Confirm outside that none of them holds one of the permissions " ++
      ", ".intercalate sightPermissions ++ ": with one of them a reader can get other rows or values."]

/-! ## The sentence about a right that is given

It names the statement by what it says. A long part is shortened, and `shortly` then names the place of the statement. -/

/-- 意味: 1 行に書いた `s`。`n` 文字より長ければ、始めの `n` 文字と、全体の長さ。改行などの制御文字は、空白にする。`all` なら、`s` のまま。 -/
def clipped (all : Bool) (n : Nat) (s : String) : String :=
  if all then s else
  let cs := s.toList.map fun c => if c.toNat < 32 then ' ' else c
  if cs.length ≤ n then String.ofList cs else String.ofList (cs.take n) ++ "… (" ++ toString cs.length ++ " characters)"

/-- 意味: `xs` を並べて書いたもの。6 つより多ければ、始めの 6 つと、残りの数。`all` なら、全部。 -/
def briefly (all : Bool) (xs : List String) : String :=
  if all || decide (xs.length ≤ 6) then ", ".intercalate xs else ", ".intercalate (xs.take 6) ++ " and " ++ toString (xs.length - 6) ++ " more"

/-- **Two statements never give one text because a part of them is left out.** `text true` is what the statement says and `text false` the short form of it.

意味: 文が言うことの、短く書いたもの。何かを縮めたか省いたなら、そのことと、スクリプトの中の文の場所 `place` を添える。 -/
def shortly (place : String) (text : Bool → String) : String :=
  if text true = text false then text false else text false ++ " (shortened; the statement is at " ++ place ++ ")"

/-- 意味: 文字列の定数を、引用符で囲んで書いたもの。`all` でなければ、長いものを縮める。 -/
def shownString (all : Bool) (s : String) : String := "\"" ++ clipped all 40 s ++ "\""

/-- 意味: 読み飛ばした文についての前提の文の終わり。 -/
def passedEnding : String :=
  ", not rows or columns. Confirm outside that the statement succeeds: the permission is given, the object exists unless the statement says IF EXISTS, and BigQuery accepts the values, for example every label and every user that is named."

/-- 意味: 読み飛ばした文についての前提の文。`what` は文が言うこと（`RawStmt.passedNotes` が作る）、`name` は対象、`effect` は、その文が変えるもの。 -/
def passedNote (what name effect : String) : String := "On " ++ name ++ ": " ++ what ++ " " ++ effect ++ passedEnding

/-- 意味: 権限を与える文が変えるもの。 -/
def grantEffect : String := "changes who may use it"

/-- 意味: 役割 `roles` を、対象 `object`（種類と名前）について、`who` が書く相手に与えることについての前提の文。文が成功すること（役割、相手、対象を挙げる）と、組織かプロジェクトが
定義した役割について確かめること。`place` は、文か設定の場所。スクリプトの GRANT と dbt の設定 `grants` が、これを使う。 -/
def grantNotes (place : String) (roles : List String) (who : Bool → List String) (object : String) : List String :=
  passedNote (shortly place fun all => "GRANT " ++ briefly all (roles.map (clipped all 120)) ++ " TO " ++ briefly all (who all)) object grantEffect :: rolesNotes roles

end Flowtract.GoogleSql.Tree
