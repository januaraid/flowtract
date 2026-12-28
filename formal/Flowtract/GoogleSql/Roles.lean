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

`dataOwner` は、行のアクセス制御とデータポリシーそのものを変えられる。それは、与えた相手の別の操作であり、与える文は、だれの見る行も変えない（`rolesGround`）。

例: `roles/bigquery.jobUser` は、プロジェクトにだけ与えられる。 -/
def roleTable : List (String × List String) :=
  ((["dataViewer", "dataEditor", "dataOwner", "metadataViewer"].map (·, grantKinds)) ++ [("user", ["SCHEMA", "PROJECT"])] ++
    ["jobUser", "readSessionUser", "connectionUser", "connectionAdmin", "resourceViewer", "resourceEditor", "resourceAdmin", "studioUser"].map (·, ["PROJECT"])).map
    fun r => ("roles/bigquery." ++ r.1, r.2)

/-- 意味: 与えてよい、BigQuery が定めた役割の一覧（`roleTable`）。 -/
def plainRoles : List String := roleTable.map (·.1)

/-- 意味: 役割の名前に使ってよい文字。英字、数字と、`_`、`.`、`-`、`:`、`/`。 -/
def roleChar (c : Char) : Bool := c.isAlphanum || ['_', '.', '-', ':', '/'].contains c

/-- **dbt writes the name of a role into its SQL as it is**, between backquotes. A name with a backquote would end there, and what follows would be SQL of its own.

意味: 役割の名前の形であること。`roles/<役割>`、`projects/<プロジェクト>/roles/<役割>`、`organizations/<組織>/roles/<役割>` のどれかで、役割は英字、数字、`_`、`.` だけ、
プロジェクトと組織は、さらに `-` と `:` だけからなる。 -/
def isRoleName (role : String) : Bool :=
  let named (s : String) := s != "" && s.toList.all fun c => roleChar c && !['-', ':'].contains c
  role.toList.all roleChar && match role.splitOn "/" with
  | ["roles", name] => named name
  | [place, owner, "roles", name] => ["projects", "organizations"].contains place && owner != "" && named name
  | _ => false

/-- 意味: 組織かプロジェクトが自分で定義した役割の名前（`projects/<プロジェクト>/roles/<役割>`、`organizations/<組織>/roles/<役割>`）であること。

例: `projects/my-project/roles/analyst`。 -/
def isOwnRole (role : String) : Bool := isRoleName role && !role.startsWith "roles/"

#guard isOwnRole "projects/my-project/roles/analyst" && isOwnRole "organizations/123/roles/a" && isOwnRole "projects/example.com:p/roles/a_b.c" &&
  !["roles/bigquery.admin", "projects//roles/a", "projects/p/roles/", "folders/1/roles/a", "projects/p/roles/a/b", "projects/p/roles/a-b", "projects/p/roles/a` on table T to 'u'; delete from T where true; grant `b",
    "projects/p q/roles/a", "projects/p/roles/a\nb", "projects/p/roles/é"].any isOwnRole
#guard plainRoles.all isRoleName

/-- 意味: 名前が役割の形でないことを述べる、断る理由。形が正しければ「なし」。 -/
def roleNameReason (role : String) : Option String :=
  if isRoleName role then none else some ("the name of a role " ++ role.quote ++
    ": it is not roles/…, projects/…/roles/… or organizations/…/roles/… with letters, digits, _ and . (in a project or an organisation also - and :) only")

/-- **One rule for both ways a right is given**, the statement of a script and the setting of dbt.

意味: 種類 `kind` の対象に役割 `roles` を与えることを断る理由と、その代わりに受け付けるもの。断らなければ「なし」。断るのは、文書が対象の種類を挙げていないとき、役割の名前の形でないとき（`isRoleName`）、見える行と値を変えるか、
変えないと分かっていない役割のとき、文書がその役割を与える対象に、その種類が入らないとき。 -/
def grantRefusal (kind : String) (roles : List String) : Option (String × String) :=
  if !grantKinds.contains kind then
    some ("rights on " ++ kind ++ ": the documentation of GRANT names no such type of resource", ", ".intercalate grantKinds)
  else if let some reason := roles.findSome? roleNameReason then some (reason, "the name of a role")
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

/-- **The name of a role that is accepted cannot end the name in the SQL that dbt writes**, nor begin another statement.

題名: 受け付けた役割の名前には、英字、数字、`_`、`.`、`-`、`:`、`/` のほかの文字が無い。逆引用符も、空白も、`;` も無い

変数:
* `kind` — 対象の種類。例: `TABLE`
* `roles` — 与える役割の一覧
* `r` — その中の 1 つ。例: `projects/my-project/roles/analyst` -/
theorem grantRefusal_plain {kind : String} {roles : List String} (h : grantRefusal kind roles = none) :
    ∀ r ∈ roles, (∀ c ∈ r.toList, roleChar c = true) ∧ '`' ∉ r.toList ∧ ' ' ∉ r.toList ∧ ';' ∉ r.toList := by
  intro r hr
  have all : ∀ c ∈ r.toList, roleChar c = true := by
    unfold grantRefusal at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hn
        have hf := List.findSome?_eq_none_iff.1 (Option.eq_none_iff_forall_ne_some.2 hn) r hr
        unfold roleNameReason at hf
        split at hf
        · rename_i ok
          unfold isRoleName at ok
          exact List.all_eq_true.1 (Bool.and_eq_true_iff.1 ok).1
        · cases hf
  exact ⟨all, fun hc => absurd (all _ hc) (by decide), fun hc => absurd (all _ hc) (by decide), fun hc => absurd (all _ hc) (by decide)⟩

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

/-- 意味: 何かを省いたことと、文の場所 `place`。場所が分からなければ、省いたことだけ。 -/
def shortenedAt : Option String → String
  | none => " (shortened)"
  | some p => " (shortened; the statement is at " ++ p ++ ")"

/-- **Two statements never give one text because a part of them is left out.** `text true` is what the statement says and `text false` the short form of it.

意味: 文が言うことの、短く書いたもの。何かを縮めたか省いたなら、そのことと、分かっていれば文の場所 `place` を添える。 -/
def shortly (place : Option String) (text : Bool → String) : String :=
  if text true = text false then text false else text false ++ shortenedAt place

/-- 意味: 文字列の定数を、引用符で囲んで書いたもの。`all` でなければ、長いものを縮める。 -/
def shownString (all : Bool) (s : String) : String := "\"" ++ clipped all 40 s ++ "\""

/-- 意味: 読み飛ばした文についての前提の文の終わり。 -/
def passedEnding : String :=
  ", not rows or columns. Confirm outside that the statement succeeds: the permission is given, the object is of the kind that the statement names and exists unless the statement says IF EXISTS, and BigQuery accepts the values, for example every label and every user that is named."

/-- 意味: 読み飛ばした文についての前提の文。`what` は文が言うこと（`RawStmt.passedNotes` が作る）、`name` は対象、`effect` は、その文が変えるもの。 -/
def passedNote (what name effect : String) : String := "On " ++ name ++ ": " ++ what ++ " " ++ effect ++ passedEnding

/-- 意味: 権限を与える文が変えるもの。 -/
def grantEffect : String := "changes who may use it"

/-- 意味: 役割 `roles` を、対象 `object`（種類と名前）について、`who` が書く相手に与えることについての前提の文。文が成功すること（役割、相手、対象を挙げる）と、組織かプロジェクトが
定義した役割について確かめること。`place` は、文か設定の場所。スクリプトの GRANT と dbt の設定 `grants` が、これを使う。 -/
def grantNotes (place : Option String) (roles : List String) (who : Bool → List String) (object : String) : List String :=
  passedNote (shortly place fun all => "GRANT " ++ briefly all (roles.map (clipped all 120)) ++ " TO " ++ briefly all (who all)) object grantEffect :: rolesNotes roles

end Flowtract.GoogleSql.Tree
