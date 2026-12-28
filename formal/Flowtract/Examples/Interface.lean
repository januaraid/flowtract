import Flowtract.Assist
import Flowtract.Adapter.Read
import Flowtract.Effects

/-!
# Flowtract.Examples.Interface — the interface contracts are satisfiable

Non-vacuity of the interface contracts: a well-formed invocation is accepted and the same
invocation with one defect is not; a limit given as an option replaces the default; a
combination of framework, dialect and engine outside the supported list is not processed; a consistent extraction is accepted; a report is
written only into the named output directory. General properties are the theorems of
`Flowtract.Cli`, `Adapter`, `Effects` and `Assist`, not these examples.
-/

namespace Flowtract.Examples.Interface

open Flowtract Flowtract.Cli

set_option maxRecDepth 100000

def verifyRaw : Raw :=
  ⟨"verify", [("framework", "dataform"), ("dialect", "googlesql"), ("engine", "bigquery"),
    ("project", "proj"), ("compiled", "compiled.json"), ("target", "sales.daily"),
    ("format", "json")]⟩

/-- 題名: 例: 整った要件検証の呼び出しは指定どおり受け付けられ、要件はプロジェクトから読まれ、上限は既定値になる

A well-formed invocation is accepted as given; the requirements are read from the
project when no other place is named, the three axes are those named, and the default
limits apply when none is given. -/
theorem verify_accepted :
    (parse verifyRaw).toOption.map
        (fun i => (i.operation, i.format, i.requirementsRoot, i.combination, i.limits)) =
      some (.verify, .json, some "proj", some ⟨"dataform", "googlesql", "bigquery"⟩,
        defaultLimits) := by decide

/-- A limit given as an option replaces the default, the other default stays. Without the
project the invocation is rejected. -/
theorem limit_accepted :
    (parse { verifyRaw with options := verifyRaw.options ++ [("time-limit", "600")] }).toOption.map
        (fun i => (i.operation, i.get .project, i.limits)) =
      some (.verify, some "proj", ⟨600, defaultLimits.memoryMegabytes⟩) ∧
    (parse { verifyRaw with options := verifyRaw.options.filter (·.1 != "project") }).toOption =
      none := by decide

/-- 題名: 例: 一覧に無い組合せは終了コード 4、成果物や設定と食い違う組合せは 3 で、推測では処理されない

A combination outside the supported list is not a usage error: the invocation is
well formed, and the run ends as unsupported (exit code 4) before anything is processed.
A named combination that disagrees with the compiled configuration, or with the framework
that produced the compiled artifact, ends the run as unusable input (exit code 3). -/
theorem combination_not_guessed :
    let other : Invocation := ⟨.verify, [(.framework, "dbt"), (.dialect, "postgresql"),
      (.engine, "bigquery"), (.project, "proj"), (.target, "t")]⟩
    let named : Invocation := ⟨.verify, [(.framework, "dbt"), (.dialect, "googlesql"),
      (.engine, "bigquery"), (.project, "proj"), (.target, "t")]⟩
    (combinationOutcome other .dbt ⟨true, "googlesql", "bigquery"⟩).map
      exitCode = some 4 ∧
    (combinationOutcome named .dbt ⟨true, "postgresql", "bigquery"⟩).map
      exitCode = some 3 ∧
    (combinationOutcome named .dataform
      ⟨true, "googlesql", "bigquery"⟩).map exitCode = some 3 ∧
    (combinationOutcome named .dbt ⟨true, "googlesql", "bigquery"⟩).map
      exitCode = none := by decide

def errorOf (raw : Raw) : Option UsageError :=
  match parse raw with
  | .error e => some e
  | .ok _ => none

/-- 題名: 例: 未知のオプション、必須オプションの欠落、オプションの重複、正の数でない上限は、それぞれの誤りとして拒否される

One defect each: an unknown option, a missing required option, an option given
twice, a limit that is not a positive number. -/
theorem defects_rejected :
    errorOf { verifyRaw with options := verifyRaw.options ++ [("force", "yes")] } =
      some (.unknownOption "force") ∧
    errorOf { verifyRaw with options := verifyRaw.options.drop 1 } =
      some (.missingOption .framework) ∧
    errorOf { verifyRaw with options := verifyRaw.options ++ [("target", "sales.weekly")] } =
      some (.duplicateOption .target) ∧
    errorOf { verifyRaw with options := verifyRaw.options ++ [("time-limit", "0")] } =
      some (.invalidValue .timeLimit "0") ∧
    errorOf { verifyRaw with options := verifyRaw.options ++ [("memory-limit", "unlimited")] } =
      some (.invalidValue .memoryLimit "unlimited") := by decide

open Adapter in
/-- 題名: 例: 整合した dbt の抽出結果は受け付けられ、二つのノードを持つ共通の依存グラフになる

A consistent extraction becomes the common graph. The references in the SQL are not
part of an extraction: they are found by the analysis of the SQL, given here as a
function that finds none. -/
theorem extraction_accepted :
    (normalize (fun _ => []) (fun d => d.createSql.getD "") ⟨.dbt, ("dbt", "1.0"),
      ⟨[{ name := "stg", kind := .view, aliases := [], declaredDeps := ["raw"],
          compiledSql := some "select * from raw" },
        { name := "mart", kind := .table, aliases := [], declaredDeps := ["stg"],
          compiledSql := some "select * from stg" }], ["raw"]⟩⟩).toOption.map
      (fun g => g.nodes.map (·.name)) = some ["stg", "mart"] := by decide

open Adapter in
/-- The declaration of an incremental node as a reading rule extracts it: the strategy
and the key as written, the update they mean, and that the table may be rebuilt. -/
def rawIncremental (kind : Dependency.NodeKind) (query : Option String) : Extraction :=
  ⟨.dbt, ("dbt", "1.0"),
    ⟨[{ name := "mart", kind := kind, aliases := [], declaredDeps := ["raw"],
        compiledSql := some "select * from raw",
        incremental := some { query, strategy := some "merge", uniqueKey := .columns ["id"], update := .mergeByKey ["id"], fullRefresh := .allowed } }],
      ["raw"]⟩⟩

open Adapter in
/-- 題名: 例: 増分ノードは両方のクエリがあれば受け付けられ、増分クエリが無いときや増分でないノードに更新の宣言があるときは拒否される

**An incremental node is accepted only with its whole declaration.** With both
compiled queries the extraction becomes the graph. Without the compiled incremental query
(what one compile result of dbt alone gives) it is rejected with that reason; nothing is
filled in. A declaration of an update on a node that is not incremental is rejected too. -/
theorem incremental_declaration_required :
    let reason := fun (x : Extraction) =>
      match normalize (fun _ => []) (fun d => d.createSql.getD "") x with
      | .ok _ => none
      | .error e => some e
    reason (rawIncremental .incremental
      (some "select * from raw where id > (select max(id) from mart)")) = none ∧
    reason (rawIncremental .incremental none) = some (.missingIncrementalQuery "mart") ∧
    reason (rawIncremental .table (some "select * from raw")) =
      some (.incrementalOnOtherKind "mart") := by
  decide

open Adapter in
/-- 題名: 例: 互いに依存する二つのノードは依存順に並べられず、両者の名前を挙げて拒否される

**A dependency cycle is rejected when the artifact is read**: two nodes that depend on
each other cannot be ordered, and the reason names them. -/
theorem cycle_rejected :
    (match normalize (fun _ => []) (fun d => d.createSql.getD "") ⟨.dataform, ("dataform", "3.2.1"),
      ⟨[{ name := "a", kind := .table, aliases := [], declaredDeps := ["b"],
          compiledSql := some "select * from b" },
        { name := "b", kind := .table, aliases := [], declaredDeps := ["a"],
          compiledSql := some "select * from a" }], []⟩⟩ with
      | .ok _ => none
      | .error e => some e) = some (.noDependencyOrder ["a", "b"]) := by decide

open Adapter in
/-- 題名: 例: Dataform と dbt の戦略とキーの宣言の、形式モデルの更新方式への対応づけ

**The mapping from a declared update to an update of the model.** Dataform: a unique
key means update-and-insert by that key, no key means append, also when the strategy
`MERGE` is written. dbt (BigQuery): a key written as a list of column names means
update-and-insert by key. The replacement of partitions and a dbt key written as a string are
updates that only their statements describe, and so is `microbatch`; unknown names are refused. -/
theorem update_mapping :
    dataformUpdate none (.columns ["order_id"]) = .mergeByKey ["order_id"] ∧
    dataformUpdate (some "MERGE") .absent = .append ∧
    dataformUpdate (some "INSERT_OVERWRITE") .absent = .byStatement ∧
    dbtUpdate none (.columns ["order_id"]) = .mergeByKey ["order_id"] ∧
    dbtUpdate none .absent = .append ∧
    dbtUpdate (some "insert_overwrite") (.columns ["order_id"]) = .byStatement ∧
    dbtUpdate (some "merge") (.text "order_id") = .byStatement ∧
    dbtUpdate (some "microbatch") .absent = .byStatement ∧
    dbtUpdate (some "delete+insert") .absent = .other "delete+insert" := by
  decide

open Adapter in
/-- 題名: 例: Dataform のノードの知らないキーと、対応していない機能のキーは、対応範囲外の理由として挙がり、前処理の文は挙がらない

**An unknown key and a feature that is not supported are reported.** A Dataform table with
`preOps`, disabled, and with a key the rules do not know: the last two are reported; `preOps` is not
a reason, its text is delivered. -/
theorem unknown_key_reported :
    (Dataform.tableNode (.obj
      [ ("type", .str "table"), ("enumType", .str "TABLE"),
        ("target", .obj [("database", .str "p"), ("schema", .str "mart"), ("name", .str "t")]),
        ("query", .str "select 1"), ("disabled", .bool true),
        ("preOps", .arr [.str "DECLARE x INT64"]), ("newSetting", .bool true) ])).declaredUnsupported =
      [("disabled", "true"), ("unknown key: newSetting", "true")] := by
  decide

open Adapter in
/-- What the shell hands over for `read` on a small Dataform compile result: one source,
one table that reads it. -/
def readInput (framework : String) (extra : List (String × Json)) : ReadInput :=
  { operation := "read"
    options := [("framework", framework), ("dialect", "googlesql"), ("engine", "bigquery"),
      ("compiled", "compile.json"), ("target", "p.mart.t")]
    artifacts := [⟨"compiled", "file", "",
      [⟨"", "", 0, some (.obj
        [ ("dataformCoreVersion", .str "3.2.1"),
          ("projectConfig", .obj [("warehouse", .str "bigquery")]),
          ("declarations", .arr [.obj [("target",
            .obj [("database", .str "p"), ("schema", .str "raw"), ("name", .str "s")])]]),
          ("tables", .arr [.obj ([ ("type", .str "table"), ("enumType", .str "TABLE"),
            ("target", .obj [("database", .str "p"), ("schema", .str "mart"), ("name", .str "t")]),
            ("dependencyTargets", .arr [.obj
              [("database", .str "p"), ("schema", .str "raw"), ("name", .str "s")]]),
            ("query", .str "select * from `p.raw.s`") ] ++ extra)]) ]), ""⟩], []⟩] }

open Adapter in
/-- 題名: 例: 小さな Dataform 成果物の read は、そのままなら 0、dbt として指定すれば 3、対象に対応していない設定があれば 4 で終わる

**The operation `read` on a small artifact.** Read as it is, the answer is delivered
(exit code 0). Named as a dbt artifact it is unusable input (3). When the table that is
the target has a key the rules do not know it is unsupported (4). -/
theorem read_outcomes :
    exitCode (readAnswer (readInput "dataform" [])).outcome = 0 ∧
    exitCode (readAnswer (readInput "dbt" [])).outcome = 3 ∧
    exitCode (readAnswer (readInput "dataform" [("newSetting", .bool true)])).outcome
      = 4 := by
  decide

open Effects in
/-- A report is created in the output directory; it is not replaced as an ordinary file
without the explicit option, it is not created in the project directory when that is named
as the output directory, a file name is a plain name, and nothing is sent anywhere. -/
theorem writes_explicit :
    let ver : Invocation := ⟨.verify, [(.project, "proj"), (.out, "out")]⟩
    let bad : Invocation := ⟨.verify, [(.project, "proj"), (.out, "proj")]⟩
    allowed ⟨ver, []⟩ (.createFile "out" "report.json") = true ∧
    allowed ⟨ver, []⟩ (.replaceFile "out" "report.json") = false ∧
    allowed ⟨bad, []⟩ (.createFile "proj" "report.json") = false ∧
    allowed ⟨ver, []⟩ (.createFile "out" "../report.json") = false ∧
    allowed ⟨ver, []⟩ (.network "example.invalid") = false := by decide

end Flowtract.Examples.Interface
