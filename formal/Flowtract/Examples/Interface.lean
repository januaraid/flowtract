import Flowtract.Assist
import Flowtract.Adapter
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
    ("project", "proj"), ("target", "sales.daily"), ("format", "json")]⟩

/-- A well-formed invocation is accepted as given; the requirements are read from the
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

/-- A combination outside the supported list is not a usage error: the invocation is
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

/-- One defect each: an unknown option, a missing required option, an option given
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
/-- A consistent extraction becomes the common graph. -/
theorem extraction_accepted :
    (normalize (·.createSql) ⟨.dbt, ("dbt", "1.0"),
      ⟨[{ name := "stg", kind := .view, aliases := [], declaredDeps := ["raw"], sqlRefs := ["raw"],
          compiledSql := some "select * from raw" },
        { name := "mart", kind := .table, aliases := [], declaredDeps := ["stg"], sqlRefs := ["stg"],
          compiledSql := some "select * from stg" }], ["raw"]⟩⟩).toOption.map
      (fun g => g.nodes.map (·.name)) = some ["stg", "mart"] := by decide

open Adapter in
/-- The declaration of an incremental node as an adapter extracts it. -/
def rawIncremental (query : Option String) (fullRefresh : Option Bool) : Extraction :=
  ⟨.dbt, ("dbt", "1.0"),
    ⟨[{ name := "mart", kind := .incremental, aliases := [], declaredDeps := ["raw"],
        sqlRefs := ["raw"], compiledSql := some "select * from raw",
        incrementalRefs := query.map fun _ => ["raw", "mart"],
        incremental := some ⟨query, some "merge", ["id"], fullRefresh⟩ }], ["raw"]⟩⟩

open Adapter in
/-- **An incremental node is accepted only with its whole declaration.** With both
compiled queries and the full-refresh setting the extraction becomes the graph. Without
the compiled incremental query (what the compiled SQL of dbt alone gives), or without the
full-refresh setting, it is rejected with that reason; nothing is filled in. -/
theorem incremental_declaration_required :
    let reason := fun (x : Extraction) =>
      match normalize (·.createSql) x with
      | .ok _ => none
      | .error e => some e
    reason (rawIncremental (some "select * from raw where id > (select max(id) from mart)")
      (some false)) = none ∧
    reason (rawIncremental none (some false)) = some (.missingIncrementalQuery "mart") ∧
    reason (rawIncremental (some "select * from raw") none) = some (.missingFullRefresh "mart") := by
  decide

open Effects in
/-- A report is created in the output directory; it is not replaced without the explicit
option, nothing is written into the project, a file name is a plain name, and nothing is
sent anywhere. -/
theorem writes_explicit :
    let ver : Invocation := ⟨.verify, [(.project, "proj"), (.out, "out")]⟩
    let bad : Invocation := ⟨.verify, [(.project, "proj"), (.out, "proj")]⟩
    allowed ⟨ver⟩ (.createFile "out" "report.json") = true ∧
    allowed ⟨ver⟩ (.replaceFile "out" "report.json") = false ∧
    allowed ⟨bad⟩ (.createFile "proj" "report.json") = false ∧
    allowed ⟨ver⟩ (.createFile "out" "../report.json") = false ∧
    allowed ⟨ver⟩ (.network "example.invalid") = false := by decide

end Flowtract.Examples.Interface
