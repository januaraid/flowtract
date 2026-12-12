import Flowtract.Assist
import Flowtract.Adapter
import Flowtract.Effects

/-!
# Flowtract.Examples.Interface — the interface contracts are satisfiable

Non-vacuity of the interface contracts: a well-formed invocation is accepted and the same
invocation with one defect is not; an invocation of the equivalence verification names
both versions; a combination of framework, dialect and engine outside the supported list
is not processed; a consistent extraction is accepted; a report is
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

def equivRaw : Raw :=
  ⟨"equiv", [("framework", "dbt"), ("dialect", "googlesql"), ("engine", "bigquery"),
    ("old-project", "build/old"), ("new-project", "build/new"), ("target", "sales.daily"),
    ("requirements", "reqs"), ("time-limit", "600")]⟩

/-- An equivalence verification names the old and the new compiled project explicitly;
a limit given as an option replaces the default, the other default stays. Without the
old project the invocation is rejected. -/
theorem equiv_accepted :
    (parse equivRaw).toOption.map
        (fun i => (i.operation, i.get .oldProject, i.get .newProject, i.limits)) =
      some (.equiv, some "build/old", some "build/new", ⟨600, defaultLimits.memoryMegabytes⟩) ∧
    (parse { equivRaw with options := equivRaw.options.filter (·.1 != "old-project") }).toOption =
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
    (combinationOutcome other [.dbt] []).map exitCode = some 4 ∧
    (combinationOutcome named [.dbt] [⟨supportedSemantics, true, "postgresql", "bigquery"⟩]).map
      exitCode = some 3 ∧
    (combinationOutcome named [.dataform]
      [⟨supportedSemantics, true, "googlesql", "bigquery"⟩]).map exitCode = some 3 ∧
    (combinationOutcome named [.dbt] [⟨supportedSemantics, true, "googlesql", "bigquery"⟩]).map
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
    (normalize id ⟨.dbt, ("dbt", "1.0"),
      ⟨[⟨"stg", .view, [], ["raw"], ["raw"], some "select * from raw"⟩,
        ⟨"mart", .table, [], ["stg"], ["stg"], some "select * from stg"⟩], ["raw"]⟩⟩).toOption.map
      (fun g => g.nodes.map (·.name)) = some ["stg", "mart"] := by decide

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
