import Flowtract.Assist
import Flowtract.Adapter
import Flowtract.Html

/-!
# Flowtract.Examples.Interface — the interface contracts are satisfiable

Non-vacuity of the F4 contracts: a well-formed invocation is accepted and the same
invocation with one defect is not; a consistent extraction is accepted; an explicit
`run-checks` may run the check of a granted assumption and nothing else on BigQuery; text
with markup is written without markup. General properties are the theorems of
`Flowtract.Cli`, `Adapter`, `Effects`, `Html` and `Assist`, not these examples.
-/

namespace Flowtract.Examples.Interface

open Flowtract Flowtract.Cli

set_option maxRecDepth 100000

def verifyRaw : Raw :=
  ⟨"verify", [("framework", "dataform"), ("project", "proj"), ("target", "sales.daily"),
    ("revision", "r1"), ("format", "json")]⟩

/-- A well-formed invocation is accepted as given; the requirements are read from the
project when no other place is named. -/
theorem verify_accepted :
    (parse verifyRaw).toOption.map (fun i => (i.operation, i.format, i.requirementsRoot)) =
      some (.verify, .json, some "proj") := by decide

def errorOf (raw : Raw) : Option UsageError :=
  match parse raw with
  | .error e => some e
  | .ok _ => none

/-- One defect each: an unknown option, a missing required option, an option given
twice, a value that is not one of the listed ones. -/
theorem defects_rejected :
    errorOf { verifyRaw with options := verifyRaw.options ++ [("force", "yes")] } =
      some (.unknownOption "force") ∧
    errorOf { verifyRaw with options := verifyRaw.options.drop 1 } =
      some (.missingOption .framework) ∧
    errorOf { verifyRaw with options := verifyRaw.options ++ [("target", "sales.weekly")] } =
      some (.duplicateOption .target) ∧
    errorOf ⟨"verify", [("framework", "airflow"), ("project", "proj"), ("target", "t"),
      ("revision", "r1")]⟩ = some (.invalidValue .framework "airflow") := by decide

open Adapter in
/-- A consistent extraction becomes the common graph. -/
theorem extraction_accepted :
    (normalize id ⟨.dbt, ("dbt", "1.0"),
      ⟨[⟨"stg", .view, [], ["raw"], ["raw"], some "select * from raw"⟩,
        ⟨"mart", .table, [], ["stg"], ["stg"], some "select * from stg"⟩], ["raw"]⟩⟩).toOption.map
      (fun g => g.nodes.map (·.name)) = some ["stg", "mart"] := by decide

open Effects in
/-- With an explicit `run-checks`, the check of a granted assumption may run; another
assumption's may not, and no other operation may run it. -/
theorem checks_explicit :
    let run : Invocation := ⟨.runChecks, [(.out, "out")]⟩
    let ver : Invocation := ⟨.verify, []⟩
    allowed ⟨run, [("a1", "d1")]⟩ (.bigQueryCheck ("a1", "d1")) = true ∧
    allowed ⟨run, [("a1", "d1")]⟩ (.bigQueryCheck ("a2", "d2")) = false ∧
    allowed ⟨ver, [("a1", "d1")]⟩ (.bigQueryCheck ("a1", "d1")) = false ∧
    allowed ⟨ver, []⟩ (.writeFile "out" "report.json") = false ∧
    allowed ⟨run, []⟩ (.writeFile "out" "report.json") = true ∧
    allowed ⟨run, []⟩ (.writeFile "out" "../report.json") = false := by decide

/-- Markup in untrusted text is written as text. -/
theorem markup_escaped :
    Html.escape "<b onclick=\"x\">A&B</b>" =
      "&lt;b onclick=&quot;x&quot;&gt;A&amp;B&lt;/b&gt;" := by decide

end Flowtract.Examples.Interface
