import Flowtract.Verify.Render
import Verifier.Library
import Flowtract.Setup
import Verifier.Instructions

/-!
# Verifier.Authoring — the instruction text of the work on a requirement

The text `flowtract instruct --task formalize`, `--task amend` and `--task repair --artifact
requirement` write beside the work package, for a reader (a person or an external AI) who knows
Lean and nothing about Flowtract. Everything concrete in it comes from the project (the
requirement systems read as literals), from the work package of the specification
(`Flowtract.Assist.Package`: the rules with their texts, what Flowtract does not judge, the
definitions and statements with their Lean text) and from `Verifier.Library.authorItems`; the
fixed sentences are written here. The text takes no part in any judgement: it cannot change a
check, a goal or a verdict.
-/

namespace Verifier.Authoring

open Flowtract Flowtract.Verify Verifier.Instructions

/-- What the text needs besides the package. -/
structure Info where
  target : String
  /-- The current requirement system of the target, if the project has one. -/
  current : Option Spec.System
  otherTargets : List String
  systemsConst : String
  specModules : List String
  /-- The problems of the check, for a repair. -/
  problems : List String
  /-- The command that checks the product, with the options as typed. -/
  checkCommand : String
  notPrinted : List String
  /-- What the package names without giving it, one line each (`Verifier.unavailableLines`). -/
  unavailable : List String := []

/-- The target as the text names it: a repair without a target is about every system. -/
def targetWords (t : String) : String :=
  if t.isEmpty then "every requirement system of the project" else t

def taskTitle : Cli.Task → String
  | .formalize => "Write a new requirement system"
  | .amend => "Change a requirement system"
  | .repair => "Correct a requirement system"
  | .prove => "Prove"

/-- A skeleton of a requirement system for the target, to be filled in. -/
def template (target : String) : String :=
  "import Flowtract.Verify\nimport Flowtract.Spec\n\nnamespace MyProject\n\nopen Flowtract Flowtract.GoogleSql\n\n" ++
  "/-- The columns of the final table, with their names and types, in order: what the readers of the table rely on.\n\n意味: …（読む人のための説明） -/\n" ++
  "def outputColumns : List OutputColumn :=\n  [⟨\"order_id\", .int64⟩, ⟨\"amount_cents\", .int64⟩]\n\n" ++
  "/-- 題名: <what the proposition states, never more>\n\n意味: …\n\n例: … -/\n" ++
  "def amountsPositive : ReqDef :=\n  { target := \"" ++ target ++ "\"\n    columns := outputColumns\n    post := fun _db output =>\n      ∀ row ∈ output, ∃ amount : Int, row[1]? = some (Value.int amount) ∧ 0 < amount }\n\n" ++
  "def systems : List Flowtract.Spec.System :=\n  [ { target := \"" ++ target ++ "\"\n      title := \"<the table in the words of its readers>\"\n      purpose := \"<why the table exists>\"\n      requirements :=\n        [ { id := \"R-01\"\n            title := \"<a sentence that says what has to hold>\"\n            purpose := \"<why it is needed>\"\n            conditions :=\n              [ { text := \"<what concretely must be the case>\"\n                  propositions := [ { id := \"R-01.amounts-positive\", statement := ``MyProject.amountsPositive } ]\n                  description := {\n                    scene := some {\n                      who := \"<who>\"\n                      situation := \"<in which situation>\"\n                      wants := \"<wants to do what>\" } } },\n                { text := \"<a condition not yet formalized: it has no proposition and nothing is claimed for it>\"\n                  description := {\n                    scene := none -- <ask who, in which situation, wants what; never invent it>\n                    notFormal := \"<why it has no proposition yet>\" } } ] } ] } ]\n\nend MyProject"

/-- **The instruction text of the work on a requirement.** -/
def text (p : Assist.Package) (info : Info) : String :=
  let task := p.task
  let head :=
    ["# " ++ taskTitle task ++ " for " ++ targetWords info.target, "",
     "WORK PACKAGE; NO VERIFICATION WAS PERFORMED OR ESTABLISHED. Nothing in this directory is a requirement, a proof or a result.", "",
     "You are asked to write the requirements of one final table of a data pipeline in Lean 4, as a requirement system that Flowtract reads. Flowtract does not interpret natural language and calls no AI: what the people who own the table want is told to you by them; you write it in Lean; Flowtract checks the structure of what you wrote (`flowtract check --artifact requirement`) and, later, verifies the compiled SQL against it (`flowtract verify`, with proofs). A passing check says nothing about whether the requirement is the right one: people review that in the catalog (`flowtract docs`).", "",
     "The work package `flowtract-work-package.json` (format `" ++ packageFormat ++ "`) has the same content in machine-readable form. The command line describes itself with `flowtract describe`."] ++
    (if p.usable then [] else
      ["", "**This package is NOT complete.** Some content could not be given (listed under \"Not available\" below). Missing dependency information is not \"no dependencies\"."])
  let taskBody := section_ "Your task" (match task with
    | .formalize =>
      ["The project has no requirement system for `" ++ info.target ++ "` yet. Write one, in a module of the specification (" ++
        ", ".intercalate (info.specModules.map fun m => "`" ++ m ++ "`") ++ ") or in a module it imports, and add it to the list constant `" ++
        info.systemsConst ++ "`. One requirement system per final table.", "",
       "What the pipeline is now, as facts of the present SQL (never the requirement): `flowtract read --framework … --dialect googlesql --engine bigquery --compiled … --target " ++ info.target ++ " --format json` gives the dependency closure of the target and its external input tables; `flowtract translate … --project <the project> --target " ++ info.target ++ " --format json` gives the output columns as the present SQL derives them (names and types), the declared schemas of the input tables it reads, or the reason why the SQL is outside the supported range. Use them to name tables and columns exactly; what the table must contain is decided by the people who own it."]
    | .amend =>
      ["Change the requirement system of `" ++ info.target ++ "` as the people who own it asked: add, change or retire requirements and conditions. Requirements that are not being changed keep their identifiers, statements and assumptions. The current system is printed below."]
    | .repair =>
      ["`flowtract check --artifact requirement` reported the problems listed below for the requirement systems of the project. Correct them; do not weaken or remove a requirement to make a problem go away — a problem that cannot be corrected without changing the meaning of a requirement is put to its owner."]
    | .prove => [] )
  let current := match info.current with
    | none => section_ "The current requirement system" ["None for this target."]
    | some s =>
      section_ "The current requirement system"
        (["Target `" ++ s.target ++ "`" ++ (if s.title.isEmpty then "" else " — " ++ s.title) ++
          ". Common assumptions: " ++ (if s.commonAssumptions.isEmpty then "none" else
            ", ".intercalate (s.commonAssumptions.map fun a => "`" ++ a.toString ++ "`")) ++ ".", ""] ++
         s.requirements.flatMap (fun r =>
          ["* Requirement " ++ r.id ++ ": " ++ r.title] ++
          r.conditions.zipIdx.map fun (c, k) =>
            "  * Condition " ++ Spec.conditionLabel r.id k ++ ": " ++ c.text ++
              (if c.propositions.isEmpty then " — no formal proposition" else
                " — propositions: " ++ ", ".intercalate (c.propositions.map fun q =>
                  "`" ++ q.id ++ "` (" ++ kindName q.kind ++ ", statement `" ++ q.statement.toString ++ "`)"))) ++
         ["", "Texts for people (titles, purposes, descriptions, usage scenes) are not interpreted here; read them in the source of the project, and find the missing ones in `quality.json` of `flowtract docs`."])
  let others := section_ "Other requirement systems of the project"
    (if info.otherTargets.isEmpty then ["None."] else
      ["Targets: " ++ ", ".intercalate (info.otherTargets.map fun t => "`" ++ t ++ "`") ++
        ". Definitions and assumptions may be shared with them; their requirements are not part of this task."])
  let problems := if task == .repair then
      section_ "Problems the check reported" (if info.problems.isEmpty then ["None."] else info.problems.map ("* " ++ ·))
    else []
  let howToWrite := section_ "How a requirement system is written"
    (["The essentials are here; the full account is chapter 3 of `docs/verify-guide.md` in the public repository https://github.com/januaraid/flowtract at the tag of the release you run (`flowtract --version`).", "",
      "* **A statement** (`Flowtract.ReqDef`) is a Lean proposition about the input database and the content of the final table, together with the target's full name and the **output columns**: the names (letter case counts), types and order of the columns of the final table. Every statement of a system states the same list; the verification compares it with the columns the SQL gives. Decide the columns from what the readers of the table rely on, not by copying the SQL.",
      "* A row is the list of its values; a value is `none` for NULL. A row of a declared input table holds the columns that have value semantics (BOOL and INT64 today), in the order of the declaration. Tables are lists of rows; order has no meaning, multiplicity has.",
      "* **A requirement system** (`Flowtract.Spec.System`): the target, requirements (identifier, title — a sentence that says what has to hold —, purpose), conditions (a concrete text, the formal propositions that express it, a description for people), common assumptions. A condition without a proposition is allowed: it is shown as not formalized, and nothing is claimed for it.",
      "* **An assumption** (`Flowtract.AssumptionDef`) is a property of the input data a statement needs (uniqueness of a key, for example). It declares the tables it reads, which must be external inputs of the target's dependency closure. Common assumptions apply to every proposition and to normal execution; individual assumptions (`assumptions` of a proposition) to that proposition and to normal execution. An assumption that a proof established in the run uses is reported as to be confirmed outside; one that no such proof uses is reported as unused. Adding one is a change of the requirement, which its owner decides.",
      "* **Normal execution** (the pipeline runs without a run-time error on every admissible input) is a requirement Flowtract adds by itself; do not write it.",
      "* **Do not put the conclusion into the premises**, and do not write only properties that an empty table satisfies: say also that the rows that should be there are there.",
      "* The systems and the evidence are read as written literals (no `map`, no `++` in the lists); texts for people may be literals, shared constants or computed: they never change a verdict.",
      "* Every statement and assumption gets a documentation comment whose first paragraph is `題名: …` (a human title, never stronger than the proposition), followed by `意味:` and `例:` where they help.", "",
      "A skeleton (names, columns and texts are placeholders to replace):", ""] ++
     fenced "lean" (template info.target))
  let scenes := section_ "Usage scenes (a required step)"
    ["Every condition gets a usage scene in its `description`: who (`who`), in which situation (`situation`), wants to do what (`wants`), in the words of the business, without internal implementation. It lets a person compare the formal proposition with the business intent. Do not invent a scene: if you do not know it, ask the people who own the requirement, and until then leave `scene` empty and report the condition. A missing scene never prevents a verification; `flowtract docs` lists it in `quality.json` (issue `no-scene`)."]
  let schemas := section_ "Declared schemas of the external input tables"
    ["The schema of every external input table the target reads is declared in Lean (`Flowtract.Schema.Table`, a list constant that `schemas` in the section `[catalog]` of `flowtract.toml` names). Do not transcribe it by hand: obtain the table metadata (for BigQuery, the JSON of `bq show --format=json <table>`, with the permission of the people who own the environment) and convert it with " ++ Setup.importSchema ++ ". Keep no environment-specific identifiers or data in the project beyond what the declaration needs, and delete the temporary metadata. A column declared REQUIRED holds no NULL in every goal; constraints BigQuery does not enforce (PRIMARY KEY) are never premises."]
  let rules := section_ "Rules" (p.directives.map fun d => "* " ++ d.text ++ " (`" ++ tag d ++ "`)")
  let check := section_ "How to check your work"
    ["1. `" ++ info.checkCommand ++ "` — the structural check (identifiers, one system per target, statements defined for the target, assumptions defined, output columns stated alike). Exit code 0 means no problem was found; it is not a verification. Correct what it reports (`flowtract instruct --task repair --artifact requirement …` gives the problems back with this package).",
     "2. `flowtract docs --requirements <the project> --out <a directory outside the project>` — the catalog for people, and `quality.json` / `quality.txt`, the quality check of the readings: work through the classes `missing` and `metadata` for this target (titles, words for definitions, names of variables, usage scenes). It is not a verification. `flowtract docs-site --catalogs <the directory that holds it> --out <another directory>` makes the page `flowtract-catalog.html` for the people who review.",
     "3. Report to the people who own the requirement what you wrote, what you assumed and what is open (below)."]
  let notJudged := section_ "What Flowtract does not judge (report it for people to review)"
    (p.notJudged.map fun n => "* " ++ n.text)
  let statements := section_ "The statements and assumptions, as written in the project"
    (if p.statements.isEmpty then ["None."] else
      let sources := (p.statements.map (·.text)).eraseDups
      sources.flatMap fun t => (match t with
        | some t => fenced "lean" t
        | none => ["(not available)"]) ++ [""])
  let library := section_ "Definitions of the formal package for authors"
    (["The declarations of the formal package that a requirement system, a statement, an assumption, the output columns, a declared schema and the evidence are written with, and what they refer to inside the formal package, as written in its source."] ++
      Library.authorItems.flatMap fun it => [""] ++ fenced "lean" it.text)
  let unavailable := section_ "Not available or not printed"
    (info.unavailable.map ("* " ++ ·) ++
     (info.notPrinted.map fun n => "* `" ++ n ++ "` (a declaration outside the project that a statement refers to; not printed)") ++
     (if p.unavailable.isEmpty && info.notPrinted.isEmpty then ["Nothing."] else []))
  let identity := section_ "Identification"
    (p.toolVersions.map (fun v => "* " ++ v.1 ++ " " ++ v.2) ++ ["* semantics digest " ++ p.semanticsDigest])
  let ls := head ++ taskBody ++ problems ++ current ++ others ++ howToWrite ++ scenes ++ schemas ++ rules ++
    check ++ notJudged ++ statements ++ library ++ unavailable ++ identity
  String.join (ls.map (· ++ "\n"))

end Verifier.Authoring
