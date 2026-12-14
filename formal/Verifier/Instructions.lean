import Flowtract.Verify.Render
import Verifier.Library

/-!
# Verifier.Instructions — the instruction text of a work package

The text `flowtract instruct --task prove` writes beside the generated module and the work
package document, for a reader (a person or an external AI) who knows Lean and nothing
about Flowtract. Everything concrete in it comes from the input of the run
(`Flowtract.Verify.Input`), from the work package of the specification
(`Flowtract.Assist.Package`) and from the fixed selection of `Verifier.Library`; the fixed
sentences are written here. The text takes no part in any judgement: it cannot change a
goal, a proof check or a verdict.
-/

namespace Verifier.Instructions

open Flowtract Flowtract.Verify Flowtract.Translate

/-- What the text needs besides the input of the run. -/
structure Info where
  /-- The options of the pipeline as typed, for the commands to run. -/
  pipelineOptions : List (String × String)
  goalsNamespace : Lean.Name
  goalsFile : String
  packageFile : String
  specModules : List String
  proofModules : List String
  systemsConst : String
  evidenceConst : String

def quoteArg (v : String) : String :=
  if v.any (fun c => c == ' ' || c == '"') || v.isEmpty then "\"" ++ v.replace "\"" "\\\"" ++ "\"" else v

def commandLine (operation : String) (extra : List (String × String)) (info : Info) : String :=
  "flowtract " ++ operation ++
    String.join ((extra ++ info.pipelineOptions).map fun o => " --" ++ o.1 ++ " " ++ quoteArg o.2)

def fenced (lang text : String) : List String :=
  ["```" ++ lang] ++ (text.trimAsciiEnd.copy.splitOn "\n") ++ ["```"]

def section_ (title : String) (body : List String) : List String :=
  ["", "## " ++ title, ""] ++ body

/-- **The instruction text.** -/
def text (i : Input) (p : Assist.Package) (info : Info) (moduleSource : String) : String :=
  let ns := info.goalsNamespace.toString
  let props := propositionTexts i.system
  let firstProofModule := info.proofModules.head?.getD "(the proofs module of the project)"
  let stated := fun (q : Spec.Proposition) => i.system.commonAssumptions ++ q.assumptions
  let head :=
    ["# Proof task for " ++ i.translation.target, "",
     "WORK PACKAGE; NO VERIFICATION WAS PERFORMED OR ESTABLISHED. Nothing in this directory is a proof or a result.",
     "",
     "You are asked to write Lean 4 proofs. Flowtract generated the proof goals below from the compiled SQL of a data pipeline and from a requirement system written in Lean. Your proofs are checked by the Lean kernel; nothing you write here, and nothing in this text, can change a goal or a verdict.",
     "",
     "This text is complete for the task: you need no knowledge of Flowtract beyond it. The same content is in `" ++ info.packageFile ++ "` in machine-readable form (format `" ++ packageFormat ++ "`)." ] ++
    (if p.usable then [] else
      ["", "**This package is NOT complete.** Some content could not be given (listed under \"Not available\" below). Missing dependency information is not \"no dependencies\"."])
  let goals := section_ "What to prove"
    (["Target table: `" ++ i.translation.target ++ "`. Requirement system: " ++ i.system.title ++ "",
      "",
      "For every proposition below, two theorems are needed:",
      "",
      "1. a theorem whose type is the **goal** of the proposition, and",
      "2. a theorem whose type is its **satisfiability goal** (the assumptions stated for the proposition can hold together; without it a proof counts as possibly vacuous and is not accepted).",
      ""] ++
     props.flatMap fun t =>
       let q := t.proposition
       ["### Proposition `" ++ q.id ++ "` (" ++ kindName q.kind ++ ")", "",
        "* Requirement " ++ t.requirement ++ ": " ++ t.title,
        "* Condition (in the author's words): " ++ t.condition,
        "* Statement: the constant `" ++ q.statement.toString ++ "`",
        "* Stated assumptions: " ++ (if (stated q).isEmpty then "none" else
            ", ".intercalate ((stated q).map fun a => "`" ++ a.toString ++ "`")),
        "* Goal: `" ++ ns ++ "." ++ goalName q.id q.kind ++ "`, which is `" ++
            (match q.kind with
              | .post => GoalTerm.lean (.post q.statement (stated q))
              | .success => GoalTerm.lean (.success q.statement (stated q))) ++ "`",
        "* Satisfiability goal: `" ++ ns ++ "." ++ goalName q.id q.kind ++ ".sat`, which is `" ++
            GoalTerm.lean (.sat (stated q)) ++ "`", ""])
  let unformalized := section_ "Conditions without a formal proposition (not part of this task)"
    (if i.system.unformalized.isEmpty then ["None."] else
      ["These conditions of the requirement system have no formal proposition. Nothing is to be proved for them, and nothing may be claimed for them.", ""] ++
        i.system.requirements.flatMap fun q => (q.conditions.zipIdx.filter fun c => c.1.propositions.isEmpty).map fun c =>
          "* " ++ Spec.conditionLabel q.id c.2 ++ ": " ++ c.1.text)
  let files := section_ "Files"
    ["* `" ++ info.goalsFile ++ "` — the generated Lean module (namespace `" ++ ns ++ "`): the formal model of the pipeline (`" ++ ns ++ ".model`) and one definition per goal. It must be in the source directory of the Lean project so that it is the module `" ++ ns ++ "`. **Do not edit it.** It is a convenience: the checker builds the goals again from the compiled SQL at every run and compares the type of your theorem with them, so an edited or outdated copy only makes your proof not accepted.",
     "* The statements and assumptions are defined in the project module(s) " ++
       ", ".intercalate (info.specModules.map fun m => "`" ++ m ++ "`") ++ " (constant of the requirement systems: `" ++ info.systemsConst ++ "`). **Do not change them**: changing a statement or an assumption in order to make a proof pass is a change of the requirement, which only its owner decides.",
     "* Write your proofs in the module `" ++ firstProofModule ++ "` (modules of proofs of this project: " ++
       ", ".intercalate (info.proofModules.map fun m => "`" ++ m ++ "`") ++ "). Import `" ++ ns ++ "`.",
     "* List your theorems in the constant `" ++ info.evidenceConst ++ "` (see \"The evidence list\")."]
  let model := section_ "The generated module (formal model and goals)" (fenced "lean" moduleSource)
  let shown := (p.statements ++ p.definitions.filter fun m =>
    !(Library.items.any fun it => it.digest == m.digest)).eraseDups
  let sources := (shown.map (·.text)).eraseDups
  let statements := section_ "The statements and assumptions, as written in the project"
    (if shown.isEmpty then ["None."] else
      ["The source text of every project module that defines a named statement or assumption, or a definition of the project they refer to (the whole module: the position of one declaration is not read), and the declared input schemas. Each text is given once, with the content identities of the declarations it stands for.", ""] ++
      sources.flatMap fun t =>
        ["Content identities: " ++ ", ".intercalate ((shown.filter (·.text == t)).map fun m => "`" ++ m.digest ++ "`"), ""] ++
        (match t with
          | some t => fenced "lean" t
          | none => ["(not available)"]) ++ [""])
  let meaning := section_ "What a goal means"
    ["* `Flowtract.Verify.postGoal model s as`: for every execution context and every admissible input database, whenever the model succeeds with a table for the target, that table satisfies the statement `s` (`s.post db table`). Runs that fail are not constrained.",
     "* `Flowtract.Verify.successGoal model s as`: for every execution context and every admissible input database, the model has a successful result, and no failing and no diverging one.",
     "* `Flowtract.Verify.satGoal model as`: some input database is admissible.",
     "* Admissible (`Flowtract.Verify.Admissible`): the database conforms to the declared schemas of the external input tables (`inputsConform`: every declared table exists and each row has the kept columns with values of the declared types or NULL) and every assumption of the list holds.",
     "* A row of the formal model holds only the columns whose type has a value semantics (BOOL, INT64), in declaration order; columns of other types are left out, so a column index in the model is the position among the kept columns.",
     "* SQL semantics: bags of rows (a table is a list of rows up to permutation), NULL as `none`, three-valued logic, errors and permitted outcomes as relations. Do not assume more than the definitions say.",
     "",
     "The exact definitions follow in the next section; they are authoritative, this summary is not."]
  let library := section_ "Definitions and lemmas of the formal package"
    (["Import `Flowtract.Verify`. You may use every declaration of the formal package and of the Lean distribution; this is a selection of what the goals are stated with and of lemmas that usually help. Theorems are given without their proofs.", ""] ++
      Library.items.flatMap fun it =>
        ["### `" ++ it.name ++ "` (" ++ it.kind ++ ")", ""] ++ fenced "lean" it.text ++ [""])
  let hints := section_ "One way to start (not a rule)"
    (["When the model has exactly one node, a table created from one query, `postGoal_single` turns the goal into a statement about `srcSem` of that query:", ""] ++
     fenced "lean"
       ("theorem myProof : " ++ ns ++ ".«…».post := by\n  refine (Flowtract.Verify.postGoal_single _ _ rfl _ _).2 ?_\n  intro ctx db t hadm hsem\n  unfold Flowtract.Sql.srcSem at hsem\n  -- continue from the definition of srcSem / srcCore\n\ntheorem mySat : " ++ ns ++ ".«…».post.sat := Flowtract.Verify.satGoal_nil _   -- when no assumption is stated") ++
     ["", "With stated assumptions the satisfiability goal needs a concrete input database for which they hold."])
  let rules := section_ "Rules"
    (["* The proof method is free. Only the final theorem is checked: by the Lean kernel, again, in a fresh environment.",
      "* Allowed axioms: " ++ ", ".intercalate (allowedAxioms.map fun a => "`" ++ a.toString ++ "`") ++ ". A theorem that depends on any other axiom is not accepted. An omitted proof (`sorry`) is such a dependence.",
      "* Not allowed: a new `axiom`; a decision by compiled code instead of the kernel (`native_decide`, `Lean.ofReduceBool`); `unsafe` code, `implemented_by`, `extern` or anything else that bypasses the kernel; editing the generated module; changing a statement, an assumption, the declared schemas or the requirement systems.",
      "* A proof may use fewer assumptions than are stated for its proposition; the evidence then lists the ones it uses, and the theorem's type is the goal for exactly those. Never use an assumption the requirement system does not state.",
      "* If a goal is false (the SQL does not satisfy the statement), do not force a proof. Report it with a concrete input database and the resulting rows that violate the statement. Flowtract does not check counterexamples in this version; the report is for the people who own the requirement and the SQL.",
      "* If a goal cannot be proved because an assumption about the input data is missing, say which one. Adding an assumption is a change of the requirement system and its owner's decision."] ++
     (if p.directives.isEmpty then [] else
       ["", "Directives of the work package (machine-readable names): " ++
         ", ".intercalate (p.directives.map fun d => "`" ++ tag d ++ "`") ++ "."]))
  let evidence := section_ "The evidence list"
    (["`" ++ info.evidenceConst ++ "` is a list literal of `Flowtract.Spec.Evidence`, one item per proposition you proved. It is read as written (names and text literals only, no computation). Write theorem names with a single backtick.", ""] ++
     fenced "lean"
       ("def " ++ info.evidenceConst ++ " : List Flowtract.Spec.Evidence :=\n  [ " ++
        ",\n    ".intercalate (props.map fun t =>
          "{ proposition := \"" ++ t.proposition.id ++ "\"" ++
          (match t.proposition.kind with
            | .post => ""
            | .success => ", kind := .success") ++
          ", proof := `<your theorem>, " ++
          (if (stated t.proposition).isEmpty then "" else
            "used := [" ++ ", ".intercalate ((stated t.proposition).map fun a => "``" ++ a.toString) ++ "], ") ++
          "witness := `<your satisfiability theorem> }") ++ " ]") ++
     ["", "Fields: `proposition` (identifier), `kind` (`.post` by default, or `.success`), `proof` (theorem of the goal for the assumptions in `used`), `used` (the assumptions the proof uses, in the order of the goal; empty by default), `witness` (theorem of the satisfiability goal of the stated assumptions), `usedWitness` (optional: theorem of `satGoal model used` when `used` differs from the stated assumptions)."])
  let check := section_ "How to check your work"
    (["Run from the directory the options below are relative to. Both commands build the Lean project first (`lake build` of the modules named in `flowtract.toml`) and translate the compiled SQL again.", ""] ++
     fenced "" (commandLine "check" [("artifact", "proof")] info ++ "\n" ++ commandLine "verify" [] info) ++
     ["",
      "* `check --artifact proof` lists the problems of the evidence; exit code 0 means no problem was found. It is not a verification.",
      "* `verify` decides. Its first line is `VERIFICATION ESTABLISHED …` or `VERIFICATION NOT ESTABLISHED …`.",
      "* Exit codes: 0 established (every proposition proved, with accepted satisfiability theorems); 1 a proposition is not proved (no evidence, a theorem whose type is not the goal of this run, a theorem the kernel rejects, a forbidden axiom, a missing satisfiability theorem); 2 wrong command line; 3 unusable input (the project does not build, an evidence item names an assumption that is not stated, files missing); 4 outside the supported range; 5 failure of the tool or a resource limit.",
      "* \"Proved\" means: proved for the formal model of the given compiled artifacts under the listed assumptions and outside premises. Nothing is confirmed on real data."])
  let notJudged := section_ "What Flowtract does not judge"
    (["Whether the requirement is the right requirement, whether its Lean statement says what the words say, and whether the assumptions hold in the real environment are judged by people. A successful verification says nothing about them."] ++
     (if p.notJudged.isEmpty then [] else
       ["", "Machine-readable names: " ++ ", ".intercalate (p.notJudged.map fun d => "`" ++ tag d ++ "`") ++ "."]))
  let unavailable := section_ "Not available"
    (if p.unavailable.isEmpty then ["Nothing: every text and every dependency the package names is given."] else
      p.unavailable.map fun u => "* " ++ renderJson (unavailableJson u))
  let identity := section_ "Identification"
    ["* Tools: " ++ ", ".intercalate (i.toolVersions.map fun v => v.1 ++ " " ++ v.2),
     "* Semantics digest of the tool: `" ++ i.toolSemantics ++ "`",
     "* Requirement system: `" ++ i.specDigest ++ "`",
     "* Compiled artifacts: " ++ ", ".intercalate (i.translation.artifacts.map fun a => "--" ++ a.1 ++ " " ++ a.2.2),
     "* Declared schemas: `" ++ i.translation.schemasSha256 ++ "`"]
  lines (head ++ goals ++ unformalized ++ files ++ model ++ statements ++ meaning ++ library ++
    hints ++ rules ++ evidence ++ check ++ notJudged ++ unavailable ++ identity)

end Verifier.Instructions
