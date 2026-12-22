import Flowtract.Verify.Render
import Verifier.Library

/-!
# Verifier.Instructions — the instruction text of a work package

The text `flowtract instruct --task prove` writes beside the generated module and the work
package document, for a reader (a person or an external AI) who knows Lean and nothing
about Flowtract. Everything concrete in it comes from the input of the run
(`Flowtract.Verify.Input`), from the work package of the specification
(`Flowtract.Assist.Package`) and from the selection of `Verifier.Library`; the fixed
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
  /-- Declarations outside the project and outside the Lean distribution that the
  statements and assumptions of the project refer to and that this text does not print. -/
  notPrinted : List String
  /-- What the package names without giving it, one line each (`Verifier.unavailableLines`). -/
  unavailable : List String := []

def quoteArg (v : String) : String :=
  if v.any (fun c => c == ' ' || c == '"') || v.isEmpty then "\"" ++ v.replace "\"" "\\\"" ++ "\"" else v

def commandLine (operation : String) (extra : List (String × String)) (info : Info) : String :=
  "flowtract " ++ operation ++
    String.join ((extra ++ info.pipelineOptions).map fun o => " --" ++ o.1 ++ " " ++ quoteArg o.2)

/-- The options whose value is a path of the machine of the run. -/
def pathOptions : List String := ["project", "compiled", "compiled-incremental", "compiled-full-refresh"]

/-- The command with every path replaced by a placeholder that says what it is. -/
def commandForm (operation : String) (extra : List (String × String)) (info : Info) : String :=
  commandLine operation extra { info with
    pipelineOptions := info.pipelineOptions.map fun o =>
      if pathOptions.contains o.1 then
        (o.1, if o.1 == "project" then "<the Lean project directory>" else "<the compile result given as --" ++ o.1 ++ ">")
      else o }

def fenced (lang text : String) : List String :=
  ["```" ++ lang] ++ (text.trimAsciiEnd.copy.splitOn "\n") ++ ["```"]

def section_ (title : String) (body : List String) : List String :=
  ["", "## " ++ title, ""] ++ body

/-- The number of lines the elements take when they are written. -/
def lineCount (ls : List String) : Nat :=
  ls.foldl (fun n l => n + (l.splitOn "\n").length) 0

/-- **The text in two parts with a table of contents**: `head`, the contents, the sections of the first
part (what the task needs), and the sections of the second (reference, to be looked up). A section is a
value of `section_`; its title is read from it and its first line is counted, so that a reader can open
the text at a section without reading what stands before it. -/
def withContents (head first reference : List String × List (List String)) : List String :=
  let part (n : String) (p : List String × List (List String)) := (["", "# " ++ n, ""] ++ p.1, p.2)
  let one := part "Part 1: what the task needs" first
  let two := part "Part 2: reference, to be looked up" reference
  let title (s : List String) : String := (((s[1]?).getD "").drop 3).toString
  let lead := head.1 ++ ["", "## Contents", ""]
  -- one line per section, one per part and one empty line between the parts, so that the length is known beforehand
  -- (one more line: the marker of a generated file is written before the text, `Effects.marked`)
  let start := 1 + lineCount lead + first.2.length + reference.2.length + 3
  let rec entries (line : Nat) : List (List String) → List String
    | [] => []
    | s :: rest => ("* line " ++ toString (line + 2) ++ ": " ++ title s) :: entries (line + lineCount s) rest
  let startOne := start + lineCount one.1
  let startTwo := startOne + lineCount one.2.flatten + lineCount two.1
  lead ++
    ["**Part 1, what the task needs** (line " ++ toString (start + 2) ++ "). It is enough to begin."] ++ entries startOne one.2 ++
    ["", "**Part 2, reference** (line " ++ toString (startOne + lineCount one.2.flatten + 2) ++ "). Look things up in it; do not read it through."] ++ entries startTwo two.2 ++
    one.1 ++ one.2.flatten ++ two.1 ++ two.2.flatten

/-- The rows of one declared input table in the value model: position among the kept
columns, name and type of every kept column, and the declared columns that are left out. -/
def modelRowLine (t : Schema.Table) : String :=
  let kept := t.keptTyped.zipIdx.map fun (c, k) =>
    toString k ++ " `" ++ ((t.columns[c.1]?).map (·.name)).getD "?" ++ "` " ++ (match c.2 with
      | .bool => "BOOL" | .int64 => "INT64") ++
      (if t.modelRequired.contains k then " (REQUIRED: not NULL)" else "")
  let dropped := (t.columns.zipIdx.filter fun (_, k) => !t.kept.contains k).map fun (c, _) => "`" ++ c.name ++ "`"
  "* `" ++ t.table ++ "` — a row is the list of these values, by position: " ++
    (if kept.isEmpty then "(no column with value semantics)" else ", ".intercalate kept) ++
    (if dropped.isEmpty then "" else "; not in the model (no value semantics): " ++ ", ".intercalate dropped)

/-- **The instruction text.** -/
def text (i : Input) (p : Assist.Package) (info : Info) (moduleSource : String) : String :=
  let ns := info.goalsNamespace.toString
  let props := propositionTexts i.system
  let firstProofModule := info.proofModules.head?.getD "(the proofs module of the project)"
  let stated := fun (q : Spec.Proposition) => i.system.commonAssumptions ++ q.assumptions
  let names := fun (as : List Lean.Name) =>
    if as.isEmpty then "none" else ", ".intercalate (as.map fun a => "`" ++ a.toString ++ "`")
  let head :=
    ["# Proof task for " ++ i.translation.target, "",
     "WORK PACKAGE; NO VERIFICATION WAS PERFORMED OR ESTABLISHED. Nothing in this directory is a proof or a result.",
     "",
     "You are asked to write Lean 4 proofs. Flowtract generated the proof goals below from the compiled SQL of a data pipeline and from a requirement system written in Lean. Your proofs are checked by the Lean kernel; nothing you write here, and nothing in this text, can change a goal or a verdict.",
     "",
     "This text is written to be enough for the task for a reader who knows Lean 4 and nothing about Flowtract. **Part 1 is what you need to read; part 2 is long and is there to look things up.** The text gives the goals, the formal model of the pipeline, the statements of your project, every definition of the formal package that the goal definitions use — directly or through other definitions, down to the Lean standard library, which is not printed — and the statements of lemmas that usually help. What it does not print is listed under \"Not available or not printed\". The work package `" ++ info.packageFile ++ "` (format `" ++ packageFormat ++ "`) has the goals, the model and the statements in machine-readable form.",
     "",
     "The Lean project depends on the formal package of Flowtract, on the Lean distribution and on whatever other package its `lakefile.toml` requires. A project may require Mathlib or another package, and a proof may use its theorems and tactics: `flowtract verify` checks every theorem again with the kernel and collects its axioms through every package (only `propext`, `Classical.choice` and `Quot.sound` are permitted). If the lakefile of this project requires no such package, there is no Mathlib: `simp`, `omega`, `decide`, `rcases`, `obtain`, `induction`, `cases`, `exact`, `refine` are available; tactics of Mathlib (`linarith`, `norm_num`, `aesop`, `ring`, …) are not. Do not add a package to the project yourself unless you were asked to." ] ++
    ["",
     "**If you only have to prove normal execution** (the pipeline cannot fail on an admissible input), you need only: \"What to prove\" (its last item, with the rows of the input tables), \"The generated module\" (the model), the theorem `myRun` in \"One way to start\", \"The evidence list\" and \"How to check your work\"."] ++
    (if p.usable then [] else
      ["", "**This package is NOT complete.** Some content could not be given (listed under \"Not available\" below). Missing dependency information is not \"no dependencies\"."])
  let statedCols := i.system.outputColumns i.consts
  let sqlCols := Verify.outputColumnsOf i.translation i.translation.target
  let columns := section_ "Output columns of the final table"
    (["The specification states the columns of the final table: their names (letter case counts), types and order. A verification is established only if the SQL gives the final table exactly these columns; the verifier compares them itself, and no proof is needed or can replace it.", ""] ++
      Verify.columnLines statedCols sqlCols ++
      (if (columnDifferences (statedCols.getD []) (sqlCols.getD [])).isEmpty then [] else
        ["", "**As things are, no verification can be established, whatever is proved.** Either the SQL or the stated columns have to change. The stated columns are what readers of the table rely on: changing them is a change of the requirements, which the owner of the requirements decides. Do not change them to make the SQL fit."]))
  let goals := section_ "What to prove"
    (["Target table: `" ++ i.translation.target ++ "`. Requirement system: " ++ i.system.title ++ "",
      "",
      "For every proposition below, and for **normal execution** (the last item; Flowtract adds it to every requirement system, and without it no verification is established), two theorems are needed:",
      "",
      "1. a theorem whose type is the **goal** of the proposition, and",
      "2. a theorem whose type is its **satisfiability goal** (the assumptions the goal is stated under can hold together; without it a proof counts as possibly vacuous and is not accepted).",
      "",
      "**Assumptions are of exactly two kinds.** A *common* assumption is stated for the whole requirement system (`commonAssumptions`): it is a premise of every proposition and of normal execution. An *individual* assumption is stated for particular propositions (`assumptions` of a proposition): it is a premise of those propositions and of normal execution. The goal of a proposition is stated under the common assumptions followed by its own individual ones; the goal of normal execution under all of them. There is no third kind: an assumption that only normal execution needs (a bound that excludes an overflow, for example) is written as a common assumption, by the owner of the requirement system. The satisfiability goal of a goal is about exactly the set that goal is stated under — for normal execution the whole set, so assumptions that contradict each other establish nothing.",
      ""] ++
     (props.flatMap fun t =>
       let q := t.proposition
       ["### Proposition `" ++ q.id ++ "` (" ++ kindName q.kind ++ ")", "",
        "* Requirement " ++ t.requirement ++ ": " ++ t.title,
        "* Condition " ++ t.label ++ " (in the author's words): " ++ t.condition,
        "* Statement: the constant `" ++ q.statement.toString ++ "`",
        "* Stated assumptions: common: " ++ names i.system.commonAssumptions ++ "; individual: " ++ names q.assumptions,
        "* Goal: `" ++ ns ++ "." ++ goalName q.id q.kind ++ "`, which is `" ++
            (match q.kind with
              | .post => GoalTerm.lean (.post q.statement (stated q))
              | .success => GoalTerm.lean (.success q.statement (stated q))) ++ "`",
        "* Satisfiability goal: `" ++ ns ++ "." ++ goalName q.id q.kind ++ ".sat`, which is `" ++
            GoalTerm.lean (.sat (stated q)) ++ "`", ""]) ++
     (if i.system.propositions.isEmpty then [] else
       ["### Normal execution (generated by Flowtract; proposition `" ++ Spec.normalExecutionId ++ "`, success)", "",
        "* The requirement `" ++ Spec.normalExecutionId ++ "`, which Flowtract adds to every requirement system; its author does not write it and cannot remove it. It belongs to no purpose of the requirement system: leave it out when purposes, goals and means are considered. It says that the pipeline runs to its end: for every admissible input the model has a successful result, and no failing and no diverging one. An error that depends on the data (an overflow of `+` or `ABS`, for example) is a failing result.",
        "* Stated assumptions (all of them: the common ones, then the individual ones of all propositions, each once): common: " ++ names i.system.commonAssumptions ++ "; individual: " ++ names i.system.runAssumptions,
        "* Goal: `" ++ ns ++ "." ++ runGoalName ++ "`, which is `" ++ GoalTerm.lean (.run (runStated i.system)) ++ "`",
        "* Satisfiability goal: `" ++ ns ++ "." ++ runGoalName ++ ".sat`, which is `" ++
            GoalTerm.lean (.sat (runStated i.system)) ++ "`",
        "* If the pipeline can fail on an admissible input, this goal is false: do not force a proof (see \"Rules\"). An assumption about the input data that excludes the failure is a change of the requirement system.",
        "* **A WHERE filter does not make a failing select-list expression safe.** " ++ droppedRowLimit ++ " So for a query like `SELECT x + 1 … WHERE x < 100` normal execution is not provable without an assumption that bounds `x` on every row of the input (not only on the rows the filter keeps).",
        "* Rows of the input tables in the model (the columns a proof addresses by position; `inputsConform_iff` gives `InputRow t r` for a row `r` of the declared table `t`: `.typed : Row.HasSchema r <the types in this order>`, `.width : r.length = <their number>`, `.required : ∀ p ∈ t.modelRequired, r[p]? ≠ some none`). A column marked REQUIRED holds no NULL: this is a premise of every goal, generated from the declared schema; it is not listed among the stated assumptions and need not be stated. `InputRow.int` and `InputRow.bool` give the value of such a column. Every other column, and every column of the target and of an intermediate table, may hold NULL:"] ++
        i.model.inputs.map (fun t => "  " ++ modelRowLine t) ++ [""]))
  let unformalized := section_ "Conditions without a formal proposition (not part of this task)"
    (if i.system.unformalized.isEmpty then ["None."] else
      ["These conditions of the requirement system have no formal proposition. Nothing is to be proved for them, and nothing may be claimed for them.", ""] ++
        i.system.requirements.flatMap fun q => (q.conditions.zipIdx.filter fun c => c.1.propositions.isEmpty).map fun c =>
          "* " ++ Spec.conditionLabel q.id c.2 ++ ": " ++ c.1.text ++
            (if c.1.description.notFormal.isEmpty then "" else " Why it has none, in the author's words: " ++ flatText c.1.description.notFormal))
  let files := section_ "Files"
    ["* `" ++ info.goalsFile ++ "` — the generated Lean module (namespace `" ++ ns ++ "`): the formal model of the pipeline (`" ++ ns ++ ".model`) and one definition per goal. It must be in the source directory of the Lean project so that it is the module `" ++ ns ++ "`. **Do not edit it.** It is a convenience: the checker builds the goals again from the compiled SQL at every run and compares the type of your theorem with them, so an edited or outdated copy only makes your proof not accepted.",
     "* The statements and assumptions are defined in the project module(s) " ++
       ", ".intercalate (info.specModules.map fun m => "`" ++ m ++ "`") ++ " (constant of the requirement systems: `" ++ info.systemsConst ++ "`). **Do not change them**: changing a statement or an assumption in order to make a proof pass is a change of the requirement, which only its owner decides. (To try a premise you want to propose, change a separate copy of the project: the rule `justifyAddedPremise`.)",
     "* Write your proofs in the module `" ++ firstProofModule ++ "` (modules of proofs of this project: " ++
       ", ".intercalate (info.proofModules.map fun m => "`" ++ m ++ "`") ++ "). Import `" ++ ns ++ "`.",
     "* List your theorems in the constant `" ++ info.evidenceConst ++ "` (see \"The evidence list\")."]
  let model := section_ "The generated module (formal model and goals)" (fenced "lean" moduleSource)
  let shown := (p.statements ++ p.definitions.filter fun m =>
    !(Library.items.any fun it => it.digest == m.digest)).eraseDups
  let sources := (shown.map (·.text)).eraseDups
  let statements := section_ "The statements and assumptions, as written in the project"
    (if shown.isEmpty then ["None."] else
      ["The source text of every project module that defines a named statement or assumption, or a definition of the project they refer to (the whole module: the position of one declaration is not read), and a rendering of the declared input schemas this run read (the text beginning with `import Flowtract.Schema`: it is written by Flowtract from the values it read; `declaredInputs` is not a constant of your project — the source is the constant that `schemas` in `flowtract.toml` names). Each text is given once, with the content identities of the declarations it stands for.", ""] ++
      sources.flatMap fun t =>
        ["Content identities: " ++ ", ".intercalate ((shown.filter (·.text == t)).map fun m => "`" ++ m.digest ++ "`"), ""] ++
        (match t with
          | some t => fenced "lean" t
          | none => ["(not available)"]) ++ [""])
  let meaning := section_ "What a goal means"
    ["* `Flowtract.Verify.postGoal model s as`: for every execution context and every admissible input database, whenever the model succeeds with a table for the target, that table satisfies the statement `s` (`s.post db table`). Runs that fail are not constrained.",
     "* `Flowtract.Verify.successGoal model s as`: for every execution context and every admissible input database, the model has a successful result, and no failing and no diverging one.",
     "* `Flowtract.Verify.runGoal model as` (normal execution): the same as `successGoal`, without a statement: for every execution context and every admissible input database, the model has a successful result, and no failing and no diverging one (`successGoal_iff_runGoal`).",
     "* `Flowtract.Verify.satGoal model as`: some input database is admissible.",
     "* Admissible (`Flowtract.Verify.Admissible`): the database conforms to the declared schemas of the external input tables (`inputsConform`: every declared table exists and each row has exactly the kept columns, with values of the declared types or NULL, and no NULL in a column declared REQUIRED: `InputRow`) and every assumption of the list holds.",
     "* A row of the formal model holds only the columns whose type has a value semantics (BOOL, INT64), in declaration order; columns of other types are left out, so a column index in the model is the position among the kept columns.",
     "* SQL semantics: bags of rows (a table is a list of rows up to permutation), NULL as `none`, three-valued logic, errors and permitted outcomes as relations. Do not assume more than the definitions say.",
     "",
     "The exact definitions are in \"Definitions of the formal package\" below; they are authoritative, this summary is not."]
  let shownItems (group : String) : List String :=
    (Library.items.filter (·.group == group)).flatMap fun it =>
      ["### `" ++ it.name ++ "` (" ++ it.kind ++ ")", ""] ++ fenced "lean" it.text ++ [""]
  let library := section_ "Definitions of the formal package"
    (["The generated module imports `Flowtract.Verify` and `Flowtract.GoogleSql.Lemmas`; a proof that imports the generated module has everything below, except `inputRowB_sound`, which is in `Flowtract.Verify.Counterexample`: import that module too.",
      "",
      "Printed here: every declaration of the formal package that the goal definitions `Flowtract.Verify.postGoal`, `successGoal`, `runGoal` and `satGoal`, or the statement of a lemma of \"Lemmas that usually help\", use — directly or through the type or the body of another printed definition — in the order of the source (" ++
        toString (Library.items.filter (·.group == "definition")).length ++ " declarations). A name of the formal package that occurs in a printed definition is therefore itself printed; a name that is not printed here and not in your project belongs to the Lean distribution (`List`, `Option`, `Except`, `Int`, `List.Perm`, …). Constructors, projections and instances of `deriving` clauses are part of the text of their type. Definitions are printed as written, with their documentation comments (the Japanese part of a comment says the same as the English part or explains the meaning; it is not needed for the task).",
      "",
      "You do not need all of it. For a model with one node and one query, the definitions that matter are `Value`, `Row`, `Table`, `Database`, `Res`, `Expr`, `Query`, `Expr.Sem`, `Expr.SemAll`, `Query.RowSem`, `srcSem`, the entries of `Registry.core`, `Conn.Out`, `ReqDef`, `AssumptionDef`, `Admissible`, `inputsConform` and the goals; the definitions about pipelines of several nodes, logical views and incremental updates (`Flowtract.Pipeline.…`) are needed only if you open `modelSem` yourself instead of using `postGoal_single`, `postGoal_tables`, `runGoal_single` and `runGoal_tables`.",
      ""] ++ shownItems "definition")
  let lemmas := section_ "Lemmas that usually help"
    (["All of these are proved in the formal package (`Flowtract.GoogleSql.Lemmas`, `Flowtract.Verify`, `Flowtract.GoogleSql.Registry`); you may use them, or any other declaration of the formal package and of the Lean distribution, or open the definitions yourself. Each is given by its documentation comment and its statement as Lean prints it under `open Flowtract Flowtract.GoogleSql Flowtract.Verify` (not as written in the source, and without its proof).",
      ""] ++ shownItems "lemma")
  let singleQuery :=
    match i.model.nodes with
    | [(n, .table P)] => if n == i.model.target && P.incremental.isNone then some P.create else none
    | _ => none
  -- several nodes, all of them tables made by one query: the shape of `postGoal_tables`
  let tableQueries : Option (List (String × GoogleSql.Query)) := i.model.nodes.mapM fun n => match n.2 with
    | .table P => if P.incremental.isNone then some (n.1, P.create) else none
    | _ => none
  let severalTables : List (String × GoogleSql.Query) := match singleQuery, tableQueries with
    | none, some qs => qs
    | _, _ => []
  let asNames (as : List Lean.Name) : String := "[" ++ ", ".intercalate (as.map (·.toString)) ++ "]"
  -- the first proposition, for the names in the skeletons
  let firstPost := props.find? fun t => t.proposition.kind == .post
  let postType := match firstPost with
    | some t => if (stated t.proposition).isEmpty then ns ++ "." ++ goalName t.proposition.id .post
        else "postGoal " ++ ns ++ ".model " ++ t.proposition.statement.toString ++ " []"
    | none => ns ++ ".«…».post"
  let postNote := match firstPost with
    | some t => if (stated t.proposition).isEmpty then "" else
        "-- No assumption is used (`[]`). If the proof needs some, write exactly those: " ++ asNames (stated t.proposition) ++
        " is all that is\n-- stated, and `" ++ ns ++ "." ++ goalName t.proposition.id .post ++ "` is the goal under all of them. `used` of the evidence lists the same ones.\n"
    | none => ""
  let runType := if (runStated i.system).isEmpty then ns ++ "." ++ runGoalName else
    "runGoal " ++ ns ++ ".model []"
  let runNote := if (runStated i.system).isEmpty then "" else
    "-- As above: `[]`, or exactly the assumptions the proof needs, of " ++ asNames (runStated i.system) ++ " (`" ++ ns ++ "." ++ runGoalName ++ "` has all).\n"
  let zeroRow (t : Schema.Table) : String :=
    "[" ++ ", ".intercalate (t.keptTyped.map fun c => match c.2 with
      | .bool => "Value.bool false" | .int64 => "Value.int 0") ++ "]"
  let satText (name goal : String) (as : List Lean.Name) : String :=
    if as.isEmpty then "theorem " ++ name ++ " : " ++ goal ++ " := satGoal_nil _   -- no assumption is stated\n\n" else
      "-- " ++ goal ++ ": the assumptions can hold together. Give one input for which they do, with rows; an example\n" ++
      "-- worked out is `satisfiable` in the file named below.\n" ++
      "theorem " ++ name ++ " : satGoal " ++ ns ++ ".model " ++ asNames as ++ " := by\n" ++
      "  refine ⟨fun n =>" ++ String.join (i.model.inputs.map fun t => "\n    if n = \"" ++ t.table ++ "\" then some [" ++ zeroRow t ++ "] else") ++ " none, ?_, ?_⟩\n" ++
      "  · -- the input conforms to the declared schemas: (inputsConform_iff _ _).2, and per row inputRowB_sound (by decide)\n" ++
      "    sorry\n" ++
      "  · -- every stated assumption holds on it: `simp [restrictTo, <the assumption>]` opens one\n" ++
      "    sorry\n\n"
  let evidenceName := info.evidenceConst.toName
  let evidenceNs := evidenceName.getPrefix
  let proofsNs := firstProofModule
  let hints := section_ "One way to start (not a rule)"
    (["When the model has exactly one node, a table created from one query, `postGoal_single` turns the goal into a statement about `srcSem` of that query. The queries of the supported range are order-free (`q.OrderFree` is proved by `⟨rfl, rfl⟩`), and `srcSem_filter_map` then reduces the goal to what the query makes of one row.",
      "",
      "`postGoal_single m q hn s as` needs the query `q` of the model as a term of its own and the proof `hn` that the model is exactly one table made by `q`. The generated module defines the model as a whole (`" ++ ns ++ ".model`) and no constant for the query, so **restate the query in your proofs module**: copy the `Flowtract.GoogleSql.Query` literal from `" ++ ns ++ ".model` (the term after `Flowtract.Pipeline.NodeProgram.table`). `hn` is then `rfl` — Lean compares your `q` with the model, so a `q` that is not the query of the model is not accepted there, and nothing has to be trusted about the copy." ++
        (match singleQuery with
          | some _ => " For this run the copy is written out below."
          | none => if severalTables.isEmpty then
              " (The model of this run is not of that shape: `postGoal_single` does not apply, and the skeleton below is only an illustration of the lemmas.)"
            else
              " **The model of this run has several tables**, so `postGoal_single` does not apply; the skeleton below uses the lemmas for this shape instead."),
      ""] ++
     (if severalTables.isEmpty then [] else
      ["**Several tables, one after the other.** `postGoal_tables m queries rfl s as` turns the goal into `TablesPost`: for every table the first query returns, for every table the second returns on the database that now holds the first, and so on, the statement holds for the last. `runGoal_tables` does the same for normal execution (`TablesRun`). There is no need to open `modelSem` or `dagSem`. Between the tables: `srcSem_mem` gives, for a row of the table a query returned, the row of its source it comes from, with `q.RowSem` between the two; so a property of a final row is followed back query by query. A bound for `+` is `Expr.safe_add_cols` (two columns) or `Expr.safe_add`, for `ABS` `Expr.safe_abs`: they ask for the bounds of the values, which come from an assumption about the input, carried over the tables in the same way. For uniqueness and for \"every row that should be there is there\" use `srcSem_filter_map` per query (`List.Perm`, `List.Nodup`, `List.filter`, `List.map`).",
       "",
       "**A worked example of exactly this shape** (two tables, an assumption, a sum, all theorems) is in the formal package your project has fetched: `.lake/packages/flowtract-formal/Flowtract/Examples/TwoTables.lean`. Read it before you start.",
       ""]) ++
     ["**Sums and counts, also per key.** From the `List.Perm` between the final table and what the SQL makes of the input: `List.Perm.filter` (the rows of one key), `List.Perm.map` (one column), then `List.Perm.length_eq` or `List.Perm.countP_eq` for a count, and `h.foldr_eq' (fun _ _ _ _ _ => by omega) 0 : l.sum = l'.sum` for `h : l.Perm l'` on lists of `Int`. `List.filter_map` and `List.map_map` bring the two sides into the same form.",
      ""] ++
     ["Where things go: the skeleton puts your theorems into the namespace `" ++ proofsNs ++ "` (any namespace of your own will do; the evidence names them by their full names). The evidence constant must have exactly the name `" ++ info.evidenceConst ++ "`" ++
        (if evidenceNs.isAnonymous then ": define it outside every `namespace`."
         else ": define it as `def evidence` inside `namespace " ++ evidenceNs.toString ++ "`, or as `def " ++ info.evidenceConst ++ "` outside every `namespace` — not inside the namespace of your theorems, where its name would become `" ++ proofsNs ++ "." ++ info.evidenceConst ++ "`."),
      ""] ++
     fenced "lean"
       ("import " ++ ns ++ "\nimport Flowtract.Verify.Counterexample   -- for inputRowB_sound, and to write a counterexample\n\n" ++
        "namespace " ++ proofsNs ++ "\n\n" ++
        "open Flowtract Flowtract.GoogleSql Flowtract.Verify\n\n" ++
        (match singleQuery with
          | some q =>
            "/-- The query of the model, restated (the same term as in `" ++ ns ++ ".model`). -/\n" ++
            "def q : Query :=\n      " ++ queryLean q ++ "\n\n"
          | none => if severalTables.isEmpty then
              "-- def q : Query := …   -- the query, copied from `" ++ ns ++ ".model`\n\n"
            else
              "/-! The queries of the model, restated in its order (the same terms as in `" ++ ns ++ ".model`). -/\n\n" ++
              String.join (severalTables.zipIdx.map fun (n, k) =>
                "/-- " ++ n.1 ++ " -/\nabbrev q" ++ toString (k + 1) ++ " : Query :=\n      " ++ queryLean n.2 ++ "\n\n") ++
              "abbrev queries : List (String × Query) :=\n  [" ++ ", ".intercalate (severalTables.zipIdx.map fun (n, k) =>
                "(\"" ++ n.1 ++ "\", q" ++ toString (k + 1) ++ ")") ++ "]\n\n" ++
              "-- Below: `q` is one of them; write the lemma `rowSem_eq` for each query you need it for.\n") ++
        "-- `keep : Row → Bool` and `out : Row → Row` are your own description of what `q` does\n" ++
        "-- (which rows it keeps, what it makes of a kept row); define them, or use definitions\n" ++
        "-- of the project's statements if they have them.\n" ++
        (if severalTables.isEmpty then "" else "/-\n") ++
        "theorem rowSem_eq (ctx : Ctx) (r : Row) (x : Option Row) (h : q.RowSem (coreEnv ctx) r x) :\n" ++
        "    x = if keep r then some (out r) else none := by\n" ++
        "  refine Query.rowSem_eq (keep := keep) (out := out) ?_ ?_ ?_ h\n" ++
        "  · intro v hf hv   -- the filter is TRUE on r: show `keep r`\n" ++
        "    -- simp only [Expr.sem_call2, Expr.sem_call1, Expr.sem_col, Expr.sem_lit, coreEnv, core_and] at hf\n" ++
        "    -- then Conn.and_true / Conn.or_true, core_not, core_less_int, colResult_ok, and back from\n" ++
        "    -- a value to the argument: strict1_notD_true, strict2_lessD_int_true, strict2_equalD_int_true\n" ++
        "    sorry\n" ++
        "  · intro hk v hf   -- `keep r`: every value the filter may have is TRUE\n" ++
        "    sorry\n" ++
        "  · intro hk o hsel -- `keep r`: the select list gives `out r`\n" ++
        "    -- have := (Expr.semAll_cols_ok _ _ [0, 1, 2] o).1 hsel\n" ++
        "    -- or, for the first n columns in order: (Expr.semAll_cols_range _ _ 3 o).1 hsel : 3 ≤ r.length ∧ o = r.take 3\n" ++
        "    sorry\n" ++ (if severalTables.isEmpty then "" else "-/\n") ++ "\n" ++
        postNote ++
        "theorem myProof : " ++ postType ++ " := by\n" ++
        (if !severalTables.isEmpty then
          "  refine (postGoal_tables _ queries rfl _ _).2 ?_   -- `rfl`: these are the queries of the model\n" ++
          "  intro ctx db hadm\n" ++
          "  simp only [TablesPost]\n" ++
          "  intro" ++ String.join (severalTables.zipIdx.map fun (_, k) => " t" ++ toString (k + 1) ++ " h" ++ toString (k + 1)) ++ " t ht\n" ++
          "  -- h1 : srcSem … q1 db (.success t1) ; h2 : srcSem … q2 <db with t1> (.success t2) ; … ; ht : `t` is the final table:\n" ++
          "  obtain rfl : t" ++ toString severalTables.length ++ " = t := by simpa [Pipeline.setTable, " ++ ns ++ ".model] using ht\n" ++
          "  -- a row of a table: obtain ⟨src, hsrc, r, hr, hsem⟩ := srcSem_mem ⟨rfl, rfl⟩ h2 hrow ; hsem : q2.RowSem _ r (some row)\n" ++
          "  sorry\n\n"
        else
        "  refine (postGoal_single _ q rfl _ _).2 ?_   -- `rfl`: the model is one table made by `q`\n" ++
        "  intro ctx db t hadm hsem\n" ++
        "  obtain ⟨rows, hdb, hperm⟩ :=\n" ++
        "    srcSem_filter_map (q := q) ⟨rfl, rfl⟩ (fun _ _ r _ x hx => rowSem_eq ctx r x hx) hsem\n" ++
        "  -- hperm : ((rows.filter keep).map out).Perm t ; now show the statement for t\n" ++
        "  sorry\n\n") ++
        (match firstPost with
          | some t => satText "mySat" (ns ++ "." ++ goalName t.proposition.id .post ++ ".sat") (stated t.proposition)
          | none => "theorem mySat : " ++ ns ++ ".«…».post.sat := satGoal_nil _   -- when no assumption is stated\n\n") ++
        "-- Normal execution: the query has a successful result and no other, on every admissible input.\n" ++
        runNote ++
        "theorem myRun : " ++ runType ++ " := by\n" ++
        (if !severalTables.isEmpty then
          "  refine runGoal_tables _ queries rfl _ ?_\n" ++
          "  intro ctx db hadm\n" ++
          "  -- per declared input table `t`: (inputsConform_iff _ db).1 hadm.1 t (by simp [" ++ ns ++ ".model]) gives its rows and,\n" ++
          "  -- with (hrows r hr).typed : Row.HasSchema r …, the types of their values\n" ++
          "  simp only [TablesRun]\n" ++
          "  -- per query, in order: it has a successful result and no other, `srcSem_total (rows := …) ⟨rfl, rfl⟩ <the source> fun r hr => …`\n" ++
          "  -- with `Query.row_total ?filter ?select` from Expr.safe_not, Expr.safe_and, Expr.safe_or, Expr.safe_less_int,\n" ++
          "  -- Expr.safe_equal_int, Expr.safe_is_null, Expr.safe_lit, Expr.safe_col_of_schema, Expr.safe_col, Expr.safe_add_cols,\n" ++
          "  -- Expr.safe_abs, Expr.safeAll_cons, Expr.safeAll_nil; then the same for the next query, on the table this one returned;\n" ++
          "  -- at the end the final table is there: ⟨_, by simp [Pipeline.setTable, " ++ ns ++ ".model]⟩\n" ++
          "  sorry\n\n"
        else
        "  refine (runGoal_single _ q rfl _).2 ?_\n" ++
        "  intro ctx db hadm\n" ++
        "  -- the source table exists and its rows conform to the declared schema:\n" ++
        "  obtain ⟨rows, hdb, hrows⟩ := (inputsConform_iff _ db).1 hadm.1 _ (List.mem_singleton.2 rfl)   -- adapt to the input table of `q`\n" ++
        "  refine srcSem_total (q := q) ⟨rfl, rfl⟩ hdb fun r hr => ?_\n" ++
        "  have hs := (hrows r hr).typed   -- hs : Row.HasSchema r (the kept columns of the declared table)\n" ++
        "  -- a column declared REQUIRED is not NULL: obtain ⟨i, hi⟩ := (hrows r hr).int (p := <position>) (by decide) (by decide)\n" ++
        "  -- the filter cannot fail and is BOOL; the select list cannot fail:\n" ++
        "  -- refine Query.row_total ?filter ?select, built along the shape of the expressions with\n" ++
        "  -- Expr.safe_and, Expr.safe_or, Expr.safe_not, Expr.safe_less_int, Expr.safe_equal_int, Expr.safe_is_null,\n" ++
        "  -- Expr.safe_lit (v := Value.int 0) (by decide), Expr.safe_col_of_schema hs rfl,\n" ++
        "  -- Expr.safeAll_cons, Expr.safeAll_nil. `+` and `ABS` can overflow: Expr.safe_add, Expr.safe_add_cols and\n" ++
        "  -- Expr.safe_abs ask for a proof that the result is an INT64, from bounds an assumption gives.\n" ++
        "  -- Shortcut for a select list of plain columns: Expr.safeAll_cols (cols := [0, 1, 2]) (fun i hi => …),\n" ++
        "  -- which needs only `i < r.length` for every listed column (from `hs`), not their types.\n" ++
        "  -- Several input tables: `(inputsConform_iff _ db).1 hadm.1 t ht` gives the rows of every declared table `t`;\n" ++
        "  -- prove `ht : t ∈ " ++ ns ++ ".model.inputs` with `by simp [" ++ ns ++ ".model]` (or List.mem_cons_self, List.mem_cons_of_mem).\n" ++
        "  sorry\n\n") ++
        satText "myRunSat" (ns ++ "." ++ runGoalName ++ ".sat") (runStated i.system) ++
        "end " ++ proofsNs ++ "\n\n" ++
        (if evidenceNs.isAnonymous then
          "def " ++ info.evidenceConst ++ " : List Flowtract.Spec.Evidence := [ … ]   -- see \"The evidence list\""
         else
          "namespace " ++ evidenceNs.toString ++ "\n\n" ++
          "def evidence : List Flowtract.Spec.Evidence := [ … ]   -- see \"The evidence list\"; names `" ++ proofsNs ++ ".myProof`, `" ++ proofsNs ++ ".mySat`\n\n" ++
          "end " ++ evidenceNs.toString)) ++
     ["",
      "The `sorry`s mark what is left to you; a proof that still contains one is not accepted. Without the lemmas: `srcSem` is `if q.OrderFree then … else …` (`simp only [srcSem, (⟨rfl, rfl⟩ : q.OrderFree), ↓reduceIte]` opens it), and `simp only [Expr.Sem, Expr.SemAll]` opens expressions.",
      "With stated assumptions the satisfiability goal needs a concrete input database for which they hold (and which conforms to the declared schemas). A worked example with every theorem of a verification — an assumption, its satisfiability, a sum that needs bounds — is `.lake/packages/flowtract-formal/Flowtract/Examples/TwoTables.lean`, in the formal package your project has fetched."])
  let rules := section_ "Rules"
    (["* The proof method is free. Only the final theorem is checked: by the Lean kernel, again, in a fresh environment.",
      "* Allowed axioms: " ++ ", ".intercalate (allowedAxioms.map fun a => "`" ++ a.toString ++ "`") ++ ". A theorem that depends on any other axiom is not accepted. An omitted proof (`sorry`) is such a dependence.",
      "* Not allowed: a new `axiom`; a decision by compiled code instead of the kernel (`native_decide`, `Lean.ofReduceBool`); `unsafe` code, `implemented_by`, `extern` or anything else that bypasses the kernel; editing the generated module; changing a statement, an assumption, the declared schemas or the requirement systems of this project (a separate copy, made to try a premise you propose, is not this project); code that acts while your file is built (`#eval`, `run_cmd`, `initialize`, a macro or an elaborator that performs input or output) and writes or replaces files, starts programs or changes anything outside the proof. A run in which a compiled file of the specification changed while the proofs were built is not judged (exit code 3).",
      "* A proof may use fewer assumptions than are stated for its proposition; the evidence then lists the ones it uses, and the theorem's type is the goal for exactly those. Never use an assumption the requirement system does not state.",
      "* If a goal is false (the SQL does not satisfy the statement), do not force a proof. Write a counterexample instead (see \"If a goal is false: a counterexample\"): a concrete input and a run of the model that violates the statement, which Flowtract checks and reports to the people who own the requirement and the SQL.",
      "* If a goal cannot be proved because an assumption about the input data is missing, say which one: the rule `justifyAddedPremise` below says what to report about it. Adding an assumption is a change of the requirement system and its owner's decision."] ++
     (if p.directives.isEmpty then [] else
       ["", "The rules of the work package (`directives` and `directiveTexts` in the package):"] ++
         p.directives.map fun d => "* " ++ d.text ++ " (`" ++ tag d ++ "`)"))
  let evidence := section_ "The evidence list"
    (["`" ++ info.evidenceConst ++ "` is a list literal of `Flowtract.Spec.Evidence`, one item per proposition you proved, and one item for normal execution (the proposition `" ++ Spec.normalExecutionId ++ "` of kind `.success`; without it no verification is established). It is read as written (names and text literals only, no computation). Write theorem names with a single backtick, by their full names (namespace included). The definition below is written for the top level of the module, outside every `namespace`" ++
        (if evidenceNs.isAnonymous then "." else "; inside `namespace " ++ evidenceNs.toString ++ "` write `def evidence` instead.") ++
        " It has to be in a module of proofs of this project (" ++ ", ".intercalate (info.proofModules.map fun m => "`" ++ m ++ "`") ++ ").", ""] ++
     fenced "lean"
       ("def " ++ info.evidenceConst ++ " : List Flowtract.Spec.Evidence :=\n  [ " ++
        ",\n    ".intercalate (props.map fun t =>
          "{ proposition := \"" ++ t.proposition.id ++ "\"" ++
          (match t.proposition.kind with
            | .post => ""
            | .success => ", kind := .success") ++
          ", proof := `<your theorem>, " ++
          "witness := `<your satisfiability theorem> }") ++
        (if i.system.propositions.isEmpty then "" else
          ",\n    -- normal execution (generated by Flowtract; always this id and kind)\n    { proposition := \"" ++ Spec.normalExecutionId ++ "\", kind := .success, proof := `<your theorem of " ++ runGoalName ++ ">, " ++
          "witness := `<your theorem of " ++ runGoalName ++ ".sat> }") ++ " ]") ++
     ["", "Fields: `proposition` (identifier), `kind` (`.post` by default, or `.success`), `proof` (theorem of the goal for the assumptions in `used`), `used` (the assumptions the proof uses, in the order of the goal; empty by default), `witness` (theorem of the satisfiability goal of the stated assumptions), `usedWitness` (optional: theorem of `satGoal model used` when `used` differs from the stated assumptions)."] ++
     (if (runStated i.system).isEmpty then [] else
       ["",
        "**Choosing `used`.** The list above has no `used`, which says: the theorem is the goal under no assumption, `postGoal " ++ ns ++ ".model <statement> []` (`runGoal " ++ ns ++ ".model []`). Begin with that; many statements need none, and an assumption that no proof uses is reported as such instead of as something to confirm. If a proof needs assumptions, state the theorem under exactly those and list exactly those in `used`, in the same order: `used := [" ++ ", ".intercalate ((runStated i.system).map fun a => "``" ++ a.toString) ++ "]` when it is all of them (then the type may be written as the generated definition, which has all that are stated). When `used` and the type of the theorem differ, the check answers that the theorem is not the goal of this run. Listing more than the proof needs asks people to confirm things that did not matter.",
        "",
        "`witness` does not depend on `used`: it is always about **all** assumptions stated for the proposition (for normal execution: all of the system)."]) ++
     ["",
      "**When you cannot write the satisfiability theorem**, leave `witness` out and keep the rest. The item is then reported as not proved and nothing is established: an omission, a proof method that is missing and assumptions that cannot hold together look the same to Flowtract, and it does not guess. Look for the contradiction: take the smallest input that could satisfy the assumptions and see which one fails. Report a contradiction only if you proved it in Lean (`¬ satGoal " ++ ns ++ ".model [ … ]`, in your own file; it is no evidence for Flowtract), otherwise say that satisfiability is unproved, what you suspect and what you tried. Changing an assumption is its owner's decision; the SQL is not the cause."])
  let counterexamples := section_ "If a goal is false: a counterexample"
    (["A proof that cannot be written and a requirement that is violated are different things. If the SQL does not satisfy a statement, or can fail on an admissible input, you can show it: write a **counterexample**, which Flowtract checks. Without a checked counterexample the result of the proposition is only \"not proved\".",
      "",
      "A counterexample is (1) data, a constant of type `Flowtract.Verify.Counterexample`: for every declared input table its rows, the outcome of one run — `.success rows` with the rows of the target table, or `.failure` for a run-time error — and, for a failure, optionally its cause (below); (2) a theorem that these data are a counterexample of the model of this run:",
      "",
      "* for a proposition of the kind `post`: `Flowtract.Verify.postRefutes " ++ ns ++ ".model <statement> [<stated assumptions>] <data>` — the input conforms to the declared schemas (exact columns of the value model, declared types, no NULL in a column declared REQUIRED) and satisfies **exactly the assumptions the goal of the proposition is stated under**: the common assumptions and the individual assumptions of this proposition, all of them (an individual assumption of another proposition need not hold), the model permits the presented successful run, and its table does not satisfy the statement;",
      "* for normal execution and for a proposition of the kind `success`: `Flowtract.Verify.runRefutes " ++ ns ++ ".model [<stated assumptions>] <data>` — the same about the input (for normal execution the list is **all** stated assumptions: the common ones and the individual ones of every proposition), and the model permits the presented run, which is not a success.",
      "",
      "The list of assumptions is written exactly as in the goal of the proposition (see \"What to prove\"). An input that violates one of them is no counterexample.",
      "",
      "A row of an input table holds exactly the columns of the value model, in declared order (columns of types without value semantics are left out; a row with fewer or more values is refused). For this run:",
      ""] ++
     (i.model.inputs.map fun t =>
       "* `" ++ t.table ++ "`: " ++ ", ".intercalate (t.keptTyped.map fun c =>
         ((t.columns[c.1]?).map (·.name)).getD "?" ++ " " ++ (match c.2 with
           | .bool => "BOOL" | .int64 => "INT64") ++
         (match (t.columns[c.1]?).map (·.mode) with
           | some .required => " (REQUIRED: not NULL)" | _ => ""))) ++
     ["",
      "Values are written `Value.int 7`, `Value.int (-3)`, `Value.bool true`, and `none` for NULL. The data are read as written: tables, rows and values written out, no computation and no reference to another constant (also no `{ x with … }`).",
      "",
      "**The cause of a run-time error.** For the outcome `.failure` the data can state why the run fails: `cause := some { node := \"<node>\", part := <part>, row := [<the row of the table the node reads>], error := <kind>, call := <optional call> }`, where `<part>` is `.select k` (expression `k` of the select list, counted from 0), `.filter` (the WHERE expression fails) or `.filterNotBool` (its value cannot be read as BOOL; the error is then `.typeMismatch`), `<kind>` is a `SqlError` (`.overflow`, …), and `call` is `none` or `some (⟨\"<function id>\", false⟩, [<argument values>])` for a call inside that expression that gives the error on these argument values (functions are named as in the model, `$add` for `+`; a `SAFE.` call gives no error and cannot be stated). A stated cause is part of the proposition: the theorem `runRefutes … <data>` then also proves that this part of the query of this node permits this error on this row (`Counterexample.Caused`), and the report shows the cause as **confirmed by the kernel** — as one cause in the formal model, not as the only one. Without `cause` the report says that no place and no kind of error was confirmed, and what it then prints about the error is auxiliary output of an evaluator. State the cause whenever you can. A cause can be stated for a model whose nodes are all tables whose queries have no ORDER BY and LIMIT; data for a proposition of the kind `post` state none.",
      "",
      "For a model whose nodes are all tables, the theorem is usually a computation the kernel does: `postRefutes_of_runs` and `runRefutes_of_runs` take `by decide` for the check `Counterexample.runs` (the data name the declared input tables, the rows have the declared types, and the presented outcome is the one the evaluator `Model.run` computes — rows in the order of the input rows). What is left to you is that the stated assumptions hold on your input and that the presented table violates the statement. If `by decide` fails, the presented outcome is not what the evaluator computes (check the rows and their order), or the evaluator computes nothing for this model (a logical view; `AND`/`OR` next to a failing operand; a `SAFE.` call): then prove `Counterexample.Presents` by hand (\"Lemmas that usually help\").",
      "",
      "**Which part of the check fails?** A failing `by decide` does not say. Give the parts separately: `postRefutes_of_runs (Counterexample.runs_of_parts (by decide) (by decide) (by decide) (by decide)) …` (a fifth `(by decide)` for the stated cause, if the data state one). The `by decide` that Lean rejects is the part that does not hold, in this order: (1) no table is named twice; (2) only declared input tables are named; (3) every row has exactly the kept columns with values of the declared types or `none`, and no `none` in a column declared REQUIRED (a BOOL in an INT64 column, a row that is too short, or a NULL in a REQUIRED column fails here — and such data are no counterexample: the input must conform to the declared schemas, exactly as every goal assumes it); (4) the presented outcome is exactly what the evaluator computes (rows in the order of the input rows; `.failure` only if the evaluator computes a failure); (5) the stated cause holds (the node exists and reads the row, and the stated part gives the stated error on it).",
      "",
      "**A failure the evaluator does not compute.** " ++ droppedRowLimit ++ " The evaluator filters first, so for such a row part (4) fails for `.failure`; for a model of one table node the lemma `runRefutes_of_select_error` presents such a run: `runRefutes_of_select_error (q := <the query of the node>) (r := <the row>) (rs := <what the select list computes on the row, e.g. [.ok (Value.int 1), .error .overflow]>) (e := .overflow) (by decide) (by decide) (by decide) (by simp) rfl ⟨rfl, rfl⟩ (by decide) (by simp) rfl (by simp) rfl` (`Flowtract.Verify.Example.guarded_refutes` in the formal package is an instance); the data of that lemma state no cause. Simpler, for any model of table nodes, and with a confirmed cause: state the cause in the data and prove `runRefutes_of_cause (by decide) <the assumptions hold>` — the check `Counterexample.fails` (the data are well formed and the stated cause holds) needs no agreement with the evaluator (`Flowtract.Verify.Example.guarded_refutes_cause` is an instance). The report of such a counterexample says, as auxiliary information, that the evaluator computed no failure.",
      ""] ++
     fenced "lean"
       ("import " ++ ns ++ "\nimport Flowtract.Verify.Counterexample   -- the definitions and lemmas of counterexamples\n\n" ++
        "namespace " ++ proofsNs ++ "\n\n" ++
        "open Flowtract Flowtract.GoogleSql Flowtract.Verify\n\n" ++
        "/-- The input rows and the run that violates the statement. -/\n" ++
        "def myCounterexample : Counterexample :=\n" ++
        "  { inputs := [" ++ ",\n               ".intercalate (i.model.inputs.map fun t =>
            "(\"" ++ t.table ++ "\", [[" ++ ", ".intercalate (t.keptTyped.map fun c => match c.2 with
              | .bool => "Value.bool false" | .int64 => "Value.int 0") ++ "]])") ++ "]\n" ++
        "    outcome := .success [[ … ]]   -- the rows of " ++ i.translation.target ++ " in that run; or `.failure`\n" ++
        "    note := \"what goes wrong, in your words (not checked by Flowtract)\" }\n\n" ++
        "theorem myCounterexample_refutes :\n" ++
        "    postRefutes " ++ ns ++ ".model " ++ (match firstPost with
            | some t => t.proposition.statement.toString ++ " " ++ asNames (stated t.proposition)
            | none => "<statement> []") ++ " myCounterexample :=\n" ++
        "  postRefutes_of_runs (by decide)\n" ++
        (if (runStated i.system).isEmpty then
          "    (by simp)        -- every stated assumption holds on the input (none is stated)\n"
         else
          "    (by              -- every stated assumption holds on the input; `by simp` when the list is empty\n" ++
          "      intro a ha\n" ++
          "      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha\n" ++
          "      -- several assumptions: `rcases ha with rfl | rfl | …`, then the same for each\n" ++
          "      subst ha\n" ++
          "      refine ⟨by simp [<the assumption>], ?_⟩      -- it says of no table that it is absent\n" ++
          "      -- the assumption sees its declared tables only (`restrictTo`); `hd` gives the rows of the data:\n" ++
          "      have hd : myCounterexample.db \"<table>\" = some [[<the rows written in the data>]] :=\n" ++
          "        Counterexample.db_eq_of_mem (by decide) (by decide)\n" ++
          "      simp [restrictTo, <the assumption>, hd])\n") ++
        "    rfl              -- the presented outcome is `.success t`\n" ++
        "    (by sorry)       -- `t` does not satisfy the statement: ¬ <statement>.post myCounterexample.db t\n\n" ++
        "-- When the statement mentions an input table (`∃ rows, db \"<table>\" = some rows ∧ …`), the last argument\n" ++
        "-- opens the database of the data with `Counterexample.db_eq_of_mem` (or `Counterexample.db_single`):\n" ++
        "--   (by\n" ++
        "--     rintro ⟨rows, hdb, h⟩      -- the statement, as far as it is an `∃ rows, db … = some rows ∧ …`\n" ++
        "--     have hd : myCounterexample.db \"<table>\" = some [[<the rows written in the data>]] :=\n" ++
        "--       Counterexample.db_eq_of_mem (by decide) (by decide)\n" ++
        "--     rw [hd] at hdb\n" ++
        "--     cases hdb                  -- `rows` is now the table written in the data\n" ++
        "--     exact absurd (h …) (by decide))\n\n" ++
        "-- a run-time error against normal execution, with its cause stated (the list is ALL stated assumptions):\n" ++
        "-- def myFailure : Counterexample :=\n" ++
        "--   { inputs := [ … ]\n" ++
        "--     outcome := .failure\n" ++
        "--     cause := some { node := \"" ++ i.translation.target ++ "\", part := .select 0, row := [ … ], error := .overflow } }\n" ++
        "-- theorem myFailure_refutes : runRefutes " ++ ns ++ ".model [] myFailure :=\n" ++
        "--   runRefutes_of_cause (by decide) (by simp)\n" ++
        "-- (or, when the evaluator computes the failure too: runRefutes_of_runs (by decide) (by simp) rfl)\n\n" ++
        "end " ++ proofsNs) ++
     ["",
      "In the evidence list a counterexample is an item with the field `counterexample`; `proof` names the theorem; `used` and `witness` are not written:",
      ""] ++
     fenced "lean"
       ("{ proposition := \"<id>\", counterexample := some `" ++ proofsNs ++ ".myCounterexample,\n" ++
        "  proof := `" ++ proofsNs ++ ".myCounterexample_refutes }\n" ++
        "-- against normal execution:\n" ++
        "{ proposition := \"" ++ Spec.normalExecutionId ++ "\", kind := .success,\n" ++
        "  counterexample := some `" ++ proofsNs ++ ".myFailure, proof := `" ++ proofsNs ++ ".myFailure_refutes }") ++
     ["",
      "What Flowtract confirms before it reports \"counterexample\": the theorem exists, the kernel accepts it as a proof of the refutation for the model of **this** run (a theorem about another model — the SQL before a change, for example — is not accepted), for the statement, for the assumptions the goal of the proposition is stated under (common and individual; for normal execution all stated assumptions) and for the data it read from your constant, a stated cause included; allowed axioms only. A candidate that is not confirmed is reported as not confirmed, never as a counterexample. `verify` then ends with exit code 1 and prints the input rows, the result, what is violated and, for a failure, the confirmed cause; in the JSON report every value carries its type, and an INT64 value is a text of decimal digits, never a JSON number.",
      "",
      "A confirmed counterexample is a counterexample **in the formal model**. It is not a reproduction on BigQuery, and a reproduction is not a condition of the confirmation: the model permits every result the documented semantics does not exclude, so a run it permits need not occur on a real system. That a complete input database of the formal model exists for your input (all declared columns, also those left out of the value model) is a theorem of the specification (`Flowtract.Verify.counterexample_realizable`); whether such data can exist in the real environment is not confirmed. **A row of your input must not hold NULL in a column declared REQUIRED**: such an input cannot be the content of a table with the declared schema, and a candidate with one is never confirmed (the report names the columns). The proof goals speak about the same inputs: that such a column holds no NULL is a premise of every goal, so an input with NULL there neither has to be covered by a proof nor refutes one. Where your cause states a `call`, confirmed is that a call of that function inside the expression of the stated part gives the stated error on the stated argument values and that this error is a permitted result of the whole expression; not that it is the only one. Say so when you report it. Your `note` is printed as your explanation, marked as not checked."])
  let check := section_ "How to check your work"
    (["Two commands of the product check your work. Both build the Lean project with `lake` into the build area of Flowtract inside the project (the directory `.flowtract`; your own build directory `.lake/build` is neither read nor changed) — first the modules of the specification named in `flowtract.toml`, then, separately, the modules of the proofs — and translate the compiled SQL again. Every run compiles the modules of the project again from their sources (the modules of the packages the project requires are not built again), and the kernel is asked about every theorem in every run. Their form, with the paths as placeholders:", ""] ++
     fenced "" (commandForm "check" [("artifact", "proof")] info ++ "\n" ++ commandForm "verify" [] info) ++
     ["",
      "The same two commands **with the paths exactly as they were typed in the run that made this package**. These paths are those of that run: of its machine and, for a relative path, of the directory in which `flowtract instruct` was run (Flowtract does not record that directory). They are not paths of your machine unless you made the package yourself in the same place; otherwise use the form above with your own paths.", ""] ++
     fenced "" (commandLine "check" [("artifact", "proof")] info ++ "\n" ++ commandLine "verify" [] info) ++
     ["",
      "* `check --artifact proof` lists the problems of the evidence; exit code 0 means no problem was found. It is not a verification.",
      "* `verify` decides. Its first line is `VERIFICATION ESTABLISHED …` or `VERIFICATION NOT ESTABLISHED …`.",
      "* Exit codes: 0 established (every proposition and normal execution proved, with accepted satisfiability theorems); 1 a proposition or normal execution is not proved (no evidence, a theorem whose type is not the goal of this run, a theorem the kernel rejects, a forbidden axiom, a missing satisfiability theorem); 2 wrong command line; 3 unusable input (the project does not build, an evidence item names an assumption that is not stated, files missing, a module of the project that was not compiled by the run from the sources of the project — the requirement systems, statements, assumptions and evidence have to be in modules of the project itself, which the run builds into the build area `.flowtract`, and the requirement systems, statements and assumptions in modules of the specification, which are built before the proofs and must not import them; a compiled file of the specification that changed during the run); 4 outside the supported range; 5 failure of the tool or a resource limit.",
      "* \"Proved\" means: proved for the formal model of the given compiled artifacts under the listed assumptions and outside premises. Nothing is confirmed on real data."])
  let notJudged := section_ "What Flowtract does not judge"
    (["Whether the requirement is the right requirement, whether its Lean statement says what the words say, and whether the assumptions hold in the real environment are judged by people. A successful verification says nothing about them."] ++
     (if p.notJudged.isEmpty then [] else
       ["", "Machine-readable names: " ++ ", ".intercalate (p.notJudged.map fun d => "`" ++ tag d ++ "`") ++ "."]))
  let unavailable := section_ "Not available or not printed"
    ((if p.unavailable.isEmpty then ["Every text and every dependency the work package names could be given."] else
      ["Could not be given (missing dependency information is not \"no dependencies\"):"] ++
        info.unavailable.map ("* " ++ ·)) ++
     ["",
      (if info.notPrinted.isEmpty then
        "Every declaration outside your project that its statements and assumptions refer to is printed in part 2 or belongs to the Lean distribution."
       else
        "Declarations your statements and assumptions refer to that are outside your project, not part of the Lean distribution and NOT printed here by themselves: " ++
          ", ".intercalate (info.notPrinted.map fun n => "`" ++ n ++ "`") ++
          ". A name of this list that begins with `inst` is an instance (those of a `deriving` clause are generated by Lean from the printed type: `instDecidableEq…`, `instRepr…`, `instBEq…`); any other one is a declaration to read in the source of the package that defines it."),
      "Not printed in any case: the declarations of the Lean distribution; the lemmas of the formal package other than the ones listed; the source of the generated goals of other targets."])
  let identity := section_ "Identification"
    ["* Tools: " ++ ", ".intercalate (i.toolVersions.map fun v => v.1 ++ " " ++ v.2),
     "* Semantics digest of the tool: `" ++ i.toolSemantics ++ "`",
     "* Requirement system: `" ++ i.specDigest ++ "`",
     "* Compiled artifacts: " ++ ", ".intercalate (i.translation.artifacts.map fun a => "--" ++ a.1 ++ " " ++ a.2.2),
     "* Declared schemas: `" ++ i.translation.schemasSha256 ++ "`"]
  lines (withContents (head, [])
    ([], [columns, goals, files, hints, evidence, rules, counterexamples, check, unformalized, notJudged, unavailable, identity])
    (["The definitions here are authoritative; the same texts are in the formal package (`.lake/packages/flowtract-formal`) and, machine-readable, in `" ++ info.packageFile ++ "`."],
      [model, meaning, statements, library, lemmas]))

end Verifier.Instructions
