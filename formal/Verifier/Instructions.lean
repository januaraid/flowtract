import Flowtract.Verify.Render
import Flowtract.Examples.Counterexamples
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

/-- The columns of a declared table that are in the model, as a proof meets them: position, name, type,
and whether the column is never NULL. -/
def modelRowLine (t : Schema.Table) : String :=
  let kept := (modelColumns t).zipIdx.map fun (c, k) =>
    toString k ++ " `" ++ c.1.name ++ "` " ++ c.2.text ++
      (if c.1.mode == .required then " (REQUIRED: not NULL)" else if c.1.mode == .repeated then " (REPEATED: not NULL, no NULL element)" else "") ++
      (match c.1.type.requiredPaths with
        | [] => ""
        | ps => " (REQUIRED inside it, not NULL in a STRUCT that is there: " ++ ", ".intercalate (ps.map (".".intercalate ·)) ++ ")")
  let dropped := (leftOut t).map fun c => "`" ++ c.name ++ "`"
  "* `" ++ t.table ++ "` — a row is the list of these values, by position: " ++
    (if kept.isEmpty then "(no column with value semantics)" else ", ".intercalate kept) ++
    (if dropped.isEmpty then "" else "; not in the model (no value semantics): " ++ ", ".intercalate dropped)

/-- The line of an input of the model; where the same run writes the table before the reading, or may, with what a proof and an assumption must not forget. -/
def inputRowLine (d : Translate.Delivered) (t : Schema.Table) : String :=
  let at_ := rowsAt d t.table
  let ws := Translate.rowsBefore d.readings d.keptWritten t.table
  let who := ((if ws.any (·.own) then ["an earlier statement of the node that reads it"] else []) ++ ws.flatMap (·.writers)).eraseDups
  modelRowLine t ++ (if !who.isEmpty then
    ". In the same run this table is written before the reading, or may be, by " ++ Translate.shownNames who ++ ": the goal is about any rows, and an assumption about them is refused" else
    if at_.contains .perhaps then
    ". Another entry of the project, of which not all that it runs can be seen, may have written this table before in the same run: the rows it writes may be there or not, so the goal is about any rows. Never assume that they are not there" else
    if at_.contains .version then
    ". Another entry of the project, of which not all that it runs can be seen, may have written this table before in the same run: whether the version read has these rows depends on its time. Never assume that they are not there without looking at that time" else "")

/-- A value of a type as Lean source, for an example of a row. -/
partial def sampleValue : GoogleSql.Core.SqlType → String
  | .bool => "Value.bool false"
  | .int64 => "Value.int 0"
  | .string => "Value.str \"\""
  | .float64 => "some (.float (.ofBits 0))"
  | .date => "some (.date 0)"
  | .timestamp => "some (.timestamp 0)"
  | .json => "some (.json \"null\")"
  | .numeric => "some (.numeric 0)"
  | .bignumeric => "some (.bignumeric 0)"
  | .bytes => "some (.bytes [])"
  | .time => "some (.time 0)"
  | .datetime => "some (.datetime 0)"
  | .interval => "some (.interval 0 0 0)"
  | .geography => "some (.geography \"POINT(0 0)\")"
  | .range _ => "some (.range none none)"
  | .array _ => "some (.arr [])"
  | .struct fs => "some (.struct [" ++ ", ".intercalate (fs.map (sampleValue ·.2)) ++ "])"

def sampleRow (t : Schema.Table) : String := "[" ++ ", ".intercalate ((modelColumns t).map (sampleValue ·.2)) ++ "]"

/-- What stands in a plan at the place of a view that is written once, under the name `name`. -/
def placeOf (name : String) : String := "flowtract:" ++ name

/-- Whether conditions from above stay above the plan (`Rel.push`): then the plan is the same wherever it is read. -/
def keepsConditionsOut : GoogleSql.Core.Rel → Bool
  | .filter .. | .join .inner .. | .scan _ => false
  | _ => true

/-- **The plans of the tables, with every view written once**: the views that get a name (node, name, plan), then the tables. The plan of a
view that conditions from above would enter is written out where it is read. `known` are views that have a name already: a plan among them keeps it, and
the first component has every node that is this view.
A text only: Lean compares what is written with the model. -/
def namedPlans (nodes : GoogleSql.Core.Closure) (known : List (String × String × GoogleSql.Core.Rel) := [])
    (labelled : String → String := id) : List (String × String × GoogleSql.Core.Rel) × List (String × GoogleSql.Core.Rel) :=
  let step := fun (acc : GoogleSql.Core.Views × List (String × String × GoogleSql.Core.Rel) × List (String × GoogleSql.Core.Rel)) (n : String × GoogleSql.Core.Node) =>
    match n.2 with
    | .view q _ =>
      let plan := acc.1.plan q
      if keepsConditionsOut plan then
        match acc.2.1.find? (·.2.2 == plan.push []) with
        | some v => ((n.1, .scan (placeOf v.2.1)) :: acc.1, acc.2.1.map fun u => if u.2.1 == v.2.1 then (u.1 ++ "; " ++ labelled n.1, u.2) else u, acc.2.2)
        | none =>
          let name := "view" ++ toString (acc.2.1.length + 1)
          ((n.1, .scan (placeOf name)) :: acc.1, acc.2.1 ++ [(labelled n.1, name, plan.push [])], acc.2.2)
      else ((n.1, plan) :: acc.1, acc.2)
    | .result q _ => (acc.1, acc.2.1, acc.2.2 ++ [(n.1, (acc.1.plan q).push [])])
  (nodes.foldl step ([], known, [])).2

/-- **The plans of the runs of a pipeline with cases**: the views with a name, and per plan what it is, in the order of the statements. The three
tables of a MERGE are one entry, the query of its source, which the lemmas of `Core.Merge` that take the three together leave a statement
about; none stands under a condition of a script. A plan that an
earlier case has too is written once. -/
def casePlans (runs : List (String × GoogleSql.Core.Closure)) : List (String × String × GoogleSql.Core.Rel) × List (List String × GoogleSql.Core.Rel) :=
  let rec entries (run : String) : List ((String × GoogleSql.Core.Rel) × GoogleSql.Core.Delivery) → List (String × GoogleSql.Core.Rel)
    | ((o, q₁), d₁) :: ((a, q₂), d₂) :: ((n, q₃), d₃) :: rest =>
      let (x, source) := GoogleSql.Core.Merge.Shape.read q₂ q₃
      let (y, checked, bad, m, cs) := GoogleSql.Core.Merge.Shape.readChecked q₂ q₃
      let alone := [d₁, d₂, d₃].all (·.gate.isNone)
      if o.endsWith "#old" && q₂ == x.actsPlan o source && q₃ == x.afterPlan o a && alone then
        ("no table: the source (`SRC`) of the MERGE that makes " ++ n ++ " — " ++ run, source) :: entries run rest
      else if o.endsWith "#old" && q₂ == y.checkedPlan o checked bad m cs && q₃ == y.afterPlan o a && alone then
        ("no table: the source (`SRC`) of the MERGE with a check of the written rows that makes " ++ n ++ " — " ++ run, checked) :: entries run rest
      else (labelOf run o d₁, q₁) :: entries run (((a, q₂), d₂) :: ((n, q₃), d₃) :: rest)
    | plans => plans.map fun p => (labelOf run p.1.1 p.2, p.1.2)
  runs.foldl (init := ([], [])) fun acc run =>
    let (views, plans) := namedPlans run.2 acc.1 (· ++ " — " ++ run.1)
    let stored := run.2.filterMap fun n => match n.2 with | .result _ d => some d | .view .. => none
    (views, (entries run.1 (plans.zip stored)).foldl (init := acc.2) fun done p =>
      if done.any (·.2 == p.2) then done.map fun d => if d.2 == p.2 then (d.1 ++ [p.1], d.2) else d
      else done ++ [([p.1], p.2)])
where
  labelOf (run n : String) (d : GoogleSql.Core.Delivery) : String :=
    n ++ " — " ++ run ++ match d.gate with
      | some g => ", computed only if " ++ g.flag ++ " is TRUE"
      | none => ""

/-- Whether an operator of a kind occurs in a plan, subqueries included. -/
partial def occurs (p : GoogleSql.Core.Rel → Bool) (q : GoogleSql.Core.Rel) : Bool :=
  p q || q.kids.any (occurs p) || match q with
    | .apply _ _ sub _ => occurs p sub
    | _ => false

/-- The variable a table of a script holds (`<table>@5/@0:i` holds `i`), if it is one. -/
def variableOf (node : String) : Option String :=
  match (node.splitOn "@").reverse with
  | last :: _ :: _ => match last.splitOn ":" with
    | [_, v] => some v
    | _ => none
  | _ => none

/-- A plan as Lean source, with the names of the views it reads. -/
def planText (views : List (String × String × GoogleSql.Core.Rel)) (q : GoogleSql.Core.Rel) : String :=
  views.foldl (init := (relSyn q).lean "  ") fun s v =>
    let scan := ".scan \"" ++ placeOf v.2.1 ++ "\""
    (s.replace ("(" ++ scan ++ ")") v.2.1).replace scan v.2.1

open Lean Elab Term in
/-- The text of a declaration as its source file has it, so that an example a package prints is one the build checked. -/
elab "source% " n:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo n
  let env ← getEnv
  let some m := env.getModuleIdxFor? c | throwError "{c} is not imported"
  let some r ← findDeclarationRanges? c | throwError "no position of {c}"
  let text ← IO.FS.readFile (modToFilePath "." env.header.moduleNames[m.toNat]! "lean")
  let ls := ((text.replace "\r\n" "\n").splitOn "\n").toArray
  return mkStrLit ("\n".intercalate (ls.extract (r.range.pos.line - 1) r.range.endPos.line).toList)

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
     "This text is written to be enough for the task for a reader who knows Lean 4 and nothing about Flowtract. **Part 1 is what you need to read; part 2 is long and is there to look things up.** The text gives the goals, the formal model of the pipeline, the statements of your project, the definitions of the formal package that the goal definitions use, except those of the single SQL functions, and the statements of lemmas that usually help. What it does not print is listed under \"Not available or not printed\". The work package `" ++ info.packageFile ++ "` (format `" ++ packageFormat ++ "`) has the goals, the model and the statements in machine-readable form.",
     "",
     "The Lean project depends on the formal package of Flowtract, on the Lean distribution and on whatever other package its `lakefile.toml` requires. A project may require Mathlib or another package, and a proof may use its theorems and tactics: `flowtract verify` checks every theorem again with the kernel and collects its axioms through every package (only `propext`, `Classical.choice` and `Quot.sound` are permitted). If the lakefile of this project requires no such package, there is no Mathlib: `simp`, `omega`, `decide`, `rcases`, `obtain`, `induction`, `cases`, `exact`, `refine` are available; tactics of Mathlib (`linarith`, `norm_num`, `aesop`, `ring`, …) are not. Do not add a package to the project yourself unless you were asked to." ] ++
    ["",
     "**If you only have to prove normal execution** (the pipeline cannot fail on an admissible input), you need only: \"What to prove\" (its last item, with the rows of the input tables), \"What a goal means\", \"One way to start\" (the theorem `myRun`, and where to see the plans of the model), \"The evidence list\" and \"How to check your work\"."] ++
    (if p.usable then [] else
      ["", "**This package is NOT complete.** Some content could not be given (listed under \"Not available or not printed\" below). Missing dependency information is not \"no dependencies\"."])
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
              | .post => i.goalLean (.post q.statement (stated q))
              | .success => i.goalLean (.success q.statement (stated q))) ++ "`",
        "* Satisfiability goal: `" ++ ns ++ "." ++ goalName q.id q.kind ++ ".sat`, which is `" ++
            i.goalLean (.sat (stated q)) ++ "`", ""]) ++
     (if i.system.propositions.isEmpty then [] else
       ["### Normal execution (generated by Flowtract; proposition `" ++ Spec.normalExecutionId ++ "`, success)", "",
        "* The requirement `" ++ Spec.normalExecutionId ++ "`, which Flowtract adds to every requirement system; its author does not write it and cannot remove it. It belongs to no purpose of the requirement system: leave it out when purposes, goals and means are considered. It says that the pipeline runs to its end: for every admissible input, every answer of external processing its contracts permit and every choice of the engine, no run-time error is possible. An error that depends on the data (an overflow of `+` or `ABS`, for example) and a failure a contract permits are such errors.",
        "* Stated assumptions (all of them: the common ones, then the individual ones of all propositions, each once): common: " ++ names i.system.commonAssumptions ++ "; individual: " ++ names i.system.runAssumptions,
        "* Goal: `" ++ ns ++ "." ++ runGoalName ++ "`, which is `" ++ i.goalLean (.run (runStated i.system)) ++ "`",
        "* Satisfiability goal: `" ++ ns ++ "." ++ runGoalName ++ ".sat`, which is `" ++
            i.goalLean (.sat (runStated i.system)) ++ "`",
        "* If the pipeline can fail on an admissible input, this goal is false: do not force a proof (see \"Rules\"). An assumption about the input data that excludes the failure is a change of the requirement system.",
        "* **A WHERE filter does not make a failing select-list expression safe.** " ++ droppedRowLimit ++ " So for a query like `SELECT x + 1 … WHERE x < 100` normal execution is not provable without an assumption that bounds `x` on every row of the input (not only on the rows the filter keeps).",
        "* **A JOIN does not either.** An expression over columns of both sides may be computed on every pair of rows, also on pairs the ON condition rejects. An assumption that excludes an overflow or another error of such an expression has to cover all pairs, not only those with equal keys.",
        "* Rows of the input tables in the model (the columns a proof addresses by position; `inputsConform_iff` gives `h : InputRow t r` for a row `r` of the declared table `t`: `h.stored.typed : r.Typed <the types in this order>`, `h.notNull : i ∈ requiredColumns t → r[i]? ≠ some none`, and `h.modes` is the check of all declared modes, the REQUIRED fields inside a STRUCT included). That a column marked REQUIRED holds no NULL, and that there is no NULL array and no array with a NULL element, is a premise of every goal, generated from the declared schema; it is not listed among the stated assumptions and need not be stated. `h.stored.typed.each fun v0 h0 v1 h1 => ?_` writes the row as the list of its values (`Row.Typed.each`; `Row.Typed.uncons` takes off one column), and `Value.int_cases`, `Value.str_cases` and the like give the value of a typed column. Every other column, and every column of the target and of an intermediate table, may hold NULL:"] ++
        i.model.inputs.map (fun t => "  " ++ inputRowLine i.translation t) ++
        (if i.model.states.isEmpty then [] else
          ["* Tables that keep their content between runs, with the columns they have where they exist before the run:"] ++
          i.model.states.map (fun t => "  " ++ modelRowLine t)) ++ [""]))
  let unformalized := section_ "Conditions without a formal proposition (not part of this task)"
    (if i.system.unformalized.isEmpty then ["None."] else
      ["These conditions of the requirement system have no formal proposition. Nothing is to be proved for them, and nothing may be claimed for them.", ""] ++
        i.system.requirements.flatMap fun q => (q.conditions.zipIdx.filter fun c => c.1.propositions.isEmpty).map fun c =>
          "* " ++ Spec.conditionLabel q.id c.2 ++ ": " ++ c.1.text ++
            (if c.1.description.notFormal.isEmpty then "" else " Why it has none, in the author's words: " ++ flatText c.1.description.notFormal))
  let files := section_ "Files"
    ["* `" ++ info.goalsFile ++ "` — the generated Lean module (namespace `" ++ ns ++ "`): the formal model of the pipeline (`" ++ ns ++ (if i.plain then ".model" else ".program") ++ "`) and one definition per goal. It must be in the source directory of the Lean project so that it is the module `" ++ ns ++ "`. **Do not edit it.** It is a convenience: the checker builds the goals again from the compiled SQL at every run and compares the type of your theorem with them, so an edited or outdated copy only makes your proof not accepted.",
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
  let meaning := section_ "What a goal means" <|
    ["A goal speaks about every **run** `Runs model contracts as E db st`: `E` is the outside world (the answers of external processing, the moment at which each statement begins, and the values of the SQL functions of which Flowtract knows only some facts; a proof holds for every value that has these facts), `db` the contents of the tables, `st` what the engine may choose (the order rows are seen in, the rows it computes early). `contracts` is the constant of the contracts of your project, or `[]`. Of such a run it is known that",
     "",
     "* `world`: the answers of external processing satisfy the contracts of the functions the SQL calls;",
     "* `input` (`Admissible`): every declared input table exists, holds only rows its declared schema permits (`InputRow`), and every assumption of the list holds;",
     "* `sizes`: the numbers of rows and the lengths this SQL measures fit INT64 (only for a query that measures one);",
     "* `clock`: every statement of the list `clocks` of the model, that is, every one that uses the current date or time and the one that makes the target, begins from 2000-01-01 on and before 2100-01-01 (UTC) (`hr.clock.inService`), and for every pair of the list `order` the first statement begins no later than the second (`hr.clock.ordered`). With it, `Clock.InService.today`, `.sub`, `.add`, `.subDays`, `.addDays` and `.dateAt` give that a date or a time near the current one is in the range of its type. It says nothing about dates and times in the input tables.",
     "",
     "The goals (`Flowtract.Verify`):",
     "",
     "* `postGoal model contracts s as`: whenever such a run succeeds, its table satisfies the statement `s` (`s.post db table`). A run that fails is not constrained.",
     "* `runGoal model contracts as` (normal execution): no error is possible in any such run. `successGoal` says the same for a proposition of the kind `success` (`successGoal_iff_runGoal`).",
     "* `satGoal model contracts as`: there is such a run. `satShown … .filled` says more: there is one whose input tables all have rows. Prove that one if you can: the report then says so, instead of leaving open whether the assumptions hold together for empty tables only.",
     "* A row of the formal model holds only the columns whose type has a value semantics, in declaration order; a column index in the model is the position among these.",
     "* SQL semantics: a table is a list of rows whose order means nothing (every order is permitted), NULL is `none`, logic is three-valued. An operator computes rows (`Den.rows`) and all errors that are possible (`Den.errs`). Do not assume more than the definitions say."] ++
     (if i.plain then [] else
      ["* **The goals of this run are those of a pipeline with cases** (`Program.postGoal`, `Program.runGoal`, `Program.successGoal`): the goal above for every case `p`, about the model `" ++ ns ++ ".program.at p`. `p \"<table>\"` says of a table that keeps its content whether it exists before the run (`present`) and whether the run is a full refresh of it (`refresh`).",
       "* In `db`, and so in the statement, a table that keeps its content stands under its own name with its rows **before** the run; it is there exactly in the cases that say so. The table after the run is the one named `<table>@after` in the model; for the target it is the second argument of the statement.",
       "* `Program.satGoal` asks for one run in a case in which every table that keeps its content exists. For `Program.satShown … .filled` those tables have rows as well."]) ++
     ["",
     "The exact definitions are in \"Definitions of the formal package\" below; they are authoritative, this summary is not."]
  -- the cases of the model that differ in what a table does: absent or there, refreshed or not
  let shapes : List Flowtract.Verify.Model := match i.model.plain? with
    | some m => [m]
    | none => [⟨false, false⟩, ⟨true, false⟩, ⟨true, true⟩].map fun b => i.model.at fun _ => b
  let nodeNames := shapes.flatMap fun m => m.nodes.map (·.1)
  let variables := (nodeNames.filterMap variableOf).eraseDups
  let gates := shapes.any fun m => m.nodes.any fun n => match n.2 with
    | .result _ d => d.gate.isSome
    | .view .. => false
  let has (p : GoogleSql.Core.Rel → Bool) : Bool := shapes.any fun m => m.nodes.any fun n => match n.2 with
    | .result q _ | .view q _ => occurs p q
  let keeps := !i.model.states.isEmpty
  let merges := nodeNames.any fun n => n.endsWith "#acts"
  -- a table that keeps its content, and the MERGE that writes it, are said only where there is one; likewise the variables of a script
  let printed := Library.items.filter fun it => !it.isFunction && !(i.model.clocks.isEmpty && it.isClock) && !(it.isKey && !(i.model.nodes.any (GoogleSql.Tree.isKeyed ·.1) || merges && it.isMergeKey)) &&
    (if it.isScript then !variables.isEmpty || gates else if it.isState then keeps else !(i.plain && it.isCase))
  -- what is not printed, by the modules it stands in
  let functionModules := ((Library.items.filter (·.isFunction)).map (·.modul)).eraseDups
  let shownItems (group : String) : List String :=
    (printed.filter (·.group == group)).flatMap fun it =>
      ["### `" ++ it.name ++ "` (" ++ it.kind ++ ")", ""] ++ fenced "lean" it.text ++ [""]
  let library := section_ "Definitions of the formal package"
    (["The generated module imports `Flowtract.Verify`. **Import `Flowtract.Verify.Toolbox` in the module of your proofs**: it has every definition and lemma printed here, those for pipelines, scripts, MERGE and counterexamples included.",
      "",
      "Printed here: every declaration of the formal package that the goal definitions `Flowtract.Verify.postGoal`, `successGoal`, `runGoal`, `satGoal` and `satShown`, those of the same names in `Flowtract.Verify.Program`, the two propositions of a counterexample (`postRefutes`, `runRefutes`), the forms of assumptions (`stateSatisfies`, `everyRead`, `fixedRows`, `rowsOnlyAdded`, `unchanged`), or the statement of a lemma of \"Lemmas that usually help\", use — directly or through the type or the body of another printed definition — in the order of the source (" ++
        toString (printed.filter (·.group == "definition")).length ++ " declarations) — except the meaning of the single SQL functions and of the rarer aggregates (" ++
        toString (Library.items.filter (·.isFunction)).length ++ " declarations). Look up the few your SQL calls in the source of the formal package: the module `Flowtract.GoogleSql.Core.Agg.Pos` is the file `Flowtract/GoogleSql/Core/Agg/Pos.lean` in the directory the lakefile of the project requires `flowtract-formal` from (under `.lake/packages` where it is fetched), or in the member `definitions` of `" ++ info.packageFile ++ "`. The functions `Fn.lib` are in the modules under `Flowtract.GoogleSql.Core.Lib`, `Fn.builtin` under `Flowtract.GoogleSql.Core.Builtin`, aggregates and window functions under `Flowtract.GoogleSql.Core.Agg`: " ++
        ", ".intercalate (functionModules.map fun m => "`" ++ (m.drop "Flowtract.GoogleSql.Core.".length).toString ++ "`") ++ ". Every other name of the formal package that occurs in a printed definition is itself printed; a name that is not printed here and not in your project belongs to the Lean distribution (`List`, `Option`, `Except`, `Int`, `List.Perm`, …). Constructors, projections and instances of `deriving` clauses are part of the text of their type. Definitions are printed as written, with their documentation comments (the Japanese part of a comment says the same as the English part or explains the meaning; it is not needed for the task).",
      "",
      "You do not need all of it. Look up: `Value`, `Row`, `Expr`, `Expr.eval`, the functions of `Fn` your SQL uses, `Rel`, `Rel.Risks`, `ReqDef`, `AssumptionDef`, `Runs`, `InputRow`" ++
        (if i.model.contracts.isEmpty then "." else ", `Contract`, `World.Conforms`."),
      ""] ++ shownItems "definition")
  let lemmas := section_ "Lemmas that usually help"
    (["All of these are proved in the formal package (`Flowtract.GoogleSql.Core`, `Flowtract.Verify`); you may use them, or any other declaration of the formal package and of the Lean distribution, or open the definitions yourself. Each is given by its documentation comment and its statement as Lean prints it under `open Flowtract Flowtract.Verify Flowtract.GoogleSql.Core` (not as written in the source, and without its proof).",
      ""] ++ shownItems "lemma")
  -- the plans of the tables as the core runs them (views in place, conditions pushed), for `Closure.Steps.table`
  let shape : Flowtract.Verify.Model := i.model.plain?.getD (i.model.at fun _ => ⟨true, false⟩)
  let (views, plans) := namedPlans shape.nodes
  -- the target is a table: one step per table. `Closure.Goal.tables` if no table has an array or FLOAT64 column (the stored rows are
  -- those of the query), else `Closure.Goal.storedTables`
  let byTables := GoogleSql.Core.Closure.hasTable shape.nodes shape.target
  let asIs := shape.nodes.all fun n => n.2.cols.all GoogleSql.Core.SqlType.storedAsIs
  -- no array: that every row can be stored needs no proof
  let floats := !asIs && shape.nodes.all fun n => n.2.cols.all GoogleSql.Core.SqlType.alwaysStored && match n.2 with
    | .result _ d => !d.asRead
    | .view .. => true
  let two := asIs || floats
  let goalLemma := if asIs then "Closure.Goal.tables" else "Closure.Goal.storedTables"
  let stepLemma := if asIs then "Closure.Steps.table" else if floats then "Closure.StoredSteps.floats" else "Closure.StoredSteps.table"
  let gatedLemma := if asIs then "Closure.Steps.gated" else "Closure.StoredSteps.gated"
  let gateOf (n : String) : Option GoogleSql.Core.Gate := shape.nodes.findSome? fun x => match x.2 with
    | .result _ d => if x.1 == n then d.gate else none
    | .view .. => none
  -- one model for all runs: the pipeline without cases, or the program none of whose tables keeps its content
  let single := i.plain || i.model.states.isEmpty
  let all := i.contractsTerm
  let asNames (as : List Lean.Name) : String := "[" ++ ", ".intercalate (as.map (·.toString)) ++ "]"
  -- a goal of this run up to its contracts: about `model`, or about `program` where the pipeline has cases
  let goalOf (name : String) : String :=
    if i.plain then name ++ " " ++ ns ++ ".model " ++ all else "Program." ++ name ++ " " ++ ns ++ ".program " ++ all
  -- the first proposition, for the names in the skeletons
  let firstPost := props.find? fun t => t.proposition.kind == .post
  let firstStated := match firstPost with
    | some t => stated t.proposition
    | none => []
  let firstStatement := match firstPost with
    | some t => t.proposition.statement.toString
    | none => "<statement>"
  let tables := i.model.inputs.zipIdx.map fun (t, k) => (t, toString (k + 1))
  -- a model that measures a size (COUNT, ROW_NUMBER, a length) is outside `satShown_of_input`; `satShown_empty` covers it where `calm` is true
  let measures := !(GoogleSql.Core.Closure.sizes shape.nodes shape.target).isEmpty
  let calm := shape.nodes.calm (fun n => ((shape.decls []).tables n).isSome) shape.target
  let satText (name : String) (as : List Lean.Name) : String :=
    let head (rows : String) : String :=
      "theorem " ++ name ++ " : " ++ goalOf "satShown" ++ " " ++ asNames as ++ " ." ++ rows ++ " := by\n" ++
      (if i.plain then "" else "  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, ?_⟩" ++ (if keeps then "   -- the case in which every table that keeps its content is there" else "") ++ "\n")
    let contracts := if i.model.contracts.isEmpty then "" else
      "  · -- every contract can be met: Contract.realizable_of_fails, Contract.realizable_of_row or Contract.realizable_of_output\n    sorry\n"
    let given := i.model.inputs ++ i.model.states
    let rows := "(fun n =>" ++ String.join (given.map fun t => "\n    if n = \"" ++ t.table ++ "\" then some [" ++ sampleRow t ++ "] else") ++ " none)"
    let filled := "(by unfold AllFilled" ++ (if i.plain then " " ++ ns ++ ".model" else "") ++ "; decide +kernel)"
    let conform := "  · -- the rows are ones the declared schemas permit: per table `⟨_, rfl, by decide +kernel⟩`" ++
      (if keeps then "\n    -- (`ht` lists the input tables and also every table that keeps its content, with its rows before the run)" else "") ++ "\n    sorry\n"
    let stated := "  · -- every stated assumption holds on them (the rows above are only an example: change them where they violate one)" ++ (if as.isEmpty then " (none is stated)\n    cases ha\n\n" else
      ": see \"How to show that an assumption holds on rows you wrote\"\n    sorry\n\n")
    if measures && i.model.contracts.isEmpty then
      "-- The premises can hold together, for tables with rows. The SQL measures a size (a COUNT, a row number, the length of a text), so one run on\n" ++
      "-- these rows is computed." ++ (if calm then " Where that takes too long: `.empty` with `satShown_empty`, for tables without rows; the report then says so.\n" else "\n") ++
      head "filled" ++
      "  refine satShown_computed " ++ rows ++ "\n    rfl (by decide +kernel) ⟨inputsConform_iff.2 fun t ht => ?_, fun a ha => ?_⟩ " ++ filled ++ "\n" ++ conform ++ stated
    else if measures && calm then
      "-- The premises can hold together. The SQL measures a size (a COUNT, a row number, the length of a text), so `satShown_of_input` does not apply;\n" ++
      "-- `satShown_empty` shows it for tables without rows.\n" ++
      head "empty" ++
      "  refine satShown_empty (by decide +kernel) ?_ (by decide +kernel) " ++ (if as.isEmpty then "nofun" else "fun a ha db empty => ?_") ++ "\n" ++
      contracts ++
      (if as.isEmpty then "\n" else
        "  · -- every stated assumption holds of tables without rows: `empty _ rows h : rows = []` for `h : db \"<table>\" = some rows`\n    sorry\n\n")
    else if measures then
      "-- The premises can hold together. The SQL measures a size also where no table has a row and calls external processing: give one run,\n" ++
      "-- `⟨<world>, <rows>, fun _ => {}, …⟩`, whose sizes `by decide +kernel` computes (`Runs`; the pattern: `Flowtract/GoogleSql/Core/Cases/Together.lean`).\n" ++
      head "filled" ++ "  sorry\n\n"
    else
      "-- The premises can hold together, for tables with rows.\n" ++
      head "filled" ++
      "  refine satShown_of_input (by decide +kernel) " ++ (if i.model.contracts.isEmpty then "nofun" else "?_") ++ " (by decide +kernel) " ++ rows ++
        "\n    ⟨inputsConform_iff.2 fun t ht => ?_, fun a ha => ?_⟩ " ++ filled ++ "\n" ++ contracts ++ conform ++ stated
  let evidenceName := info.evidenceConst.toName
  let evidenceNs := evidenceName.getPrefix
  let proofsNs := firstProofModule
  -- a large model: the options of the generated goals module, in the module of the proofs as well. A model of many small nodes
  -- needs them in the proofs only: `by decide` about the whole model goes through every node.
  let large := Verify.largeModel i
  let many := large || i.model.nodes.length > 15
  let largeLines := if many then Schema.limitLines else ""
  let largeNote := if !many then [] else
    ["**This model is large.** The skeleton begins with `set_option maxRecDepth 1000000` and `set_option maxHeartbeats 0`, because the default limits of Lean are too small for proofs about it. Keep the two lines in the module of your proofs" ++
      (if large then "; those at the top of `" ++ ns ++ "` do not reach a module that imports it" else "") ++ ". They change nothing about what is proved.",
      ""]
  let modelTerm := if i.plain then ns ++ ".model" else "(" ++ ns ++ ".program.at fun _ => ⟨false, false⟩)"
  let plansText := String.join (views.map fun n => "/-- " ++ inComment n.1 ++ " (a view) -/\nabbrev " ++ n.2.1 ++ " : Rel :=\n  " ++ planText views n.2.2 ++ "\n\n") ++
    String.join (plans.zipIdx.map fun (n, k) =>
      "/-- " ++ inComment n.1 ++ (match gateOf n.1 with
        | some g => ", computed only if " ++ inComment g.flag ++ " is TRUE"
        | none => "") ++ " -/\nabbrev plan" ++ toString (k + 1) ++ " : Rel :=\n  " ++ planText views n.2 ++ "\n\n")
  -- a pipeline with cases: the plans of the creation, of the update and of the full refresh
  let casePlansText :=
    let (views, plans) := casePlans ([("creation", false, false), ("update", true, false), ("full refresh", true, true)].map fun c =>
      (c.1, (i.model.at fun _ => ⟨c.2.1, c.2.2⟩).nodes))
    String.join (views.map fun n => "/-- " ++ inComment n.1 ++ " (a view) -/\nabbrev " ++ n.2.1 ++ " : Rel :=\n  " ++ planText views n.2.2 ++ "\n\n") ++
      String.join (plans.zipIdx.map fun (n, k) =>
        "/-- " ++ inComment ("; ".intercalate n.1) ++ " -/\nabbrev plan" ++ toString (k + 1) ++ " : Rel :=\n  " ++ planText views n.2 ++ "\n\n")
  -- the rows a table has before the step of the plan `k`: those of an earlier step or of an input
  let rowsBefore (k : Nat) (g : GoogleSql.Core.Gate) : String := match g.before with
    | none => "[]"
    | some b => match (plans.take k).findIdx? (·.1 == b) with
      | some j => "t" ++ toString (j + 1)
      | none => match i.model.inputs.findIdx? (·.table == b) with
        | some j => "rows" ++ toString (j + 1)
        | none => "_"
  let stepText (n : String) (k : Nat) : String :=
    let k' := toString (k + 1)
    -- a plan that cannot fail by its form needs no thought
    let quiet := (plans[k]?.map (·.2.quiet)).getD false && views.isEmpty
    match gateOf n with
    | none =>
      "  -- " ++ inComment n ++ "\n" ++
      "  refine " ++ stepLemma ++ " plan" ++ k' ++ " fun ch" ++ k' ++ " => ⟨?_, fun he" ++ k' ++ " => " ++ (if two then "" else "⟨?_, ") ++ "fun t" ++ k' ++ " h" ++ k' ++ " => ?_" ++ (if two then "⟩" else "⟩⟩") ++ "\n" ++
      (if quiet then "  · exact Rel.quiet_risks _ (by decide) _ _ _\n" else "  · -- no error is possible: `Rel.Risks` of the plan\n    sorry\n") ++
      (if two then "" else "  · -- every row can be stored\n    sorry\n")
    | some g =>
      "  -- " ++ inComment n ++ ": a statement under a condition of the script\n" ++
      "  refine " ++ gatedLemma ++ " plan" ++ k' ++ " (rows := " ++ rowsBefore k g ++ ") rfl " ++ (if asIs then "" else "?_ ") ++ "(fun ho" ++ k' ++ " ch" ++ k' ++ " => " ++
        (if asIs then "?_" else "⟨?_, ?_⟩") ++ ") fun t" ++ k' ++ " h" ++ k' ++ " => ?_\n" ++
      (if asIs then "" else "  · -- the rows from before are stored as they are: by how they were written\n    sorry\n") ++
      "  · -- no error is possible where the condition holds: `ho" ++ k' ++ "` says that " ++ inComment g.flag ++ " is one row with TRUE\n    sorry\n" ++
      (if asIs then "" else "  · -- and every row can be stored\n    sorry\n") ++
      "  -- `h" ++ k' ++ "`: either the condition holds and `t" ++ k' ++ "` has the rows of the plan, or it does not and `t" ++ k' ++ "` has " ++
        (if g.before.isSome then "the rows from before" else "no row") ++ "\n"
  let bothText := plansText ++
    "-- The assumptions are all that are stated for the proposition. If the proof needs fewer, state it under\n" ++
    "-- exactly those, and list the same ones in `used` of the evidence.\n" ++
    "theorem both : Closure.Goal (" ++ modelTerm ++ ".decls " ++ all ++ ") " ++ modelTerm ++ ".required " ++ modelTerm ++ ".nodes " ++ modelTerm ++ ".target\n" ++
    "    (assumeOf " ++ modelTerm ++ " " ++ asNames firstStated ++ ") (postOf " ++ firstStatement ++ (if i.plain then "" else " " ++ modelTerm ++ ".target") ++ ") := by\n" ++
    (if !byTables then "  sorry\n\n" else
      "  refine " ++ goalLemma ++ " fun E db hE hD _ ha => ?_\n" ++
      "  -- the input tables exist, and their rows have the declared types\n" ++
      String.join (tables.map fun (t, k) =>
        "  obtain ⟨rows" ++ k ++ ", hdb" ++ k ++ ", hrows" ++ k ++ "⟩ := inputsConform_iff.1 ha.1.1 _ (List.getElem_mem (l := " ++ modelTerm ++ ".inputs) (n := " ++ toString (k.toNat! - 1) ++ ") (by decide))\n" ++
        "  replace hdb" ++ k ++ " : db \"" ++ t.table ++ "\" = some rows" ++ k ++ " := hdb" ++ k ++ "\n") ++
      (if firstStated.isEmpty then "" else "  -- an assumption: `(ha.1.2 <the assumption> (by simp)).rows hdb1`, if it is about the rows of one table;\n  -- otherwise `ha.1.2 <the assumption> (by simp) (by simp [<the assumption>, hdb1])`, where the last argument says that its tables exist:\n  -- it is about `restrictTo … db`, which `simpa [restrictTo, <the assumption>] using …` opens\n") ++
      String.join (plans.zipIdx.map fun (n, k) => stepText n.1 k) ++
      "  refine ⟨t" ++ toString ((plans.findIdx? (·.1 == shape.target)).getD (plans.length - 1) + 1) ++ ", " ++ (if i.plain then "by simp [Database.set, " ++ ns ++ ".model]" else "rfl") ++ ", ?_⟩\n" ++
      "  -- the statement about the final table\n  sorry\n\n")
  -- what a proof does at each table, for every kind of pipeline
  let tableSteps : List String :=
    [(if byTables then
          "`" ++ goalLemma ++ "` turns it into one step per table, in the order of the pipeline (`" ++ stepLemma ++ "`). At a table there are two things to show" ++
            (if asIs then ":" else if floats then ". A table here has a FLOAT64 column, and storing a FLOAT64 turns -0.0 into 0.0: the table then holds `rows.map (Row.kept cols)`. `Row.kept_get` says that the columns of the other types keep their values, `Row.kept_typed` that the types stay, and `Row.kept_cons` takes the first columns off one by one:" else ", and because a table has an ARRAY or FLOAT64 column a third: that every row can be stored (an array with a NULL element cannot; `Datum.write_array`, `Datum.write_floats`, `Row.write_cons_asIs`, `Row.write_cons_float`; `Row.write_always` for a table without an ARRAY). The table then holds `rows.filterMap (·.write cols)`, in which a NULL array has become an empty one and a FLOAT64 -0.0 has become 0.0 (`Row.written_map` for the columns that do not change). A node `.reading`, which stands for a target that is a logical view, stores nothing: its rows are those of the query as they are, where a NULL array stays NULL (`Closure.StoredSteps.reading` in place of `Closure.StoredSteps.table`):")
         else
          "**The model of this run is not of the shape `Closure.Goal.tables` covers** (the target is a logical view): use `Closure.holds_view` or open `Closure.Holds`; the skeleton below only illustrates the lemmas."),
      "",
      "1. **No error is possible**: the plan's `Rel.Risks`. It asks, operator by operator, that every expression is safe on every row the operator reads — also on the rows a condition drops. Try `Rel.quiet_risks _ (by decide) _ _ _` on the whole plan first: it settles every plan in which no operator and no expression can fail by its form, also with joins, ROW_NUMBER, a scalar subquery that is one MAX, functions that never fail and SAFE calls; `exprsSafe_static (by decide)` does it for the expressions of one operator. What is left is arithmetic from bounds, SUM (`SumFits`), other scalar subqueries and external calls.",
      "2. **The rows**: `he` says that no error is possible, and then the rows of an operator are the documented ones; the table \"By the form of the query\" below names the lemma for each. `Expr.each_true`, `Expr.any_true` and `Expr.col_true` read the values off a condition that is TRUE. On a row written out as a list (`match r, hty with | [a, b], _ => …`, then `rcases a with _ | a`) a condition computes: do not unfold it with `simp`; where it is not TRUE, for example a NULL under `IS NOT NULL`, `(Bool.false_ne_true ht).elim` closes the case." ++
        (if has (·.isSettled) then " **The limits of the columns that are written** (NOT NULL, a length, a precision) are checked on the rows the statement writes and on no others: the plan has a recursion that adds nothing (`Rel.settled`) and above it the check, together `Rel.checked`. `Rel.checked_risks` asks for the risks of the query under it and that no row of its **result** breaks a limit; nothing is asked of a row a condition drops. `Rel.checked_rows` says that the rows pass unchanged. **You seldom need the two**: a table that is made empty and then filled with checked rows is one step, `Closure.Steps.checked` (`Closure.StoredSteps.checked` where the goal is a `Closure.StoredSteps`), and for a MERGE with such a check the table under \"Statements that write the table\" names the lemma. They ask, besides what the unchecked form asks, that the check is FALSE on what is written; for NOT NULL split the row into its columns and use `rfl`. Show what you say of the rows without assuming that there is no error (`Den.Keeps`, `Rel.project_sub`, `Rel.filter_sub`). An INSERT with a check, and a node under a condition of the script: one by one with `Rel.checked_risks` and `Rel.checked_rows`." else "") ++
        (if has fun q => match q with | .recur .. => !q.isSettled | _ => false then " For a recursive query (`Rel.recur`) use induction, never the iterations themselves: `Rel.recur_all` (a property of the base rows that one iteration keeps holds for every row), `Rel.recur_mem`, `Rel.recur_base`, `Rel.recur_step`, and `Rel.recur_risks` for its risks (a level that stays below the iteration limit), `Rel.recur_ends` for the absence of errors. The working table is the table `workName`." else "") ++ " State what you need of the rows of a table before you go on to the next one.",
      "",
      "**By the form of the query.** Take the operators of the plan from the outside in. The second column needs `he`; the third does not, as a check of written rows and the source of a MERGE ask (they want facts about the rows before it is known that there is no error).",
      "",
      "| in the SQL | the rows, without an error | without `he` |",
      "|---|---|---|",
      "| a table | `Rel.scan_rows` | the same |",
      "| a SELECT list | `Rel.project_rows` | `Rel.project_sub` |",
      "| WHERE, HAVING, QUALIFY | `Rel.filter_rows` | `Rel.filter_sub` |",
      "| `ROW_NUMBER() OVER (…) = 1`, the only condition | `Rel.first_rows`: the first row per key; `Rel.first_rows_named` where a SELECT list stands between, as in `WITH x AS (SELECT …, ROW_NUMBER() OVER (…) AS rn …) SELECT … WHERE rn = 1` | as the next row |",
      "| another window function | `Rel.window_rows` | `Rel.window_mem` |",
      "| a subquery in an expression, EXISTS, IN | `Rel.apply_rows`; `Rel.apply_exists` for the value of EXISTS, `Rel.apply_in` for the rows that `x NOT IN (SELECT …)` keeps | `Rel.apply_mem` |",
      "| JOIN, LEFT JOIN, FULL JOIN | `Rel.join_rows`, `Rel.left_rows`, `Rel.full_rows`; `Den.mem_join` takes a row of the first two apart | `Den.Keeps.join`, see below |",
      "| UNION ALL | `Rel.union_rows` | |",
      "| GROUP BY, SELECT DISTINCT | `Rel.agg_rows`, `Rel.agg_mem`; `Rel.agg_max`, `Rel.agg_min`, `Rel.agg_count` for the value of MAX, MIN, `COUNT(*)` (without a key `Rel.count_rows`); `Rel.agg_nodup`: no key twice | `Rel.agg_source`; `Rel.agg_max_reach` for what an expression above a MAX of a column may meet |",
      "| LIMIT without ORDER BY | `Rel.limit_rows` | |",
      "| an external function or model | `Rel.call_rows`, `Rel.rowwise_rows`, `Rel.table_rows` | |",
      "",
      "`Rel.project_sub` and `Rel.filter_sub` say that the rows are some of the documented ones, each at most as often (`.subset` takes a row back). `Rel.window_mem` and `Rel.apply_mem` say only that every row is a row of the query below with one more value.",
      "",
      "**That a key does not occur twice** goes through a query with `Den.Keeps`, one lemma per operator, without the rows and without `he`: `Den.Keeps.scan`, `.filter`, `.project`, `.window`, `.apply`, and `.join` for a JOIN or LEFT JOIN in which a row has at most one partner (`Den.matched_one`); then `Den.Keeps.nodup`. A key that the query itself makes comes from `Rel.agg_nodup` (with `nodup_range` for its form as columns) or from the `kept` of `Rel.first_rows`, both with `he`."] ++
    (if has fun | .agg .. => true | _ => false then ["",
      "**Sums and counts, also per key.** From the `List.Perm` between the final table and what the SQL makes of the input: `List.Perm.filter` (the rows of one key), `List.Perm.map` (one column), then `List.Perm.length_eq` or `List.Perm.countP_eq` for a count, and `h.foldr_eq' (fun _ _ _ _ _ => by omega) 0 : l.sum = l'.sum` for `h : l.Perm l'` on lists of `Int`. `List.filter_map` and `List.map_map` bring the two sides into the same form."] else [])
  let whereText : List String :=
     ["Where things go: the skeleton puts your theorems into the namespace `" ++ proofsNs ++ "` (any namespace of your own will do; the evidence names them by their full names). The evidence constant must have exactly the name `" ++ info.evidenceConst ++ "`" ++
        (if evidenceNs.isAnonymous then ": define it outside every `namespace`."
         else ": define it as `def evidence` inside `namespace " ++ evidenceNs.toString ++ "`, or as `def " ++ info.evidenceConst ++ "` outside every `namespace` — not inside the namespace of your theorems, where its name would become `" ++ proofsNs ++ "." ++ info.evidenceConst ++ "`."),
      ""]
  -- the statements of a script that run only where a condition holds
  let gatesText : List String := if !gates then [] else
    ["**Statements under a condition of the script.** A statement in a branch (IF, CASE) is a table of the model that has a condition, the last part of its node (`some ⟨<table of the condition>, <version before>⟩`). Where the table of the condition is one row with TRUE, the table has the rows of its query. Otherwise — FALSE, NULL — no part of the query is computed, so nothing in it can fail, and the table keeps the rows of the version before, or has none. `" ++ gatedLemma ++ "` is the step for such a table, in place of `" ++ stepLemma ++ "`: that no error is possible has to be shown only where the condition holds, and the rest from the two cases together. The lemmas for a MERGE, an INSERT (`Merge.append_step`) or the check of a declared key are about tables without a condition: where it is known that the condition holds, `" ++ (if asIs then "Closure.Steps.opened" else "Closure.StoredSteps.opened") ++ " k flag` takes it off the next `k` tables (3 for a MERGE, 1 for an INSERT, 2 for a key), " ++
      (if asIs then "and where it does not hold `Closure.Steps.skipped` goes on with the rows of the version before, one table at a time (three times for a MERGE)." else
        "and where it does not hold `Closure.StoredSteps.gated` is used for each table (`skipped`, `created` and `constant` exist for `Closure.Steps` only, which does not fit the ARRAY or FLOAT64 columns here).") ++ " In this pipeline:",
     ""] ++
    plans.filterMap (fun n => (gateOf n.1).map fun g => "* `" ++ n.1 ++ "`: computed if `" ++ g.flag ++ "` is TRUE (" ++ Translate.conditionName g.flag ++ "); otherwise " ++ (match g.before with
      | some b => "the rows of `" ++ b ++ "`"
      | none => "no row")) ++
    [""]
  let keysText : List String := if !shape.nodes.any (GoogleSql.Tree.isKeyed ·.1) then [] else
    ["**A declared key.** A node whose name ends with `#keyed`, with the condition before it, checks that the rows of a table satisfy a key declared for it. Take the statement that writes the table first, with the lemma for it, and then these two nodes. Their lemmas have a `Closure.Steps` goal; from a `Closure.StoredSteps` goal `Closure.Steps.stored` leads there, if no statement that is left writes a FLOAT64 or ARRAY column (otherwise `Closure.StoredSteps.plain`, node by node, with `Rel.askedNone_risks` and `Rel.holds_risks`). No statement of the script fails there: BigQuery does not notice a broken key, but may rely on it. For a primary key take the two nodes together with `Closure.Steps.primaryKey \"<table>\" n ks hT hn h fun _ => …`: `n` is the number of columns, `ks` the positions of the columns of the key, `hT : db \"<table>\" = some t` (`by simp [Database.set]`), `hn : ∀ r ∈ t, r.length = n`, and `h : KeyHolds ks t`, that the key columns are not NULL and the keys are distinct. So keep, from the step that writes the table, what its rows are. For `KeyHolds`: `Rel.agg_nodup` with `nodup_range` for the keys of a GROUP BY at the first positions, `KeyedAt.holds` from what the lemmas on MERGE say of a key of one column, `KeyHolds.of_key` from a key you wrote as a function of the row (`KeyHolds.key` leads back). For a foreign key take them with `Closure.Steps.foreignKey \"<table>\" \"<table it refers to>\" n ks ps hT hP hn hp h fun _ => …`: `ps` are the positions of the columns it refers to, in the order of `ks`; `hP : db \"<table it refers to>\" = some p`; `hp`, that every cell of `p` in these columns is NULL or `plain` (`Value.plain_of_type`, from the type of the column); and `h : RefHolds ks ps t p`, that every row of `t` with a value in all columns `ks` has the same values in the columns `ps` of a row of `p`. Where the table referred to is an input, nothing in the SQL gives this: it is an assumption of the requirement system about both tables, confirmed outside. A property of the input that the key rests on is an assumption of the requirement system. If the key does not hold after an INSERT and a later DELETE removes the repeated rows, no proof exists: the script has to declare the key after the DELETE, or clean the rows before it writes them. A counterexample shows `.failure .argument`, with the cause `⟨\"<node>#keyed\", ⟨[0], some 1, [2], [some (Value.bool false)], .argument⟩⟩`, so that the report says that a key is broken and not a statement fails.", ""]
  -- a variable that is set again: a script that counts, or a loop
  let setAgain := variables.any fun v => shape.nodes.countP (variableOf ·.1 == some v) ≥ 2
  let variablesText : List String := if variables.isEmpty && !gates then [] else
    ["**Variables of the script.** A variable, and a condition, is a table with one row (`<statement>:<variable>`). An expression that reads one is computed over `.apply .scalar n (.scan <variable>) q`: `Rel.variable_risks` (no error), `Rel.variable_rows` (the rows of `q` with the value added), `Rel.variable_reach` (what an expression above may meet: the value, or the cell `none`, a value that is not computed yet; the hypothesis about the name of the table is `rfl`). `Rel.assigned_risks` and `Rel.assigned_rows` are for the statement that puts the value of a query into a variable. `Rel.reads_variable` (no error) and `Rel.variable_select` (its row) are for a SELECT without FROM over a variable, as the conditions are, `Rel.count_rows` for a `COUNT(*)` in it, and `Expr.div_errs` for a `DIV` by a number the condition keeps positive.",
     ""] ++
    (if setAgain then
      ["**A variable that is set again, and loops.** A loop is written out turn by turn: before every turn and after the last one stand the value of a condition and a check that fails unless this value is TRUE, that is, unless the turns are as many as the script makes; then come the statements of the turn. Go through them in order, with the values known (`obtain rfl : v = [[some (.int 1)]]` after each SET), so that every step is about concrete values:",
       "",
       "* An expression that reads variables at **one place** is computed over `Rel.variable \"<variable>\"`; one that reads them at **two or more places** (`i < n`, `s + i`, also one variable twice: `i < 6 - i`) is a subquery of its own over the row `q` of the variables. The lemmas for the second form have `Row` in their names. The values of the row: `Rel.Reads db q vs`, which is `.one h` for the first form with `h : db \"<variable>\" = some [[v]]` (`by simp [Database.set]`), and for the second `.next .none h` for one variable, `.next (.next .none h1) h2` for two, in the order of the columns, and so on;",
       "* a condition: its plan is `Rel.asked e q` or `Rel.ownRow e q`, where `e` is the condition as the plan has it (`.call (.is true) […]`, after the last turn `.call .not [.call (.is true) […]]`). `Rel.asked_risks` and `Rel.ownRow_risks` show that it is computed without an error (`by met_cells`, `fun _ => by met_cells` in the second form), `Rel.asked_rows` and `Rel.ownRow_rows` give its value. The node `<condition>#guess` behind it (`#check` for an ASSERT or a RAISE of the script) reads this value and nothing else: `Rel.holds_risks` shows that it cannot fail, from the value TRUE;",
       "* SET: its plan is `Rel.next e q` or `Rel.nextRow e q` (`SET s = s + i`). `Rel.next_risks` and `Rel.nextRow_risks` ask that `e` does not fail on the rows of `metCells vs` (`by met_cells`, `fun _ => by met_cells`); `Rel.next_rows` and `Rel.nextRow_rows` give the new value;",
       "* `SET (a, b) = (…, …)` is a table with one row that has a column per value, and then a table per variable that takes its column. The values are added to the row one after the other: `Rel.value_risks` and `Rel.value_rows` for a value that reads variables at two or more places, `Rel.variable_risks` and `Rel.variable_rows` for one that reads one;",
       "* a statement that reads a table beside the variable: `Rel.variable_rows` and `Rel.variable_reach`.",
       "",
       "Write the plan of such a statement with these names in the step (`refine " ++ stepLemma ++ " (Rel.nextRow e q) (hp := rfl) fun ch => …`): Lean compares it with the model there, and the lemmas then see its form. Use the equalities as terms; `rw` does not find the pattern. `SET s = s + i`, with s = 1 and i = 2 before it (`q` as the plan has it):",
       "",
       "```lean",
       "    refine " ++ stepLemma ++ " (Rel.nextRow (.call (.lib (.number .add)) [.col 1, .col 0]) q) (hp := rfl) fun ch =>",
       "      ⟨Rel.nextRow_risks rfl (.next (.next .none (v := some (.int 2)) (by simp [Database.set])) (v := some (.int 1)) (by simp [Database.set])) (fun _ => by met_cells),",
       "        fun h " ++ (if two then "v hv => ?_⟩" else "=> ⟨?_, fun v hv => ?_⟩⟩"),
       "    obtain rfl : v = [[some (.int 3)]] := List.perm_singleton.1 (hv.symm.trans (.of_eq",
       "      (Rel.nextRow_rows (.next (.next .none (v := some (.int 2)) (by simp [Database.set])) (v := some (.int 1)) (by simp [Database.set])) h)))",
       "```",
       "",
       "`SET (a, b) = (…, …)`, both values reading variables at two or more places: one equality per stage, joined from the outside in. `hqa` and `hqb` are the `Rel.Reads` of the two values, `h` says that the statement has no error:",
       "",
       "```lean",
       "    obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h",
       "    obtain ⟨h2, r2⟩ := Rel.project_rows (o := []) h1",
       "    obtain ⟨h3, r3⟩ := Rel.value_rows (o := []) hqb h2",
       "    have r4 := Rel.ownRow_rows hqa h3",
       "    have r := r1.trans (congrArg _ (r2.trans (congrArg _ (r3.trans (congrArg _ r4)))))   -- the row of the two values",
       "```",
       "",
       "A value that reads at one place has `Rel.variable_rows` in the place of `Rel.value_rows`. Not of these forms: a condition with a subquery on a table.",
       ""] else [])
  let planWritten :=
    "The plan of a table is written out below as `Closure.Steps.table` needs it: the query with its views in place and its conditions as lists. A view is written once, as `view1`, `view2` and so on, and named where it is read. A view that only filters, joins (inner) or passes rows on has no name: its plan stands where it is read, because the conditions of the reader go into it. Lean compares it with the model (`rfl`), so nothing has to be trusted about the copy." ++
      (if views.isEmpty then "" else "\nProve what you need of a view once, as a theorem about its name, and use that theorem where the view is read: `theorem risks1 {D : Decls} {w : World} {db : Database} (ch : Choice) (s : Site) (out : Cells) : view1.Risks D w db ch s out`, and in the theorem of a view that reads `view1`, `risks1 _ _ _`. Views that read other views twice double the work per level if they are opened at every use.")
  let casesHint := section_ "One way to start (not a rule)" <|
    (if keeps then
      ["The goals of this run are statements about `" ++ ns ++ ".program`, a pipeline with **cases**: a table that keeps its content between runs (" ++
          ", ".intercalate (i.model.states.map fun t => "`" ++ t.table ++ "`") ++ ") is there or not before the run, and the run is a full refresh of it or not. `Program.postGoal`, `Program.runGoal` and `Program.successGoal` are the goals of a model for every case `p`, about the model `" ++ ns ++ ".program.at p`; `Program.satGoal` asks for one run in the case in which every such table is there. In a case the name of such a table is its content before the run, and `<table>@after` is its result. A statement cannot ask whether the run is a full refresh: `db \"<table>\" = none` in a requirement speaks of the first creation only; `db \"<table>\" = some old → …` speaks of the update and also of the full refresh of a table that is there; a requirement with neither has to hold in every case.",
        "",
        "**Case by case.** " ++ (if i.model.states.length == 1 then
          "With one table that keeps its content, `Program.goals_by_branch` proves both goals from one `Closure.Goal` per branch, as in the frame below. `rcases b with ⟨_ | _, _ | _⟩` gives the four: `false, _` the table is absent (creation), `true, false` it is there (update), `true, true` full refresh. The model of a branch computes to one without cases."
         else "With several tables that keep their content, do not enumerate the combinations: `Program.goals_by_node` proves both goals for every case and asks, for each node you name, for its own four branches. A node need not be named if none of its statements can fail by its form and nothing is claimed of its rows."),
        "",
        "**In one case, table by table.**", ""]
     else
      ["The goals of this run are statements about `" ++ ns ++ ".program`. No table of this pipeline keeps its content between runs, so there is only one case: `Program.goals_of_one` proves both goals from one `Closure.Goal`, as in the frame below.", ""]) ++
    tableSteps ++
    ["", if single then planWritten else "The plans of the runs are written out below, as the goal has them: the query with its views in place and its conditions as lists, not the text of the generated module. A view is written once, as `view1`, `view2` and so on (one that only filters, joins or passes rows on stands where it is read). Copy what you need into the module of your proofs, prove a theorem about its name (`theorem … (he : (plan2.den w db ch s (Row.full [])).errs = []) : … (plan2.den w db ch s (Row.full [])).rows …`), and give the name to the step: `refine " ++ stepLemma ++ " plan1 (hp := rfl) fun ch => " ++ (if two then "⟨?_, fun he t h => ?_⟩" else "⟨?_, fun he => ⟨?_, fun t h => ?_⟩⟩") ++ "`. Lean compares it with the model there (`rfl`), so nothing has to be trusted about the copy. An entry \"no table: the source of the MERGE\" is not the plan of a step: it is the `SRC` of the lemmas that take the three tables of a MERGE together (`(SRC := plan2)`), and a theorem about it is what their argument `hsrc` asks for. Where you want to take such tables one by one, or any table without copying its plan, put `_` in the place of the plan (`refine " ++ stepLemma ++ " _ (hp := rfl) …`): Lean finds it.", ""] ++
    (if single then [] else fenced "lean" casePlansText ++ [""]) ++
    (if i.model.nodes.any fun n => match n.2 with | .cached .. => true | _ => false then
      ["**A materialized view** is two nodes of the model, the rows kept when it is created or refreshed (`<view>@kept`, which no node reads) and a view: `Closure.Steps.kept` takes the two together and asks only that its query cannot fail.", ""] else []) ++
    (if keeps then
      (if merges then
        ["**Statements that write the table: a MERGE.** It is three tables of the model (`<table>@after#old`, `#acts`, `<table>@after`). Do not take them one by one, unless they are under a condition of the script: each lemma below takes the three together and leaves statements about the rows of the source and of the table before the run. Go down this list and take the first that fits:",
          "",
          "1. `Merge.unique_key`: UPDATE and INSERT on **a key**, as Dataform with `uniqueKey` and dbt with `unique_key` write it. The key is the position of one column in the table and in the source (`0 0`) or, for several columns, two lists (`[0, 1] [0, 1]`); what is asked of the keys of the source is then `KeyedAt 0 src` or `KeyHolds [0, 1] src` (no NULL in any of these columns, and `(src.map fun r => [0, 1].map (r[·]?)).Nodup`; `KeyHolds.of_key` proves it from a function of the row), and in the goals `KeyCols.key 0 a` is `a[0]?` and `KeyCols.key [0, 1] a` is `[0, 1].map (a[·]?)`. The ON may also have the condition `c IS NULL OR c IS NOT NULL`, which is always TRUE and which dbt adds with `require_partition_filter`; with any other condition beside the key go on to 5 or 6. It asks nothing of the rows before the run; `Merge.Upserted` says what the table then has.",
          "2. `Merge.unique_key_columns`: the same where the UPDATE sets **only some of the columns**, as dbt with `merge_update_columns` or `merge_exclude_columns`. `Merge.Patched` says what the table then has; that no key is there twice, `Merge.Patched.keyed`, also needs that the UPDATE leaves the key as it is and that the INSERT writes the key of the source.",
          "3. `Merge.replace`: a MERGE **ON FALSE**, which replaces a part of the table (`insert_overwrite`) or only adds rows (dbt without `unique_key`).",
          "4. `Merge.by_key`: one key with **any clauses**, as that of a dbt snapshot (its key is the identifier of a record): what is left is that no key before the run is NULL and that no identifier occurs twice among the staged rows (`Snapshot.idOf_eval`, `Snapshot.recordId_inj`, `recordsBefore_apart`). For a dbt snapshot with one `unique_key` take `Snapshot.merge_steps` instead: it says which records the table then has, that none is missing (`Snapshot.Kept`; except that a new row is **not added** if a record from before has its identifier, as when a row comes back with the key and the time of an ended record: \"every customer has an open record\" needs a premise that excludes it), and that an open record is alone with its key; `Snapshot.staged` gives it the staged rows. Not with `dbt_valid_to_current`, `hard_deletes: new_record`, a `unique_key` that is a list or no column of the query, or a FLOAT64 or ARRAY column (item 5, in the form of the table below); with `hard_deletes: invalidate` only `Snapshot.staged` does not apply. Example: `Flowtract/GoogleSql/Core/Cases/SnapshotMerge.lean`.",
          "5. `Merge.steps`: **any MERGE whose expressions cannot fail**; then the `Merge.Rules` lemmas. For UPDATE of all columns and INSERT on a key, with a further condition on the row of the table only (`T.d >= DATE '2026-01-01'`), `Merge.unique_key_fixed` of 6 is shorter. That at most one row of the source matches follows from the keys of the source alone. `Merge.upsert` (`Merge.upsert_key` where the UPDATE does not set the key) is shorter for UPDATE and INSERT, but asks that the keys of the rows before the run are not NULL and do not repeat, which an assumption has to say.",
          "6. `Merge.unique_key_fixed` for UPDATE of all columns and INSERT on a key, with a condition that reads only the row of the table; otherwise (no key, an UPDATE of some columns, a DELETE clause, a condition that reads the row of the source) `Merge.steps_fixed`: the ON condition or a clause has **an expression that can fail and reads no column**, as `updatePartitionFilter: \"d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)\"` of Dataform or `incremental_predicates` of dbt make it. Of the MERGE only this one expression is left, `Clock.InService.subDays`; the source, which often has the same condition in its WHERE, is shown not to fail with `exprsSafe_fixed`. In `Merge.unique_key_fixed` the argument `F` says for which rows of the table the condition is TRUE; what `Merge.Upserted` says then holds of these rows, and the others stay. A row before the run outside the condition matches nothing: a source row with the same key does not replace it but is added as a second row, so that keys do not repeat needs a premise about the data (the date of a key never changes; `Merge.Upserted.keyed_split`). **That premise is enough only if the source reads no row outside the condition**: the same or a narrower condition in its WHERE, and in the statement of the MERGE itself, because an earlier statement or node can see another day. Otherwise a run adds every old row of the source once more: write a counterexample with such a row, not a premise. Example: `Flowtract/GoogleSql/Core/Cases/MergeFiltered.lean`.",
          "",
          "**The form for the columns of the table.** A *limit* is NOT NULL, a length or a precision that the plan checks (`Rel.checked`), as with an enforced contract of dbt. Where a cell names `Merge.steps…` for a lemma on a key, there is no shorter form.",
          "",
          "| | no limit | with a limit | FLOAT64 or ARRAY column | with a limit and a FLOAT64 or ARRAY column |",
          "|---|---|---|---|---|",
          "| 1 | `Merge.unique_key` | `Merge.unique_key_checked` | `Merge.unique_key_stored` (no ARRAY), `Merge.unique_key_arrays` | `Merge.unique_key_checked_arrays` |",
          "| 2 | `Merge.unique_key_columns` | `Merge.steps_checked` | `Merge.unique_key_columns_stored` (no ARRAY), `Merge.unique_key_columns_arrays` | `Merge.steps_checked_stored` |",
          "| 3, 4, 5 | as above | `Merge.steps_checked` | `Merge.steps_stored` | `Merge.steps_checked_stored` |",
          "| 6 | `Merge.unique_key_fixed`, `Merge.steps_fixed` | `Merge.steps_fixed_checked` | `Merge.unique_key_fixed_stored`, `Merge.steps_fixed_stored` | `Merge.steps_fixed_checked_stored` |",
          "",
          "The two columns on the left have the goal `Closure.Steps`, the two on the right `Closure.StoredSteps`. If no lemma fits (an expression that can fail and reads a column), take the three tables one by one, with `Rel.checked_risks` and `Rel.checked_rows` for a check.",
          "",
          "**A call of `Merge.unique_key_checked`.** Name the table, its rows before the run and the source; without them Lean cannot find the plan, and the error shows the whole model:",
          "",
          "```lean",
          "refine Merge.unique_key_checked (T := \"<table>\") (old := old) (SRC := plan5) rfl 0 0 sel S types",
          "  (by simpa [Database.set] using hold) typed (fun db' same ch s => ⟨?_, fun b hb => ?_, fun he => ?_⟩) (fun src h => ?_)",
          "  (Merge.each (n := 3) fun _ _ _ => ⟨rfl, rfl, Merge.each (n := 2) fun _ _ _ => rfl⟩) (Merge.each (n := 2) fun _ _ => rfl)",
          "  fun src t t₁ t₂ h up => ?_",
          "```",
          "",
          "`old` with `hold : db \"<table>\" = some old` are the rows before the run, `plan5` stands for the plan printed as the source (`SRC`) of the MERGE, `0 0` are the positions of the key in the table and in the source, `sel` makes the written row from a row of the source, `S` is what you say of the rows of the source. Here the source has 3 columns and the table 2: `Merge.each (n := …)` splits a row into its columns, one `_` per column (in the inner one the last `_` is the hypothesis that the keys are equal). `Merge.unique_key` is called in the same way except for the part about the source: it asks for no check, so what it says of the rows comes after the errors, `(fun db' same ch s => ⟨?_, fun he => ⟨fun b hb => ?_, ?_⟩⟩)`: no risk, then, without an error, the length of a row and `S`.",
          ""] ++
        (if i.model.nodes.any (GoogleSql.Tree.isKeyed ·.1) then
          ["**The check of a declared key** (`#keyed`) comes after the three tables of the MERGE: first the lemma of the MERGE, and in its `next` `Closure.Steps.primaryKey`, or `Closure.Steps.foreignKey`; see \"A declared key\" below. That the keys of the final table do not repeat follows from what the lemma says of its rows, and needs that they did not repeat before the run, which an assumption has to say.",
            ""] else []) ++
        (if asIs then [] else
          ["**The goal here is a `Closure.StoredSteps`, because a table or a variable has an ARRAY or FLOAT64 column.** Where no statement that is left writes such a column, `Closure.Steps.stored` makes a `Closure.Steps` of it, and the two columns on the left apply. The forms on the right ask besides that the written rows can be stored: no array with a NULL element (`Row.write_cons_iff` passes over the other columns); without an ARRAY column `Row.write_always (by decide) _` shows it. A FLOAT64 inside a STRUCT with an ARRAY counts as an ARRAY column. `Merge.Rules.storing` says what is then written. `Flowtract/GoogleSql/Core/Cases/MergeStored.lean` in the formal package has examples on a plan like those above. `Row.Stored.of_write` with `Row.write_kept` (with an ARRAY: `Row.write_kept_of`) says that a row `Row.kept` is one the table can have, which the next statement about the table asks for.",
            ""]) ++
        ["**A key of dbt that can be NULL on both sides.** The MERGE of a dbt model whose `unique_key` is one text compares `(flowtract_nulls_match AND both keys are NULL) OR` the keys are equal. Of the lemmas about a key only `Merge.unique_key` and those named after it fit it: where the keys of the source are not NULL, the first half never decides. `flowtract_nulls_match` is a variable with a random BOOL, because the artifact does not say whether two NULL keys match: the proof has to hold for both values. Its table is a step before the MERGE: `Closure.Steps.coin` takes it and says that the table has one row `[v]`; with that `Rel.variable_risks` and `Rel.variable_rows` take the variable out of the source. In a `Closure.StoredSteps` goal `Closure.Steps.coin` does not apply: take the step with `Closure.StoredSteps.plain`, and `Rel.drawn_row` says the same of the table.", ""]
      else []) ++
      ["**INSERT** is `Merge.append_step`" ++ (if asIs then "." else ", or `Merge.append_stored` (FLOAT64) and `Merge.append_arrays` (ARRAY).") ++
          " Where it reads only what is newer than the table (`WHERE d > (SELECT MAX(d) FROM <the table>)`), `Rel.newer_rows` says that no row before the run has the value `d` of a row it adds.",
        "",
        "**No key twice after the statement**: `keyed_append` for an INSERT, `Merge.overwrite_keyed` for rows that are replaced, `Merge.Rules.result_keyed` for a MERGE taken with `Merge.steps…`; the lemmas on a key say it themselves (6: `Merge.Upserted.keyed_split`). All need that no key was there twice before the run, and that the new rows repeat none, neither among themselves nor of a row that stays.",
        "",
        "**The rows before the run.** What holds of them is known only as far as a stated assumption says it. An assumption about such a table says nothing where the table is not there. `stateSatisfies \"<table>\" <property>` is an assumption of this form (`stateSatisfies_holds` opens it); with it, `Program.after_every_run` says that the property holds after every sequence of runs. It has to be stated by the requirement system like any other assumption: adding it is its owner's decision. State it together with a requirement that says the same of the rows after the run (`justifyAddedPremise` below says why); a premise the SQL does not keep would hide a defect of the SQL.",
        "",
        "**A filter from the newest date on**, `WHERE d >= DATE_SUB((SELECT MAX(d) FROM {{ this }}), INTERVAL 3 DAY)`: `DATE_SUB` fails for a date in the first days of the year 1, and no type excludes such a date in the table before the run. So normal execution needs a premise about the old dates, written with `stateSatisfies`, for example that every date is from 1900 on; without one the goal is false, and that is no gap of the proof. The pipeline makes these rows, so the same is also a requirement on the rows after the run, and its proof needs a premise that every date of the input is from 1900 on: the filter does not keep older ones out (after 1900-01-01 it lets 1899-12-29 in), and the creation has none. With the premise on the old dates `Rel.daysBack_above_safe` shows that the filter cannot fail; where `DATE_SUB` stands inside, `(SELECT DATE_SUB(MAX(d), INTERVAL 3 DAY) FROM {{ this }})`, it is `Rel.daysBack_safe`. `Rel.daysBack_mem` says which rows are kept: with no date in the table before the run none, otherwise those from the newest date minus the days on. A row of the source that arrives later than that is not read by the update. So \"every row of the source is in the table\" is false after an update unless a stated assumption limits how late a row can come, and that assumption alone is **not enough**: (a) a table that is there without any date reads nothing, however new the rows are, and an assumption that compares with its dates is then vacuously true; (b) a row of the source whose date is NULL is dropped. Write a counterexample. Where the SQL may change, `WHERE d IS NULL OR d >= COALESCE(DATE_SUB((SELECT MAX(d) FROM {{ this }}), INTERVAL 3 DAY), DATE '0001-01-01')` avoids both; it reads the rows with a NULL date again in every run, so they need a key or they pile up, and `Rel.daysBack_mem` does not fit it.",
        "",
        "**One theorem per path.** `Program.postGoal_parts \"<table>\"` and `Program.runGoal_parts \"<table>\"` take the goal apart into creation, update and full refresh of one table; `Program.after_every_run_parts` does it for the property. Where the full refresh has the result of the creation, `Program.goals_without_refresh` (in `Flowtract.Verify.CaseParts`) saves its proof. It needs `rebuild = none`, which it proves by `rfl`. If that `rfl` fails, a statement before the query makes the table with CREATE TABLE IF NOT EXISTS, and the node has statements of its own for the full refresh of a table that is there (`rebuild`): they may read the rows from before the run, so the creation says nothing about them, also where the SQL is the same. Then prove the full refresh of the table that is there (`(p n).present = true`, `(p n).refresh = true`) like an update, with the stated assumptions about the rows before the run; for the full refresh of a table that is not there, `Program.refresh_covered` still carries the proof of the creation over. If several statements read an input and the statements of the full refresh are not those of the creation, it also asks (`hn`) that the plain name of the input stands for a reading of the creation: `.inr (.inr (Program.refresh_named \"<table>\"))` proves it where the refresh and the creation of this table read the input under the same names; other tables that keep their content do not matter.",
        ""] else []) ++
    gatesText ++ keysText ++ variablesText ++ whereText ++
     largeNote ++
     ["The frame of the theorems, for the first proposition:",
      ""] ++
     fenced "lean"
       ("import " ++ ns ++ "\nimport Flowtract.Verify.Toolbox\n\n" ++
        "namespace " ++ proofsNs ++ "\n\n" ++
        "open Flowtract Flowtract.Verify Flowtract.GoogleSql.Core\n\n" ++ largeLines ++
        (if single && firstPost.isSome then
          bothText ++
          "theorem myRun : " ++ goalOf "runGoal" ++ " " ++ asNames firstStated ++ " := (Program.goals_of_one both).1\n\n" ++
          "theorem myProof : " ++ goalOf "postGoal" ++ " " ++ firstStatement ++ " " ++ asNames firstStated ++ " := (Program.goals_of_one both).2\n\n"
        else if i.model.states.length == 1 && firstPost.isSome && byTables then
          "theorem goal (b : Branch) : Closure.Goal ((" ++ ns ++ ".program.at fun _ => b).decls " ++ all ++ ") (" ++ ns ++ ".program.at fun _ => b).required\n" ++
          "    (" ++ ns ++ ".program.at fun _ => b).nodes (" ++ ns ++ ".program.at fun _ => b).target\n" ++
          "    (assumeOf (" ++ ns ++ ".program.at fun _ => b) " ++ asNames firstStated ++ ") (postOf " ++ firstStatement ++ ") := by\n" ++
          "  rcases b with ⟨_ | _, _ | _⟩\n" ++
          "  -- `hD.typed \"<table>\" _ rfl` gives the rows of an input table (in the update also of the table before the run) and their types;\n  -- `hE` is about external contracts, `ha` has the assumptions\n" ++
          "  case true.false =>   -- the update: the table is there\n" ++
          "    refine " ++ goalLemma ++ " fun E db hE hD _ ha => ?_\n    sorry\n" ++
          "  all_goals            -- creation and full refresh\n" ++
          "    refine " ++ goalLemma ++ " fun E db hE hD _ ha => ?_\n    sorry\n\n" ++
          "theorem goals : " ++ goalOf "runGoal" ++ " " ++ asNames firstStated ++ " ∧ " ++ goalOf "postGoal" ++ " " ++ firstStatement ++ " " ++ asNames firstStated ++ " :=\n" ++
          "  Program.goals_by_branch \"" ++ (i.model.states.map (·.table)).headD "" ++ "\" goal\n\n" ++
          "theorem myRun : " ++ goalOf "runGoal" ++ " " ++ asNames firstStated ++ " := goals.1\n\n" ++
          "theorem myProof : " ++ goalOf "postGoal" ++ " " ++ firstStatement ++ " " ++ asNames firstStated ++ " := goals.2\n\n"
        else
        "theorem myRun : " ++ goalOf "runGoal" ++ " " ++ asNames firstStated ++ " := by\n" ++
        "  intro p E db st hr\n" ++
        "  -- `hr.input` has the rows of the input tables and the assumptions; `hr.absent`: a table the case says is not there is not in `db`\n  sorry\n\n" ++
        (if firstPost.isNone then "" else
          "theorem myProof : " ++ goalOf "postGoal" ++ " " ++ firstStatement ++ " " ++ asNames firstStated ++ " := by\n" ++
          "  intro p E db st hr ok\n  sorry\n\n")) ++
        satText "mySat" firstStated ++
        (if firstStated == runStated i.system then "" else satText "myRunSat" (runStated i.system)) ++
        "end " ++ proofsNs) ++
     ["",
      "Normal execution is proved under all stated assumptions or under the fewer ones its evidence lists, and its satisfiability theorem is about all of them: where they are more than those of the first proposition, `myRun` is needed for that list, too. The `sorry`s mark what is left to you; a proof that still contains one is not accepted.",
      "",
      "Aggregates, joins, windows and external functions: `.lake/packages/flowtract-formal/Flowtract/GoogleSql/Core/Cases/`. A pipeline without cases, with all its theorems: `.lake/packages/flowtract-formal/Flowtract/Examples/TwoTables.lean`."]
  let hints := if !i.plain then casesHint else section_ "One way to start (not a rule)" <|
    ["`goals_iff` says that normal execution and a postcondition under the same assumptions are one statement, `Closure.Goal`."] ++ tableSteps ++ ["", planWritten, "",
      "**A worked example** (two tables, an assumption, a sum, all theorems) is in the formal package your project has fetched: `.lake/packages/flowtract-formal/Flowtract/Examples/TwoTables.lean`. Read it before you start. Aggregates, joins, windows and external functions: `Flowtract/GoogleSql/Core/Cases/` (`SalesByRegion.lean`, `Dedup.lean`, `ChurnScore.lean`).", ""] ++ whereText ++
     largeNote ++
     fenced "lean"
       ("import " ++ ns ++ "\nimport Flowtract.Verify.Toolbox\n\n" ++
        "namespace " ++ proofsNs ++ "\n\n" ++
        "open Flowtract Flowtract.Verify Flowtract.GoogleSql.Core\n\n" ++ largeLines ++
        bothText ++
        "theorem myRun : runGoal " ++ ns ++ ".model " ++ all ++ " " ++ asNames firstStated ++ " := (goals_iff.2 both).1\n\n" ++
        "theorem myProof : postGoal " ++ ns ++ ".model " ++ all ++ " " ++ firstStatement ++ " " ++ asNames firstStated ++ " := (goals_iff.2 both).2\n\n" ++
        (if firstStated == runStated i.system then "" else
          "-- Normal execution has more stated assumptions than this proposition. `myRun` is accepted for it with\n" ++
          "-- `used` listing those of `myRun`; or `runGoal_mono` states it under all of them.\n\n") ++
        satText "mySat" firstStated ++
        (if firstStated == runStated i.system then "" else satText "myRunSat" (runStated i.system)) ++
        "end " ++ proofsNs ++ "\n\n" ++
        (if evidenceNs.isAnonymous then
          "def " ++ info.evidenceConst ++ " : List Flowtract.Spec.Evidence := [ … ]   -- see \"The evidence list\""
         else
          "namespace " ++ evidenceNs.toString ++ "\n\n" ++
          "def evidence : List Flowtract.Spec.Evidence := [ … ]   -- see \"The evidence list\"; names `" ++ proofsNs ++ ".myProof`, `" ++ proofsNs ++ ".mySat`\n\n" ++
          "end " ++ evidenceNs.toString)) ++
     ["",
      "The `sorry`s mark what is left to you; a proof that still contains one is not accepted. A proposition that needs an assumption only because the pipeline could fail without it: that assumption belongs to normal execution and is a common one; its owner decides."]
  -- what a proof may use of external processing: the contracts of the project, the properties from the documentation, or both
  let bases := ", or ".intercalate
    ((if i.translation.contracts.all (·.made) then [] else ["its contract, which the project declares in `" ++ all ++ "`"]) ++
      (if i.translation.contracts.any (·.made) then
        ["for a call of VECTOR_SEARCH without a contract of the project, the properties taken from the BigQuery documentation that are listed below (the project declared nothing there; `the contract` means these properties, which permit a failure of every call, so that normal execution cannot be proved with them)"] else []))
  let contracts := section_ "Contracts of external processing"
    (if i.model.contracts.isEmpty then ["The SQL calls no external function or model."] else
      ["The SQL calls processing whose inside Flowtract does not know. What a proof may use of it is " ++ bases ++ ", and nothing else: not that the same input gives the same result, not that a value is not NULL, not the number of rows, not that it succeeds, unless the contract says so. The goals are about every answer the contract permits. A failure the contract permits makes normal execution unprovable unless the SQL cannot run into it.",
       ""] ++
      i.translation.contracts.map (fun c => "* " ++ contractStatement all i.translation.reader c) ++
      ["",
       "In a proof `hE : E.Conforms …` gives it: `hE <node> <contract> <it is in the list>` is `Contract.Holds`, whose `permits` speaks about one call. That a contract can be met at all (`Contract.Realizable`) is part of the satisfiability theorem." ++
         (if i.translation.reader.isSome then " In the goals each contract stands as `Contract.apart` has it, because the target is a view that is read after the run." else ""),
       "For a processing that gives exactly one row per input row (`rowwise` with `rows := { min := 1, max := some 1 }`), `Rel.rowwise_once` and `Rel.rowwise_once_map` turn this into: every input row once, with values the contract permits added.",
       "For a processing that takes a whole table (`table`; also a program that makes a table), `Rel.table_rows` says that the rows are its answer. That the rows of a table have the declared types, whatever else the contract says, is `Closure.Steps.fits`, read with `Decls.Fits.typed`.",
       "**Do not change a contract in order to make a proof pass**: the rule `contractSaysWhatIsKnown` below."])
  let outside := section_ "To be confirmed outside, about single statements"
    (["These are no hypotheses of a goal, and no proof shows them. `verify` lists them among the outside premises; where one does not hold, a statement of the pipeline can fail or do something else than the model says. Tell the people who own the SQL (`model.statementPremises` in the package):", ""] ++
      i.translation.statementPremises.map fun x => "* " ++ x.1 ++ ": " ++ x.2)
  let rules := section_ "Rules"
    (["* The proof method is free. Only the final theorem is checked: by the Lean kernel, again, in a fresh environment.",
      "* Allowed axioms: " ++ ", ".intercalate (allowedAxioms.map fun a => "`" ++ a.toString ++ "`") ++ ". A theorem that depends on any other axiom is not accepted. An omitted proof (`sorry`) is such a dependence.",
      "* Not allowed: a new `axiom`; a decision by compiled code instead of the kernel (`native_decide`); `unsafe` code, `implemented_by`, `extern` or anything else that bypasses the kernel; editing the generated module; changing a statement, an assumption, the declared schemas or the requirement systems of this project (a separate copy, made to try a premise you propose, is not this project); code that acts while your file is built (`#eval`, `run_cmd`, `initialize`, a macro or an elaborator that performs input or output) and writes or replaces files, starts programs or changes anything outside the proof. A run in which a compiled file of the specification changed while the proofs were built is not judged (exit code 3).",
      "* A proof may use fewer assumptions than are stated for its proposition; the evidence then lists the ones it uses, and the theorem's type is the goal for exactly those. Never use an assumption the requirement system does not state.",
      "* Do not declare, change or strengthen a contract of external processing in order to make a proof pass.",
      "* If a goal is false (the SQL does not satisfy the statement), do not force a proof. Write a counterexample instead (see \"If a goal is false: a counterexample\"): a concrete input and a run of the model that violates the statement, which Flowtract checks and reports to the people who own the requirement and the SQL.",
      "* If a goal cannot be proved because an assumption about the input data is missing, say which one: the rule `justifyAddedPremise` below says what to report about it. Adding an assumption is a change of the requirement system and its owner's decision."] ++
     (if p.directives.isEmpty then [] else
       ["", "The rules of the work package (`directives` and `directiveTexts` in the package):"] ++
         p.directives.map fun d => "* " ++ d.text ++ " (`" ++ tag d ++ "`)"))
  -- the field `used` of an item whose theorem is stated under all of `as`, as the skeleton states it
  let usedField (as : List Lean.Name) : String :=
    if as.isEmpty then "" else "used := [" ++ ", ".intercalate (as.map fun a => "``" ++ a.toString) ++ "], "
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
          ", proof := `<your theorem>, " ++ usedField (stated t.proposition) ++
          "witness := `<your satisfiability theorem> }") ++
        (if i.system.propositions.isEmpty then "" else
          ",\n    -- normal execution (generated by Flowtract; always this id and kind)\n    { proposition := \"" ++ Spec.normalExecutionId ++ "\", kind := .success, proof := `<your theorem of " ++ runGoalName ++ ">, " ++ usedField (runStated i.system) ++
          "witness := `<your theorem of " ++ runGoalName ++ ".sat> }") ++ " ]") ++
     ["", "Fields: `proposition` (identifier), `kind` (`.post` by default, or `.success`), `proof` (theorem of the goal for the assumptions in `used`), `used` (the assumptions the proof uses, in the order of the goal; empty by default), `witness` (theorem of the satisfiability goal of the stated assumptions), `usedWitness` (optional: theorem of `" ++ goalOf "satGoal" ++ " <used>` when `used` differs from the stated assumptions), `target` (optional: the target the item is about, as text; needed for normal execution where one list holds the evidence of several targets)."] ++
     (if (runStated i.system).isEmpty then [] else
       ["",
        "**Choosing `used`.** The list above and the skeleton take all assumptions stated for each goal. State a theorem under fewer where the proof needs fewer: many statements need none (`" ++ goalOf "postGoal" ++ " <statement> []`, `" ++ goalOf "runGoal" ++ " []`; the item then has no `used`), and an assumption that no proof uses is reported as such instead of as something to confirm. State the theorem under exactly the assumptions it needs, and list exactly those in `used`, in the same order. When `used` and the type of the theorem differ, the check answers that the theorem is not the goal of this run. Listing more than the proof needs asks people to confirm things that did not matter.",
        "",
        "`witness` does not depend on `used`: it is always about **all** assumptions stated for the proposition (for normal execution: all of the system)."]) ++
     ["",
      "**When you cannot write the satisfiability theorem**, leave `witness` out and keep the rest. The item is then reported as not proved and nothing is established: an omission, a proof method that is missing and assumptions that cannot hold together look the same to Flowtract, and it does not guess. Look for the contradiction: take the smallest input that could satisfy the assumptions and see which one fails. Report a contradiction only if you proved it in Lean (`¬ " ++ goalOf "satGoal" ++ " [ … ]`, in your own file; it is no evidence for Flowtract), otherwise say that satisfiability is unproved, what you suspect and what you tried. Changing an assumption is its owner's decision; the SQL is not the cause."])
  -- a run of a pipeline with cases is a run of the model of its case
  let mdl := if i.plain then ns ++ ".model" else "(myCounterexample.model " ++ ns ++ ".program)"
  let refutesPost := if i.plain then "postRefutes " ++ ns ++ ".model " else "Program.postRefutes " ++ ns ++ ".program "
  let refutesRun := if i.plain then "runRefutes " ++ ns ++ ".model " else "Program.runRefutes " ++ ns ++ ".program "
  let counterexamples := section_ "If a goal is false: a counterexample"
    (["A proof that cannot be written and a requirement that is violated are different things. If the SQL does not satisfy a statement, or can fail on an admissible input, you can show it: write a **counterexample**, which Flowtract checks. Without a checked counterexample the result of the proposition is only \"not proved\".",
      "",
      "A counterexample is (1) data, a constant of type `Flowtract.Verify.Counterexample`, and (2) a theorem that these data refute the goal. The data are",
      "",
      "* `inputs`: for every declared input table its rows. A row holds exactly the columns of the value model, in declared order;",
      "* `answers`: what the run gets from external processing, one item per call the run makes (node, place in its query, function, constant arguments, rows, and the result or `none` for a failure). Leave it out when the SQL calls nothing external. **Every answer is an assumption about the outside that the contract permits; the real function need not behave so**, and the report says it;",
      "* `days`: the day of the run per node (days since 1970-01-01), only for a query that reads the date or the time; `times`: the same as microseconds since 1970-01-01 00:00:00 UTC, when the beginning of the day (UTC) is not the moment wanted. The moments have to be from 2000-01-01 on and before 2100-01-01 (UTC) and in the order of the run, as in the goals; a statement of the lists `clocks` and `order` of the model that is not listed here begins on 2000-01-01, so list those that come after a listed one as well;",
      "* `builtins`: values of functions of which Flowtract knows only some facts (`UPPER` beyond ASCII, for example), one item per function and arguments, `⟨<function as the model writes it>, [<arguments>], .ok <value>, none⟩`. If `#eval BuiltinFn.lasting <function> [<arguments>]` prints `false`, the result can differ from node to node: write one item per node, with `some \"<node>\"` in the place of `none`. With the wrong one of the two the data are not well-formed, and the counterexample is not confirmed. The values have to fit the known facts; that the real function gives them is an assumption, and the report says it;",
      "* in `days`, `times`, `answers`, `builtins` and `cause` a node is named as in the model: a table that keeps its content is `<table>@after`, a statement on the way has the name the generated module gives it. With another name the counterexample is not confirmed;",
      "* `shown`: what the run shows, `.success <rows of the target>` or `.failure <kind of error>` (`.overflow`, `.divByZero`, …);",
      "* `cause` (optional, for a failure): `some ⟨\"<node>\", ⟨<path to the operator>, <expression>, <place inside the expression>, <row>, <kind of error>⟩⟩`, the place of the error. The path goes from the root of the plan to the operator (which input, counted from 0); the expression is `some <number>`, or `none` when the operator itself fails (a SUM, an external call); the place inside the expression goes from the whole expression to the call that fails (which operand, counted from 0; `[]` is the whole expression). The row is the row the expression is computed on (an operator between the table and the expression may have changed it), every value in `some`: `[some (Value.int 0), some none]`, where `some none` is a NULL and `none` a column that is not computed yet; without `some` Lean accepts the row, but the data cannot be read. It is then confirmed with the rest, as one cause and not as the only one, and the report names the function. Data for a proposition of the kind `post` state none;",
      "* `note` (optional): what goes wrong, in your words; it is not checked.",
      "",
      "The theorem is",
      "",
      "* for a proposition of the kind `post`: `" ++ refutesPost ++ all ++ " <statement> [<stated assumptions>] <data>`: the run is one the goal speaks about, it succeeds, and its table does not satisfy the statement;",
      "* for normal execution and the kind `success`: `" ++ refutesRun ++ all ++ " [<stated assumptions>] <data>`: the run is one the goal speaks about, and the stated error is possible in it.",
      "",
      "The list of assumptions is the one the goal is stated under (see \"What to prove\"), all of it: the common assumptions and the individual ones of this proposition; for normal execution all stated assumptions. An input that violates one of them, or a row the declared schema does not permit, is no counterexample.",
      ""] ++
     (i.model.inputs.map (inputRowLine i.translation)) ++
     (if i.model.states.isEmpty then [] else
       ["", "Tables that keep their content between runs. List one in `inputs` with its rows **before** the run if it is there (an empty list of rows: it is there and empty); leave it out if it does not exist yet. `refresh := [\"<table>\"]` makes the run a full refresh of it, where the project permits one:"] ++ i.model.states.map modelRowLine) ++
     ["",
      "Values are written `Value.int 7`, `Value.int (-3)`, `Value.bool true`, `Value.str \"a\"`, `none` for NULL, and `some (.date 0)`, `some (.timestamp 0)`, `some (.float (.ofBits 0))` (the 64 bits of the number), `some (.bytes [1, 2])` (each at most 255), `some (.arr [ … ])`, `some (.struct [ … ])`. The data are read as written: no computation and no reference to another constant (also no `{ x with … }`). Use few rows and simple values.",
      "",
      "* `reference` (`.written` by default): which evaluation shows the violation. `.written` says that the run follows the SQL as it is written, every operator after the one it reads from (the SELECT list before HAVING, QUALIFY and LIMIT, as in the plan; columns of a subquery that nothing reads and an ORDER BY without effect are computed, too, and BigQuery need not fail there) and every branch only when it is taken; an error shown has to be a reason why that run has no result. `.early` says that it needs the freedom the documentation leaves to the engine (an expression computed for a row a condition drops, an operand of AND computed although another one decides). Try `.written` first; only a run in which a subquery inside an expression or an external call per row fails is always `.early`, and so is a MERGE that fails because several rows of the source match one row of the table (`.manyRows`; the model computes this check as such a subquery). Always `.early` is a run that fails at a node whose name ends with `#guess`, too: there Flowtract checks what it computed from the script (the text of an EXECUTE IMMEDIATE, a number behind LIMIT, the number of turns of a loop). The script itself need not fail then, and the report says so: such a counterexample does not show that the SQL is wrong. The report tells the two apart, and `.early` is the weaker finding.",
      "",
      "The run is a computation, so the theorem usually is one too: `postRefutes_of` and `runRefutes_of` take the world for what the data do not list (`plainWorld`), the choices of the engine (`fun _ => {}`: none), `rfl`, `by decide +kernel` for the well-formedness of the data (it computes the run, so not `by decide`: \"When a computation is too large\" below), and `by same_run` for what the run shows. Where several statements read an input, give its plain name the rows of a reading whose statement this run carries out; a reading in a branch that is not taken is refused, with that reason. If `same_run` is refused, its message says whether the run has another result, the `cause` is not one of its reasons, or only `reference := .early` fits; the run does not show what the data say (or the failure is one of a statement in a branch of a script that this run does not take, which is no counterexample): `#eval (" ++ mdl ++ ".run (myCounterexample.world plainWorld) myCounterexample.db fun _ => {})` prints it (remove the `#eval` afterwards), and a statement that names the moment of the run (`RunMoment`) needs the moment of the target, or of the statement it names, in `days` or `times`, because the violation has to follow from the data alone; and `askWorld` in the place of `plainWorld` prints the external calls that are not listed. The places to state as `cause` are printed by `#eval` of `(Closure.failures (myCounterexample.world plainWorld) " ++ mdl ++ ".nodes " ++ mdl ++ ".target (fun _ => {}) myCounterexample.db).map fun c => (c.node, c.at_.path, c.at_.expr, c.at_.sub, c.at_.row, c.at_.err)` for `.written`, and of the same with `Closure.causes` for `.early`; the two lists count places in different plans and are not exchanged.",
      "",
      "**An error on a row a condition drops.** " ++ droppedRowLimit ++ "",
      "",
      "Examples: `.lake/packages/flowtract-formal/Flowtract/Examples/Counterexamples.lean` (an overflow with its cause; a NULL that a contract permits; values of functions). Its data `renamed`, for `SELECT UPPER(name), SESSION_USER() FROM raw.t` and the requirement that the names stay as they are:",
      ""] ++
     fenced "lean" (source% Flowtract.Examples.Counterexamples.renamed) ++
     ["", "The frame for the first proposition of this run:", ""] ++
     fenced "lean"
       ("import " ++ ns ++ "\nimport Flowtract.Verify.Toolbox\n\n" ++
        "namespace " ++ proofsNs ++ "\n\n" ++
        "open Flowtract Flowtract.Verify Flowtract.GoogleSql.Core\n\n" ++ largeLines ++
        "/-- The input rows and the run that violates the statement. -/\n" ++
        "def myCounterexample : Counterexample where\n" ++
        "  inputs := [" ++ ",\n             ".intercalate (i.model.inputs.map fun t => "(\"" ++ t.table ++ "\", [" ++ sampleRow t ++ "])") ++ "]\n" ++
        "  shown := .success [[ … ]]   -- the rows of " ++ inComment i.translation.target ++ " in that run\n" ++
        "  note := \"what goes wrong, in your words\"\n\n" ++
        "theorem myCounterexample_refutes :\n" ++
        "    " ++ refutesPost ++ all ++ " " ++ firstStatement ++ " " ++ asNames firstStated ++ " myCounterexample :=\n" ++
        "  " ++ (if i.plain then "" else "⟨by decide +kernel, ") ++ "postRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel)\n" ++
        (if i.model.contracts.isEmpty then "    (conforms_nil rfl)   -- nothing external is called\n"
          else "    (by sorry)           -- the answers are permitted: `Counterexample.world_conforms`; for a contract with `same`, `Counterexample.world_conforms_of_base`\n") ++
        (if firstStated.isEmpty then "    nofun                -- no assumption is stated\n"
          else "    (by sorry)           -- every stated assumption holds on the input (\"How to show that an assumption holds on rows you wrote\")\n") ++
        "    (by same_run)        -- the run shows what the data say\n" ++
        "    (by sorry)           -- the table does not satisfy the statement\n" ++ (if i.plain then "\n" else "    ⟩\n\n") ++
        "end " ++ proofsNs) ++
     ["",
      "**How to show that an assumption holds on rows you wrote** (in a counterexample and in a satisfiability theorem with rows). `intro a ha`, then one case per assumption (`simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl`). `a.holds db` is a function of the fact that its declared tables are there. As a lemma of its own it needs the moment of the run: `theorem holds_a {_ : RunMoment} : a.holds db`. The cases:",
      "",
      "* one that names the rows, `∃ rows, db \"<table>\" = some rows ∧ …`: `intro _; exact ⟨_, rfl, by decide +kernel⟩`;",
      "* one about every content, `∀ rows, db \"<table>\" = some rows → …`: `intro _ rows h; obtain rfl := Option.some.inj h; decide +kernel`;",
      "* `everyRead`: `refine (everyRead_holds (by decide +kernel)).2 fun r hr rows h => ?_`, one case per reading `r` from `hr`, then as before; `stateSatisfies`: `refine stateSatisfies_holds.2 fun rows h => ?_`, then as before.",
      "",
      "**When a computation is too large.** `by decide` lets Lean unfold the computation before the kernel does it again; for what computes a run, that grows many times faster than the plan (measured: more than 13 GB for a script with 14 IFs in a row, against 1.4 GB; the verification then ends with 5, `memoryLimit`). Write `by decide +kernel`, which leaves it to the kernel alone and proves the same; it needs a proposition without variables. \"deep recursion\" or \"maximum recursion depth\" (long texts, many rows) is another matter: write `set_option maxRecDepth 1000000` above the theorem. If `by decide +kernel` is still too large, use fewer rows and shorter values, or show a statement of the plan by its lemma instead of computing it.",
      "",
      "`decide +kernel` computes a property of the rows written out: no key twice (`Nodup`), a comparison of numbers. A `∀` or `∃` over all numbers it does not compute: take the rows one by one (`List.mem_cons`, `List.mem_singleton`) and name the number.",
      "",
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
      "A confirmed counterexample is a counterexample **in the formal model**. It is not a reproduction on BigQuery, and a reproduction is not a condition of the confirmation: the model permits every result the documented semantics does not exclude, so a run it permits need not occur on a real system. That a complete input database of the formal model exists for your input (all declared columns, also those left out of the value model) is a theorem of the specification (`Flowtract.Verify.confirmed_counterexample_realizable`); whether such data can exist in the real environment is not confirmed. **A row of your input must not hold NULL in a column declared REQUIRED**: such an input cannot be the content of a table with the declared schema, and a candidate with one is never confirmed (the report names the columns). The proof goals speak about the same inputs: that such a column holds no NULL is a premise of every goal, so an input with NULL there neither has to be covered by a proof nor refutes one. Where you state a cause, confirmed is that this call can raise this error on this row in the shown run; not that it is the only cause. Say so when you report it. Your `note` is printed as your explanation, marked as not checked."])
  let check := section_ "How to check your work"
    (["Two commands of the product check your work. Both build the Lean project with `lake` into the build area of Flowtract inside the project (the directory `.flowtract`; your own build directory `.lake/build` is neither read nor changed) — first the modules of the specification named in `flowtract.toml`, then, separately, the modules of the proofs — and translate the compiled SQL again. Every run compiles the modules of the project again from their sources (the modules of the packages the project requires are not built again), and the kernel is asked about every theorem in every run. Their form, with the paths as placeholders:", ""] ++
     fenced "" (commandForm "check" [("artifact", "proof")] info ++ "\n" ++ commandForm "verify" [] info) ++
     ["",
      "The same two commands **with the paths exactly as they were typed in the run that made this package**. These paths are those of that run: of its machine and, for a relative path, of the directory in which `flowtract instruct` was run (Flowtract does not record that directory). They are not paths of your machine unless you made the package yourself in the same place; otherwise use the form above with your own paths.", ""] ++
     fenced "" (commandLine "check" [("artifact", "proof")] info ++ "\n" ++ commandLine "verify" [] info) ++
     ["",
      "* `check --artifact proof` lists the problems of the evidence; exit code 0 means no problem was found. It is not a verification.",
      "* `verify` decides. Its first line is `VERIFICATION ESTABLISHED …` or `VERIFICATION NOT ESTABLISHED …`.",
      "* Exit codes: 0 established (every proposition and normal execution proved, with accepted satisfiability theorems); 1 a proposition or normal execution is not proved (no evidence, a theorem whose type is not the goal of this run, a theorem the kernel rejects, a forbidden axiom, a missing satisfiability theorem), a counterexample is confirmed, or the names of the output columns differ from those the specification states; 2 wrong command line; 3 unusable input (the project does not build, an evidence item names an assumption that is not stated, files missing, a module of the project that was not compiled by the run from the sources of the project — the requirement systems, statements, assumptions and evidence have to be in modules of the project itself, which the run builds into the build area `.flowtract`, and the requirement systems, statements and assumptions in modules of the specification, which are built before the proofs and must not import them; a compiled file of the specification that changed during the run); 4 outside the supported range; 5 failure of the tool or a resource limit.",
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
     "* Declared schemas: `" ++ i.translation.constants.schemasSha256 ++ "`"] ++
     (match i.translation.constants.contractsSha256 with
       | some d => ["* Declared contracts (`" ++ all ++ "`): `" ++ d ++ "`"]
       | none => [])
  lines (withContents (head, [])
    ([], [columns, goals, meaning, contracts] ++ (if i.translation.statementPremises.isEmpty then [] else [outside]) ++ [files, hints, evidence, rules, counterexamples, check, unformalized, notJudged, unavailable, identity])
    (["The definitions here are authoritative; the same texts are in the formal package (`.lake/packages/flowtract-formal`) and, machine-readable, in `" ++ info.packageFile ++ "`."],
      [model, statements, library, lemmas]))

end Verifier.Instructions
