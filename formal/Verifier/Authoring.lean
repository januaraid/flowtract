import Flowtract.Verify.Render
import Verifier.Library
import Flowtract.Setup
import Flowtract.Reading.Template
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

/-- Words for the readings: the forms, one example each, for the instructions. The names are those of
`template`. -/
def wordsTemplate : String :=
  "import Flowtract.Reading.Ja\nimport MyProject.Requirements\n\nnamespace MyProject\n\nopen Flowtract Flowtract.GoogleSql.Core\n\n" ++
  "-- a definition without arguments (also a type): the name of the declaration, the words, the definition\n" ++
  "reading_noun outputColumnsWords : \"注文の要約の列の並び\" := outputColumns\n\n" ++
  "-- a statement or an assumption is a definition without arguments too: call it by its title in short\n" ++
  "reading_noun amountsPositiveWords : \"要件『金額は正』\" := amountsPositive\n\n" ++
  "-- a definition with arguments: every argument stands in the words once, as {name}\n" ++
  "reading_phrase isPaidWords (order : Row) : \"{order}は支払い済みである\" := isPaid order = true\n\n" ++
  "-- the variables of one statement or definition, by their names in Lean\n" ++
  "reading_names amountsPositive : output => \"最終テーブル\", row => \"出力行\", amount => \"金額\"\n\n" ++
  "-- a name that is right as it is, with the reason\n" ++
  "reading_keep customer360 : \"利用者が使っている製品名\"\n\nend MyProject"

/-- What to know about the words, beside `wordsTemplate`. -/
def wordsRules : List String :=
  ["* Put them into a module of their own (`MyProject/Words.lean`) that imports the specification, and import it from the root module of the project (`MyProject.lean`; `roots` in the section `[catalog]` of `flowtract.toml`), because the catalog reads only modules that are compiled. The specification does not import it.",
   "* The readings are Japanese sentences, so the words are Japanese. A name of a variable (`reading_names`) may have letters, digits and `_` only, and may not hold: " ++
     ", ".intercalate (Flowtract.Reading.reservedInNames.map fun w => "`" ++ w ++ "`") ++ " (not `番号と金額` or `番号・金額` but `番号つき金額`). The words of `reading_noun` and `reading_phrase` may not hold: " ++
     ", ".intercalate (Flowtract.Reading.reservedInTemplates.map fun w => "`" ++ w ++ "`") ++ ". Words that say a negation or a quantity are allowed; the quality check lists them in the class `confirm`, and they stay when the definition says so: " ++
     ", ".intercalate (Flowtract.Reading.notable.map fun n => "`" ++ n.word ++ "`") ++ ".",
   "* A variable whose name (`reading_names`) is also the noun of a type shown in the same place keeps its Lean name, and `quality.json` lists it as unnamed although you named it: choose a longer name (not `行` but `出力行`).",
   "* Choose words that belong to your table. Words that the formal package or another definition of the project already uses for something else are listed as a problem in `quality.json`.",
   "* Nothing here takes part in a check or a verification: `flowtract check --artifact requirement` does not compile this module, so its exit code 0 says nothing about it. An error in it shows when the project is compiled, and `flowtract docs` lists missing and inconsistent words in `quality.json`."]

/-- A skeleton of an assumption, for the instructions. -/
def assumptionTemplate (table : String) : String :=
  "/-- 題名: <what is assumed about the data, never more>\n\n意味: … -/\n" ++
  "def orderIdUnique : AssumptionDef :=\n  { tables := [\"" ++ table ++ "\"]   -- the full names, written here: not a constant\n    pred := fun db => ∃ rows, db \"" ++ table ++ "\" = some rows ∧ (rows.map (·[0]?)).Nodup }"

/-- A skeleton of a contract of external processing, for the instructions. -/
def contractTemplate : String :=
  "import Flowtract.Verify\n\nnamespace MyProject\n\nopen Flowtract.GoogleSql.Core\n\n" ++
  "/-- 題名: <what is known of the processing, never more>\n\n意味: … -/\n" ++
  "def predictChurn : Contract where\n" ++
  "  callee := { fn := \"ML.PREDICT\", model := some \"my-project.ml.churn\" }\n" ++
  "  form := .rowwise [.int64] [(\"score\", .float64)]   -- called once per row: the types of the input; every column it adds, also those the SQL does not read\n" ++
  "  inputs := [\"customer_id\"]          -- the columns the contract speaks about; the table may have more\n" ++
  "  -- no `placement`: the documentation does not state the order of the output columns. The SQL names the columns it reads.\n" ++
  "  rows := { min := 1, max := some 1 }\n" ++
  "  -- no `allows`: nothing is known of the score, it may be NULL. No `fails`: every call may fail.\n\n" ++
  "/-- 題名: 生成 AI の回答は 1 つで、内容も成功も約束されない\n\n意味: … -/\n" ++
  "def answer : Contract where\n" ++
  "  callee := { fn := \"AI.GENERATE\" }\n" ++
  "  form := .scalar [.string, .string] (.struct [(\"result\", .string), (\"full_response\", .json), (\"status\", .string)])\n" ++
  "  inputs := [\"prompt\", \"connection_id\"]   -- the names of the arguments, as in AI.GENERATE(prompt => …, connection_id => …)\n\n" ++
  "/-- The constant that `contracts` in the section `[catalog]` of `flowtract.toml` names. -/\n" ++
  "def contracts : List Contract := [predictChurn, answer]\n\nend MyProject"

/-- What to know about contracts, beside `contractTemplate`. -/
def contractRules : List String :=
  ["The rule `contractSaysWhatIsKnown` (under \"Rules\") says when a contract is written, how weak it is and what to report. About the form:",
   "* What is left out is not assumed: without `same`, equal inputs may give different results; without a clause on NULL, a value may be NULL; without `fails`, a call may fail.",
   "* `form` says how the function is called. `.scalar args result`: in an expression. `.aggregate args result` and `.window args result`: over the rows of a group or a window. `.rowwise columns new`: a table function that works on each row of its table and hands the columns of the table on (ML.PREDICT, ML.GENERATE_TEXT, ML.GENERATE_EMBEDDING). `.table columns output`: a table function with one table (AI.FORECAST, APPENDS). `.tables [] output`: one without a table (ML.FORECAST, EXTERNAL_QUERY, a table function of the user). `.tables [columns1, columns2] output`: one with several (VECTOR_SEARCH: first the base table, then the query table). The result of a table function may depend on every row of every table it is given.",
   "* A table function: list every column the function returns, also those you do not use (for `.rowwise`, every column it adds to those of the table). A column that is left out can change a result although the SQL never names it, for example under PIVOT. Which columns come back can depend on the constant arguments (FLATTEN_JSON_OUTPUT or OUTPUT_SCHEMA, for example), and the contract states the types of these arguments in `consts`. Write a value that decides the columns or the number of rows in `fixed`, as the place of the argument, the name of the field (\"\" if the argument is no STRUCT) and the value: `fixed := [⟨0, \"flatten_json_output\", .bool true⟩]`. It has to be written for `flatten_json_output` of ML.GENERATE_TEXT and ML.GENERATE_EMBEDDING, for `ground_with_google_search` of ML.GENERATE_TEXT, and for `top_k` of VECTOR_SEARCH if the contract promises a number of rows. A call with another value is not covered.",
   "* `callee.fn` is the name as the SQL writes it: `SEARCH`, `AI.GENERATE`, `dataset.function` or `project.dataset.function`. A contract can be about a function of GoogleSQL Flowtract has no meaning for, a function of BigQuery the analyzer does not know, or a function of the user (SQL, JavaScript, remote; also aggregate and table functions). It is refused for a function Flowtract gives a meaning to.",
   "* Arguments with names: `inputs` holds the names of the arguments of a function in an expression, `options` those of the constant arguments of a table function (their types stand in `consts`); an argument without a name comes first, with the name \"\" in `options`. State exactly the arguments the SQL gives: a call that leaves one out or gives another is not covered. For calls with different arguments write one contract each and tell them apart by `callee.variant` (any short text). For a table function the contract is chosen by the columns handed over and by the types and the stated values of the constant arguments; two contracts that both fit a call are refused.",
   "* `flowtract assess --format json` gives under `contractTemplates` a text to begin each contract with. Fill in every place marked `‹…›` from the documentation or from its owner. The text promises nothing; that is on purpose.",
   "* `placement` (only for `.rowwise`): where the new columns stand among those of the table. The reference documentation of ML.PREDICT, ML.GENERATE_TEXT and ML.GENERATE_EMBEDDING does not state it. Leave it out, and let the SQL name the columns it reads: `SELECT *`, a set operation or anything else that could depend on the order is then refused. State it only if the owner of the pipeline has confirmed the order; it is reported as something to confirm outside.",
   "* `same`: only if the documentation says, or it follows from what it says, that the result depends on nothing but the arguments. An SQL function of the user without RAND, a function of the current time, SESSION_USER or a table inside: `same := some ⟨.run, none⟩` (equal arguments in one run give equal results). Never for functions that call a generative model (AI.*, ML.GENERATE_TEXT, …): the same prompt can give another answer, also within one statement. For a function that reads a table, a model or a remote service, only what its owner states.",
   "* Never promised without a ground in the documentation: that a value is not NULL (AI functions return NULL and a status when a row fails), a range or a format of a generated value, that a score is comparable between runs, that rows come back in an order, that the call succeeds.",
   "* VECTOR_SEARCH converts without a contract: Flowtract then assumes the two clauses named next, and nothing else. Because the call may fail, normal execution cannot be proved so, and no verification is established. One contract of yours for VECTOR_SEARCH turns this off for the whole project, and every shape of a call then needs its own. " ++
   "`Clause.rowsPaired widths 1 0` (every result row pairs a row of the query table with a row of the base table) and `Clause.atMostPerRow widths 1 k` (at most `top_k` = k result rows for a query row) have a ground in the documentation, for a search over a query table; `widths` are the numbers of columns of the base table and of the query table, `Clause.both` joins the two. With a vector index the search is approximate: that the nearest rows come back may be promised only for an exact search (`use_brute_force`, or no index). What happens to a row whose vector is NULL or of another length, and which of several rows at equal distance is returned, is not documented: promise nothing.",
   "* To be confirmed outside for a function called once per row, and reported by you: the order of the output columns; that the columns of the input are copied unchanged; the number of rows returned for one input row. The documentation of ML.PREDICT promises one row per input row; for ML.GENERATE_TEXT and ML.GENERATE_EMBEDDING `rows` is a claim of the author of the contract (a multimodal embedding can give several).",
   "* Every contract is a constant of its own, with a title that says what it promises, in a module of the specification or of a package the project shares with others (then the list names it, `[Shared.predictChurn, …]`). Everything in it but `allows` and `fails` is written out as a value: constants, `++` and `map` are not followed there. Changing it changes what every result that rests on it says.",
   "* If the final table stores an array the processing returns, a NULL element makes the statement fail: normal execution then needs a clause that excludes it (`Clause.noNullElement`), if the documentation gives a ground for one, or an SQL that removes such elements.",
   "* A procedure that a script calls and does not make itself, and a text of EXECUTE IMMEDIATE that cannot be computed from the script, need one contract for each effect: `effect := some { statement := …, reads := …, gives := … }` in a contract of the form `.tables` on a function name of your own (`project.dataset.name`). `statement` is the name of the procedure, or the whole EXECUTE IMMEDIATE statement as it is written; `gives` is `.table name` (a table that is there and of which the processing changes only the rows; the result is the whole content of this table afterwards), `.newTable name` (a table that the processing makes or replaces, whose columns are those of the result), `.result place` (an argument of CALL or a variable of INTO, counted from 0), or `.nothing`; `reads` lists the tables that decide the result, and the input of the function is these tables in this order (`inputs` names the columns that are read) and then, in a table of its own (form `.tables`, also behind a single table that is read), one column for each argument, left out if there is none. For `EXECUTE IMMEDIATE` the text that is run is the first argument, a STRING, and the values of `USING` follow. A contract with `same` names every column of the tables it reads in `inputs`, or lists it in `ignores` as `(\"table\", \"column\")` if it has no influence on the result; the report names the listed ones, to be confirmed outside. The result is a function of the state before the processing. Together these contracts must be everything the processing does. If you do not know all of it, do not write them: an effect that is missing is an effect that nobody is told about."]

/-- A skeleton of a requirement system for the target, to be filled in. -/
def template (target : String) : String :=
  "import Flowtract.Verify\nimport Flowtract.Spec\n\nnamespace MyProject\n\nopen Flowtract Flowtract.GoogleSql.Core\n\n" ++
  "/-- The columns of the final table, with their names and types, in order: what the readers of the table rely on.\n\n意味: …（読む人のための説明） -/\n" ++
  "def outputColumns : List OutputColumn :=\n  [⟨\"order_id\", .int64⟩, ⟨\"amount_cents\", .int64⟩]\n\n" ++
  "/-- 題名: <what the proposition states, never more>\n\n意味: …\n\n例: … -/\n" ++
  "def amountsPositive : ReqDef :=\n  { target := \"" ++ target ++ "\"\n    columns := outputColumns\n    post := fun _db output =>\n      ∀ row ∈ output, ∃ amount : Int, row[1]? = some (Value.int amount) ∧ 0 < amount }\n\n" ++
  "def systems : List Flowtract.Spec.System :=\n  [ { target := \"" ++ target ++ "\"\n      title := \"<the table in the words of its readers>\"\n      purpose := \"<why the table exists>\"\n      requirements :=\n        [ { id := \"R-01\"\n            title := \"<a sentence that says what has to hold>\"\n            purpose := \"<why it is needed>\"\n            conditions :=\n              [ { text := \"<what concretely must be the case>\"\n                  propositions := [ { id := \"R-01.amounts-positive\", statement := ``MyProject.amountsPositive } ]\n                  description := {\n                    scene := some {\n                      who := \"<who>\"\n                      situation := \"<in which situation>\"\n                      wants := \"<wants to do what>\" }\n                    confirm := [ { what := \"<optional: what to confirm outside>\", how := \"<how>\" } ] } },\n                { text := \"<a condition not yet formalized: it has no proposition and nothing is claimed for it>\"\n                  description := {\n                    scene := none -- <ask who, in which situation, wants what; never invent it>\n                    notFormal := \"<why it has no proposition yet>\" } } ] } ] } ]\n\nend MyProject"

/-- **The instruction text of the work on a requirement.** -/
def text (p : Assist.Package) (info : Info) : String :=
  let task := p.task
  let head :=
    ["# " ++ taskTitle task ++ " for " ++ targetWords info.target, "",
     "WORK PACKAGE; NO VERIFICATION WAS PERFORMED OR ESTABLISHED. Nothing in this directory is a requirement, a proof or a result.", "",
     "You are asked to write the requirements of one final table of a data pipeline in Lean 4, as a requirement system that Flowtract reads. Flowtract does not interpret natural language and calls no AI: what the people who own the table want is told to you by them; you write it in Lean; Flowtract checks the structure of what you wrote (`flowtract check --artifact requirement`) and, later, verifies the compiled SQL against it (`flowtract verify`, with proofs). A passing check says nothing about whether the requirement is the right one: people review that in the catalog (`flowtract docs`).", "",
     "The work package `flowtract-work-package.json` (format `" ++ packageFormat ++ "`) has the same content in machine-readable form. The command line describes itself with `flowtract describe`."] ++
    (if p.usable then [] else
      ["", "**This package is NOT complete.** Some content could not be given (listed under \"Not available or not printed\" below). Missing dependency information is not \"no dependencies\"."])
  let taskBody := section_ "Your task" (match task with
    | .formalize =>
      ["The project has no requirement system for `" ++ info.target ++ "` yet. Write one, in a module of the specification (" ++
        ", ".intercalate (info.specModules.map fun m => "`" ++ m ++ "`") ++ ") or in a module it imports, and add it to the list constant `" ++
        info.systemsConst ++ "`. One requirement system per final table.", "",
       "What the pipeline is now, as facts of the present SQL (never the requirement): `flowtract read --framework … --dialect googlesql --engine bigquery --compiled … --target " ++ info.target ++ " --format json` gives the dependency closure of the target and its external input tables; `flowtract translate … --project <the project> --target " ++ info.target ++ " --format json` gives the output columns as the present SQL derives them (names and types: the member `columns` of the item of `nodes` that is named as the target), the declared schemas of the input tables it reads, or the reason why the SQL is outside the supported range. Use them to name tables and columns exactly; what the table must contain is decided by the people who own it."]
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
    (["The essentials are here; the full account is chapter 3 of `docs/verify-guide.md` (Japanese) in the directory Flowtract was unpacked to, and in the public repository https://github.com/januaraid/flowtract at the tag of the release you run (`flowtract --version`).", "",
      "* **A statement** (`Flowtract.ReqDef`) is a Lean proposition about the input database and the content of the final table, together with the target's full name and the **output columns**: the names (letter case counts), types and order of the columns of the final table. Every statement of a system states the same list; the verification compares it with the columns the SQL gives. Decide the columns from what the readers of the table rely on, not by copying the SQL. No proposition and no condition is needed for them: a condition that only repeats them would be listed as not formalized although the verification compares them.",
      "* A row is the list of its values; a value is `none` for NULL. A row of a declared input table holds the columns that have value semantics (every type of BigQuery with a name of its own in `Flowtract.Schema`; not one written as `.other`), in the order of the declaration. Tables are lists of rows; order has no meaning, multiplicity has.",
      "* **A requirement system** (`Flowtract.Spec.System`): the target, requirements (identifier, title — a sentence that says what has to hold —, purpose), conditions (a concrete text, the formal propositions that express it, a description for people), common assumptions. A condition without a proposition is allowed: it is shown as not formalized, and nothing is claimed for it.",
      "* **An assumption** (`Flowtract.AssumptionDef`) is a property of the input data a statement needs (uniqueness of a key, for example). It declares the tables it reads. Each must be an external input of the target's dependency closure or a table of the closure that keeps its content between runs (incremental), which is then meant with its content before the run: write `Flowtract.Verify.stateSatisfies \"<table>\" <property>` (import `Flowtract.Verify.Cases`); it says nothing where the table does not exist yet. If several statements of the run read the input, name the readings instead of the table (`<table>@<reader>`; rule `nameTheReading`): write the assumption with `everyRead`, `fixedRows`, `rowsOnlyAdded` or `unchanged` (import `Flowtract.Verify.Reads`). The plain name alone is then refused (exit code 3). A reading whose description ends with a remark in brackets, `[an earlier statement of this node has written the table in the same run]` or `[in the same run, before this node: written by …]`, normally finds the rows just written, and one with `[perhaps written before in the same run, by …]` can find them: never assume that they are not there; Flowtract cannot find such a contradiction, because others write the table too and can delete rows in between. A property of any other table of the pipeline is no assumption: it is proved from the SQL. Common assumptions apply to every proposition and to normal execution; individual assumptions (`assumptions` of a proposition) to that proposition and to normal execution. An assumption that a proof established in the run uses is reported as to be confirmed outside; one that no such proof uses is reported as unused. Adding one is a change of the requirement, which its owner decides; the rule `justifyAddedPremise` (under \"Rules\") says what to report about every one you introduce.",
      "* **The moment of the run.** A statement and an assumption may name the moment at which the statement that makes the final table begins (of a view: the statement that reads it): `RunMoment.now` (microseconds since 1970-01-01 00:00:00 UTC, as in `Datum.timestamp`) and `RunMoment.today` (days since 1970-01-01 in UTC, as in `Datum.date`), for example `post := fun db output => … RunMoment.now - 7 * 86400000000 ≤ at …` or `pred := fun db => … at ≤ RunMoment.now …` (no order is dated after the run). A definition of your own that uses one of them takes `[RunMoment]` as an argument; a lemma of a proof about any requirement or assumption takes the moment as `{_ : RunMoment}`: `(h : ∀ {_ : RunMoment} db t, … → s.post db t)`. The moment of another statement of the run is `RunMoment.nowOf \"<statement>\"` and `RunMoment.todayOf \"<statement>\"`; the names are those in the list `clocks` of the generated model, and another name ends the verification with 3. It is needed where a statement upstream writes its moment into a table and compares it with what was there: a dbt snapshot with the strategy `check` and no `updated_at` makes the identifier of a record from the moment of its staging statement, so that every record from before the run has to be older than that moment: `def plansAreOlder := recordsBefore \"my-project.mart.plans\" (time := 3)`, with the number of the column of the time (the first column is 0; import `Flowtract.Verify.Records`). Such a snapshot needs two more premises, that its rows are a history (the identifiers are made from key and time and do not repeat, one open record per key) and that MD5 does not collide on the texts that occur: docs/verify-guide.md, section 3.3, writes them out. That the statements begin in their order, from 2000 to 2099, is a premise of every goal already (`MomentsFit`) and is never written as an assumption. An assumption that names a moment may also restrict it, and the report says so and lists the statements it names.",
      "* **Normal execution** (the pipeline runs without a run-time error on every admissible input) is a requirement Flowtract adds by itself; do not write it.",
      "* **Do not put the conclusion into the premises**, and do not write only properties that an empty table satisfies: say also that the rows that should be there are there.",
      "* **What a run-time error can be met on.** The formal model assumes no order between a condition and the expressions beside it. An expression can fail on a row that WHERE drops, and an expression over columns of both sides of a JOIN on a pair of rows that the ON condition rejects. An assumption that excludes an overflow has to bound the values on all rows, and on all pairs, of the input.",
      "* The systems and the evidence are read as written literals (no `map`, no `++` in the lists); texts for people may be literals, shared constants or computed: they never change a verdict.",
      "* Every statement and assumption gets a documentation comment whose first paragraph is `題名: …` (a human title, never stronger than the proposition), followed by `意味:` and `例:` where they help.", "",
      "A skeleton (names, columns and texts are placeholders to replace):", ""] ++
     fenced "lean" (template info.target) ++
     ["", "An assumption, if one is needed (the row positions are those of the declared columns with value semantics). It is named in `assumptions := [``MyProject.orderIdUnique]` of a proposition, or in `commonAssumptions := […]` of the system:", ""] ++
     fenced "lean" (assumptionTemplate "<project>.<dataset>.<table>") ++
     ["", "**Written out where it is read.** The table names in `tables` and `target`, the output columns, the list of systems, the list `schemas` names and the evidence are read as written, without computing anything: write the texts, lists and structures themselves in these places (a constant for the output columns, as in the skeleton, is followed; a constant for a table name inside `tables` or after `stateSatisfies` is not)."])
  let words := section_ "Words for the readings"
    (["The people who review the requirement read a Japanese sentence that Flowtract makes from each proposition. The words for your definitions and variables come from you; without them the reading shows the Lean names. The forms, one example each:", ""] ++
      fenced "lean" wordsTemplate ++ ["", "(`isPaid` and `customer360` stand for definitions of your own.)", ""] ++ wordsRules)
  let scenes := section_ "Usage scenes (a required step)"
    ["Every condition gets a usage scene in its `description`: who (`who`), in which situation (`situation`), wants to do what (`wants`), in the words of the business, without internal implementation. It lets a person compare the formal proposition with the business intent. Do not invent a scene: if you do not know it, ask the people who own the requirement; if nobody can be asked, leave `scene` empty and tell the user which conditions have none. A missing scene never prevents a verification; `flowtract docs` lists it in `quality.json` (issue `no-scene`)."]
  let schemas := section_ "Declared schemas of the external input tables"
    ["The schema of every external input table the target reads is declared in Lean (`Flowtract.Schema.Table`, a list constant that `schemas` in the section `[catalog]` of `flowtract.toml` names). Do not transcribe it by hand: obtain the table metadata (for BigQuery, the JSON of `bq show --format=json <table>`, with the permission of the people who own the environment) and convert it with " ++ Setup.importSchema ++ ". Keep no environment-specific identifiers or data in the project beyond what the declaration needs, and delete the temporary metadata. A column declared REQUIRED holds no NULL in every goal; constraints BigQuery does not enforce (PRIMARY KEY) are never premises."]
  let contracts := section_ "Contracts of external processing (only if the SQL calls some)"
    (contractRules ++ ["", "The form (names are placeholders):", ""] ++ fenced "lean" contractTemplate)
  let rules := section_ "Rules" (p.directives.map fun d => "* " ++ d.text ++ " (`" ++ tag d ++ "`)")
  let check := section_ "How to check your work"
    ["1. `" ++ info.checkCommand ++ "` — the structural check (identifiers, one system per target, statements defined for the target, assumptions defined, output columns stated alike). Exit code 0 means no problem was found in the specification; it is not a verification, and it does not look at the module with the words for the readings. Correct what it reports (`flowtract instruct --task repair --artifact requirement …` gives the problems back with this package).",
     "2. `lake build` in the project (`check` compiles elsewhere, and `docs` reads what `lake build` made), then `flowtract docs --requirements <the project> --out <a directory outside the project>` — the catalog for people, and `quality.json` / `quality.txt`, the quality check of the readings: work through the classes `missing` and `metadata` for this target (titles, words for definitions, names of variables, usage scenes). It is not a verification. `flowtract docs-site --catalogs <the directory that holds it> --out <another directory>` makes the page `flowtract-catalog.html` for the people who review.",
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
  let ls := withContents (head, [])
    ([], [taskBody] ++ (if problems.isEmpty then [] else [problems]) ++ [current, others, howToWrite, scenes, words, schemas, contracts, rules, check, notJudged,
      unavailable, identity])
    ([], [statements, library])
  String.join (ls.map (· ++ "\n"))

end Verifier.Authoring
