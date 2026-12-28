/-!
# Flowtract.Applicability — finding out whether Flowtract fits an existing project

What an external AI, or a person, does from an installed `flowtract` to a diagnosis that can be
reported, and what the wish to try Flowtract does not permit. Both are written here once:
`flowtract --help`, `flowtract assess --help` and `flowtract describe` print these texts. The
Agent Skill (skills/flowtract/SKILL.md), which is read before anything is installed, repeats them
in the same words; that it does is not checked by Lean.
-/

namespace Flowtract.Applicability

/-- A thing that needs the word of the user each time. The rules are rules for whoever runs the
commands: Flowtract itself does none of these things, and cannot see whether another program does.

意味: 適用できるか調べてほしいという依頼だけでは許されたことにならない行為。 -/
inductive Permission where
  | changeProject
  | writeInProject
  | runPipeline
  | connect
  | readRows
  | credentials
  | sendOut
  | changeSystem
  deriving DecidableEq, Repr

def Permission.all : List Permission :=
  [.changeProject, .writeInProject, .runPipeline, .connect, .readRows, .credentials, .sendOut, .changeSystem]

/-- 題名: 許しの要る行為の一覧には、どの行為も載っている -/
theorem Permission.mem_all (p : Permission) : p ∈ Permission.all := by cases p <;> decide

def Permission.text : Permission → String
  | .changeProject => "Change the code, the settings or the dependencies of the project. A diagnosis needs no change."
  | .writeInProject => "Install dependencies or write generated files inside the user's own project (npm ci, dataform install, dbt deps, or a compile there: node_modules, dbt_packages, target, logs). Work in the copy instead."
  | .runPipeline => "Run the pipeline (dataform run, dbt run, dbt build, dbt test, …) or any statement that writes."
  | .connect => "Connect to the warehouse with the user's account: dbt compile does, and so does asking for metadata, which can cost money."
  | .readRows => "Read rows of real tables. Names, types and modes of columns are enough. A dbt macro that queries a table while dbt compiles reads rows too."
  | .credentials => "Create, copy, show or ask for credentials, or sign in for the user. Use only the sign-in that is already set up, once the user has agreed."
  | .sendOut => "Send SQL, names, schemas, compiled artifacts, a diagnosis or its summary to a person, a service or an issue tracker."
  | .changeSystem => "Use administrator rights or change settings of the system."

/-- 意味: 許しの要る行為の一覧の前に置く文。 -/
def permissionHeading : String :=
  "Ask the user before each of these; the wish to try Flowtract does not permit them:"

/-- The steps, in order.

意味: 導入を終えてから、診断の結果を報告するまでの手順。 -/
inductive Step where
  | lookAtProject
  | workOutside
  | dependencies
  | compileDataform
  | compileDbt
  | compileDbtStates
  | firstRun
  | metadata
  | secondRun
  | report
  | summary
  | again
  deriving DecidableEq, Repr

def Step.all : List Step :=
  [.lookAtProject, .workOutside, .dependencies, .compileDataform, .compileDbt, .compileDbtStates, .firstRun,
    .metadata, .secondRun, .report, .summary, .again]

/-- 題名: 手順の一覧には、どの手順も載っている -/
theorem Step.mem_all (s : Step) : s ∈ Step.all := by cases s <;> decide

def Step.text : Step → String
  | .lookAtProject => "Find the framework. Dataform: workflow_settings.yaml or dataform.json. dbt: dbt_project.yml. Flowtract does not guess it. If the repository holds several projects, ask the user which one."
  | .workOutside => "Make a directory <dir> OUTSIDE the repository and copy the project (the directory that holds the file of step 1; if it uses a local package beside it, that one too, to the same relative place) to <dir>/project, without .git, node_modules, dbt_packages, target and files that hold credentials (.df-credentials.json, profiles.yml). Everything below runs in the copy and writes below <dir> only, so the user's project stays as it is. The files name tables and hold SQL; step 12 says how long they are needed."
  | .dependencies => "In the copy, install what the project needs to compile; this fetches packages. Dataform with dataformCoreVersion in workflow_settings.yaml: nothing (dataform install refuses, and dataform compile refuses a project with package.json, package-lock.json or node_modules). Dataform with package.json: npm ci, or dataform install. dbt: dbt deps, if the project names packages. If the command dataform is not there, npx --yes @dataform/cli@<version> takes its place, with the version of dataformCoreVersion or of @dataform/core in package.json; it needs Node.js. For dbt use the environment in which the project is compiled otherwise; if you find none, ask the user."
  | .compileDataform => "Dataform: in the copy, dataform compile --json > <dir>/compiled.json, with the options the project is deployed with (--vars=<name>=<value>,<name>=<value>, --default-database, --schema-suffix and the like). They are not in the project's settings when a release configuration or a CI job sets them: ask the user, and write down the command. In PowerShell: cmd /c \"dataform compile --json > <dir>\\compiled.json\" (PowerShell's own > can write UTF-16, which is refused). It does not connect to the warehouse. With dataformCoreVersion in workflow_settings.yaml it has npm install that version of @dataform/core first, from the npm registry. If it reports errors, show them to the user: the diagnosis refuses such a file."
  | .compileDbt => "dbt: in the copy, with the environment variable DBT_SEND_ANONYMOUS_USAGE_STATS=False (otherwise dbt sends usage statistics and may write a file beside profiles.yml), dbt compile (it connects to the warehouse; with the --target and --vars the project is deployed with, no selection, no --empty; if profiles.yml lies in the user's project, name its directory with --profiles-dir and do not copy it), then copy the directory target to <dir>/creation. Macros such as run_query, statement and dbt_utils.get_column_values run queries that read rows of tables while dbt compiles: look for them in the models, the macros and the packages first, and ask the user about them by name."
  | .compileDbtStates => "dbt with incremental models (materialized incremental): instead of the one result, three are needed, compiled with the same options: of the creation (the incremental tables do not exist), of an update (they exist) and of a full refresh. Never drop a table or run the pipeline to get them. With the user's consent, add to the copy, in a directory of macro-paths, a file ft_state.sql with this one line: {% macro is_incremental() %}{{ return(execute and model.config.materialized == 'incremental' and not should_full_refresh() and env_var('FT_STATE') == 'exists') }}{% endmacro %} Then compile three times and copy the directory target after each: with FT_STATE=absent to <dir>/creation, with FT_STATE=exists to <dir>/incremental, with FT_STATE=exists and --full-refresh to <dir>/full-refresh. Give them as --compiled, --compiled-incremental and --compiled-full-refresh. The answer then names the added macro in the warning macro_may_replace_builtin, as it should. A model that finds out in another way whether its table exists (dbt.is_incremental, adapter.get_relation, load_relation) still follows the warehouse: search for these and report them. Without the three results, give the first one only: the incremental models cannot be determined, the rest is diagnosed."
  | .firstRun => "Run flowtract assess without metadata and write the output to <dir>/diagnosis.txt. It needs no Lean project, no requirement and no connection, and lists the external input tables whose columns it has to know."
  | .metadata => "Get the columns of the tables that WHAT TO DO NEXT lists, and only of these, as one JSON file, <dir>/metadata.json. It has up to two lists, each with a query for INFORMATION_SCHEMA: external input tables, which the conversion needs, and tables of the project whose columns its SQL does not show, which let the diagnosis look behind them if they exist (metadataQuery in the JSON form is the query for both). bq show --format=json <project>:<dataset>.<table> works too. Put several results together as ONE flat JSON array: the rows, or the outputs of bq show, one after the other; no array inside the array, and not one object per line (with jq: jq -s 'flatten' a.json b.json). flowtract import-bq-schema later makes the Lean declarations from the same file. Never write a schema from memory or by guessing from the SQL."
  | .secondRun => "Run the same command with --metadata <dir>/metadata.json, once as text (<dir>/diagnosis.txt) and once with --format json (<dir>/diagnosis.json). Look at the part Metadata that was not used. Repeat the two steps while a table is still listed as missing. If the SQL reads a table the project does not declare, there is no query for it before it is declared: with the user's consent declare it in the copy only (Dataform: a file with config { type: \"declaration\", database: \"…\", schema: \"…\", name: \"…\" }; dbt: a source), compile again and go on from step 7; report that the project lacks the declaration."
  | .report => "Report: how many final tables IN SHORT counts in each class; for each obstacle the feature, the tables, and the cause as DETAILS states it (a defect of the project, information the user gives, an external contract, a feature this version does not support); what information is missing. Say that \"within the range\" means the SQL can be converted, not that anything is proved. The diagnosis ends here also for a table that needs an external contract: name the function or the model, and leave the contract to the user's decision to go on. Which table matters most is the user's decision."
  | .summary => "If something is to leave the organisation, make it with --summary counts (the numbers of step 10 and the features) or --summary presence (the features without any number): fixed words, no name and no SQL. An error message is no summary: it can name tables and files, also with --summary. The user reads what is to leave and decides."
  | .again => "To be able to diagnose again, keep <dir>, with the commands and the output of flowtract --version, for as long as the user agrees; after that, remove it. With another version of Flowtract, more metadata or a contract (--project), run the command of step 9 on the same files. After a change of the project, copy and compile again with the same options, and get the metadata of the input tables that changed. Write the new diagnosis beside the old one and compare the classes table by table (in the JSON form: name, final and classes under tables). Do one change at a time, or you cannot say which one moved a table. A table that was undetermined and is now outside the range did not get worse: more is known about it."

/-- 意味: 手順を、番号を付けた行にしたもの。 -/
def stepLines : List String := Step.all.zipIdx.map fun (s, k) => toString (k + 1) ++ ". " ++ s.text

end Flowtract.Applicability
