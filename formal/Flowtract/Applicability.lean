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
  deriving DecidableEq, Repr

def Step.all : List Step :=
  [.lookAtProject, .workOutside, .dependencies, .compileDataform, .compileDbt, .compileDbtStates, .firstRun,
    .metadata, .secondRun, .report, .summary]

/-- 題名: 手順の一覧には、どの手順も載っている -/
theorem Step.mem_all (s : Step) : s ∈ Step.all := by cases s <;> decide

def Step.text : Step → String
  | .lookAtProject => "Find the framework. Dataform: workflow_settings.yaml or dataform.json. dbt: dbt_project.yml. Flowtract does not guess it."
  | .workOutside => "Make a directory <dir> OUTSIDE the repository and copy the project into it, without .git, node_modules, dbt_packages, target and files that hold credentials (.df-credentials.json, profiles.yml). Everything below runs in the copy and writes below <dir> only, so the user's project stays as it is. The files name tables and hold SQL: remove <dir> once the diagnosis is finished, not while metadata is still awaited."
  | .dependencies => "In the copy, install what the project needs to compile; this fetches packages. Dataform with dataformCoreVersion in workflow_settings.yaml: nothing (dataform install refuses, and dataform compile refuses a project with package.json, package-lock.json or node_modules). Dataform with package.json: npm ci, or dataform install. dbt: dbt deps, if the project names packages."
  | .compileDataform => "Dataform: in the copy, dataform compile --json > <dir>/compiled.json, with the --vars the project is deployed with. In PowerShell: cmd /c \"dataform compile --json > <dir>\\compiled.json\" (PowerShell's own > can write UTF-16, which is refused). It does not connect to the warehouse. With dataformCoreVersion in workflow_settings.yaml it has npm install that version of @dataform/core first, from the npm registry."
  | .compileDbt => "dbt: in the copy, with the environment variable DBT_SEND_ANONYMOUS_USAGE_STATS=False (otherwise dbt sends usage statistics and may write a file beside profiles.yml), dbt compile (it connects to the warehouse; no selection, no --empty; if profiles.yml lies in the user's project, name its directory with --profiles-dir and do not copy it), then copy the directory target to <dir>/creation. Macros such as run_query, statement and dbt_utils.get_column_values run queries that read rows of tables while dbt compiles: look for them in the models, the macros and the packages first, and ask the user about them by name."
  | .compileDbtStates => "dbt with incremental models (materialized incremental): instead of the one result, three are needed, compiled with the same options: of the creation (the incremental tables do not exist), of an update (they exist) and of a full refresh. Never drop a table or run the pipeline to get them. With the user's consent, add to the copy, in a directory of macro-paths, a file ft_state.sql with this one line: {% macro is_incremental() %}{{ return(execute and model.config.materialized == 'incremental' and not should_full_refresh() and env_var('FT_STATE') == 'exists') }}{% endmacro %} Then compile three times and copy the directory target after each: with FT_STATE=absent to <dir>/creation, with FT_STATE=exists to <dir>/incremental, with FT_STATE=exists and --full-refresh to <dir>/full-refresh. Give them as --compiled, --compiled-incremental and --compiled-full-refresh. The answer then names the added macro in the warning macro_may_replace_builtin, as it should. A model that finds out in another way whether its table exists (dbt.is_incremental, adapter.get_relation, load_relation) still follows the warehouse: search for these and report them. Without the three results, give the first one only: the incremental models cannot be determined, the rest is diagnosed."
  | .firstRun => "Run flowtract assess without metadata. It needs no Lean project, no requirement and no connection, and lists the external input tables whose columns it has to know."
  | .metadata => "Get the columns of those tables, and only these, as one JSON file. The diagnosis prints a query for INFORMATION_SCHEMA.COLUMNS (metadataQuery in the JSON form); bq show --format=json <project>:<dataset>.<table> works too, several outputs as one JSON array, and is the form to take at once for a table with a STRING inside a STRUCT: the query does not say the collation of such a STRING, and flowtract import-bq-schema, which makes the Lean declarations from the same file later, asks for it. Never write a schema from memory or by guessing from the SQL."
  | .secondRun => "Run the same command with --metadata <file>, once as text and once with --format json. Repeat the two steps while a table is still listed as missing."
  | .report => "Report: how many final tables are within the range, outside it and undetermined; for each obstacle the feature and the tables; what information is missing. Say that \"within the range\" means the SQL can be converted, not that anything is proved. Which table matters most is the user's decision."
  | .summary => "If something is to leave the organisation, make it with --summary counts (the numbers of step 10 and the features) or --summary presence (the features without any number): fixed words, no name and no SQL. An error message is no summary: it can name tables and files, also with --summary. The user reads what is to leave and decides."

/-- 意味: 手順を、番号を付けた行にしたもの。 -/
def stepLines : List String := Step.all.zipIdx.map fun (s, k) => toString (k + 1) ++ ". " ++ s.text

end Flowtract.Applicability
