import Flowtract.Applicability
import Flowtract.Assist
import Flowtract.Translate.Document
import Flowtract.GoogleSql.Tree.Sem
import Flowtract.GoogleSql.Tree.Table
import Flowtract.GoogleSql.Tree.Support
import Flowtract.GoogleSql.Tree.Forms
import Flowtract.Translate.Phases
import Flowtract.GoogleSql.PlainWords

/-!
# Flowtract.SelfDescription — what `flowtract describe` prints

`describe` tells a person or an external AI how to use the command line and how the work with
Flowtract goes, before anything else is run: the operations with their options, the exit codes
with their classes, the default resource limits and the notes (`Flowtract.Cli.describe`), and
the description of the work (`Flowtract.Assist.workDescription`: every task with its products and
its rules, the steps of the work, what Flowtract does not judge). It reads nothing, writes
nothing and fetches nothing; the document is a function of the tool alone.

Both forms are renderings of these two values, defined here and run as they are (the executable
`flowtract-translate`, mode `--describe`). That the description lists every operation with exactly
the options the parser accepts is `Cli.describe_complete`; that it gives every task the rules of
its work package is `Assist.workDescription_task`.
-/

namespace Flowtract.SelfDescription

open Flowtract Flowtract.Adapter Flowtract.Cli Flowtract.Assist Flowtract.Translate

/-- The format of the document `describe --format json` prints. -/
def format : String := "flowtract-describe-output/1"

/-- The word of an exit class in the document. -/
def exitClassWord : ExitClass → String
  | .success => "success"
  | .notEstablished => "notEstablished"
  | .usage => "usage"
  | .unusableInput => "unusableInput"
  | .unsupported => "unsupported"
  | .failure => "failure"

/-- What an exit class means, in one sentence. -/
def exitClassText : ExitClass → String
  | .success => "Delivered. For verify: the verification is established (at least one formal proposition, all proved, normal execution included). For check: no problem was found. For the other operations: the answer was delivered; it is not a verification."
  | .notEstablished => "verify: a proposition is not proved or has a confirmed counterexample, or there is nothing to verify; check: a product has a problem."
  | .usage => "Wrong use of the command line; nothing was run."
  | .unusableInput => "An input cannot be used (missing, inconsistent, not of this run). This is not a statement that a requirement fails."
  | .unsupported => "Something is outside the supported range (a feature, an SQL construct, a version or a combination). This is neither a failed proof nor a counterexample."
  | .failure => "A failure of Flowtract's own processing, a resource limit or an interruption, or a technical anomaly of the check results. Nothing is established."

def taskWord : Task → String
  | .formalize => "formalize"
  | .amend => "amend"
  | .prove => "prove"
  | .repair => "repair"

def productWord : ProductKind → String
  | .requirement => "requirement"
  | .proof => "proof"

/-- The last component of the printed name of a constructor (`Flowtract.Assist.Directive.writeLean`
gives `writeLean`). -/
def tag {α : Type} [Repr α] (x : α) : String :=
  ((reprStr x).splitOn ".").getLast!

/-- One line for a usage error of `describe`. -/
def usageMessage : Cli.UsageError → String
  | .unknownOperation w => "unknown operation: " ++ w
  | .unknownOption n => "unknown option: --" ++ n
  | .notApplicable o => "option --" ++ o.name ++ " cannot be used with describe (it takes only --format human|json)"
  | .duplicateOption o => "option --" ++ o.name ++ " is given more than once"
  | .missingOption o => "required option --" ++ o.name ++ " is missing"
  | .invalidValue o v => "option --" ++ o.name ++ " has a value that is not accepted: " ++ v
  | .incompleteSelection => "the options do not name one pipeline completely"

/-- The aids of the command line that are no operation of the specification: they judge nothing
about a pipeline or a project (`flowtract_cli::import_bq_schema`, `build_record`, `--version`). -/
def aids : List (String × String) :=
  [("flowtract --help", "The operations in one line each and the way from an installation to a diagnosis; flowtract <operation> --help: the options of one operation, and for assess every step and input."),
   ("flowtract --version", "Where this executable comes from (release tag, commit) and how a Lean project requires the formal package of this release. Provenance, not identification."),
   ("flowtract import-bq-schema <Constant>", "Converts table metadata on the standard input into the Lean declaration of a declared schema on the standard output. The metadata is the whole table resource, the JSON of `bq show --format=json <project>:<dataset>.<table>` (or an array of several), or the rows of INFORMATION_SCHEMA.COLUMNS as a JSON array, the forms flowtract assess --metadata reads (a table whose rows leave the collation of a STRING open is refused; rows without table_type do not say whether it is a table, a view or an external table: confirm it, the output says for which); the column list of `bq show --schema` is refused, because it names neither the table nor its kind. The table is named as the resource names it; column descriptions are not carried over. The output is a whole Lean module that declares `<Constant>`: with `<Module>.inputs` it can replace the file `<Module>/Inputs.lean` that `flowtract init` wrote. Connects to nothing; obtaining the metadata is done outside Flowtract, with the permission of the people who own the environment."),
   ("flowtract build-record", "What this executable was built from and for (the analyzer module, the machine code compiled from it, the target).")]

/-- **The combinations of options this version does not build** (end 4), with the reason; none for
a combination it builds. The verifier refuses with this judgement (`plan` in Verifier/Main.lean),
and `builtForms` says the same in words for `describe`; the checks below this definition run one
invocation of each line of `builtForms` through it, so that the two cannot drift apart unnoticed.

意味: この版が作っていないオプションの組み合わせ（終了コード 4）と、その理由。作っている組み合わせでは無い。 -/
def formGap (inv : Cli.Invocation) : Option String :=
  if (inv.get .requirements).isSome then
    some "the option --requirements (a specification outside the project) is not implemented; the requirement systems are read from the project"
  else match inv.operation with
  | .instruct =>
    match Cli.taskOf inv.options with
    | some .prove =>
      if (inv.get .project).isNone || (inv.get .compiled).isNone then
        some "this version gives the work package of proving for a pipeline of a project only (--project, --compiled, --target and the three axes)"
      else none
    | some .formalize | some .amend =>
      if (inv.get .project).isNone then
        some "this version gives the work package of a requirement for a Lean project only (--project and --target); a project is prepared with flowtract init"
      else none
    | some .repair =>
      if Cli.artifactOf inv.options == some .proof then
        some "this version repairs a requirement only (--artifact requirement); for proofs, `flowtract check --artifact proof` lists the problems and `flowtract instruct --task prove` gives the goals again"
      else if (inv.get .project).isNone then
        some "this version repairs a requirement of a Lean project only (--project)"
      else none
    | none => some "no task"
  | _ => none

/-- The forms of the operations that this version builds, where `operations` lists more options than
one form takes: the other combinations end with 4 (not supported in this version, `formGap`) or 2
(wrong use). -/
def builtForms : List String :=
  ["instruct --task prove: with a pipeline (--project, --compiled [--compiled-incremental, --compiled-full-refresh], --target, --framework, --dialect, --engine).",
   "instruct --task formalize | amend: with --project and --target, without a pipeline (--compiled and the three axes are wrong use there: 2; to learn what an existing pipeline does, read its source and compiled artifacts yourself, or use flowtract read and flowtract translate: these are facts about the SQL, not the requirement).",
   "instruct --task repair --artifact requirement: with --project [--target]; --artifact proof: 4 (flowtract check --artifact proof lists the problems, flowtract instruct --task prove gives the goals again).",
   "check --artifact requirement: --project [--target]; check --artifact proof and verify: with a pipeline, as instruct --task prove.",
   "--requirements (a specification outside the project): 4 in check, instruct and verify.",
   "assess: --compiled and the three axes; [--target] for one table with its dependency closure, the whole project otherwise; [--metadata <file>] and [--project] for the schemas of the external input tables; [--summary counts|presence]. Needs no requirement and no proof.",
   "init: --out [--name]; upgrade: --project [--apply yes].",
   "setup: [--plan yes] [--archive <file>] [--time-limit <seconds>]. Run it once after unpacking Flowtract, on a computer without the Lean toolchain; of the other commands only docs-site, build-record, --help and --version work before it."]

/-- The functions and operators the reader accepts, in the words of SQL: the names of the
tables the conversion uses (`GoogleSql.Tree.lazyNames`, `GoogleSql.Tree.tableNames`), without those the reader adds (`GoogleSql.Tree.sqlNames`).

意味: 対応している関数と演算子。解析器の答えを読むのに使う表そのものから作る。 -/
def supportedFunctions : List String :=
  ((GoogleSql.Tree.lazyNames ++ GoogleSql.Tree.sqlNames).map GoogleSql.functionWord).eraseDups

/-- 意味: 解析器が答える名前 `name` の関数に、変換が使う意味があること。引数をすべては評価しない関数の規則、行ごとの関数の表
（日付の部分ごと）、集約関数の表、窓関数の表、呼び出すたびに新しい値を返す関数の表のどれかで引けること。 -/
def HasMeaning (name : String) : Prop :=
  name ∈ GoogleSql.Tree.lazyNames ∨ (∃ parts, (GoogleSql.Tree.opOf name parts).isSome) ∨
    GoogleSql.Tree.isAgg name = true ∨ GoogleSql.Tree.isPos name = true ∨ (GoogleSql.Tree.freshOf name).isSome = true

/-- 題名: 対応している関数の一覧のもとになる名前は、変換が意味を引ける名前と、過不足なく同じである

**The list of functions is the tables of the conversion**: `supportedFunctions` writes these names in the words of SQL.

変数:
* `name` — 解析器が答える関数の名前。例: `GoogleSQL:safe_divide` -/
theorem meantName_iff (name : String) :
    name ∈ GoogleSql.Tree.lazyNames ++ GoogleSql.Tree.tableNames ↔ HasMeaning name := by
  have hop : (∃ parts, (GoogleSql.Tree.opOf name parts).isSome = true) ↔ name ∈ GoogleSql.Tree.ops.map (·.1.1) := by
    simp only [GoogleSql.Tree.opOf, GoogleSql.Tree.lookup_mem, List.mem_map]
    exact ⟨fun ⟨_, x, hx, e⟩ => ⟨x, hx, by rw [e]⟩, fun ⟨x, hx, e⟩ => ⟨x.1.2, x, hx, by rw [← e]⟩⟩
  unfold HasMeaning GoogleSql.Tree.tableNames
  rw [hop, List.mem_append, List.mem_eraseDups, List.mem_append, List.mem_append, List.mem_append,
    GoogleSql.Tree.isAgg, GoogleSql.Tree.isPos, GoogleSql.Tree.freshOf, GoogleSql.Tree.lookup_mem, GoogleSql.Tree.lookup_mem, GoogleSql.Tree.lookup_mem, or_assoc, or_assoc]

/-- 意味: 変換が読む種類のノードの名前。解析器の答えを読む規則の表（式と走査）そのものから取り出す。 -/
def readNodes : List String :=
  let env : GoogleSql.Tree.Env := { call := fun _ _ _ => [], type := fun _ => true, outside := fun _ _ => false, spelling := {}, varies := none }
  let (e, s) := GoogleSql.Tree.rules env 0
  (GoogleSql.Tree.exprArms env e s).map (·.name) ++ (GoogleSql.Tree.scanArms env e s).map (·.name)

/-- 意味: 問い合わせの部分の、SQL での呼び方（SQL の言葉のあるノードについて）。`read` が真なら変換が読む種類、偽なら規則の無い種類。 -/
def queryParts (read : Bool) : List String :=
  let words (p : String → Bool) := ((GoogleSql.plainWords.filter fun w => "resolved_".toList.isPrefixOf w.1.toList && p w.1).map (·.2)).eraseDups
  let yes := words readNodes.contains
  -- the calls of aggregates and window functions are read inside their scans and have no rule of their own
  if read then yes else (words fun n => !readNodes.contains n && !"_function_call_node".toList.isSuffixOf n.toList).filter (!yes.contains ·)

/-- 意味: パイプラインの形の例。名前と、対象のノード、閉包のノード。 -/
def nodeForms : List (String × String × List RawNode) :=
  let n (name : String) (k : Dependency.NodeKind) (inc : Option RawIncremental := none) : RawNode := { name, kind := k, aliases := [], declaredDeps := [], compiledSql := some "", incremental := inc }
  let step : RawIncremental := { query := some "", strategy := none, uniqueKey := .absent, update := .append, fullRefresh := .allowed }
  [("tables", "t", [n "t" .table]), ("a table over logical views and tables", "t", [n "v" .view, n "u" .table, n "t" .table]),
   ("a logical view over input tables and other logical views as the target", "v", [n "w" .view, n "v" .view]),
   ("a logical view as the target with a table of the project upstream", "v", [n "t" .table, n "v" .view]),
   ("an incremental table, as the target or upstream", "t", [n "t" .incremental (some step)]),
   ("a materialized view", "m", [n "m" .materializedView]),
   ("an operation of Dataform (statements of its own that write its tables), as the target if it declares its output, or upstream", "o", [n "o" .operation])]

/-- 意味: パイプラインの形のうち、ノードの種類を調べる 2 つの判定（`supportedNodeKind` と `checkKinds`）が通すもの（`yes` が真）、または断るもの。 -/
def nodeWords (yes : Bool) : List String :=
  (nodeForms.filter fun (_, _, ns) => (ns.all (supportedNodeKind ·.kind) && (checkKinds ns matches .ok _)) == yes).map (·.1)

/-- What SQL this version can translate and verify, for a reader who has not run it yet. What is
listed is computed from what the reader and the conversion do: the kinds of nodes of a query
(`readNodes`), the forms of them (`GoogleSql.Tree.forms`, by converting an example of each), the constants
(`GoogleSql.Tree.isWritten`), the kinds of tables (`nodeWords`), the types (`GoogleSql.Core.plainTypes`) and
the functions; the types of the arguments are in the table of the signatures
(`GoogleSql.Tree.supportTable`, member `functions` of the document). By hand is only which forms are named;
the refusal of `flowtract translate` decides. -/
def supportedSql : List String :=
  let list := "; ".intercalate
  -- a sentence about a list that can be empty
  let also (head sep : String) (l : List String) : String := if l.isEmpty then "" else " " ++ head ++ sep.intercalate l ++ "."
  ["Tables and views: " ++ list (nodeWords true) ++ "." ++ also "Refused: " "; " (nodeWords false),
   "Parts of a query that are read: " ++ list (queryParts true) ++ "." ++ also "Refused in every form: " "; " (queryParts false),
   "Of the parts that are read, these forms are converted: " ++ list (GoogleSql.Tree.formWords true) ++ ".",
   "Of the parts that are read, these forms are REFUSED: " ++ list (GoogleSql.Tree.formWords false) ++ ". The two lists name the forms that matter most, not every one; flowtract translate names the form it refuses and the reason.",
   "Constants written as, for example, " ++ ", ".intercalate (GoogleSql.Tree.constantWords true) ++ "." ++ also "Refused: constants written as " ", " (GoogleSql.Tree.constantWords false),
   "Values of type " ++ ", ".intercalate (GoogleSql.Core.plainTypes.map GoogleSql.Core.SqlType.text) ++ ", and ARRAY and STRUCT of these, NULL included. A table may have columns of other types as long as the query does not read them.",
   "Functions and operators: " ++ ", ".intercalate (supportedFunctions ++ GoogleSql.Tree.untabledWords) ++ ", and GROUPING beside GROUP BY. Under their other names too: " ++ ", ".intercalate GoogleSql.Tree.aliasWords ++ ". For which types of arguments, and in which use (with SAFE., with DISTINCT, as a window function and over which rows): the member functions of the JSON form of this description and of a work package.",
   "Any other function, a machine learning or AI function (ML.PREDICT, ML.GENERATE_EMBEDDING, ML.GENERATE_TEXT, …) and a function of the user can be used after the project declares a contract for it in Lean ([catalog] contracts in flowtract.toml): its types and what may be relied on. Nothing that the contract does not say is available to a proof, and that the real function keeps the contract has to be confirmed outside Flowtract.",
   "To find out for a project or a target before anything is formalized: flowtract assess (it lists what is used, every obstacle it can find and the information that is missing). For one target: flowtract translate (it converts, and proves nothing), before a requirement is proved. What it refuses is reported to the people who own the pipeline; the SQL is not rewritten only to get past it."]

-- No function is described by an internal name.
#guard supportedFunctions.all fun w => !w.contains '$' && !w.contains ':'

/-- Whether a command line is built (`formGap` gives none); false for a command line that is wrong use. -/
def built (op : String) (opts : List (String × String)) : Bool :=
  match Cli.parse ⟨op, opts⟩ with
  | .ok inv => (formGap inv).isNone
  | .error _ => false

/-- Whether a command line is accepted and not built; false for a command line that is wrong use. -/
def notBuilt (op : String) (opts : List (String × String)) : Bool :=
  match Cli.parse ⟨op, opts⟩ with
  | .ok inv => (formGap inv).isSome
  | .error _ => false

/-- Whether a command line is wrong use. -/
def refused (op : String) (opts : List (String × String)) : Bool :=
  match Cli.parse ⟨op, opts⟩ with
  | .ok _ => false
  | .error _ => true

-- One invocation per line of `builtForms`, judged by `formGap` (run when this module is built).
private def pipe : List (String × String) :=
  [("project", "p"), ("compiled", "c.json"), ("target", "a.b.c"), ("framework", "dataform"), ("dialect", "googlesql"), ("engine", "bigquery")]
#guard built "assess" (pipe.filter fun o => o.1 != "project" && o.1 != "target")
#guard built "assess" (pipe ++ [("metadata", "m.json"), ("summary", "presence")])
#guard built "instruct" ([("task", "prove")] ++ pipe)
#guard built "instruct" [("task", "formalize"), ("project", "p"), ("target", "a.b.c")]
#guard built "instruct" [("task", "amend"), ("project", "p"), ("target", "a.b.c")]
#guard refused "instruct" ([("task", "formalize")] ++ pipe)
#guard refused "instruct" ([("task", "amend")] ++ pipe)
#guard built "instruct" [("task", "repair"), ("artifact", "requirement"), ("project", "p")]
#guard built "instruct" [("task", "repair"), ("artifact", "requirement"), ("project", "p"), ("target", "a.b.c")]
#guard notBuilt "instruct" ([("task", "repair"), ("artifact", "proof")] ++ pipe)
#guard built "check" [("artifact", "requirement"), ("project", "p")]
#guard built "check" ([("artifact", "proof")] ++ pipe)
#guard built "verify" pipe
#guard notBuilt "verify" (pipe ++ [("requirements", "r")])
#guard notBuilt "check" [("artifact", "requirement"), ("project", "p"), ("requirements", "r")]
#guard built "init" [("out", "o")]
#guard built "init" [("out", "o"), ("name", "Shop")]
#guard built "upgrade" [("project", "p"), ("apply", "yes")]
#guard built "setup" []
#guard built "setup" [("plan", "yes")]
#guard built "setup" [("archive", "a")]

def message : String :=
  "DESCRIPTION OF THE COMMAND LINE AND OF THE WORK; NOTHING WAS READ, VERIFIED OR CHECKED."

-- The table is computed when the document is made, not when a program starts.
set_option compiler.extract_closed false in
/-- The document `flowtract-describe-output/1`. -/
def json (d : Cli.Description) (w : WorkDescription) : Json :=
  .obj [("schema", .str format),
    ("message", .str message),
    ("operations", .arr (d.operations.map fun o =>
      .obj [("name", .str o.name), ("required", strs o.required), ("optional", strs o.optional)])),
    ("exitCodes", .arr (d.exitCodes.map fun (c, k) =>
      .obj [("code", nat c), ("class", .str (exitClassWord k)), ("text", .str (exitClassText k))])),
    ("defaultLimits", .obj [("timeSeconds", nat d.defaultLimits.timeSeconds),
      ("memoryMegabytes", nat d.defaultLimits.memoryMegabytes)]),
    ("notes", strs d.notes),
    ("builtForms", strs builtForms),
    ("supportedSql", strs supportedSql),
    ("functions", functionsJson (GoogleSql.Tree.supportTable ())),
    ("aids", .arr (aids.map fun (c, x) => .obj [("command", .str c), ("text", .str x)])),
    ("applicability", .obj [
      ("steps", .arr (Applicability.Step.all.map fun x => .obj [("step", .str (tag x)), ("text", .str x.text)])),
      ("askTheUserBefore", .arr (Applicability.Permission.all.map fun x => .obj [("name", .str (tag x)), ("text", .str x.text)]))]),
    ("tasks", .arr (w.tasks.map fun t =>
      .obj [("task", .str (taskWord t.task)),
        ("products", strs (t.products.map productWord)),
        ("check", .str t.check.name),
        ("directives", .arr (t.directives.map fun (x, s) =>
          .obj [("name", .str (tag x)), ("text", .str s)]))])),
    ("workflow", .arr (w.workflow.map fun (s, o, x) =>
      .obj [("step", .str (tag s)), ("operation", match o with
          | some o => .str o.name
          | none => .null), ("text", .str x)])),
    ("notJudged", .arr (w.notJudged.map fun (n, x) => .obj [("name", .str (tag n)), ("text", .str x)]))]

/-- The text for people: the same content as the document, in sections. -/
def text (d : Cli.Description) (w : WorkDescription) : String :=
  let ls : List String :=
    [message, "", "Operations (required options; optional options):"] ++
    d.operations.map (fun o => "  flowtract " ++ o.name ++ " — required: " ++
      (if o.required.isEmpty then "none" else ", ".intercalate (o.required.map ("--" ++ ·))) ++
      "; optional: " ++ (if o.optional.isEmpty then "none" else ", ".intercalate (o.optional.map ("--" ++ ·)))) ++
    ["", "Exit codes:"] ++
    d.exitCodes.map (fun (c, k) => "  " ++ toString c ++ " " ++ exitClassWord k ++ ": " ++ exitClassText k) ++
    ["", "Default limits: " ++ toString d.defaultLimits.timeSeconds ++ " seconds, " ++
      toString d.defaultLimits.memoryMegabytes ++ " megabytes (provisional; --time-limit, --memory-limit)."] ++
    ["", "Forms this version builds (other combinations end with 4 or 2):"] ++ builtForms.map ("  * " ++ ·) ++
    ["", "Supported SQL (GoogleSQL; everything else is refused with exit code 4):"] ++ supportedSql.map ("  * " ++ ·) ++
    ["", "Notes:"] ++ d.notes.map ("  * " ++ ·) ++
    ["", "Aids (no operation of the specification):"] ++ aids.map (fun (c, x) => "  " ++ c ++ " — " ++ x) ++
    ["", "Finding out whether Flowtract fits an existing project (no requirement and no proof needed):"] ++
    Applicability.stepLines.map ("  " ++ ·) ++
    ["", Applicability.permissionHeading] ++ Applicability.Permission.all.map (fun x => "  * [" ++ tag x ++ "] " ++ x.text) ++
    ["", "The work (an external AI or a person writes; Flowtract checks):"] ++
    w.workflow.zipIdx.map (fun ((_, _, x), k) => "  " ++ toString (k + 1) ++ ". " ++ x) ++
    w.tasks.flatMap (fun t =>
      ["", "Task " ++ taskWord t.task ++ " (products: " ++ ", ".intercalate (t.products.map productWord) ++
        "; checked with flowtract " ++ t.check.name ++ "). Rules:"] ++
      t.directives.map fun (x, s) => "  * [" ++ tag x ++ "] " ++ s) ++
    ["", "What Flowtract does not judge (people review it):"] ++
    w.notJudged.map (fun (n, x) => "  * [" ++ tag n ++ "] " ++ x)
  String.join (ls.map (· ++ "\n"))

end Flowtract.SelfDescription
