import Flowtract.Assess.Overview
import Flowtract.SelfDescription

/-!
# Flowtract.Help — what `flowtract --help` and `flowtract <operation> --help` print

The help is made from the tables the parser uses (`Cli.Operation`, `Cli.Opt`), so that no option
can be missing in it, and from the texts of `Flowtract.Applicability`, which `describe` prints too.
It is enough by itself to get from an installed `flowtract` to a diagnosis of an existing Dataform
or dbt project. Like `--version`, asking for help is no operation of the command line: it reads
nothing, writes nothing and judges nothing.
-/

namespace Flowtract.Help

open Flowtract.Cli

/-- 意味: 操作の 1 行の説明。 -/
def about : Operation → String
  | .describe => "print the whole description of the command line and of the work, for an external AI"
  | .instruct => "write the work package of a task: requirements to write or change, or proofs"
  | .check => "check a requirement draft or proofs, without deciding a verification"
  | .verify => "verify a final table: the only operation that establishes a verification"
  | .read => "read compiled artifacts and report the nodes; no SQL is analysed"
  | .translate => "convert the SQL of one table and all it depends on into the formal model; proves nothing"
  | .assess => "diagnose how far an existing Dataform or dbt project lies within the supported range; START HERE with an existing project"
  | .docs => "generate the catalog data of the requirements of a Lean project"
  | .docsSite => "put catalog data together into one HTML file"
  | .init => "write a new Lean project for requirements and proofs; not needed for assess"
  | .upgrade => "report, and with --apply yes make, the changes that bring a Lean project to this release"

/-- 意味: オプションの値の書き方と、その説明。操作によって意味が変わらないように書く。 -/
def option : Opt → String × String
  | .framework => ("<dataform|dbt>", "the framework that compiled the project")
  | .dialect => ("googlesql", "the SQL dialect; googlesql is the only one")
  | .engine => ("bigquery", "the engine; bigquery is the only one")
  | .project => ("<dir>", "the Lean project (the directory with flowtract.toml), not the Dataform or dbt project")
  | .compiled => ("<path>", "Dataform: the file with the output of dataform compile --json. dbt: the directory target that dbt compile wrote, or a copy of it")
  | .compiledIncremental => ("<dir>", "dbt only: the same directory, compiled while the incremental tables exist")
  | .compiledFullRefresh => ("<dir>", "dbt only: the same directory, written by dbt compile --full-refresh")
  | .requirements => ("<dir>", "for docs the Lean project whose requirements are shown; elsewhere not supported yet")
  | .target => ("<project.dataset.table>", "one table or view, with everything it depends on")
  | .task => ("<formalize|amend|prove|repair>", "what the work package is for")
  | .artifact => ("<requirement|proof>", "what is checked or repaired")
  | .format => ("<format>", "the form of the output: human (text) or json; for translate json or lean")
  | .baseline => ("<dir>", "an earlier state of the Lean project, built, to compare with")
  | .results => ("<dir>", "saved verification results to show in the catalog")
  | .catalogs => ("<dir>", "the directory whose subdirectories are catalog data")
  | .out => ("<dir>", "the directory to write into (a directory, not a file)")
  | .saveResult => ("<dir>", "also save the result there, outside the Lean project; it contains the SQL")
  | .overwrite => ("yes", "permit replacing files that are already in the output directory")
  | .timeLimit => ("<seconds>", "stop the run after this time; default " ++ toString defaultLimits.timeSeconds)
  | .memoryLimit => ("<megabytes>", "stop a program of the run at this memory; default " ++ toString defaultLimits.memoryMegabytes ++ "; not enforced on macOS")
  | .moduleName => ("<Name>", "the name of the Lean modules that are written, beginning with a capital letter")
  | .apply => ("yes", "make the changes; without it they are only reported")
  | .metadata => ("<file>", "columns of external input tables, as JSON: rows of INFORMATION_SCHEMA.COLUMNS, or the output of bq show --format=json")
  | .summary => ("<counts|presence>", "print, instead of the diagnosis, a summary without any name or SQL; presence leaves the numbers out too")

/-- 意味: オプション 1 つを説明する行。 -/
def optionLine (o : Opt) : String := "  --" ++ o.name ++ " " ++ (option o).1 ++ "\n      " ++ (option o).2

/-- 意味: 使い方の 1 行。省けるオプションは角括弧で囲む。 -/
def usageLine (o : Operation) : String :=
  "Usage: flowtract " ++ " ".intercalate (o.name ::
    (o.required.map (fun x => "--" ++ x.name ++ " " ++ (option x).1) ++
      o.optional.map fun x => "[--" ++ x.name ++ " " ++ (option x).1 ++ "]"))

def permissionLines : List String :=
  Applicability.permissionHeading :: Applicability.Permission.all.map ("  * " ++ ·.text)

/-- 意味: `assess` のヘルプにだけ書く、手順、例、結果の読み方。 -/
def assessLines : List String :=
  ["", "It needs compiled output only: no Lean project, no requirement, no connection to BigQuery. It writes no file.",
   "", "Example, Dataform:",
   "  dataform compile --json > ../ft/compiled.json",
   "  flowtract assess --framework dataform --dialect googlesql --engine bigquery --compiled ../ft/compiled.json",
   "Example, dbt:",
   "  dbt compile        (then copy the directory target to ../ft/creation)",
   "  flowtract assess --framework dbt --dialect googlesql --engine bigquery --compiled ../ft/creation",
   "", "Steps (<dir> is a directory outside the repository):"] ++
  Applicability.stepLines.map ("  " ++ ·) ++
  ["", "Reading the result: IN SHORT counts the tables, WHAT TO DO NEXT names what is missing, DETAILS lists every obstacle.",
   "  A table counts as one of:"] ++
  (Assess.Standing.all.map Assess.Standing.text).map ("  * " ++ ·) ++
  ["  Exit code 0 means that a diagnosis was delivered, whatever it says. The full diagnosis names tables and quotes the SQL's",
   "  messages; the output of --summary does not.", ""] ++ permissionLines

/-- 意味: 操作 1 つのヘルプの行。 -/
def operationLines (o : Operation) : List String :=
  ["flowtract " ++ o.name ++ ": " ++ about o, "", usageLine o] ++
  (if o.required.isEmpty then [] else ["", "Required:"]) ++ o.required.map optionLine ++
  (if o.optional.isEmpty then [] else ["", "Optional:"]) ++ o.optional.map optionLine ++
  (match SelfDescription.builtForms.filter fun l => (l.splitOn " ").contains o.name || (l.splitOn " ").contains (o.name ++ ":") with
    | [] => []
    | ls => ["", "Which options belong together:"] ++ ls.map ("  " ++ ·)) ++
  (if o = .assess then assessLines else ["", "flowtract describe has the rules of the work and what the exit codes mean."])

/-- 意味: `flowtract --help` の行。 -/
def overviewLines : List String :=
  ["flowtract: formal verification of the SQL of Dataform and dbt projects on BigQuery",
   "", "Does it fit an existing project? flowtract assess --help has every step, input and command.",
   "", "Operations (flowtract <operation> --help for one of them):"] ++
  Operation.all.map (fun o => "  " ++ o.name ++ ": " ++ about o) ++
  ["", "Other commands:"] ++ SelfDescription.aids.map (fun x => "  " ++ x.1 ++ ": " ++ x.2) ++
  ["", "Exit codes:"] ++
  exitClasses.map (fun k => "  " ++ toString k.code ++ " " ++ SelfDescription.exitClassText k) ++
  ["", "Flowtract connects to nothing, runs no SQL and calls no AI. Guides: https://github.com/januaraid/flowtract", ""] ++
  permissionLines

/-- The answer to a request for help: about one operation, about everything (no word), or, for a
word that is no command, none.

意味: ヘルプの答え。操作の名前があればその操作の、無ければ全体のヘルプ。知らない語なら「なし」。 -/
def text (word : Option String) : Option String :=
  let join (ls : List String) := String.join (ls.map (· ++ "\n"))
  match word with
  | none => some (join overviewLines)
  | some w =>
    match findOperation w with
    | some o => some (join (operationLines o))
    | none => (SelfDescription.aids.find? fun x => (x.1.splitOn " ").contains w).map fun x => join [x.1 ++ ": " ++ x.2]

/-- 題名: 操作のヘルプには、その操作が受け付けるオプションがすべて、1 つずつの行で載る

**No option the parser accepts is missing in the help of its operation.**

変数:
* `o` — 操作。例: `assess`
* `x` — オプション。例: `--metadata` -/
theorem options_listed (o : Operation) (x : Opt) (h : x ∈ o.allowed) : optionLine x ∈ operationLines o := by
  rcases List.mem_append.1 h with h | h <;>
    simp only [operationLines, List.mem_append, List.mem_map]
  · exact .inl (.inl (.inl (.inl (.inr ⟨x, h, rfl⟩))))
  · exact .inl (.inl (.inr ⟨x, h, rfl⟩))

/-- 題名: 全体のヘルプには、どの操作も説明とともに載り、どの操作の名前についても、その操作のヘルプが得られる

変数:
* `o` — 操作。例: `assess` -/
theorem operations_listed (o : Operation) :
    ("  " ++ o.name ++ ": " ++ about o) ∈ overviewLines ∧
      text (some o.name) = some (String.join ((operationLines o).map (· ++ "\n"))) := by
  refine ⟨?_, by simp [text, findOperation_name]⟩
  simp only [overviewLines, List.mem_append, List.mem_map]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨o, Operation.mem_all o, rfl⟩))))))

/-- 題名: assess のヘルプには、診断までの手順と、利用者の許しの要る行為が、1 つ残らず載る

変数:
* `p` — 許しの要る行為。例: 実際のデータを読むこと -/
theorem assess_help_complete (p : Applicability.Permission) :
    ("  * " ++ p.text) ∈ operationLines .assess ∧
      ∀ l ∈ Applicability.stepLines, ("  " ++ l) ∈ operationLines .assess := by
  have sub : ∀ l ∈ assessLines, l ∈ operationLines .assess := fun l hl => by
    simp only [operationLines, ↓reduceIte, List.mem_append]
    exact .inr hl
  refine ⟨sub _ ?_, fun l hl => sub _ ?_⟩
  · refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
    exact List.mem_map.2 ⟨p, Applicability.Permission.mem_all p, rfl⟩
  · simp only [assessLines, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inr (List.mem_map.2 ⟨l, hl, rfl⟩)))))

end Flowtract.Help
