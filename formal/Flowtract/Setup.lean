import Flowtract.Effects
import Flowtract.Translate.Document
import Flowtract.Verify.Render

/-!
# Flowtract.Setup — `flowtract init` and `flowtract upgrade`

What the two operations that prepare and update a Lean project for Flowtract write and decide.
Both are definitions run as they are (the executable `flowtract-translate`, modes `--init` and
`--upgrade`); the shell only finds out what is on the disk, hands it over and puts the answer in
place. Neither starts a program, neither fetches anything (`lake update` is a step the answer tells
the user to run) and neither connects to anything (`Effects`).

* **`init`** writes the files of a new project into the output directory (`initFiles`): the
  configuration `flowtract.toml`, the Lake configuration `lakefile.toml` that requires the formal
  package of the release of the executable, `lean-toolchain`, `.gitignore` and three modules with
  empty lists (declared schemas, requirement systems, evidence). It writes all of them or none:
  when one of them is there already, nothing is written and the answer names those that are
  (`init_writes_nothing_over`, `init_all_or_nothing`). There is no option to overwrite.
* **`upgrade`** reads `lakefile.toml` and `lean-toolchain` of a project and reports how they are
  brought to the release of the executable, and the steps of migration of the specification
  (`migrations`). It changes nothing without `--apply yes` (`upgrade_without_apply_writes_nothing`).
  With it, it writes `lakefile.toml` and `lean-toolchain` only (`upgrade_files_named`), and in
  `lakefile.toml` it changes exactly the line of the revision of the requirement of the formal
  package and deletes its line `subDir` (the earlier form, which fetched the whole development
  repository), and nothing else: every other line stays as it was, in its order
  (`upgrade_edits_named`, `upgrade_lakefile_keeps`). No other dependency of the project is touched.

What is trusted: that the shell finds correctly which of the named files exist and what they
contain, and that it writes what the answer says (`Effects`, external trust boundary). The shell
creates a file of `init` only where none is, and replaces a file of `upgrade` only while it still
has the content that was read.
-/

namespace Flowtract.Setup

open Flowtract Flowtract.Adapter Flowtract.Translate

/-- What the executable knows of its own release: the tag of the product release (none for a build
from source) and the Lean toolchain it was built with.

意味: 実行ファイルが知っている、自身のリリース。製品のリリースのタグ（ソースからのビルドでは無い）と、
ビルドに使った Lean のツールチェーン。 -/
structure Release where
  tag : Option String
  toolchain : String
  deriving DecidableEq, Repr

/-- The name of the formal package as a project requires it. -/
def packageName : String := "flowtract-formal"

/-- The public repository the Lean package is fetched from. -/
def repository : String := "https://github.com/januaraid/flowtract"

/-- The version of a product tag: the tag without its leading `v`. -/
def versionOf (tag : String) : String :=
  if tag.startsWith "v" then (tag.drop 1).copy else tag

/-- The tag of the Lean package of a product release (`lean-v<version>` beside `v<version>`). -/
def packageTag (tag : String) : String := "lean-v" ++ versionOf tag

/-- The line of a revision. -/
def revLine (indent tag cr : String) : String := indent ++ "rev = \"" ++ packageTag tag ++ "\"" ++ cr

/-- The requirement of the formal package of a release, as `lakefile.toml` writes it; for a build
that is not a release, a comment that says what to write. -/
def requireLines (r : Release) : List String :=
  match r.tag with
  | some t =>
    ["[[require]]", "name = \"" ++ packageName ++ "\"", "git = \"" ++ repository ++ "\"",
     revLine "" t ""]
  | none =>
    ["# This executable was built from source, not as a release: the revision of the formal package",
     "# is not known. Require the Lean package of the release whose flowtract you run:",
     "# [[require]]",
     "# name = \"" ++ packageName ++ "\"",
     "# git = \"" ++ repository ++ "\"",
     "# rev = \"lean-v<version>\""]

/-! ## `init` -/

/-- The root of the modules when `--name` is not given. -/
def defaultRoot : String := "Pipeline"

/-- **The files `init` writes**, each with its path below the output directory and its content.

意味: `init` が書くファイル。出力先からの相対パスと内容の組。 -/
def initFiles (r : Release) (root : String) : List (String × String) :=
  let lines (ls : List String) : String := String.join (ls.map (· ++ "\n"))
  [ ("flowtract.toml", lines
      ["# The settings of this project for Flowtract (written by flowtract init).",
       "[catalog]",
       "title = \"" ++ root ++ "\"",
       "roots = [\"" ++ root ++ "\"]",
       "lib = \".lake/build/lib/lean\"",
       "src = \".\"",
       "# The constant with the declared schemas of the external input tables.",
       "schemas = \"" ++ root ++ ".inputs\"",
       "",
       "# What flowtract verify, check and instruct read.",
       "[verify]",
       "systems = \"" ++ root ++ ".systems\"",
       "evidence = \"" ++ root ++ ".evidence\"",
       "specification = [\"" ++ root ++ ".Requirements\"]",
       "proofs = [\"" ++ root ++ ".Proofs\"]",
       "# Written by flowtract instruct --task prove --out " ++ root,
       "goals = \"" ++ root ++ ".Goals\""]),
    ("lakefile.toml", lines
      (["name = \"" ++ root ++ "\"",
        "version = \"0.1.0\"",
        "defaultTargets = [\"" ++ root ++ "\"]",
        "",
        "[[lean_lib]]",
        "name = \"" ++ root ++ "\"",
        ""] ++ requireLines r)),
    ("lean-toolchain", r.toolchain ++ "\n"),
    (".gitignore", lines [".lake/", ".flowtract/"]),
    (root ++ ".lean", lines
      ["import " ++ root ++ ".Inputs", "import " ++ root ++ ".Requirements", "import " ++ root ++ ".Proofs"]),
    (root ++ "/Inputs.lean", lines
      ["import Flowtract.Schema",
       "",
       "namespace " ++ root,
       "",
       "/-- The declared schemas of the external input tables. Generate each declaration with",
       "`flowtract import-bq-schema <Constant>` from the table metadata (on its standard input); do not",
       "transcribe a schema by hand. With the constant `" ++ root ++ ".inputs` the output can replace this file. -/",
       "def inputs : List Flowtract.Schema.Table := []",
       "",
       "end " ++ root]),
    (root ++ "/Requirements.lean", lines
      ["import Flowtract.Verify",
       "import Flowtract.Spec",
       "import " ++ root ++ ".Inputs",
       "",
       "namespace " ++ root,
       "",
       "/- An assumption about the input data, if a requirement needs one. The table names are written",
       "here as texts; a constant is not followed:",
       "",
       "def orderIdUnique : Flowtract.AssumptionDef :=",
       "  { tables := [\"<project>.<dataset>.<table>\"]",
       "    pred := fun db => ∃ rows, db \"<project>.<dataset>.<table>\" = some rows ∧ (rows.map (·[0]?)).Nodup }",
       "",
       "Words for the readings people review go into a module of their own, " ++ root ++ "/Words.lean, that",
       "imports this one and is imported by " ++ root ++ ".lean (forms: reading_noun, reading_phrase,",
       "reading_names; an example of each is in the instructions of flowtract instruct --task formalize). -/",
       "",
       "/-- The requirement systems of the project, one per final table",
       "(`flowtract instruct --task formalize` gives the work package of a new one). -/",
       "def systems : List Flowtract.Spec.System := []",
       "",
       "end " ++ root]),
    (root ++ "/Proofs.lean", lines
      ["import " ++ root ++ ".Requirements",
       "",
       "namespace " ++ root,
       "",
       "/-- The evidence: per proposition the theorem that proves it (`flowtract instruct --task prove`). -/",
       "def evidence : List Flowtract.Spec.Evidence := []",
       "",
       "end " ++ root]) ]

/-- Files that are not written by `init` but make the output directory a Lake project already: a
`lakefile.lean` beside the `lakefile.toml` it would write, or a `lake-manifest.json` of another
project. When one is there, `init` writes nothing, as for its own files.

意味: `init` は書かないが、あれば出力先が既に Lake のプロジェクトであることを示すファイル。 -/
def initBlockers : List String := ["lakefile.lean", "lake-manifest.json"]

/-- The paths whose presence `init` asks the shell about: the files it writes and `initBlockers`. -/
def initNeed (r : Release) (root : String) : List String :=
  (initFiles r root).map (·.1) ++ initBlockers

/-- The answer of `init` and `upgrade`: exit code, what is printed, the one line on the standard
error, and the files to write (path and content). -/
structure Answer where
  exit : Nat
  stdout : String
  stderr : String
  files : List (String × String)
  deriving Repr

/-- The format of the document of `init --format json`. -/
def initFormat : String := "flowtract-init-output/1"

/-- The format of the document of `upgrade --format json`. -/
def upgradeFormat : String := "flowtract-upgrade-output/1"

/-- How the table metadata is converted into a declaration, in a shell that hands files over as bytes
and in PowerShell, which has no `<` and changes characters in a pipe and with `>`.

意味: テーブルのメタデータを宣言に変えるコマンド。PowerShell は `<` を持たず、パイプと `>` で文字を
変えるので、`cmd` を通す形も示す。 -/
def importSchema : String :=
  "`flowtract import-bq-schema <Constant> < metadata.json > <a new .lean file>`; in PowerShell through cmd, because PowerShell has no `<` and changes characters outside ASCII in a pipe: `cmd /c \"flowtract import-bq-schema <Constant> < metadata.json > <a new .lean file>\"` (and `cmd /c \"bq show … > metadata.json\"`)"

/-- What a user does after `init`. -/
def initSteps (dir : String) : List String :=
  [Verify.firstPackage dir ++ ".",
   "Declare the schemas of the external input tables: obtain the table metadata with the permission of the people who own the environment, convert it with " ++ importSchema ++ " (with the constant `<Module>.inputs` the output can replace the file Inputs.lean as it is), delete the metadata file.",
   "Compile the pipeline with Dataform (`dataform compile --json`, its output saved to a file; in PowerShell `cmd /c \"dataform compile --json > compiled.json\"`, because `>` of Windows PowerShell writes UTF-16) or dbt (`dbt compile`), as you run it.",
   "Write the requirements of a final table: `flowtract instruct --task formalize --project " ++ dir ++ " --target <the full table name> --out <a directory outside the project>`.",
   "Read `flowtract describe` for the operations and the rules of the work."]

/-- **What `init` writes**, given the paths of `need` that exist already (`existing`): all the
files when none of `need` is there, otherwise nothing.

意味: `init` が書くもの。確かめるパスのどれも無ければ全部、一つでもあれば何も書かない。 -/
def initWrites (need : List String) (files : List (String × String)) (existing : List String) :
    List (String × String) :=
  if (need.filter existing.contains).isEmpty then files else []

/-- **What `init` answers**, given the files of `initFiles` that exist already (`existing`).

意味: `init` の答え。`existing` は、書くファイルのうち既にあるもの。 -/
def initAnswer (r : Release) (inv : Cli.Invocation) (existing : List String) : Answer :=
  let root := (inv.get .moduleName).getD defaultRoot
  let dir := (inv.get .out).getD "."
  let files := initFiles r root
  let there := (initNeed r root).filter existing.contains
  let json := inv.format == .json
  let ok := there.isEmpty
  let message := if ok then
      "PROJECT PREPARED in " ++ dir ++ " (" ++ toString files.length ++ " files); NOTHING WAS VERIFIED." ++
        (if r.tag.isNone then " This executable is not a release: lakefile.toml names no revision of the formal package (see the comment in it)." else "")
    else
      "unusable input: these files exist already in " ++ dir ++ ": " ++
        ", ".intercalate there ++ ". init writes a new project only into a directory that has none of its files and is no Lake project (no lakefile.lean, no lake-manifest.json), and never replaces a file; for a project that exists, use flowtract upgrade. Nothing was written"
  { exit := if ok then 0 else 3
    files := initWrites (initNeed r root) files existing
    stderr := message ++ "\n"
    stdout :=
      if json then
        renderJson (.obj ([("schema", .str initFormat), ("message", .str message), ("exit", nat (if ok then 0 else 3))] ++
          (if ok then [("files", strs (files.map (·.1))), ("steps", strs (initSteps dir))]
           else [("existing", strs there)]))) ++ "\n"
      else if ok then
        String.join ((["Written:"] ++ files.map (fun (f : String × String) => "  " ++ f.1) ++ ["", "Next steps:"] ++
          (initSteps dir).zipIdx.map (fun (s, k) => "  " ++ toString (k + 1) ++ ". " ++ s)).map (· ++ "\n"))
      else "" }

/-- 題名: init は、既にあるファイルには書かない

**`init` never writes over a file that is there**: every file of its answer is one the shell did
not find. -/
theorem init_writes_nothing_over (r : Release) (inv : Cli.Invocation) (existing : List String)
    (f : String × String) (h : f ∈ (initAnswer r inv existing).files) : f.1 ∉ existing := by
  intro hf
  change f ∈ initWrites _ _ existing at h
  unfold initWrites at h
  split at h
  · rename_i hthere
    have hm : f.1 ∈ (initNeed r ((inv.get .moduleName).getD defaultRoot)).filter existing.contains :=
      List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_map.2 ⟨f, h, rfl⟩), by simpa using hf⟩
    rw [List.isEmpty_iff] at hthere
    rw [hthere] at hm
    simp at hm
  · simp at h

/-- 題名: init は、書くファイルのすべてを書くか、どれも書かない。書くファイルか lakefile.lean・lake-manifest.json が一つでも既にあれば、何も書かない

**All or nothing**: the answer writes either every file of the new project, when none of the files
it writes and none of `initBlockers` is there, or none, when one of them is there. -/
theorem init_all_or_nothing (r : Release) (inv : Cli.Invocation) (existing : List String) :
    ((initAnswer r inv existing).files = initFiles r ((inv.get .moduleName).getD defaultRoot) ∧
      ∀ n ∈ initNeed r ((inv.get .moduleName).getD defaultRoot), n ∉ existing) ∨
    ((initAnswer r inv existing).files = [] ∧
      ∃ n ∈ initNeed r ((inv.get .moduleName).getD defaultRoot), n ∈ existing) := by
  change (initWrites _ _ existing = _ ∧ _) ∨ (initWrites _ _ existing = [] ∧ _)
  unfold initWrites
  split
  · rename_i hthere
    left
    refine ⟨rfl, fun n hn hmem => ?_⟩
    have hm : n ∈ (initNeed r ((inv.get .moduleName).getD defaultRoot)).filter existing.contains :=
      List.mem_filter.2 ⟨hn, by simpa using hmem⟩
    rw [List.isEmpty_iff] at hthere
    rw [hthere] at hm
    simp at hm
  · rename_i hthere
    right
    refine ⟨rfl, ?_⟩
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ (by intro h0; exact hthere (List.isEmpty_iff.2 h0))
    obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
    exact ⟨p, hp1, by simpa using hp2⟩

/-! ## `upgrade` -/

/-- What the shell found in the project: the text of `lakefile.toml` and of `lean-toolchain` (none:
not there), and whether a `lakefile.lean` is there.

意味: シェルがプロジェクトで見つけたもの。`lakefile.toml` と `lean-toolchain` の内容（無ければ無い）と、
`lakefile.lean` があるかどうか。 -/
structure ProjectFiles where
  lakefileToml : Option String
  lakefileLean : Bool
  toolchain : Option String
  deriving DecidableEq, Repr

/-- The lines of a text; a carriage return stays at the end of its line. -/
def linesOf (s : String) : List String := (s.toList.splitOn '\n').map String.ofList

/-- A text from its lines. -/
def textOf (ls : List String) : String := String.ofList (['\n'].intercalate (ls.map String.toList))

/-- 題名: 行に分けて戻した文字列は、元の文字列と同じである

**Splitting into lines and joining them again gives the text back**, byte for byte: so a line
`upgrade` does not change keeps its bytes, carriage returns included, and a file without changes
is written as it was read. -/
theorem textOf_linesOf (s : String) : textOf (linesOf s) = s := by
  simp [textOf, linesOf, List.map_map, Function.comp_def, List.intercalate_splitOn]

/-- The key of a line `key = value` of TOML, trimmed; none for any other line. -/
def keyOf (l : String) : Option String :=
  match l.splitOn "=" with
  | k :: _ :: _ =>
    let k := k.trimAscii.copy
    if k.isEmpty || k.startsWith "#" || k.startsWith "[" then none else some k
  | _ => none

/-- The value of a line `key = value`, trimmed. -/
def valueOf (l : String) : String :=
  match l.splitOn "=" with
  | _ :: rest => ("=".intercalate rest).trimAscii.copy
  | [] => ""

/-- The leading blanks of a line. -/
def indentOf (l : String) : String := String.ofList (l.toList.takeWhile fun c => c == ' ' || c == '\t')

/-- The carriage return at the end of a line, if it has one. -/
def crOf (l : String) : String := if l.endsWith "\r" then "\r" else ""

/-- Whether a line opens a table of TOML (`[…]` or `[[…]]`). -/
def isHeader (l : String) : Bool := l.trimAscii.copy.startsWith "["

/-- The index of the header a line belongs to: the last header at or before it. -/
def ownerOf (ls : List String) (i : Nat) : Option Nat :=
  ((ls.zipIdx.filter fun (l, j) => j ≤ i && isHeader l).map (·.2)).getLast?

/-- Whether the header at index `h` opens the requirement of the formal package. -/
def isFormalRequire (ls : List String) (h : Nat) : Bool :=
  ls[h]?.map (·.trimAscii.copy) == some "[[require]]" &&
    ls.zipIdx.any fun (l, j) => ownerOf ls j == some h && keyOf l == some "name" &&
      (valueOf l == "\"" ++ packageName ++ "\"" || valueOf l == "'" ++ packageName ++ "'")

/-- The lines of the requirement of the formal package, with their indices. -/
def formalBlock (ls : List String) : List (String × Nat) :=
  ls.zipIdx.filter fun (_, j) => match ownerOf ls j with
    | some h => isFormalRequire ls h
    | none => false

/-- Whether the requirement of the formal package has a line `rev`. Without one nothing in it is
changed: deleting its `subDir` alone would leave a requirement of the root of the repository.

意味: 形式パッケージの要求に `rev` の行があるかどうか。無ければ、その要求は変えない。 -/
def hasRev (ls : List String) : Bool := (formalBlock ls).any fun (l, _) => keyOf l == some "rev"

/-- One change of a line: the line at `idx` becomes `new` (none: it is deleted). -/
structure Edit where
  idx : Nat
  new : Option String
  deriving DecidableEq, Repr

/-- **The changes of `lakefile.toml`** for a release: the line `rev` of the requirement of the formal
package names the package tag of the release; its line `subDir` is deleted.

意味: `lakefile.toml` の変更。形式パッケージの要求の `rev` の行をリリースのパッケージのタグにし、`subDir` の行を消す。 -/
def edits (tag : String) (ls : List String) : List Edit :=
  if !hasRev ls then [] else
  (formalBlock ls).filterMap fun (l, i) =>
    match keyOf l with
    | some "rev" =>
      let new := revLine (indentOf l) tag (crOf l)
      if new == l then none else some ⟨i, some new⟩
    | some "subDir" => some ⟨i, none⟩
    | _ => none

/-- The lines after the changes. -/
def applyEdits (es : List Edit) (ls : List String) : List String :=
  ls.zipIdx.filterMap fun (l, i) =>
    match es.find? (·.idx == i) with
    | none => some l
    | some e => e.new

/-- 題名: upgrade が変える lakefile.toml の行は、形式パッケージの要求の rev か subDir の行だけである

**Only the named lines change**: every change is of a line of the requirement of the formal package
whose key is `rev` or `subDir`. -/
theorem upgrade_edits_named (tag : String) (ls : List String) (e : Edit) (h : e ∈ edits tag ls) :
    ∃ l, ls[e.idx]? = some l ∧ (keyOf l = some "rev" ∨ keyOf l = some "subDir") ∧
      ∃ hd, ownerOf ls e.idx = some hd ∧ isFormalRequire ls hd = true := by
  unfold edits at h
  split at h
  · simp at h
  obtain ⟨⟨l, i⟩, hm, he⟩ := List.mem_filterMap.1 h
  obtain ⟨hz, hb⟩ := List.mem_filter.1 hm
  have hl : ls[i]? = some l := by
    have := List.mem_zipIdx_iff_getElem?.1 hz
    simpa using this
  have howner : ∃ hd, ownerOf ls i = some hd ∧ isFormalRequire ls hd = true := by
    cases ho : ownerOf ls i with
    | none => simp [ho] at hb
    | some hd => exact ⟨hd, rfl, by simpa [ho] using hb⟩
  simp only at he
  split at he
  · rename_i hk
    split at he
    · cases he
    · cases he
      exact ⟨l, hl, Or.inl hk, howner⟩
  · rename_i hk
    cases he
    exact ⟨l, hl, Or.inr hk, howner⟩
  · cases he

/-- A list filtered with fewer elements is a sublist of the list filtered with more. -/
theorem filterMap_sublist_of {α β : Type} (L : List α) (f g : α → Option β)
    (h : ∀ x y, g x = some y → f x = some y) : (L.filterMap g).Sublist (L.filterMap f) := by
  induction L with
  | nil => simp
  | cons x t ih =>
    cases hg : g x with
    | none =>
      simp only [List.filterMap_cons, hg]
      cases f x with
      | none => exact ih
      | some _ => exact ih.cons _
    | some y =>
      simp only [List.filterMap_cons, hg, h x y hg]
      exact ih.cons_cons _

/-- 題名: upgrade は、変えない行を、元の順のまま残す

**Every line that is not changed stays, in its order**: the lines no change names are a sublist of
the lines after the changes. -/
theorem upgrade_lakefile_keeps (es : List Edit) (ls : List String) :
    (ls.zipIdx.filterMap fun (l, i) => if es.any (·.idx == i) then none else some l).Sublist
      (applyEdits es ls) := by
  unfold applyEdits
  refine filterMap_sublist_of _ _ _ ?_
  intro ⟨l, i⟩ y hg
  cases hc : es.any (·.idx == i)
  · simp only [hc] at hg
    cases hg
    have : es.find? (·.idx == i) = none := by
      rw [List.find?_eq_none]
      intro e he hb
      have := List.any_eq_false.1 hc e he
      simp_all
    simp [this]
  · simp [hc] at hg

/-- A step of migrating a specification to this release.

意味: 仕様をこのリリースに移すための手順の一つ。どのリリースから要るか、何が変わったか、どうするか。 -/
structure Migration where
  /-- The releases it concerns. -/
  since : String
  what : String
  how : String

/-- **The steps of migration** of a specification written for an earlier release, in the order in which
they are done: each step works on the state the steps before it leave (a check needs the fetched
package, a build needs the names, the columns, the goals and the proofs). `CHANGELOG.md` has the same
steps in the same order.

意味: 以前のリリースのために書かれた仕様を移す手順。行う順に並べる。 -/
def migrations : List Migration :=
  [ { since := "every upgrade"
      what := "The formal package and the executable belong to one release: a project built against another version of the package is never established by `flowtract verify`."
      how := "Let `flowtract upgrade --project <dir> --apply yes` write the changes above. " ++ Verify.updatePackage ++ ". The project need not compile before the steps below are done; do not build it yet." },
    { since := "projects written for v0.1.0-dev.2 or earlier"
      what := "The semantics of GoogleSQL has a namespace of its own: `Flowtract.Sql` is `Flowtract.GoogleSql`, `Flowtract.Resolved` is `Flowtract.GoogleSql.Resolved`, `Flowtract.Analyzer` is `Flowtract.GoogleSql.Analyzer`. `Flowtract.Schema` is unchanged. A file with the old names does not compile."
      how := "In the files you wrote, replace the names in `import`, `open` and qualified names, also where `open Flowtract` shortened them (`Sql.Row` is `GoogleSql.Core.Row` in this release). Do not edit the generated goals module." },
    { since := "projects written for v0.1.0-dev.2 or earlier"
      what := "Every statement (`Flowtract.ReqDef`) states the output columns of its final table: `columns : List Flowtract.OutputColumn`, the names (letter case counts), the types and the order (REQ-50). The earlier field `columns : Schema` (types without names) is gone, and a statement written that way does not compile."
      how := "For every requirement system, write one list `List OutputColumn` of the final table — the columns its readers rely on, not a copy of the SQL — and use it as `columns` in every statement of that target. Then `flowtract check --artifact requirement --project <dir>`; `flowtract translate` shows the columns the present SQL gives, as a fact of the SQL." },
    { since := "projects written for v0.1.0-dev.5 or earlier"
      what := "The callee of a contract and a declared table have a third field, an assumption has no field `absent`, and a declared column with a name BigQuery reserves has to be marked. A target that reads a dbt seed, a disabled Dataform table, a materialized view or a table an operation makes was refused; it can be verified now."
      how := "Write `callee := { fn := \"ML.PREDICT\", model := some \"p.d.m\" }` where it was `⟨\"ML.PREDICT\", some \"p.d.m\"⟩`, and `{ table := \"p.raw.orders\", columns := […] }` where it was `⟨\"p.raw.orders\", […]⟩`; if an input table has a partition expiration, add `expires` (docs/translate-guide.md chapter 3). Delete `absent`, and mark a reserved column with `pseudo := true`. Declare the columns of a seed or a disabled table like those of a source. Do not state an assumption about a table that an operation of the pipeline makes: it is no input, and its rows follow from the statements of the operation." },
    { since := "every upgrade"
      what := "The goals of an earlier release are not the ones of this release; the generated goals module may not compile."
      how := "Run `flowtract instruct --task prove` for every target, with the options and the `--out` you used before. It writes three files; if somebody edited one of them, it writes none and ends with 3: delete the edited file if the edits are not needed, and run it again." },
    { since := "projects written for v0.1.0-dev.2 or earlier"
      what := "A column of a declared input table with the mode REQUIRED holds no NULL: this is a premise of every goal now, and the premise about the rows of an input table is `Flowtract.Verify.InputRow` (before: the types of the row only)."
      how := "In a proof that used the types of an input row, take them from the new premise: `(h r hr).stored.typed` where it was `h r hr`." },
    { since := "projects written for v0.1.0-dev.4 or earlier"
      what := "The formal semantics of SQL is a new one, `Flowtract.GoogleSql.Core`: tables, rows and values have its types (`Core.Value.int 7`, `Core.Row`, `Core.Database`), the goals have another form, and proofs and counterexamples of an earlier release do not fit."
      how := "In statements, assumptions and proofs write `open Flowtract.GoogleSql.Core` where it was `open Flowtract.GoogleSql`. Make the goals again and write the proofs from the new instruction text (`flowtract instruct --task prove`), which shows the lemmas and the form of a counterexample. Requirements, conditions and their identifiers stay as they are." },
    { since := "projects written for v0.1.0-dev.5 or earlier"
      what := "In a proof, the premise about the input tables lies one level deeper, `post` and `pred` can read the moment of the run, that an assumption holds is a function and no pair, and the rows of a target with a FLOAT64 or ARRAY column are those that were written."
      how := "Write `inputsConform_iff.1 ha.1.1` where it was `inputsConform_iff.1 ha.1`; `∀ {_ : RunMoment} db t` in a lemma about any requirement (without it: \"failed to synthesize RunMoment\"); `fun _ => proof` where a proof of `a.holds db` was `⟨by simp [a], proof⟩`; the callee as in the contract, also in a plan. For a target with a FLOAT64 or ARRAY column use `Closure.Goal.storedTables` and `Closure.StoredSteps.table` for `Closure.Goal.tables` and `Closure.Steps.table`, and `Datum.write_floats` for `Datum.write_array` on an array of FLOAT64; CHANGELOG.md names the lemmas and a finished example. For a materialized view inside the pipeline take `Closure.Steps.kept`; the table that an operation makes under another name than its own is `<table>@after` in the model." },
    { since := "projects with a counterexample written for v0.1.0-dev.5 or earlier"
      what := "A run written out has two more parts, the values of the built-in functions that the documentation leaves open; the callee of an assumed answer has the form it has in the contract; a run that uses the current date begins from 2000 to 2099."
      how := "Write `⟨fun _ => .ofDay 0 (by decide), .plain, answers, fun _ => .plain⟩` where a `RunWorld` was `⟨fun _ => ⟨0, by decide⟩, answers⟩`, `callee := { fn := …, model := … }` in `answers`, and in `days` a day from 2000 on if the SQL reads the date." },
    { since := "every upgrade"
      what := "Proofs are checked against the goals of this release."
      how := "Run `flowtract check --artifact proof` and correct the proofs it reports; then `flowtract verify` for every target." },
    { since := "every upgrade"
      what := "A saved verification result belongs to the release that wrote it; one of another format is listed as unusable, one made under another semantics asks for a new verification."
      how := "If you keep saved results, write them again with `flowtract verify … --save-result <dir>`." },
    { since := "every upgrade"
      what := "The formats of the JSON output can have another version (the member `schema`)."
      how := "Adapt the programs that read it; CHANGELOG.md lists the versions and what changed." } ]

/-- Whether `lean-toolchain` differs from the toolchain of the release. -/
def toolchainChanges (r : Release) (p : ProjectFiles) : Bool :=
  p.toolchain.map (·.trimAscii.copy) != some r.toolchain

/-- Whether the requirement of the formal package is a local path. -/
def localPath (ls : List String) : Bool := (formalBlock ls).any fun (l, _) => keyOf l == some "path"

/-- **What `upgrade` writes**: nothing without `--apply yes` (`apply`); otherwise, for a project with
`lakefile.toml` that requires the formal package from the repository and an executable of a
release, `lakefile.toml` with the changes `edits` names applied, if there are any, and
`lean-toolchain` with the toolchain of the release, if it differs.

意味: `upgrade` が書くもの。`--apply yes` が無ければ何も書かない。 -/
def upgradeWrites (r : Release) (apply : Bool) (p : ProjectFiles) : List (String × String) :=
  if !apply || p.lakefileLean then [] else
  match p.lakefileToml, r.tag with
  | some text, some tag =>
    let ls := linesOf text
    if (formalBlock ls).isEmpty || localPath ls then [] else
      (if (edits tag ls).isEmpty then [] else [("lakefile.toml", textOf (applyEdits (edits tag ls) ls))]) ++
        (if toolchainChanges r p then [("lean-toolchain", r.toolchain ++ "\n")] else [])
  | _, _ => []

/-- What `upgrade` says (exit code, printed text); what it writes is `upgradeWrites`. -/
def upgradeReport (r : Release) (inv : Cli.Invocation) (p : ProjectFiles) : Answer :=
  let apply := inv.get .apply == some "yes"
  let json := inv.format == .json
  let stop (code : Nat) (reason message : String) : Answer :=
    { exit := code, files := [], stderr := message ++ "\n"
      stdout := if json then renderJson (.obj [("schema", .str upgradeFormat), ("message", .str message),
        ("exit", nat code), ("reason", .str reason)]) ++ "\n" else "" }
  if p.lakefileLean then
    stop 4 "lakefileNotToml" "not supported: the project has a lakefile.lean; Flowtract reads and changes only lakefile.toml. The command `lake translate-config toml` converts it; compare the two and delete lakefile.lean. Nothing was changed"
  else match p.lakefileToml with
  | none => stop 3 "noLakefile" "unusable input: the project has no lakefile.toml; nothing was changed (a new project is prepared with flowtract init)"
  | some text =>
    let ls := linesOf text
    if (formalBlock ls).isEmpty then
      stop 3 "noFormalPackage" ("unusable input: lakefile.toml does not require the package " ++ packageName ++ "; nothing was changed")
    else if localPath ls then
      stop 0 "localPath" "the formal package is required by a local path; upgrade changes nothing (the path is the project's own choice). NOTHING WAS CHANGED."
    else match r.tag with
    | none =>
      if apply then stop 4 "notARelease" "not supported: this executable was built from source and is no release, so there is no revision to upgrade to; nothing was changed"
      else stop 0 "notARelease" "this executable was built from source and is no release: there is no revision to upgrade to. NOTHING WAS CHANGED."
    | some tag =>
      let es := edits tag ls
      let changes : List String :=
        es.filterMap (fun e => (ls[e.idx]?).map fun old =>
          "lakefile.toml line " ++ toString (e.idx + 1) ++ ": " ++ old.trimAscii.copy ++ " → " ++
            ((e.new.map (·.trimAscii.copy)).getD "(deleted)")) ++
        (if toolchainChanges r p then ["lean-toolchain: " ++ ((p.toolchain.map (·.trimAscii.copy)).getD "(none)") ++ " → " ++ r.toolchain] else [])
      let noRev := !hasRev ls
      let others := (ls.filter fun l => l.trimAscii.copy == "[[require]]").length > 1
      let message :=
        (if noRev then "the requirement of the formal package in lakefile.toml names no rev, so upgrade does not change it (deleting its subDir alone would require the root of the repository): write rev = \"" ++ packageTag tag ++ "\" in it and delete its line subDir yourself. " else "") ++
        (if changes.isEmpty then "Nothing differs from " ++ tag ++ " in what upgrade changes. NOTHING WAS CHANGED."
         else if apply then "CHANGED to " ++ tag ++ ": " ++ toString changes.length ++ " change(s) written; no other line of lakefile.toml was changed."
         else "change to " ++ tag ++ ": " ++ toString changes.length ++ " change(s) to make; NOTHING WAS CHANGED (give --apply yes to write them).") ++
        (if others && toolchainChanges r p then " The project requires other packages: their revisions are not changed and must suit the toolchain " ++ r.toolchain ++ " too (for Mathlib, a revision made for that toolchain)." else "")
      let steps := migrations.map fun m => m.since ++ ": " ++ m.what ++ " " ++ m.how
      { exit := 0, files := [], stderr := message ++ "\n"
        stdout := if json then
            renderJson (.obj [("schema", .str upgradeFormat), ("message", .str message), ("exit", nat 0),
              ("release", .str tag), ("packageRevision", .str (packageTag tag)), ("toolchain", .str r.toolchain),
              ("applied", .bool apply), ("changes", strs changes),
              ("migrations", .arr (migrations.map fun m => .obj [("since", .str m.since), ("what", .str m.what), ("how", .str m.how)]))]) ++ "\n"
          else String.join (([message, "", "Changes:"] ++ (if changes.isEmpty then ["  none"] else changes.map ("  " ++ ·)) ++
            ["", "Steps of migrating the project, in this order (each says which projects need it; CHANGELOG.md of the release has them with examples):"] ++
              steps.zipIdx.map (fun (s, k) => "  " ++ toString (k + 1) ++ ". " ++ s)).map (· ++ "\n")) }

/-- **What `upgrade` answers**: the report, and the files of `upgradeWrites`.

意味: `upgrade` の答え。報告と、`upgradeWrites` が書くファイル。 -/
def upgradeAnswer (r : Release) (inv : Cli.Invocation) (p : ProjectFiles) : Answer :=
  { upgradeReport r inv p with files := upgradeWrites r (inv.get .apply == some "yes") p }

/-- 題名: --apply yes が無ければ、upgrade は何も書かない

**Without `--apply yes` nothing is written.** -/
theorem upgrade_without_apply_writes_nothing (r : Release) (inv : Cli.Invocation) (p : ProjectFiles)
    (h : inv.get .apply ≠ some "yes") : (upgradeAnswer r inv p).files = [] := by
  have hb : (inv.get .apply == some "yes") = false := by simpa using h
  simp [upgradeAnswer, hb, upgradeWrites]

/-- 題名: upgrade が書くのは、lakefile.toml と lean-toolchain だけであり、lakefile.toml には、読んだ内容に名前の付いた変更だけを当てたものを書く

**What `upgrade` writes**: only `lakefile.toml` and `lean-toolchain`, and the new `lakefile.toml` is
the one it read with exactly the changes `edits` names applied (`upgrade_edits_named`,
`upgrade_lakefile_keeps`). -/
theorem upgrade_files_named (r : Release) (inv : Cli.Invocation) (p : ProjectFiles)
    (f : String × String) (h : f ∈ (upgradeAnswer r inv p).files) :
    f.1 ∈ Effects.upgradeFiles ∧
      (f.1 = "lakefile.toml" → ∃ text tag, p.lakefileToml = some text ∧ r.tag = some tag ∧
        f.2 = textOf (applyEdits (edits tag (linesOf text)) (linesOf text))) := by
  change f ∈ upgradeWrites r _ p at h
  unfold upgradeWrites at h
  split at h
  · simp at h
  · split at h
    · rename_i text tag htext htag
      have hf : f = ("lakefile.toml", textOf (applyEdits (edits tag (linesOf text)) (linesOf text))) ∨
          f = ("lean-toolchain", r.toolchain ++ "\n") := by
        cases hc : ((formalBlock (linesOf text)).isEmpty || localPath (linesOf text))
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
          rcases h with h | h
          · cases he : (edits tag (linesOf text)).isEmpty
            · simp only [he, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h
              exact .inl h
            · simp [he] at h
          · cases ht : toolchainChanges r p
            · simp [ht] at h
            · simp only [ht, ↓reduceIte, List.mem_singleton] at h
              exact .inr h
        · simp [hc] at h
      rcases hf with rfl | rfl
      · exact ⟨by simp [Effects.upgradeFiles], fun _ => ⟨text, tag, htext, htag, rfl⟩⟩
      · exact ⟨by simp [Effects.upgradeFiles], fun h => by simp at h⟩
    · simp at h

end Flowtract.Setup
