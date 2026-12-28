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
* **Both** place the compiled modules of the formal package that the release carries, so that the first verification need
  not compile them (`placement`): only where nothing is, or after what was compiled for the earlier release was moved to a
  free name (`placement_keeps`, `init_places_fresh`, `upgrade_places_keeping`). Neither touches the build directory of the
  project itself.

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

/-! ## The compiled modules of the formal package

A release carries the compiled modules of the formal package that a verification reads, in the compressed form of Lake
(one `.ltar` and one build record per module, `lib/package` beside `bin`). `init` and `upgrade` place them where Lake keeps
what it compiled for the package. **Placing accepts nothing**: on what it relies of Lake and leantar, with the grounds, is
`placingRests` — another revision of the package, a module without its file and a file without its record cost time and nothing else. A packed file that was damaged
after it was placed either ends the build with an error or is unpacked to other bytes; what was unpacked and is loaded, the comparison of the verifier refuses. Both end with 3 until
the directory is removed (the shell compares the copy with the digest in VERSION when it places it). And every run compares what it loaded with the modules the tool was built with, computes the semantics
digest from it and checks the proofs again, as for modules the user compiled (`TrustBoundary`). -/

/-- **What placing relies on in the behaviour of Lake and leantar**, each with its grounds. After another toolchain is taken
up they are read again, and `Studied.Product.version` is changed (the `#guard` below).

意味: モジュールを置くことが当てにする、Lake と leantar のふるまいと、その根拠。 -/
def placingRests : List (Grounded String) :=
  let lean (f : String) : Ground := .source f Studied.Product.lean.text
  [{ rule := "Lake uses a compiled module only if its record names the hash of the present source, options, toolchain and imports, and compiles the module from its source otherwise.",
     grounds := [lean "Lake/Build/Module.lean", lean "Lake/Build/Common.lean"] },
   { rule := "Where the directory of a package is there without a repository, Lake makes the repository in it and leaves `.lake` alone.",
     grounds := [lean "Lake/Load/Materialize.lean (materializeGitRepo)"] },
   { rule := "A damaged packed file can be unpacked without an error; neither leantar nor Lake then compares the bytes with the record.",
     grounds := [.seen "one packed file with one bit changed, at 80 places: 22 of them were unpacked with exit code 0"] }]

#guard Provision.toolchain == "leanprover/lean4:v" ++ Studied.Product.lean.version

/-- The directory of the formal package in a project. -/
def packageDir : String := ".lake/packages/" ++ packageName

/-- Where Lake keeps what it compiled for the formal package.

意味: Lake が、形式パッケージのコンパイルの結果を置くディレクトリ。 -/
def compiledDir : String := packageDir ++ "/.lake/build"

/-- The name under which the modules are copied before they get their place, so that a copy that was interrupted is never
taken for one. -/
def partDir : String := packageDir ++ "/.lake/build-part"

/-- The name to which `upgrade` moves what was compiled for the earlier release.

意味: `upgrade` が、以前のリリースのためにコンパイルされたものを移す先。 -/
def asideDir (tag : String) : String := packageDir ++ "/.lake/build-before-" ++ versionOf tag

/-- The paths whose presence the shell looks up for the placement. -/
def placeNeed (r : Release) : List String :=
  match r.tag with
  | some tag => [compiledDir, partDir, asideDir tag]
  | none => []

/-- What the shell found: whether the release carries compiled modules that can be placed in this project (none also when
a directory on the way is a link or no directory, and when a first attempt failed), and which paths of `placeNeed` are there.

意味: シェルが見つけたもの。リリースに、置くことのできるモジュールがあるか（`shipped`）と、`placeNeed` のうち既にあるパス（`present`）。 -/
structure Found where
  shipped : Bool := false
  present : List String := []
  deriving DecidableEq, Repr

/-- What is placed: the directory that gets the modules, and the name the directory that is there is moved to first (none:
no such directory is there).

意味: 置くもの。モジュールを置くディレクトリ（`into`）と、そこに既にあるディレクトリを先に移す名前（`aside`。無ければ、移すものは無い）。 -/
structure Placement where
  into : String
  aside : Option String
  deriving DecidableEq, Repr

/-- **What is placed**, or why nothing is (empty: nothing to say). `newRevision`: this run changes the revision of the
package, so that what is compiled there belongs to another one.

意味: 何を置くか、または置かない理由。`newRevision` は、この実行がパッケージの版を変えること。 -/
def placement (tag : String) (newRevision : Bool) (f : Found) : Except String Placement :=
  if !f.shipped then .error ""
  else if f.present.contains partDir then
    .error ("The compiled modules of the package were not placed: " ++ partDir ++ " is there, perhaps left by an interrupted run; look at it, remove it and run flowtract upgrade with --apply yes.")
  else if !f.present.contains compiledDir then .ok { into := compiledDir, aside := none }
  else if !newRevision then
    .error ("Something is compiled in " ++ compiledDir ++ " already; it was left as it is.")
  else if f.present.contains (asideDir tag) then
    .error ("The compiled modules of the package were not placed: " ++ asideDir tag ++ " is there, the name to which upgrade moves what was compiled before.")
  else .ok { into := compiledDir, aside := some (asideDir tag) }

/-- What is said about the placement. -/
def placeText : Except String Placement → String
  | .error "" => ""
  | .error why => " " ++ why ++ " lake compiles what is missing (some minutes, once)."
  | .ok p => " The compiled modules of the package were placed in " ++ p.into ++ ": lake uses those that belong to the source it fetches and compiles the others." ++
      match p.aside with
      | some a => " What was compiled there for the earlier release was moved to " ++ a ++ "; delete it when you do not need it."
      | none => ""

/-- The placement as a member of the JSON answer. -/
def placeJson (p : Option Placement) : Json :=
  match p with
  | none => .null
  | some p => .obj [("into", .str p.into), ("movedAside", match p.aside with | some a => .str a | none => .null)]

/-- 題名: 形式パッケージのコンパイル済みのモジュールは、何も無い場所にだけ置く。以前のリリースのためにコンパイルされたものがあるときは、使われていない名前に移してから置く

**Nothing that is there is replaced**: the modules go to `compiledDir` when it is not there; when it is there, only if this
run changes the revision, and then that directory is moved to a name that is not taken. -/
theorem placement_keeps (tag : String) (newRevision : Bool) (f : Found) (p : Placement)
    (h : placement tag newRevision f = .ok p) :
    p.into = compiledDir ∧ partDir ∉ f.present ∧
      ((compiledDir ∉ f.present ∧ p.aside = none) ∨
        (newRevision = true ∧ p.aside = some (asideDir tag) ∧ asideDir tag ∉ f.present)) := by
  unfold placement at h
  repeat' split at h
  all_goals cases h
  all_goals simp_all

/-- The answer of `init` and `upgrade`: exit code, what is printed, the one line on the standard
error, and the files to write (path and content). -/
structure Answer where
  exit : Nat
  stdout : String
  stderr : String
  files : List (String × String)
  /-- What is placed of the compiled modules the release carries (none: nothing). -/
  place : Option Placement := none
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

/-- What `init` places in the project it makes: the package has no revision there yet, so nothing is moved. -/
def initPlace (r : Release) (found : Found) : Except String Placement :=
  match r.tag with
  | some tag => placement tag false found
  | none => .error ""

/-- **What `init` answers**, given the files of `initFiles` that exist already (`existing`) and what was found for the placement.

意味: `init` の答え。`existing` は、書くファイルのうち既にあるもの、`found` は、コンパイル済みのモジュールを置くために調べた結果。 -/
def initAnswer (r : Release) (inv : Cli.Invocation) (existing : List String) (found : Found := {}) : Answer :=
  let root := (inv.get .moduleName).getD defaultRoot
  let dir := (inv.get .out).getD "."
  let files := initFiles r root
  let there := (initNeed r root).filter existing.contains
  let json := inv.format == .json
  let ok := there.isEmpty
  let placed := if ok then initPlace r found else .error ""
  let message := if ok then
      "PROJECT PREPARED in " ++ dir ++ " (" ++ toString files.length ++ " files); NOTHING WAS VERIFIED." ++
        (if r.tag.isNone then " This executable is not a release: lakefile.toml names no revision of the formal package (see the comment in it)." else "") ++ placeText placed
    else
      "unusable input: these files exist already in " ++ dir ++ ": " ++
        ", ".intercalate there ++ ". init writes a new project only into a directory that has none of its files and is no Lake project (no lakefile.lean, no lake-manifest.json), and never replaces a file; for a project that exists, use flowtract upgrade. Nothing was written"
  { exit := if ok then 0 else 3
    files := initWrites (initNeed r root) files existing
    place := placed.toOption
    stderr := message ++ "\n"
    stdout :=
      if json then
        renderJson (.obj ([("schema", .str initFormat), ("message", .str message), ("exit", nat (if ok then 0 else 3))] ++
          (if ok then [("files", strs (files.map (·.1))), ("compiledPackage", placeJson placed.toOption), ("steps", strs (initSteps dir))]
           else [("existing", strs there)]))) ++ "\n"
      else if ok then
        String.join ((["Written:"] ++ files.map (fun (f : String × String) => "  " ++ f.1) ++ ["", "Next steps:"] ++
          (initSteps dir).zipIdx.map (fun (s, k) => "  " ++ toString (k + 1) ++ ". " ++ s)).map (· ++ "\n"))
      else "" }

/-- 題名: init は、既にあるファイルには書かない

**`init` never writes over a file that is there**: every file of its answer is one the shell did
not find. -/
theorem init_writes_nothing_over (r : Release) (inv : Cli.Invocation) (existing : List String) (found : Found)
    (f : String × String) (h : f ∈ (initAnswer r inv existing found).files) : f.1 ∉ existing := by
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
theorem init_all_or_nothing (r : Release) (inv : Cli.Invocation) (existing : List String) (found : Found) :
    ((initAnswer r inv existing found).files = initFiles r ((inv.get .moduleName).getD defaultRoot) ∧
      ∀ n ∈ initNeed r ((inv.get .moduleName).getD defaultRoot), n ∉ existing) ∨
    ((initAnswer r inv existing found).files = [] ∧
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

/-- 題名: init がモジュールを置くのは、プロジェクトのファイルを書くときだけで、置く場所に何も無いときだけである

**`init` places the modules only with the project it writes, and moves nothing.** -/
theorem init_places_fresh (r : Release) (inv : Cli.Invocation) (existing : List String) (found : Found)
    (p : Placement) (h : (initAnswer r inv existing found).place = some p) :
    (initAnswer r inv existing found).files = initFiles r ((inv.get .moduleName).getD defaultRoot) ∧
      p.into = compiledDir ∧ p.aside = none ∧ compiledDir ∉ found.present := by
  change (if ((initNeed r ((inv.get .moduleName).getD defaultRoot)).filter existing.contains).isEmpty
    then initPlace r found else .error "").toOption = some p at h
  change initWrites _ _ existing = _ ∧ _
  unfold initWrites
  split at h
  · rename_i hthere
    refine ⟨by simp only [hthere, ↓reduceIte], ?_⟩
    unfold initPlace at h
    split at h
    · rename_i tag _
      cases hp : placement tag false found with
      | error e => simp [hp, Except.toOption] at h
      | ok q =>
        simp only [hp, Except.toOption, Option.some.injEq] at h
        subst h
        have := placement_keeps tag false found q hp
        simp_all
    · simp [Except.toOption] at h
  · simp [Except.toOption] at h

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

意味: 仕様をこのリリースに移すための手順の一つ。どのリリースから移すときに要るか、何が変わったか、どうするか。 -/
structure Migration where
  /-- The last development build whose projects need the step; none: every upgrade needs it.

  意味: この手順が要る最後の開発ビルドの番号。無ければ、どの更新にも要る。例: `some 5` は、`v0.1.0-dev.5` までのプロジェクト。 -/
  last : Option Nat
  /-- Whom it concerns, if not every project of these builds. -/
  who : String := "projects"
  what : String
  how : String

/-- 意味: 手順がどのプロジェクトに要るかを述べる文。 -/
def Migration.since (m : Migration) : String := match m.last with
  | none => "every upgrade"
  | some n => m.who ++ " written for v0.1.0-dev." ++ toString n ++ " or earlier"

/-- **The steps of migration** of a specification written for an earlier release, in the order in which
they are done: each step works on the state the steps before it leave (a check needs the fetched
package, a build needs the names, the columns, the goals and the proofs). They are written here only: the
section of `CHANGELOG.md` is made from them (`changelogSteps`).

意味: 以前のリリースのために書かれた仕様を移す手順。行う順に並べる。 -/
def migrations : List Migration :=
  [ { last := none
      what := "The formal package and the executable belong to one release: a project built against another version of the package is never established by `flowtract verify`."
      how := "Let `flowtract upgrade --project <dir> --apply yes` write the changes of `lakefile.toml` and `lean-toolchain`. " ++ Verify.updatePackage ++ ". The project need not compile before the steps below are done; do not build it yet." },
    { last := some 2
      what := "The semantics of GoogleSQL has a namespace of its own: `Flowtract.Sql` is `Flowtract.GoogleSql`, `Flowtract.Resolved` is gone, `Flowtract.Analyzer` is `Flowtract.GoogleSql.Analyzer`. `Flowtract.Schema` is unchanged. A file with the old names does not compile."
      how := "In the files you wrote, replace the names in `import`, `open` and qualified names, also where `open Flowtract` shortened them (`Sql.Row` is `GoogleSql.Core.Row` in this release). Do not edit the generated goals module." },
    { last := some 2
      what := "Every statement (`Flowtract.ReqDef`) states the output columns of its final table: `columns : List Flowtract.OutputColumn`, the names (letter case counts), the types and the order (REQ-50). The earlier field `columns : Schema` (types without names) is gone, and a statement written that way does not compile."
      how := "For every requirement system, write one list `List OutputColumn` of the final table — the columns its readers rely on, not a copy of the SQL — and use it as `columns` in every statement of that target. Then `flowtract check --artifact requirement --project <dir>`; `flowtract translate` shows the columns the present SQL gives, as a fact of the SQL." },
    { last := some 5
      what := "Contracts. The callee of a contract has a third field, so `⟨\"ML.PREDICT\", some \"p.d.m\"⟩` does not compile. If a contract of the form `rowwise` promises equal results (`same`) and the SQL hands over columns that `inputs` does not name, `translate` and `verify` list them: the promise says that the result does not depend on them."
      how := "Write `callee := { fn := \"ML.PREDICT\", model := some \"p.d.m\" }`. If the result depends on a listed column, add it to `inputs`. A contract without `placement` can be used now, as long as the SQL reads the new columns by name." },
    { last := some 6
      who := "projects with a contract for a temporary JavaScript function"
      what := "The `variant` of a contract for a temporary JavaScript function (`temp:<node>:<name>`) has a line `parameter <name>` for every parameter now, because the code reads its parameters by their names. A contract in the earlier form is not used any more, and the statement that makes the function is refused (4)."
      how := "Write each of these contracts anew: put one line `parameter <name>` for every parameter, in the order of the statement, directly before the code (after the lines `library …`, if there are any), and check that the contract holds for exactly this function. The refusal prints the `variant` to write. A function without parameters keeps its contract." },
    { last := some 6
      who := "projects with a contract for a function that an operation or a script of the project makes (CREATE OR REPLACE FUNCTION in JavaScript, Python or another language, with a parameter of ANY TYPE, or with a query in its body; CREATE OR REPLACE TABLE FUNCTION)"
      what := "Such a contract states the statement that makes the function in its `variant`, behind the line `definition`. A contract without it, or with another statement, is refused (4), so that a changed function is noticed. The types of the contract are compared with those the statement writes: the number and the types of the parameters, the type of the result, the names, types and order of the columns of a table function; a contract with other types, one with `same` for a function that is NOT DETERMINISTIC, and one for a statement with a type that Flowtract cannot read are refused (4)."
      how := "Confirm that the function as the statement makes it does what the contract says, and write the `variant` that the refusal prints. Where the types differ, correct the contract, and prove again what rested on it. A contract for a function that no operation of the project makes stays as it is." },
    { last := some 6
      who := "projects with a contract for a function or a procedure that the project itself makes in a dbt function (`functions`), in a hook of the whole project (on-run-start, on-run-end), or in a node that the calling node does not wait for"
      what := "Every entry of the compiled artifacts is looked through for the statements that make functions and procedures. A contract is refused (4) if such an entry can make, change or drop the function or the procedure and is not in the dependency closure, or if the contract does not state the statement that makes it. A dbt function with `overloads` is refused as well. So is a contract for a procedure that another node or a hook makes. Also without a contract, a node that uses a function, a procedure or a model which an entry of the project can make, change or drop is refused (4) now unless it waits for that entry; the one exception is a dbt hook on-run-start, for which no node can wait: it counts as run before every model if it makes the object, by CREATE OR REPLACE as a statement of its own, in every compile result that was given. Before, it was a warning at most. A script that makes such an object itself has to make it before the first statement that uses it, outside IF, CASE and loops."
      how := "For a function: declare the entry that makes it as a dependency (`ref`, `dependencies`, in dbt `function()`), and write the `variant` that the refusal prints. A function made in on-run-start needs no dependency: make it with CREATE OR REPLACE FUNCTION in a hook that is a plain list of statements, with the same text in every compile result, nowhere else, and state this statement. Write overloads as functions with names of their own. For a procedure: write CREATE OR REPLACE PROCEDURE into the script that calls it, before the call." },
    { last := some 6
      who := "projects with a contract for a table function, or for a function with a query in its body, that an operation or a script of the project makes"
      what := "The tables that the body of such a function reads are looked for, also through the functions it calls. Where a node of the project writes one of them, or where the names do not say what is read, the contract is refused (4): no premise may be stated about data that the pipeline makes itself. For a body that reads other tables only, the report names them among what to confirm outside."
      how := "Write the query of the function into the statements that call it, or make it a table or a view of the project that they read. Where a name is the reason, write every table of the body as `project.dataset.table`." },
    { last := some 6
      who := "projects with proofs about contracts"
      what := "A contract can be about a built-in function of which Flowtract states only some facts (LOWER for texts beyond ASCII): it adds to these facts. `Contract.Holds` has a third part for it, and the lemmas of the library that give a world for the declared contracts ask in addition that no two of them are about the same function of this kind."
      how := "Where a proof writes `Contract.Holds` out as `⟨h, k⟩` for a contract of an external function, write `⟨h, k, nofun⟩`. Leave the field `about` of a contract out; Flowtract fills it in. Generate the goals again." },
    { last := some 6
      who := "projects with a contract for a function that GoogleSQL has itself, such as ST_GEOGFROMKML"
      what := "A call of such a function with SAFE. before its name is converted under a contract that Flowtract makes from the declared one: NULL where the declared contract permits a failure, and otherwise what it permits. Earlier builds refused such a call."
      how := "Declare no second contract. Generate the goals again where the SQL has such a call; that the made contract can be satisfied follows from the declared one by `Contract.guarded_realizable`." },
    { last := some 6
      who := "projects whose SQL calls VECTOR_SEARCH with query_value"
      what := "A call of VECTOR_SEARCH that gives one constant vector (query_value) in place of the query table is converted. The result has the columns base and distance. Without a contract of the project, two properties from the BigQuery documentation are taken, as for the other form. Earlier builds refused such a call."
      how := "Nothing has to be changed. To verify such a table, state an external contract for VECTOR_SEARCH with one table and query_value among its options; it can stand beside a contract for calls with a query table." },
    { last := some 6
      who := "projects whose SQL has a variable or a parameter of an array type (dbt and Dataform send one for `insert_overwrite`)"
      what := "Variables and parameters of an array type, also the list of partitions that dbt and Dataform send for `insert_overwrite`. Where the value put into one is a NULL array (`SET ids = (SELECT ARRAY_AGG(id) FROM t)` with no row in `t`), it holds NULL or the empty array now, because the documentation does not say which. Earlier builds knew the NULL only, so a verification they established for SQL that reads such a variable may have been wrong."
      how := "Verify these targets again; do not rely on their earlier results. Proofs over such a variable have to be written again: they have to hold for either value. If the requirement holds for one of them only, change the SQL so that the value is never NULL: `IFNULL((SELECT ARRAY_AGG(id) FROM t), [])` or `ARRAY(SELECT id FROM t)`. For the list of partitions of `insert_overwrite`, `Rel.setTo` and `Rel.setToField` have lost their first argument, the name of the field; `Rel.setTo_risks`, `Rel.setTo_rows`, `Rel.setToField_risks` and `Rel.setToField_rows` go through the statement (`docs/verify-guide.md`)." },
    { last := some 5
      what := "Assumptions. The field `absent` of `AssumptionDef` is gone: an assumption about a table says nothing in a run in which the table is not there, and every such run is a case of the goals."
      how := "Delete `absent`. An assumption that only said that a table is not there has nothing left to say: delete it. A proposition stated under it, for the first run only, speaks of every run without it and usually does not hold. A proposition whose assumption is about the rows before the run covers the first run too, because the assumption asks for nothing there; whether it takes the place of the other is for the owner of the requirement to say." },
    { last := some 5
      what := "Declared tables and columns. `Flowtract.Schema.Table` has a third field, `expires`, and a column a sixth, `pseudo`; a declaration written by position, `⟨\"p.raw.orders\", […]⟩`, does not compile. A declared column whose name BigQuery reserves (`_PARTITIONTIME`, `_TABLE_SUFFIX`, …) is refused (3) unless it is marked, and so are two columns of a table whose names differ only in the case of a letter such as É and é."
      how := "Write `{ table := \"p.raw.orders\", columns := […] }`; what `import-bq-schema` wrote stays as it is. Mark a reserved column with `pseudo := true`. If an input table has a partition expiration, add it: `expires := .partitions \"day\" .day 2592000000` (the partitioning column, its unit, the expiration in milliseconds), or `expires := .anyRow` if you do not know them; `import-bq-schema` writes it from the metadata (docs/translate-guide.md chapter 3)." },
    { last := some 5
      what := "Targets that were refused before. A target that reads a dbt seed, a disabled Dataform table, a materialized view or a table an operation makes can be verified, and so can an incremental table whose statements are in the supported range: its goals are about every case, the table there or not before the run, and a full refresh or not."
      how := "Declare the columns of a seed or a disabled table like those of a source. Do not state an assumption about a table that an operation of the pipeline makes: it is no input, and its rows follow from the statements of the operation. What has to hold of the rows of an incremental table before the run is an assumption you state (`stateSatisfies`); the proof starts from the frame in the instruction text (`Program.goals_by_branch`)." },
    { last := some 5
      what := "An input table that several statements of a run read may have another content for each of them, because somebody may write it during the run. Each reading has a name, `<table>@<reader>` (`raw.orders@mart.sales`). An assumption with the plain name alone is refused (3) there, and a requirement with the plain name is proved only if it holds whichever reading is meant. A target view counts the query that reads it as one more reader, and a materialized view its refresh (`raw.orders@mart.view/refresh`)."
      how := "`flowtract translate` lists the names (`readings`). Name the reading a requirement or an assumption is about, or state how the readings are related (`everyRead`, `fixedRows`, `rowsOnlyAdded`, `unchanged`; docs/verify-guide.md 3.5). Which reading is meant, and whether such a relation holds, is for the owner of the requirement to say." },
    { last := some 5
      what := "A requirement that looks up a table under a name that is neither an input, nor declared, nor there before the run ends the verification with 3: under such a name it said nothing about the pipeline. A declared table that no statement of the SQL reads is an input of the goals now, and the requirement is judged."
      how := "Correct the name, or declare the table if it is an input. The report lists these names (`tableNames`, `unreadTables`)." },
    { last := some 5
      what := "Some SQL that an earlier release accepted is refused (4) now, because BigQuery itself refuses it or because what it does was not certain: output column names that BigQuery cannot store, texts of settings that can end the place they are written in, `CREATE OR REPLACE TABLE` that gives a table another partitioning or clustering, among others. What was refused before may be accepted."
      how := "Run `flowtract assess` again, with the options you used before. Every refusal names the place, the reason and what can be written instead." },
    { last := some 6
      what := "A `FOR` over `UNNEST([…])` or `UNNEST(GENERATE_ARRAY(…))` with two or more rounds is refused (4) without an ORDER BY: the documentation of BigQuery does not say in which order `UNNEST` gives the elements."
      how := "Write `FROM UNNEST([…]) AS x WITH OFFSET AS i ORDER BY i` and name the columns you select (`SELECT x`, not `SELECT *`). Then compile again." },
    { last := none
      what := "The goals of an earlier release are not the ones of this release; the generated goals module may not compile."
      how := "Run `flowtract instruct --task prove` for every target, with the options and the `--out` you used before. It writes three files; if somebody edited one of them, it writes none and ends with 3: delete the edited file if the edits are not needed, and run it again." },
    { last := some 2
      what := "A column of a declared input table with the mode REQUIRED holds no NULL: this is a premise of every goal now, and the premise about the rows of an input table is `Flowtract.Verify.InputRow` (before: the types of the row only)."
      how := "In a proof that used the types of an input row, take them from the new premise: `(h r hr).stored.typed` where it was `h r hr`." },
    { last := some 4
      what := "The formal semantics of SQL is a new one, `Flowtract.GoogleSql.Core`: tables, rows and values have its types (`Core.Value.int 7`, `Core.Row`, `Core.Database`), the goals have another form, and proofs and counterexamples of an earlier release do not fit."
      how := "In statements, assumptions and proofs write `open Flowtract.GoogleSql.Core` where it was `open Flowtract.GoogleSql`. Make the goals again and write the proofs from the new instruction text (`flowtract instruct --task prove`), which shows the lemmas and the form of a counterexample. Requirements, conditions and their identifiers stay as they are." },
    { last := some 5
      what := "Proofs: the input tables and the assumptions. The premises about them lie one level deeper, and a stated assumption is a function from \"its tables are there\"."
      how := "Write `inputsConform_iff.1 ha.1.1` where it was `inputsConform_iff.1 ha.1`, and `ha.1.2 a mem there` for an assumption `a` where it was `(ha.2 a mem).2`; `there` is `by simp [a, …]` with the tables found before. Where the SQL reads an input several times, the plan of a proof names the reading: `.scan \"raw.orders@mart.sales\"`; a proof that used the same rows for two statements does not hold any more. The list of the inputs then has the plain name and every reading, so positions in it (`n := 0`) and the cases of a satisfiability theorem move, and that theorem gives rows for each of them: take its beginning from the frame in the new instruction text." },
    { last := some 5
      what := "Proofs: the place of a call or a scan (`Site`) has a third part, and the queries below a filter and a join stand at places of their own. This changes `Rel.filter_rows`, `Rel.filter_adds`, `Rel.join_rows`, `Rel.join_adds`, `Rel.first_rows`, `Closure.Steps.table`, `Closure.StoredSteps.table`, `Closure.Goal.single`, `Closure.Goal.single_write` and `Rel.run_errs`."
      how := "Write `.top \"p.mart.scores\"` where it was `⟨\"p.mart.scores\", []⟩`. The query below a filter `p` stands at `s.under p.drops` (before: `s`), the sides of a join of the kind `k` at `s.left k` and `s.right k` (before: `s.at 0` and `s.at 1`), the rows of `Rel.first_rows` at `(s.under true).at 0` (before: `s.at 0`). `Rel.first_rows` has at the end an argument `h1` more, that the number of the comparison is 1; it proves itself where the plan is written out. In `Rel.join_adds` the hypothesis `one` is about every row the left side can give early too, with the partners counted among the early rows of the right side (`Den.partners`). `Tree.where_errs`, `Rel.push_placed` and `Placed.where` take a proof that every condition can drop a row (`∀ c ∈ cs, c.drops = true`; `by decide` for conditions written out). `Placed` names two places, first the one of `q`, then the one of `p`; the hypothesis of `Placed.filter` is about `q` at `s'.under e.drops`." },
    { last := some 5
      what := "Proofs: the moment of the run. `post` and `pred` can read it. A lemma with `s.post db t` or `a.holds db` for a requirement `s` or an assumption `a` it does not name ends with \"failed to synthesize RunMoment\". `goals_iff` speaks of `postOf rd m.target` (before: `postOf rd`), and `postRefutes_of` and `runRefutes_of` take requirement and assumptions at the moment `m.moment (cx.world base)`."
      how := "Take the moment as an implicit argument: `(h : ∀ {_ : RunMoment} db t, … → s.post db t)`, `theorem … {_ : RunMoment} …`. With `[RunMoment]` instead, the use of the lemma fails with the same message." },
    { last := some 5
      what := "Proofs: lemmas with another list of arguments. `Closure.run_single` speaks of a node whose columns are a `Delivery`: `{ts : List SqlType} {b : Bool}` where it was `{cols : List SqlType}`. `satGoal_nil`, `satShown_nil`, `satGoal_of_input` and `satShown_of_input` have two arguments more, about the readings of the inputs, and the last two take the assumptions at the moment `.sample`."
      how := "Normally nothing: `Closure.run_single` finds the columns from the goal, and the new arguments prove themselves. Where columns were given by name, write `(ts := …)` for `(cols := …)`. If a new argument is not proved, the input table has several readings: give every reading rows, and the plain name the rows of one of them. `Rel.first_rows` has a new last argument too (the step about the place of a call or a scan)." },
    { last := some 5
      what := "Proofs: that an assumption holds (`a.holds db`, in a witness or a counterexample, or as a premise) was a pair whose first half was about `absent`. It is a function now, from \"the declared tables are there\"."
      how := "`⟨by simp [a], proof⟩` becomes `fun _ => proof`, and `h.2` becomes `h there`." },
    { last := some 5
      what := "Proofs: a target with a FLOAT64 or ARRAY column. Such a value can change or fail when it is stored, so a proof speaks of the written rows."
      how := "Use `Closure.Goal.storedTables` and `Closure.StoredSteps.table` for `Closure.Goal.tables` and `Closure.Steps.table`. Show that every row can be written (`Row.write_cons_float`, `Row.write_cons_asIs`) and speak of the written rows (`Row.written_map`). For an array of FLOAT64, `Datum.write_floats` takes the place of `Datum.write_array`: it says that the array can be written, not that its elements stay the same (`obtain ⟨ys, h⟩ := …`). Finished examples in the repository: `ChurnScores/Proofs.lean` and `ReviewEmbeddings/Proofs.lean` in `testdata/shop/contracts/flowtract/Contracts`." },
    { last := some 5
      what := "Proofs: views and operations. The last node of a target that is a view of tables is a `.reading`, the query that reads the view. A materialized view inside the pipeline is two nodes of the model, and a column of it that is a FLOAT64 value or an array is `IF(RAND() < 0.5, <stored>, <computed>)` there, because stored rows and rows computed again differ (a NULL array is stored as an empty one, -0.0 as 0.0). A table that an operation makes under another name than its own is `<table>@after`."
      how := "`Closure.holds_view` speaks of `nodes.deliveryOf target` (before: `nodes.colsOf target`). Use `Closure.StoredSteps.reading` for the `.reading` and `Closure.Steps.kept` for the two nodes; a proof about such a column has to hold for either value." },
    { last := some 5
      who := "projects with a counterexample or a witness"
      what := "A run written out (`RunWorld`) has two more parts, the values of the built-in functions that the documentation leaves open: those that are the same in the whole run, and those that may differ from node to node. The callee of an assumed answer has the form it has in the contract. A run whose SQL uses the current date begins from 2000 to 2099. Every reading of an input has rows of its own."
      how := "Write `⟨fun _ => .ofDay 0 (by decide), .plain, answers, fun _ => .plain⟩` where it was `⟨fun _ => ⟨0, by decide⟩, answers⟩`, `callee := { fn := …, model := … }` in `answers`, and in `days` a day from 2000 on if the SQL reads the date. Give rows for every reading and for the plain name; those of the plain name equal the rows of one reading that happens in the case. Give none for `<table>@after`." },
    { last := none
      what := "Proofs are checked against the goals of this release. The plan of a query can have another form although its SQL is unchanged; a proof that writes a plan out does not fit then, and is refused."
      how := "Run `flowtract check --artifact proof` and correct the proofs it reports; then `flowtract verify` for every target. Take a plan that a proof writes out from the new goals module, or use the name the library has for it, such as `Batch.sourcePlan` for the rows of a dbt microbatch: the library moves such a name together with the conversion." },
    { last := none
      what := "A saved verification result belongs to the release that wrote it; one of another format is listed as unusable, one made under another semantics asks for a new verification."
      how := "If you keep saved results, write them again with `flowtract verify … --save-result <dir>`." },
    { last := none
      what := "The formats of the JSON output can have another version (the member `schema`)."
      how := "Adapt the programs that read it; CHANGELOG.md lists the versions and what changed." } ]

/-- **The steps a project needs**, by the development build it was written for; all of them if that is not known.

意味: 開発ビルド `build` のために書かれたプロジェクトに要る手順。どのビルドか分からなければ、すべて。 -/
def stepsFrom (build : Option Nat) : List Migration :=
  migrations.filter fun m => match m.last, build with
    | some l, some n => decide (n ≤ l)
    | _, _ => true

/-- 題名: upgrade が示す移行の手順から除かれるのは、プロジェクトの使うリリースより前のものにだけ要る手順である

**A step is left out only if it concerns older projects only**: a step of the list is shown unless it says that the last build
whose projects need it is before the build the project was written for.

変数:
* `build` — プロジェクトが使う開発ビルドの番号。分からなければ無い
* `m` — 移行の手順 -/
theorem upgrade_steps_complete (build : Option Nat) (m : Migration) (hm : m ∈ migrations) :
    m ∈ stepsFrom build ↔ ¬ ∃ last n, m.last = some last ∧ build = some n ∧ last < n := by
  simp only [stepsFrom, List.mem_filter, hm, true_and]
  cases m.last <;> cases build <;> simp

/-- The development build a revision of the formal package names (`lean-v0.1.0-dev.5`, before that `v0.1.0-dev.2`).

意味: 形式パッケージの版の名前が指す、開発ビルドの番号。 -/
def buildOf (rev : String) : Option Nat :=
  match rev.splitOn "v0.1.0-dev." with
  | ["", n] | ["lean-", n] => n.toNat?
  | _ => none

/-- **The build the project was written for**, as its `lakefile.toml` says it; none if it names no development build, or this
release already: then it is not known from which release the project comes.

意味: プロジェクトが使う開発ビルドの番号。`lakefile.toml` の形式パッケージの `rev` から読む。もうこのリリースを指しているとき（`upgrade` の後など）は、
どのリリースから来たか分からないので、無い。 -/
def projectBuild (tag : String) (ls : List String) : Option Nat := do
  let (l, _) ← (formalBlock ls).find? fun (l, _) => keyOf l == some "rev"
  let v := valueOf l
  let rev := String.ofList (v.toList.filter fun c => c != '"' && c != '\'')
  if rev == packageTag tag || rev == tag then none else buildOf rev

/-- The steps a project of the release before this one needs, as the numbered list of `CHANGELOG.md`; `scripts/WriteTables.lean`
writes it there, and the check of the tables compares it.

意味: 1 つ前のリリースのプロジェクトに要る手順を、`CHANGELOG.md` の番号付きの一覧にしたもの。 -/
def changelogSteps : String :=
  String.join ((stepsFrom (some 5)).zipIdx.map fun (m, k) => toString (k + 1) ++ ". " ++ m.what ++ " " ++ m.how ++ "\n")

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

/-- **What `upgrade` places**: nothing without `--apply yes`, and nothing unless the project requires the formal package from
the repository at a revision, which is the one of this release after the changes, and keeps its packages where Lake does
without a setting (`packagesDir`).

意味: `upgrade` が置くもの。`--apply yes` が無ければ何も置かない。 -/
def upgradePlace (r : Release) (apply : Bool) (p : ProjectFiles) (found : Found) : Except String Placement :=
  if !apply || p.lakefileLean then .error "" else
  match p.lakefileToml, r.tag with
  | some text, some tag =>
    let ls := linesOf text
    if (formalBlock ls).isEmpty || localPath ls || !hasRev ls then .error ""
    else if (text.splitOn "packagesDir").length > 1 then
      .error "The compiled modules of the package were not placed: lakefile.toml names a packagesDir."
    else placement tag ((edits tag ls).any (·.new.isSome)) found
  | _, _ => .error ""

/-- What `upgrade` says (exit code, printed text); what it writes is `upgradeWrites`. -/
def upgradeReport (r : Release) (inv : Cli.Invocation) (p : ProjectFiles) (found : Found) : Answer :=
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
      stop 0 "localPath" "the formal package is required by a local path; upgrade changes nothing (the path is the project's own choice). The steps of migrating a project are in CHANGELOG.md of the release. NOTHING WAS CHANGED."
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
        (if changes.isEmpty then "Nothing differs from " ++ tag ++ " in what upgrade changes." ++
            (if (upgradePlace r apply p found).toOption.isNone then " NOTHING WAS CHANGED." else "")
         else if apply then "CHANGED to " ++ tag ++ ": " ++ toString changes.length ++ " change(s) written; no other line of lakefile.toml was changed."
         else "change to " ++ tag ++ ": " ++ toString changes.length ++ " change(s) to make; NOTHING WAS CHANGED (give --apply yes to write them).") ++
        (if others && toolchainChanges r p then " The project requires other packages: their revisions are not changed and must suit the toolchain " ++ r.toolchain ++ " too (for Mathlib, a revision made for that toolchain)." else "") ++
        placeText (upgradePlace r apply p found)
      let build := projectBuild tag ls
      let needed := stepsFrom build
      let steps := needed.map fun m => m.since ++ ": " ++ m.what ++ " " ++ m.how
      let left := migrations.length - needed.length
      let stepsHead := match build with
        | some n => "Steps of migrating the project from v0.1.0-dev." ++ toString n ++ ", in this order" ++
            (if left = 0 then ":" else " (" ++ toString left ++ " step(s) that only projects of earlier releases need are left out):")
        | none => "Steps of migrating the project, in this order (lakefile.toml names no earlier development build, so all are listed; each says which projects need it):"
      { exit := 0, files := [], stderr := message ++ "\n"
        stdout := if json then
            renderJson (.obj [("schema", .str upgradeFormat), ("message", .str message), ("exit", nat 0),
              ("release", .str tag), ("packageRevision", .str (packageTag tag)), ("toolchain", .str r.toolchain),
              ("applied", .bool apply), ("changes", strs changes),
              ("compiledPackage", placeJson (upgradePlace r apply p found).toOption),
              ("migratesFrom", match build with | some n => .str ("v0.1.0-dev." ++ toString n) | none => .null),
              ("migrations", .arr (needed.map fun m => .obj [("since", .str m.since), ("what", .str m.what), ("how", .str m.how)]))]) ++ "\n"
          else String.join (([message, "", "Changes:"] ++ (if changes.isEmpty then ["  none"] else changes.map ("  " ++ ·)) ++
            ["", stepsHead] ++
              steps.zipIdx.map (fun (s, k) => "  " ++ toString (k + 1) ++ ". " ++ s)).map (· ++ "\n")) }

/-- **What `upgrade` answers**: the report, the files of `upgradeWrites` and the placement of `upgradePlace`.

意味: `upgrade` の答え。報告と、`upgradeWrites` が書くファイルと、`upgradePlace` が置くもの。 -/
def upgradeAnswer (r : Release) (inv : Cli.Invocation) (p : ProjectFiles) (found : Found := {}) : Answer :=
  { upgradeReport r inv p found with
    files := upgradeWrites r (inv.get .apply == some "yes") p
    place := (upgradePlace r (inv.get .apply == some "yes") p found).toOption }

/-- 題名: --apply yes が無ければ、upgrade は何も書かず、何も置かない

**Without `--apply yes` nothing is written and nothing is placed.** -/
theorem upgrade_without_apply_writes_nothing (r : Release) (inv : Cli.Invocation) (p : ProjectFiles) (found : Found)
    (h : inv.get .apply ≠ some "yes") : (upgradeAnswer r inv p found).files = [] ∧ (upgradeAnswer r inv p found).place = none := by
  have hb : (inv.get .apply == some "yes") = false := by simpa using h
  simp [upgradeAnswer, hb, upgradeWrites, upgradePlace, Except.toOption]

/-- 題名: upgrade が内容を書き換えるファイルは、lakefile.toml と lean-toolchain だけであり、lakefile.toml には、読んだ内容に名前の付いた変更だけを当てたものを書く（コンパイル済みのモジュールを置くことは、別の命題が述べる）

**The files whose content `upgrade` writes** (what it places: `upgrade_places_keeping`): only `lakefile.toml` and `lean-toolchain`, and the new `lakefile.toml` is
the one it read with exactly the changes `edits` names applied (`upgrade_edits_named`,
`upgrade_lakefile_keeps`). -/
theorem upgrade_files_named (r : Release) (inv : Cli.Invocation) (p : ProjectFiles) (found : Found)
    (f : String × String) (h : f ∈ (upgradeAnswer r inv p found).files) :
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

/-- 題名: upgrade がモジュールを置くために移すのは、以前のリリースのためにコンパイルされた形式パッケージの出力だけで、移す先の名前は使われていない

**What `upgrade` places and moves**: the modules go to the directory of the formal package only; what is there is moved, and
only when the run changes the revision of the package, to a name that is not taken. -/
theorem upgrade_places_keeping (r : Release) (inv : Cli.Invocation) (p : ProjectFiles) (found : Found)
    (q : Placement) (h : (upgradeAnswer r inv p found).place = some q) :
    q.into = compiledDir ∧
      ((compiledDir ∉ found.present ∧ q.aside = none) ∨
        ∃ text tag, p.lakefileToml = some text ∧ r.tag = some tag ∧
          (edits tag (linesOf text)).any (·.new.isSome) = true ∧
          q.aside = some (asideDir tag) ∧ asideDir tag ∉ found.present) := by
  change (upgradePlace r _ p found).toOption = some q at h
  unfold upgradePlace at h
  split at h
  · simp [Except.toOption] at h
  · split at h
    · rename_i text tag htext htag
      simp only at h
      split at h
      · simp [Except.toOption] at h
      · split at h
        · simp [Except.toOption] at h
        · cases hp : placement tag ((edits tag (linesOf text)).any (·.new.isSome)) found with
          | error e => simp [hp, Except.toOption] at h
          | ok x =>
            simp only [hp, Except.toOption, Option.some.injEq] at h
            subst h
            obtain ⟨h1, -, h2⟩ := placement_keeps _ _ _ _ hp
            exact ⟨h1, h2.imp id fun ⟨a, b, c⟩ => ⟨text, tag, htext, htag, a, b, c⟩⟩
    · simp [Except.toOption] at h

/-- 題名: init が作るプロジェクトにモジュールを置くことと、upgrade の答えがモジュールを置くと言うときに指定されたプロジェクトに置くことは、許可された作用である

**What the two operations place is permitted** (`Effects.allowed`), in the project the invocation names. -/
theorem placed_permitted (g : Effects.Grant) (project : String) (r : Release) (p : ProjectFiles) (found : Found) :
    (g.invocation.operation = .init → g.invocation.get .out = some project →
      Effects.allowed g (.placePackage project) = true) ∧
    (g.invocation.operation = .upgrade → g.invocation.get .project = some project →
      (upgradeAnswer r g.invocation p found).place ≠ none → Effects.allowed g (.placePackage project) = true) := by
  refine ⟨fun h1 h2 => by simp [Effects.allowed, h1, h2], fun h1 h2 h3 => ?_⟩
  have ha : g.invocation.get .apply = some "yes" :=
    Classical.byContradiction fun h => h3 (upgrade_without_apply_writes_nothing r g.invocation p found h).2
  simp [Effects.allowed, h1, h2, ha]

end Flowtract.Setup
