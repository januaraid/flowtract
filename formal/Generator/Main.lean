import Generator.Read
import Generator.Pretty
import Generator.Views
import Generator.Schemas
import Generator.Contracts
import Generator.Formal
import Generator.Structured
import Generator.Reading.Json
import Flowtract.Verify.Status
import Flowtract.Translate.Document
import Flowtract.ReadingBasis

/-!
# flowtract-model — the display model of the requirement catalog, as JSON

Reads the compiled modules of a Lean project, builds the display model with the
definitions of the formal specification (`Flowtract.Catalog.display`, run as they are)
and writes it as JSON for the renderer. Decides nothing about how it is shown.

    flowtract-model --root <Module> [--root ...] [--index <Constant>=<group> ...]
                    --lib <dir of .olean> --src <dir of .lean> --out <file or ->
                    [--targets <Constant>] [--goals <Constant>] [--project <Constant>]
                    [--import <Module> ...] [--path <dir> ...]
                    [--baseline-lib <dir> --baseline-src <dir> [--baseline-path <dir> ...]]
                    [--limit <n>]

`--out -` writes the model to the standard output (what `flowtract docs` uses: no file of the
model is ever made beside files of a person).

`--path` and `--baseline-path` name the directories with the compiled modules of the
packages the project (the baseline) requires; they are looked in after `--lib`
(`--baseline-lib`). What a module
of a package declares is an external declaration of the catalog.

A constant given with `--index` is a list of requirements in the project's own structure
(`Generator.Read.readIndex`) or the requirement systems of a verification
(`List Flowtract.Spec.System`, `Generator.Structured`). `--project` names a constant of type
`Flowtract.Describe.OverviewText` that describes the project. `--import` loads a module the
catalog is not about (one that defines a named constant).

Structured descriptions (`Flowtract.Describe`) are additional members of the output, present
only where something structured is written: `description` of a requirement, a condition
(member of `parts`), a purpose, a verification target and a declaration, and
`projectDescription`. A description is a list of sections, each with its `role` and, by
kind, `blocks` (`["h", text]`, `["p", text]`, `["ul", [text, ...]]`), `who` / `situation` /
`wants`, or `checks` (`{"what", "how"}`, `how` is null where no example is written). The
text `about` beside it holds the same content as one plain text. `words` gives the labels of
the roles and of the names of notes the model itself uses. `descriptionProblems` lists the
problems of how things are described (`Flowtract.Describe.Check.problems`): they concern the
display only and are no diagnostics.

A second mode reads the declared schemas of the external input tables of a project and
prints them as one JSON document (`flowtract-schemas/1`, `Flowtract.Schema.toJson`) on the
standard output:

    flowtract-model --root <Module> [--root ...] --lib <dir of .olean> [--path <dir> ...]
                    [--formal <dir> ...] [--run <dir> [--as-found <dir> ...]]
                    --schemas <Constant> [--contracts <Constant>]

With `--contracts`, a second line follows: the contracts of external processing that the constant lists
(`flowtract-contracts/3`, `Flowtract.Translate.contractsJson`, read by `Generator.Contracts`).

The constant is read as a literal, without evaluating any code of the project
(`Generator.Schemas`). The modules of the project import the formal package
(`Flowtract.Schema`); its compiled modules are the ones the project was compiled against: they
are looked for in the directories given with `--path` and in those of `LEAN_PATH`, which
`flowtract` hands over as `lake env` prints it. This program brings no compiled modules of its own. A loaded module that has the name of a module of the
formal package this program was built with must be that compiled module, wherever it was
read from, and a directory given with `--formal` — a package the project requires by a
local path under the name of the formal package, whose compiled modules are used as
found — must hold no other module (`Generator.Formal.check`); otherwise the mode ends
with 3 and the word `formalPackageNotOfThisTool`. With `--run` (the directory of the run
in the build area of Flowtract) every loaded module must have been read from inside that
directory, a directory given with `--as-found` (a package used as found), a directory given
with `--path` or the Lean distribution (`Generator.Formal.strayModule`);
otherwise the mode ends with 3 and the word `moduleNotOfThisRun`. Exit codes as below; a constant that is missing or is
not a literal is 3; a project that imports the formal package when no directory has its
compiled modules is 5 (this very run compiled the project against them, so they went away since); and so is a compiled file that is there and cannot be read
(`unreadable`): in this mode it was compiled by this very run, in the build area of Flowtract, so its state is not the
input of the user. `flowtract-verify` ends with 5 for the same event.

Exit codes:

* 0 — the model was written.
* 2 — usage: the arguments are wrong. Nothing was read.
* 3 — the project given cannot be used: a compiled module of the project (or of the
  baseline) is missing or cannot be loaded, a constant named by the arguments is missing
  or has not the expected form, a source or build-record file of the project cannot be
  read, or the project contains something this version does not write (requirement
  artifacts of final tables).
* 5 — the generator's own processing failed, or the environment it needs is not there:
  the Lean toolchain or the modules of the Lean distribution cannot be found or loaded,
  the output file cannot be written, or an exception was raised after the project had been
  loaded and extracted (notation, views). **A required toolchain that is not installed is
  a problem of the execution environment and ends with 5** (owner decision 2026-12-12,
  fifth directive); it is not unusable input (3).

5 is used only where the cause is not the project given. Where the two cannot be told
apart, the code is 3; these cases are:

* Loading the project's modules also loads the modules of the Lean distribution they
  import. A missing or unreadable distribution module at this point is reported like a
  missing project module (3).
* A compiled file of the project that is there and cannot be read. Without `--schemas` the modules are those the caller
  hands over, so a damaged one is unusable input (3); with `--schemas` see above (5).
* An exception during the extraction is reported as 3, also when its cause is a defect of
  the extraction and not the project's files.

Two cases are classified 5 although the project has a part in them:

* The modules `Init` and `Std` of the distribution are loaded through the same search path
  as the project's library directory, so a library directory that itself contains modules
  of these names could make that step fail.
* The Lean toolchain is the one `LEAN_SYSROOT` names. `flowtract` sets it to the toolchain
  it runs this program with, which is the one this program was built with, whatever
  toolchain the project names: a project compiled with another version is refused (3), its
  compiled modules have another header. Started by hand without the variable, this
  program asks the `lean` command for its prefix; if that fails, for example because the
  toolchain a `lean-toolchain` file names is not installed, the code is 5: a toolchain
  that is not installed is a matter of the execution environment.

Any other way the process ends (a crash, a signal) is not an exit code of this program;
the caller treats it as a failure of the generator.
-/

open Lean
open Flowtract Flowtract.Catalog

namespace Generator

/-! ## JSON -/

def q (s : String) : String := (Json.str s).compress

def arr (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"

def obj (kvs : List (String × String)) : String :=
  "{" ++ ",".intercalate (kvs.map fun (k, v) => q k ++ ":" ++ v) ++ "}"

def opt {α : Type} (f : α → String) : Option α → String
  | some a => f a
  | none => "null"

def bool (b : Bool) : String := if b then "true" else "false"

def strs (xs : List String) : String := arr (xs.map q)

def pairs (xs : List (String × String)) : String := arr (xs.map fun (a, b) => arr [q a, q b])

def bkJ : BinderKind → String
  | .default => "0" | .implicit => "1" | .strictImplicit => "2" | .instImplicit => "3"

/-- The complete form as one text: the tokens in order, separated by a space; a word of
the notation as it is, a text of the term in double quotes (escaped as in JSON), a
number in digits. The three kinds cannot be confused, and a quoted text ends at its
closing quote, so the tokens are recovered from the text. -/
def toksJ (ts : List Tok) : String := Id.run do
  let mut a := ""
  let mut first := true
  for t in ts do
    if !first then a := a ++ " "
    first := false
    match t with
    | .sym s => a := a ++ s
    | .str s => a := a ++ q s
    | .nat n => a := a ++ toString n
  return q a

def kindJ (k : DeclKind) : String := q (kindWord k)

/-- Lines of a paragraph put together: no blank between two lines where either side of
the break is not ASCII (Japanese text), one blank otherwise. -/
def joinLines : List String → String
  | [] => ""
  | [l] => l
  | l :: m :: rest =>
    let ascii (c : Option Char) := match c with | some c => c.toNat < 128 | none => false
    l ++ (if ascii l.back? && ascii m.front? then " " else "") ++ joinLines (m :: rest)

/-- What the author wrote about a declaration in its documentation comment, by the
conventions of docs/lean-spec-conventions.md: a paragraph that starts with `意味:` (what
it stands for), one that starts with `例:` (a concrete example), and after a line
`変数:` one line per variable, `* \`name\` — role。例: example`. Only what is written is
taken; nothing is derived from names or types. `null` where there is none of them. -/
def aboutJ (doc : Option String) : String :=
  match doc with
  | none => "null"
  | some d =>
    let lines := (d.splitOn "\n").map fun l => l.trimAscii.toString
    let para (keys : List String) : Option String :=
      match lines.dropWhile (fun l => !keys.any (fun k => l.startsWith k)) with
      | [] => none
      | l :: rest =>
        let key := (keys.find? (fun k => l.startsWith k)).getD ""
        some (joinLines (((l.drop key.length).toString.trimAscii.toString :: rest.takeWhile (· ≠ "")).filter (· ≠ "")))
    -- the reader of the description check (`Describe.Doc.sections`): wrapped lines joined,
    -- several variables of one line (`` `a`、`b` ``) split
    let vs := (Flowtract.Describe.Doc.sections d).flatMap fun sec => match sec.content with
      | .variables vs => vs.flatMap fun v => (Flowtract.Describe.Doc.Variable.names v).map fun name =>
          arr [q name, q v.role, if v.ex.isEmpty then "null" else q v.ex]
      | _ => []
    let mean := para ["意味:", "意味："]
    let ex := para ["例:", "例："]
    if mean.isNone && ex.isNone && vs.isEmpty then "null"
    else obj [("mean", opt q mean), ("ex", opt q ex), ("vars", arr vs)]

/-! ### Structured descriptions -/

def blockJ : Describe.Block → String
  | .heading t => arr [q "h", q t]
  | .paragraph t => arr [q "p", q t]
  | .list items => arr [q "ul", strs items]

def sectionJ (s : Describe.Section) : String :=
  obj (("role", q s.role.key) ::
    match s.content with
    | .text bs => [("blocks", arr (bs.map blockJ))]
    | .scene c => [("who", q c.who), ("situation", q c.situation), ("wants", q c.wants)]
    | .confirm cs => [("checks", arr (cs.map fun c =>
        obj [("what", q c.what), ("how", if c.how.isEmpty then "null" else q c.how)]))]
    | .variables vs => [("variables", arr (vs.map fun v => arr [q v.name, q v.role, q v.ex]))])

/-- The member `description`, or no member where nothing structured is written. -/
def describedJ (d : Describe.Description) : List (String × String) :=
  if d.isEmpty then [] else [("description", arr (d.map sectionJ))]

/-- The free text and the structured description of one thing: `about` is the whole as one
text (the free text, unchanged, where nothing structured is written). -/
def aboutJs (about : String) (d : Describe.Description) : List (String × String) :=
  ("about", q (Describe.Ja.shown about d)) :: describedJ (Describe.Ja.whole about d)

def propositionJ (p : PropositionInfo) : String :=
  obj [("id", q p.id), ("kind", q p.kind), ("statement", q p.statement),
    ("assumptions", strs p.assumptions)]

/-- The labels of the words the model uses: the roles, the parts of a usage scene, the names
of the notes of a requirement system. -/
def wordsJ : String :=
  pairs (Describe.Role.all.map (fun r => (r.key, Describe.Ja.heading r)) ++
    [("who", Describe.Ja.who), ("situation", Describe.Ja.situation),
     ("wants", Describe.Ja.wants), ("how", Describe.Ja.how),
     (Describe.Check.commonAssumptionsNote, Describe.Ja.commonAssumptions),
     (Describe.Check.assumptionsNote, Describe.Ja.assumptions)])

def descriptionProblemJ (p : Describe.Check.Problem) : String :=
  obj [("kind", q p.kind), ("subject", strs p.subject), ("fault", q p.fault.key),
    ("about", q p.fault.subject), ("text", q p.fault.describe)]

def linesJ (c : Decl) : String := opt (fun (a, b) => arr [toString a, toString b]) c.lines

/-- What a person wrote about a declaration, and where. -/
def textsJ (c : Decl) : List (String × String) :=
  let e := c.entry
  [("name", q e.name), ("kind", kindJ e.kind), ("module", q c.module), ("lines", linesJ c),
    ("external", bool c.external), ("parent", opt q c.parent),
    ("source", opt q e.source), ("doc", opt q e.doc), ("title", opt q e.title), ("about", aboutJ e.doc)] ++
    describedJ ((e.doc.map Describe.Doc.others).getD [])

/-- A declaration as the display model shows it (`Shown`): `shown` says which of the three it is. -/
def declJ (printedOf readingOf viewsOf : Std.HashMap String String) : Shown → String
  | .named c why =>
    let (form, source) := match why with
      | .apart owner => ("", owner)
      | .readOff f o => (f.key, o)
    obj [("shown", q "name"), ("name", q c.entry.name), ("kind", kindJ c.entry.kind), ("module", q c.module),
      ("lines", linesJ c), ("external", bool c.external), ("parent", opt q c.parent), ("form", q form), ("from", q source),
      ("pp", printedOf[c.entry.name]?.getD "null")]
  | .texts c generated => obj (("shown", q "texts") :: textsJ c ++ [("generated", strs generated)])
  | .content v =>
    let c := v.decl
    let e := c.entry
    obj ([("shown", q "content"),
      ("pp", printedOf[e.name]?.getD "null"), ("reading", readingOf[e.name]?.getD "null"), ("views", viewsOf[e.name]?.getD "null")] ++
      textsJ c ++
      [("digest", q c.digest), ("axioms", strs c.axioms),
      ("attributes", pairs e.attributes),
      ("members", strs e.members),
      ("typeForm", toksJ v.typeForm), ("valueForm", opt toksJ v.valueForm),
      ("references", arr (v.references.map fun (n, d) => arr [q n, bool d.isSome])),
      ("through", opt (fun t => arr (t.map fun (n, d) => arr [q n, bool d.isSome])) v.through),
      ("compiled", strs c.compiled),
      ("dependenciesAvailable", bool v.dependencies.isSome),
      ("usedBy", strs v.usedBy), ("generated", strs v.generated)])

def diagnosticJ : Diagnostic → String
  | .reported p => obj [("kind", q "reported"), ("what", q p.kind), ("subject", q p.subject),
      ("detail", q p.detail)]
  | .noSource d => obj [("kind", q "no-source"), ("subject", q d)]
  | .unresolved d n => obj [("kind", q "unresolved"), ("subject", q d), ("name", q n)]
  | .noDependencies d => obj [("kind", q "no-dependencies"), ("subject", q d)]
  | .missingStatement i n => obj [("kind", q "missing-statement"), ("subject", q i), ("name", q n)]
  | .noModule d => obj [("kind", q "no-module"), ("subject", q d)]

/-- `named`: per condition the names of its propositions as the index gives them; those that could not be read
(`GeneralItem.missing`) are shown with the condition. -/
def itemJ (g : GeneralItem) (named : List (List String) := []) : String :=
  obj ([("id", q g.id), ("title", q g.title), ("group", q g.group),
    ("attributes", pairs g.attributes), ("statements", strs g.statements),
    ("category", q g.category), ("purpose", q g.purpose), ("subject", q g.subject),
    ("parts", arr (g.parts.zipIdx.map fun (p, k) =>
      let missing := (named[k]?.getD []).filter (g.missing.contains ·)
      obj (("title", q p.title) :: aboutJs p.about p.description ++
        [("statements", strs p.statements)] ++
        (if missing.isEmpty then [] else [("missing", strs missing)]) ++
        (if p.propositions.isEmpty then [] else
          [("propositions", arr (p.propositions.map propositionJ))])))),
    ("notes", arr (g.notes.map fun n => arr [q n.1, strs n.2])), ("target", q g.target)] ++
    describedJ g.description ++
    (if g.description.isEmpty then [] else
      [("descriptionText", q (Describe.Ja.plain g.description))]))

def refJ (r : ItemRef) : String := arr [q r.target, q r.id]

def keyJ (g : GeneralItem) : String := arr [q g.group, q g.target, q g.id]

def goalJ (g : Purpose) : String :=
  obj ([("id", q g.id), ("title", q g.title)] ++ aboutJs g.about g.description.sections ++
    [("parent", q g.parent), ("requirements", arr (g.requirements.map refJ)),
     ("targets", strs g.targets), ("kind", q g.kind)])

/-- The output columns a specification states, in order: name and type of each. -/
def columnsJ (cs : List Flowtract.OutputColumn) : String :=
  arr (cs.map fun c => arr [q c.name, q (c.type.text)])

def targetJ (t : TargetInfo) : String :=
  obj ([("name", q t.name), ("title", q t.title)] ++ aboutJs t.about t.description.sections)

def problemJ : OutlineProblem → String
  | .duplicateItem g t i => obj [("kind", q "duplicate-item"), ("group", q g), ("target", q t), ("id", q i)]
  | .duplicateTarget n => obj [("kind", q "duplicate-target"), ("target", q n)]
  | .duplicateGoal i => obj [("kind", q "duplicate-goal"), ("goal", q i)]
  | .missingParent g p => obj [("kind", q "missing-parent"), ("goal", q g), ("parent", q p)]
  | .notRooted g => obj [("kind", q "not-rooted"), ("goal", q g)]
  | .missingRequirement g r => obj [("kind", q "missing-requirement"), ("goal", q g), ("ref", refJ r)]
  | .ambiguousRequirement g r => obj [("kind", q "ambiguous-requirement"), ("goal", q g), ("ref", refJ r)]
  | .unknownTarget g t => obj [("kind", q "unknown-target"), ("goal", q g), ("target", q t)]

def itemChangeJ : ItemChange → String
  | .title => q "title" | .category => q "category" | .purpose => q "purpose"
  | .subject => q "subject"
  | .attributes => q "attributes" | .notes => q "notes" | .guarantees => q "guarantees"
  | .statements => q "statements" | .description => q "description" | .premises => q "premises"
  | .premisePlacement => q "premisePlacement" | .unread => q "unread"

def substanceJ : Substance → String
  | .conditionRemoved => q "conditionRemoved" | .unformalized => q "unformalized"
  | .propositions => q "propositions" | .premises => q "premises" | .unread => q "unread"
  | .conditionAdded => q "conditionAdded" | .formalized => q "formalized" | .supporting => q "supporting"
  | .outputColumns => q "outputColumns" | .inputSchemas => q "inputSchemas"
  | .outputColumnsUnread => q "outputColumnsUnread" | .inputSchemasUnread => q "inputSchemasUnread"
  | .externalContracts => q "externalContracts" | .externalContractsUnread => q "externalContractsUnread"

def reviewGroupJ : ReviewGroup → String
  | .guarantee => q "guarantee" | .unconfirmed => q "unconfirmed" | .affected => q "affected" | .text => q "text"
  | .target => q "target"

def partChangeJ : PartChange → String
  | .about => q "about" | .premises => q "premises" | .statements => q "statements"
  | .formalized => q "formalized" | .unformalized => q "unformalized"

/-- A condition as the difference shows it: as written, its statements by the name of the
declaration that has that content identity (in the set the condition is from). -/
def conditionJ (names : Std.HashMap String String) (p : Part) : String :=
  obj (("title", q p.title) :: aboutJs p.about p.description ++
    [("statements", strs (p.statements.map fun s => names[s]?.getD s))])

/-- Which parts of a description differ, as (heading of the role, what happened to it). A free
text of the earlier form counts as a part of its own. -/
def rolesJ (oa : String) (o : Describe.Description) (na : String) (n : Describe.Description) : String :=
  let all (about : String) (d : Describe.Description) : Describe.Description :=
    if about.isEmpty then d else ⟨.unstructured, .text [.paragraph about]⟩ :: d
  pairs ((Describe.roleChanges (all oa o) (all na n)).map fun (r, k) => (Describe.Ja.heading r, k.key))

/-- The difference of the conditions of a changed requirement (`Catalog.conditionDelta`). A
difference of the assumptions of a proposition is told per proposition (`premiseMoves`), not a
second time here. Of a changed condition also which statements it no longer names and which it names newly
(`Catalog.change`, by content identity). -/
def conditionsJ (oldN newN : Std.HashMap String String) (d : PartDelta) : String :=
  obj [("added", arr (d.added.map (conditionJ newN))),
    ("removed", arr (d.removed.map (conditionJ oldN))),
    ("changed", arr ((d.changed.map fun (o, n, ks) => (o, n, ks.filter (· != PartChange.premises))).filterMap fun (o, n, ks) =>
      if ks.isEmpty then none else
      let c := change o.statements n.statements
      some <| obj [("old", conditionJ oldN o), ("new", conditionJ newN n),
        ("kinds", arr (ks.map partChangeJ)),
        -- what differs is only what is written for people
        ("text", bool (ks.all (·.ofText))),
        ("roles", rolesJ o.about o.description n.about n.description),
        ("statementsRemoved", strs (c.removed.map fun s => oldN[s]?.getD s)),
        ("statementsAdded", strs (c.added.map fun s => newN[s]?.getD s))]))]

def purposeChangeJ : PurposeChange → String
  | .kind => q "kind" | .title => q "title" | .about => q "about" | .parent => q "parent"
  | .requirements => q "requirements" | .targets => q "targets"

/-- The difference of the outline of purposes (`Catalog.goalDelta`). Of a changed entry
also which requirements it no longer refers to and which it refers to newly
(`Catalog.change`). -/
def goalsJ (d : PurposeDelta) : String :=
  obj [("added", arr (d.added.map goalJ)), ("removed", arr (d.removed.map goalJ)),
    ("changed", arr (d.changed.map fun (o, n, ks) =>
      let c := change o.requirements n.requirements
      obj [("old", goalJ o), ("new", goalJ n), ("kinds", arr (ks.map purposeChangeJ)), ("text", bool (ks.all (·.ofText))),
        ("requirementsRemoved", arr (c.removed.map refJ)),
        ("requirementsAdded", arr (c.added.map refJ))]))]

def declChangeJ : DeclChange → String
  | .kind => q "kind" | .body => q "body" | .signature => q "signature"
  | .variables => q "variables" | .premises => q "premises"
  | .conclusion => q "conclusion" | .conclusionUnconfirmed => q "conclusion-unconfirmed"
  | .arrangement => q "arrangement"
  | .members => q "members" | .title => q "title"

/-- A statement of a requirement. What is shown of it is the declaration with this
content identity, which is written once, with its module; here: the identity and the name
of that declaration. -/
def statementJ (names : Std.HashMap String String) (s : StatementView) : String :=
  obj [("digest", q s.digest),
    ("name", opt q names[s.digest]?),
    ("available", bool s.available)]

/-! ## Paths of references

For a requirement that is itself unchanged while something below it differs: which
changed declarations it reaches, each with a path of references from one of its
statements. The search is a breadth-first search over the references of the extracted
declarations; a path is written only if `Catalog.isChain` accepts it. -/

structure Cause where
  name : String
  /-- "changed", "added" (in the new set), "removed" (reached in the old set). -/
  change : String
  path : List String
  /-- It is reached from an assumption of the requirement: a premise rests on it. -/
  premise : Bool := false

def refsOf (table : Std.HashMap String Decl) (n : String) : List String :=
  match table[n]? with
  | some c => if c.external then [] else c.entry.refs.eraseDups
  | none => []

/-- From the start names: every reached name with the name it was reached from. -/
partial def search (table : Std.HashMap String Decl) (start : List String) :
    Std.HashMap String (Option String) := Id.run do
  let mut seen : Std.HashMap String (Option String) := {}
  let mut queue : Array String := #[]
  for s in start do
    if !seen.contains s then
      seen := seen.insert s none
      queue := queue.push s
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    for r in refsOf table n do
      if !seen.contains r then
        seen := seen.insert r (some n)
        queue := queue.push r
  return seen

partial def pathTo (seen : Std.HashMap String (Option String)) (n : String) (acc : List String) :
    List String :=
  match seen[n]? with
  | some (some p) => pathTo seen p (n :: acc)
  | _ => n :: acc

def causesIn (table : Std.HashMap String Decl) (start : List String)
    (marks : List (String × String)) : List Cause :=
  let seen := search table start
  marks.filterMap fun (n, change) =>
    if seen.contains n then
      let path := pathTo seen n []
      if isChain (refsOf table) path then some { name := n, change, path } else some { name := n, change, path := [] }
    else none

def causeJ (c : Cause) : String :=
  obj [("name", q c.name), ("change", q c.change), ("path", strs c.path), ("premise", bool c.premise)]

structure Compared where
  old : Extraction
  /-- The concise notation of declarations of the old set. -/
  printed : Std.HashMap String String
  /-- The constants the catalog was asked to read (index, targets, goals, project) and, where the
  input schemas were compared, the ones that declare them. -/
  shown : List String := []
  /-- The assumptions of the requirements with the tables they declare (`assumptionTables`). -/
  tables : List (String × Option (List String)) := []
  /-- The readings of the old set, as the lines of `readingJ`: of the declarations whose content changed, and of the
  propositions of requirements that are the same and read differently. -/
  readings : List (String × String) := []
  /-- The sides whose readings could not be made, in words: the page then says that none was compared. -/
  unmade : List String := []
  /-- Of each unchanged proposition in `readings`, what its reading rests on and differs (`Flowtract.ReadingBasis.under`). -/
  under : List (String × List Flowtract.ReadingBasis.Under) := []
  /-- The unchanged propositions of requirements of which one side only has a reading, with the side that has none (`old`, `new`). -/
  oneSided : List (String × String) := []

/-- The constant at the head of a type, if it has one. -/
def tmHead : Tm → Option String
  | .const n _ => some n
  | .app f _ => tmHead f
  | .mdata _ e => tmHead e
  | _ => none

/-- **Whether a declaration is display vocabulary**: its type is a type of the readings
(`Flowtract.Reading.Phrase`, `VariableNames`, `Alias`, `Keep`, …), written with `reading_phrase`,
`reading_noun`, `reading_names` and the like. Such a declaration says how a proposition is read to
people; the verifier never reads it. The difference lists it apart from the definitions and
theorems of the specification. -/
def isDisplayVocabulary (c : Decl) : Bool :=
  (tmHead c.entry.type).any (·.startsWith "Flowtract.Reading.")

/-- A column type in full: the fields of a STRUCT with their modes, the element of a RANGE. -/
partial def typeText : Flowtract.Schema.ColType → String
  | .struct fs => "STRUCT<" ++ ", ".intercalate (fs.map fun
      | .mk n t m => n ++ " " ++ typeText t ++ (if m == .nullable then "" else " " ++ m.name)) ++ ">"
  | .range t => "RANGE<" ++ typeText t ++ ">"
  | t => t.name

/-- How the declared input schemas differ, per table and column (`Flowtract.Schema.compare`), and
whether that is a changed premise (`Comparison.premiseChanged`). `tablesOf`: the assumptions of the
requirements with the tables they declare; none where they could not be read. -/
def schemasJ (tablesOf : List (String × Option (List String))) (s : Flowtract.Schema.Comparison) : String :=
  let warn := ("premiseChanged", bool s.premiseChanged)
  match s with
  | .notCompared o n => obj [("compared", bool false), warn, ("oldWhy", opt q o), ("newWhy", opt q n)]
  | .compared ts =>
    let side (old new : Bool) : String := if !old then q "added" else if !new then q "removed" else q "changed"
    let column (c : Flowtract.Schema.Column) : String := obj [
      ("type", q (typeText c.type ++ (if c.params.isEmpty then "" else "(" ++ ", ".intercalate (c.params.map toString) ++ ")") ++
        (c.collation.elim "" (" COLLATE " ++ ·)) ++ (if c.pseudo then " (pseudo column)" else ""))), ("mode", q c.mode.name)]
    obj [("compared", bool true), warn,
      ("undetermined", strs (if s.premiseChanged then (tablesOf.filter (·.2.isNone)).map (·.1) else [])), ("tables", arr (ts.map fun t =>
      obj [("table", q t.table), ("change", side (!t.old.isEmpty) (!t.new.isEmpty)), ("positionsMoved", bool t.positionsMoved),
        ("expires", q (let was := t.old.map (·.expires); let is := t.new.map (·.expires)
          let rows := if was == is then []
            else if !was.any (·.loses) then ["古い分割の行が期限で消えるという宣言が加わった"]
            else if !is.any (·.loses) then ["古い分割の行が期限で消えるという宣言が無くなった"]
            else ["期限で消えうる行の宣言（分割の列、単位、期限）が変わった"]
          let outside := if t.old.map (·.external) == t.new.map (·.external) then []
            else if t.new.any (·.external) then ["外部テーブルであるという宣言が加わった"] else ["外部テーブルであるという宣言が無くなった"]
          if t.old.isEmpty || t.new.isEmpty then "" else "。".intercalate (rows ++ outside))),
        ("premises", strs ((tablesOf.filter fun a => (a.2.getD []).contains t.table).map (·.1))),
        ("columns", arr (if t.old.isEmpty || t.new.isEmpty then [] else t.columns.map fun (n, o, w) =>
          obj [("name", q n), ("change", side (!o.isEmpty) (!w.isEmpty)),
            ("old", arr (o.map column)), ("new", arr (w.map column))]))]))]

def calleeJ (c : Flowtract.DeclaredContracts.Entry) : String := obj [("function", q c.function), ("model", opt q c.model)]

/-- The contracts of external processing a project declares, or why they could not be read. -/
def contractsJ : Flowtract.DeclaredContracts.Declared → String
  | .none => "null"
  | .unread w => obj [("why", q w), ("contracts", arr [])]
  | .contracts cs => obj [("why", "null"), ("contracts", arr (cs.map fun c => obj [("name", q c.name), ("callee", calleeJ c)]))]

/-- How the declared contracts differ (`Flowtract.DeclaredContracts.compare`). -/
def contractChangesJ (c : Flowtract.DeclaredContracts.Comparison) : String :=
  let warn := ("premiseChanged", bool c.premiseChanged)
  match c with
  | .notCompared o n => obj [("compared", bool false), warn, ("oldWhy", opt q o), ("newWhy", opt q n), ("contracts", arr [])]
  | .compared cs => obj [("compared", bool true), warn, ("contracts", arr (cs.map fun d => obj [("name", q d.name),
      ("change", q (if d.old.isEmpty then "added" else if d.new.isEmpty then "removed" else "changed")),
      ("old", opt calleeJ d.old.head?), ("new", opt calleeJ d.new.head?)]))]

def diffJ (x : Extraction) (cmp : Compared) (disp : Display) (d : Diff) : String :=
  let old := cmp.old
  let newT := nameTable x
  let oldT := nameTable old
  let nameOf (t : Extraction) : Std.HashMap String String :=
    t.decls.foldl (fun m c => m.insertIfNew c.digest c.entry.name) {}
  let newN := nameOf x
  let oldN := nameOf old
  let dc := disp.declChanges.getD ⟨[], [], []⟩
  -- a declaration of the Lean distribution is not a cause that is looked at
  let own (t : Std.HashMap String Decl) (n : String) : Bool :=
    (t[n]?).any fun c => !(c.external && ofDistribution c.module)
  -- one that is only referred to newly, or no more, says nothing beyond the declaration that does so
  let marksNew := dc.changed.map (·, "changed") ++ (dc.added.filter (own newT)).map (·, "added")
  let marksOld := dc.changed.map (·, "changed") ++ (dc.removed.filter (own oldT)).map (·, "removed")
  let namesOf (names : Std.HashMap String String) (ds : List Digest) : List String :=
    ds.map fun s => names[s]?.getD s
  -- what a requirement reaches from its statements and from its premises (`GeneralItem.roots`); a
  -- declaration reached from both is listed once, as one a premise rests on, with that path
  let causes (t : Std.HashMap String Decl) (names : Std.HashMap String String)
      (g : GeneralItem) (marks : List (String × String)) : List Cause :=
    let ofPremises := causesIn t (namesOf names g.premises) marks
    ofPremises.map ({ · with premise := true }) ++
      (causesIn t (namesOf names g.statements) marks).filter fun c => !ofPremises.any (·.name == c.name)
  -- the changed, added and removed declarations that are themselves a premise of a listed requirement
  let premiseNames : Std.HashSet String := Std.HashSet.ofList
    (x.index.flatMap (·.premises) ++ old.index.flatMap (·.premises))
  -- what was found below a requirement, besides its own statements and premises, which are named as
  -- changes of the requirement; which requirements are listed is the specification's (`Diff.impacts`)
  let impactJ (p : ItemImpact) : String :=
    let below (t : Std.HashMap String Decl) (names : Std.HashMap String String) (g : GeneralItem)
        (marks : List (String × String)) : List Cause :=
      let roots := namesOf names g.roots
      (causes t names g marks).filter fun c => !roots.contains c.name
    let now := below newT newN p.new marksNew
    let found := now ++ (below oldT oldN p.old marksOld).filter fun c => !now.any (·.name == c.name)
    obj [("key", keyJ p.new), ("impact", q (if p.impact == .unconfirmed then "unconfirmed" else "affected")),
      -- why not confirmed: its statements and assumptions that could not be read; none: the
      -- dependencies of something below it are not available
      ("missing", strs (p.old.missing ++ p.new.missing).eraseDups),
      ("causes", arr ((found.filter fun c => own newT c.name || own oldT c.name).map causeJ))]
  -- the remarks without those that repeat the assumptions, which are told per proposition
  let remarks (g : GeneralItem) : List (String × List String) :=
    g.notes.filter fun m => m.1 != Describe.Check.commonAssumptionsNote && m.1 != Describe.Check.assumptionsNote
  let kindsOf (o n : GeneralItem) (ks : List ItemChange) : List ItemChange :=
    if remarks o == remarks n && (ks.contains .premises || ks.contains .premisePlacement || ks.contains .statements)
    then ks.filter (· != .notes) else ks
  let item (g : GeneralItem) : String := obj [("item", itemJ { g with notes := remarks g })]
  -- a proposition without a counterpart of its identifier and kind, with the assumptions it has
  let unpaired (a b : GeneralItem) : String := arr ((unpairedPropositions a b).map fun p =>
    obj [("id", q p.id), ("statement", q p.statement), ("premises", strs (a.premisesOf p).eraseDups)])
  let delta := disp.itemDelta.getD ⟨[], [], []⟩
  -- which goals refer to a requirement, where that differs (`Catalog.linkChanges`)
  let links := (linkChanges (projectOf old) (projectOf x)).map fun (g, a, b) =>
    obj [("key", keyJ g), ("old", strs a), ("new", strs b)]
  -- of the old set: written by a person in a module of the set, as the catalog data tells
  -- it of the new set (not generated by Lean, not outside the extracted modules)
  let written (c : Decl) : Bool := c.parent.isNone && old.modules.any (·.name == c.module)
  obj [("added", arr (delta.added.map item)),
    ("removed", arr (delta.removed.map item)),
    ("changed", arr (delta.changed.map fun (o, n, ks) =>
      -- the statements it no longer has and those it has newly, by content identity (one
      -- that several conditions name is listed once)
      let c := change o.statements n.statements
      -- the same of the assumptions: one whose content changed is in both
      let a := change o.premises n.premises
      obj [("old", item o), ("new", item n), ("kinds", arr ((kindsOf o n ks).map itemChangeJ)),
        ("roles", rolesJ "" o.description "" n.description),
        -- which kinds concern only what is written for people
        ("textKinds", arr (((kindsOf o n ks).filter (·.ofText)).map itemChangeJ)),
        ("statementsRemoved", strs (c.removed.eraseDups.map fun s => oldN[s]?.getD s)),
        ("statementsAdded", strs (c.added.eraseDups.map fun s => newN[s]?.getD s)),
        ("premisesRemoved", strs (a.removed.eraseDups.map fun s => oldN[s]?.getD s)),
        ("premisesAdded", strs (a.added.eraseDups.map fun s => newN[s]?.getD s)),
        ("propositionsRemoved", unpaired o n), ("propositionsAdded", unpaired n o),
        ("premiseMoves", arr ((premiseMoves o n).map fun m => obj [("proposition", q m.proposition),
          ("kind", q m.kind),
          ("statement", opt q ((n.propositions.find? fun p => p.id == m.proposition && p.kind == m.kind).map (·.statement))), ("added", strs m.added), ("removed", strs m.removed)])),
        ("conditions", conditionsJ oldN newN (conditionDelta o n)),
        ("conditionsRearranged", bool (conditionsRearranged o n))])),
    ("impacts", arr (d.impacts.map impactJ)),
    -- every requirement of both sets with a difference, once, with the group it is looked at for and what bears on its guarantee
    ("review", arr ((reviewList (projectOf old) (projectOf x) old.schemas x.schemas old.contracts x.contracts d).map fun e =>
      obj [("key", keyJ e.new), ("group", reviewGroupJ e.group), ("substance", arr (e.changes.map substanceJ))])),
    ("premiseTables", strs ((disp.schemas.map (·.premiseTables)).getD [])),
    ("premiseDeclarations", strs ((dc.changed ++ dc.added ++ dc.removed).filter premiseNames.contains)),
    ("schemas", opt (schemasJ cmp.tables) disp.schemas),
    ("contracts", opt contractChangesJ disp.contracts),
    ("goals", goalsJ (goalDelta old.goals x.goals)),
    -- stated output columns that cannot be compared, with the reason on each side; they are in no list of differences
    ("outputColumnsUnread", arr ((x.targets.map (·.name)).eraseDups.filterMap fun t =>
      match ((projectOf old).statedColumns t).flatMap (·.2), ((projectOf x).statedColumns t).flatMap (·.2) with
      | [], [] => none
      | o, n => some (obj [("target", q t), ("old", strs o), ("new", strs n)]))),
    ("outputColumns", arr (((columnChanges old.targets x.targets).filter fun (t, _) =>
        ((projectOf old).statedColumns t ++ (projectOf x).statedColumns t).all (·.2.isEmpty)).map fun (t, ds) =>
      let side (c : Option Flowtract.OutputColumn) : String :=
        opt (fun c => arr [q c.name, q (c.type.text)]) c
      obj [("target", q t), ("differences", arr (ds.map fun d =>
        obj [("position", toString d.position), ("old", side d.stated), ("new", side d.actual)]))])),
    ("targetsAdded", arr (d.targetInfos.added.map targetJ)),
    ("targetsRemoved", arr (d.targetInfos.removed.map targetJ)),
    ("links", arr links),
    -- changed declarations whose source text is available on both sides and the same
    ("sameSource", strs (x.decls.filterMap fun c =>
      match oldT[c.entry.name]? with
      | some o => if o.digest != c.digest && c.entry.source.isSome && o.entry.source == c.entry.source
          then some c.entry.name else none
      | none => none)),
    ("oldGoals", arr (old.goals.map goalJ)),
    ("oldDecls", arr (old.decls.filterMap fun c =>
      if cmp.printed.contains c.entry.name || dc.removed.contains c.entry.name then
        some (obj [("name", q c.entry.name), ("kind", kindJ c.entry.kind), ("module", q c.module),
          ("lines", opt (fun (a, b) => arr [toString a, toString b]) c.lines),
          ("source", opt q c.entry.source), ("doc", opt q c.entry.doc),
          ("title", opt q c.entry.title),
          ("written", bool (written c)),
          ("pp", cmp.printed[c.entry.name]?.getD "null")])
      else none)),
    ("oldReadings", obj (cmp.readings.map fun (n, ls) => (n, obj [("lines", ls)]))),
    ("readingsUnmade", strs cmp.unmade),
    ("readingsUnder", obj (cmp.under.map fun (n, us) => (n, Flowtract.Translate.renderJson (Flowtract.ReadingBasis.json us)))),
    ("readingsOneSided", obj (cmp.oneSided.map fun (n, s) => (n, q s)))]

/-- The constants that write the requirements themselves: those the catalog was asked to read and
the parts of requirement systems they name. What differs in them is told with the requirements, so
the lists of changed definitions leave them out. -/
def requirementTexts (x : Extraction) (shown : List String) : List String :=
  let table := nameTable x
  let part (n : String) : Bool := (table[n]?).any fun c =>
    let t := match c.entry.type with
      | .app (.const "List" _) e => tmHead e
      | t => tmHead t
    t.any ["Flowtract.Spec.System", "Flowtract.Spec.Requirement", "Flowtract.Spec.Condition", "Flowtract.Spec.Proposition"].contains
  shown ++ (search table shown).keys.filter part

def displayJ (h : IO.FS.Stream) (x : Extraction) (d : Display) (cmp : Option Compared)
    (printedOf readingOf viewsOf : Std.HashMap String String) (header : List (String × String)) : IO Unit := do
  -- content identity → name of the first declaration that has it (as `Extraction.byDigest`)
  let names : Std.HashMap String String :=
    x.decls.foldl (fun m c => m.insertIfNew c.digest c.entry.name) {}
  h.putStr ("{\"format\":\"flowtract-display-6\"," ++ ",".intercalate
    (header.map fun (k, v) => q k ++ ":" ++ v) ++ ",\"modules\":[")
  let mut first := true
  for m in d.modules do
    if !first then h.putStr ","
    first := false
    h.putStr ("{\"name\":" ++ q m.module.name ++ ",\"file\":" ++ opt q m.module.file ++
      ",\"docs\":" ++ strs m.module.docs ++ ",\"imports\":" ++ strs m.module.imports ++
      ",\"decls\":[")
    let mut f := true
    for v in m.decls do
      if !f then h.putStr ","
      f := false
      h.putStr (declJ printedOf readingOf viewsOf v)
    h.putStr "]}"
  h.putStr "],\"unplaced\":["
  first := true
  for v in d.unplaced do
    if !first then h.putStr ","
    first := false
    h.putStr (declJ printedOf readingOf viewsOf v)
  h.putStr "],\"requirements\":["
  first := true
  -- (the requirements of the catalog are those of the index, in its order: `display_pages`)
  for (g, i) in d.catalog.general.zip x.index do
    if !first then h.putStr ","
    first := false
    h.putStr (obj [("item", itemJ g.item (i.parts.map (·.statements))), ("statements", arr (g.statements.map (statementJ names)))])
  let project := projectOf x
  h.putStr ("],\"targets\":" ++ arr (project.targetNames.map fun n =>
    match x.targets.find? (·.name == n) with
    | some t => obj ([("name", q n), ("title", q t.title), ("columns", opt columnsJ t.columns), ("columnProblems", strs t.columnProblems)] ++
        aboutJs t.about t.description.sections ++ [("described", "true")])
    | none => obj [("name", q n), ("title", q ""), ("about", q ""), ("columns", "null"), ("described", "false")]))
  h.putStr (",\"goals\":" ++ arr (x.goals.map goalJ))
  -- the listed requirements each goal refers to (`ItemRef.names`)
  h.putStr (",\"goalItems\":" ++ arr (x.goals.map fun g =>
    arr [q g.id, arr ((project.general.filter fun i => g.requirements.any (·.names i)).map keyJ)]))
  -- how many conditions have a proposition, per goal and per listed requirement (`Verify.Status.formalCounts`)
  h.putStr (",\"conditionCounts\":" ++ Flowtract.Translate.renderJson
    (Flowtract.Verify.Status.formalCounts x.goals (d.catalog.general.map (·.item))))
  h.putStr (",\"outline\":" ++ arr (d.outline.map problemJ))
  h.putStr (",\"unlinked\":" ++ arr (d.unlinked.map keyJ))
  h.putStr (",\"bareGoals\":" ++ strs (d.bareGoals.map (·.id)))
  h.putStr (",\"diff\":" ++ (match cmp, d.catalog.diff with
    | some c, some df => diffJ x c d df
    | _, _ => "null"))
  -- the changed declarations that are display vocabulary (`isDisplayVocabulary`), in the new or the old extraction
  let display (c : DeclChanges) : List String :=
    let isDisp (t : Extraction) (n : String) : Bool := t.decls.any fun e => e.entry.name == n && isDisplayVocabulary e
    (c.added ++ c.changed).filter (isDisp x) ++
      (c.removed.filter fun n => (cmp.map fun o => isDisp o.old n).getD false)
  let texts := Std.HashSet.ofList ((cmp.map fun c => requirementTexts x c.shown ++ requirementTexts c.old c.shown).getD [])
  h.putStr (",\"declChanges\":" ++ opt (fun (c : DeclChanges) =>
    obj [("added", strs c.added), ("removed", strs c.removed), ("changed", strs c.changed),
      ("display", strs (display c)), ("requirementTexts", strs ((c.added ++ c.changed ++ c.removed).filter texts.contains))])
    d.declChanges)
  h.putStr (",\"declKinds\":" ++ arr (d.declKinds.map fun (n, ks) =>
    arr [q n, arr (ks.map declChangeJ)]))
  h.putStr (",\"textChanges\":" ++ arr (d.textChanges.map fun t =>
    obj [("name", q t.name), ("source", bool t.source), ("doc", bool t.doc),
      ("spaceOnly", bool t.spaceOnly), ("title", bool t.title)]))
  h.putStr (",\"words\":" ++ wordsJ)
  h.putStr (",\"projectDescription\":" ++ arr (x.overview.sections.map sectionJ))
  h.putStr (",\"descriptionProblems\":" ++
    arr ((Describe.Check.problems x).map descriptionProblemJ))
  h.putStr (",\"diagnostics\":" ++ arr (d.diagnostics.map diagnosticJ) ++ "}\n")

/-! ## Command line -/

/-! ## The quality check of the readings -/

/-- The input of the quality check (`Flowtract.Reading.Quality`): every declaration of the
catalog that was written by a person, however much the catalog shows of it, with its title and what its reading found; the places
of the listed requirements (each condition's statements, then the supporting ones); the
findings of the vocabulary about declarations of the project itself (not of a package it requires).

The places are those the index names, as it names them (not those the catalog could read): a name that leads
nowhere is a place too. A proposition a requirement names counts wherever it is declared: of one in a required package
`titleOf` gives the title (`none`: there is no such declaration; then the check lists it as not
found). The requirement Flowtract itself adds (normal execution) is left out: its words are
Flowtract's, and the author of the project could not change them. -/
def qualityInput (x : Extraction) (d : Display) (rd : Readings.All) (notReached : Nat) (titleOf : String → Option (Option String)) :
    Flowtract.Reading.Quality.Input :=
  let general := d.catalog.general.filter (!·.item.common)
  let kindText : DeclKind → String
    | .thm => "theorem" | .defn => "definition" | _ => "other"
  let decls := (x.decls.filter fun c => !c.external && c.parent.isNone).map fun c =>
    ({ name := c.entry.name, kind := kindText c.entry.kind, title := c.entry.title
       reading := rd.facts[c.entry.name]?, namesGiven := (rd.namesGiven[c.entry.name]?).getD [] } :
      Flowtract.Reading.Quality.Decl)
  let conditions := general.flatMap fun g => g.item.parts.zipIdx.map fun (p, k) =>
    ({ place := { group := g.item.group, target := g.item.target, requirement := g.item.id, condition := k + 1
                  conditionText := p.title, declaration := "" }
       scene := (Describe.sceneAt p.description).isSome } : Flowtract.Reading.Quality.Condition)
  let places := (x.index.filter (!·.attributes.contains addedByFlowtract)).flatMap fun i =>
    let at_ (k : Nat) (t : String) (s : String) : Flowtract.Reading.Quality.Place :=
      { group := i.group, target := i.target, requirement := i.id, condition := k, conditionText := t
        declaration := s }
    let direct := i.parts.zipIdx.flatMap fun (p, k) => p.statements.map (at_ (k + 1) p.title)
    let named := i.parts.flatMap (·.statements)
    direct ++ ((i.statements.eraseDups.filter (!named.contains ·)).map (at_ 0 ""))
  -- the vocabulary of a package the project requires (the formal package of Flowtract, for one) is not the project's:
  -- its findings are not reported as the project's, which could not fix them
  let own : Std.HashSet String := x.decls.foldl (fun m c => if c.external then m else m.insert c.entry.name) {}
  let listed : Std.HashSet String := Std.HashSet.ofList (decls.map (·.name))
  let required := ((places.map (·.declaration)).eraseDups.filter (!listed.contains ·)).filterMap fun n =>
    (titleOf n).map fun title =>
      ({ name := n, kind := "required", title
         reading := some { extent := "none", made := false, why := "declared in a package the project requires" } } :
        Flowtract.Reading.Quality.Decl)
  { decls := decls ++ required, places, conditions, kept := rd.kept, vocabulary := rd.problems.filter (own.contains ·.1),
    unusedPhrases := rd.unusedPhrases.filter own.contains, notReached }

structure Args where
  roots : List Name := []
  indexes : List (Name × String) := []
  targets : Option Name := none
  goals : Option Name := none
  /-- The constant that describes the project (`--project`). -/
  project : Option Name := none
  /-- Modules that are loaded although the catalog is not about them (`--import`). -/
  imports : List Name := []
  lib : Option String := none
  src : Option String := none
  out : Option String := none
  baselineLib : Option String := none
  baselineSrc : Option String := none
  limit : Nat := 1000000
  schemas : Option Name := none
  /-- The constant that lists the contracts of external processing (`--contracts`), read in the mode `--schemas`. -/
  contracts : Option Name := none
  /-- The same constant, for the catalog: a premise of the requirements of every final table
  (`--input-schemas`). -/
  inputSchemas : Option Name := none
  /-- The constant the baseline itself names for them (`--baseline-input-schemas`). -/
  baselineInputSchemas : Option Name := none
  /-- The constant of the declared contracts of external processing (`--input-contracts`). -/
  inputContracts : Option Name := none
  baselineInputContracts : Option Name := none
  paths : List String := []
  /-- The same for the baseline (`--baseline-path`). -/
  baselinePaths : List String := []
  /-- The directories of a package the project names as the formal package (`--formal`). -/
  formal : List String := []
  /-- The directory of the run in the build area (`--run`): with it, the mode `--schemas`
  refuses a module that was read from elsewhere (`Formal.strayModule`). -/
  run : Option String := none
  /-- The directories of the packages that are used as found (`--as-found`). -/
  asFound : List String := []

def parseArgs : List String → Args → Except String Args
  | [], a => .ok a
  | "--root" :: v :: r, a => parseArgs r { a with roots := a.roots ++ [v.toName] }
  | "--index" :: v :: r, a =>
    match v.splitOn "=" with
    | [c, g] => parseArgs r { a with indexes := a.indexes ++ [(c.toName, g)] }
    | _ => .error s!"--index expects <Constant>=<group>: {v}"
  | "--targets" :: v :: r, a => parseArgs r { a with targets := some v.toName }
  | "--goals" :: v :: r, a => parseArgs r { a with goals := some v.toName }
  | "--project" :: v :: r, a => parseArgs r { a with project := some v.toName }
  | "--import" :: v :: r, a => parseArgs r { a with imports := a.imports ++ [v.toName] }
  | "--lib" :: v :: r, a => parseArgs r { a with lib := some v }
  | "--src" :: v :: r, a => parseArgs r { a with src := some v }
  | "--out" :: v :: r, a => parseArgs r { a with out := some v }
  | "--baseline-lib" :: v :: r, a => parseArgs r { a with baselineLib := some v }
  | "--baseline-src" :: v :: r, a => parseArgs r { a with baselineSrc := some v }
  | "--input-schemas" :: v :: r, a => parseArgs r { a with inputSchemas := some v.toName }
  | "--baseline-input-schemas" :: v :: r, a => parseArgs r { a with baselineInputSchemas := some v.toName }
  | "--input-contracts" :: v :: r, a => parseArgs r { a with inputContracts := some v.toName }
  | "--baseline-input-contracts" :: v :: r, a => parseArgs r { a with baselineInputContracts := some v.toName }
  | "--schemas" :: v :: r, a => parseArgs r { a with schemas := some v.toName }
  | "--contracts" :: v :: r, a => parseArgs r { a with contracts := some v.toName }
  | "--path" :: v :: r, a => parseArgs r { a with paths := a.paths ++ [v] }
  | "--baseline-path" :: v :: r, a => parseArgs r { a with baselinePaths := a.baselinePaths ++ [v] }
  | "--formal" :: v :: r, a => parseArgs r { a with formal := a.formal ++ [v] }
  | "--run" :: v :: r, a => parseArgs r { a with run := some v }
  | "--as-found" :: v :: r, a => parseArgs r { a with asFound := a.asFound ++ [v] }
  | "--limit" :: v :: r, a =>
    match v.toNat? with
    | some n => parseArgs r { a with limit := n }
    | none => .error s!"--limit expects a number: {v}"
  | x :: _, _ => .error s!"unknown or incomplete option: {x}"

def load (sysroot : System.FilePath) (lib : String) (roots : List Name)
    (more : List System.FilePath := []) : IO Environment := do
  initSearchPath sysroot ((lib : System.FilePath) :: more)
  -- Extension states are not loaded: that would run initializers of the project.
  let libDir ← getLibDir sysroot
  let env ← Verifier.Kernel.importDistFirst roots.toArray libDir
  -- a project that writes requirement systems and does not import the proof goals yet (a draft): the
  -- goal of normal execution, which the catalog shows for every requirement system, is loaded too
  if env.contains ``Flowtract.Spec.System && !env.contains Flowtract.Spec.normalExecutionGoal then
    try Verifier.Kernel.importDistFirst (roots ++ [`Flowtract.Verify]).toArray libDir
    catch _ => return env
  else return env

/-- The extraction of one environment. It walks through the terms as they are written, in work proportional
to their size, so the whole has no limit; the one question in it that evaluates a term has its own
(`Generator.conv`). -/
def runExtract (env : Environment) (req : Request) :
    IO (Except String Extraction × Std.HashMap String Name) := do
  let act : MetaM (Except String Extraction × St) := (extract env req).run {}
  let (r, _) ← act.run'.toIO { fileName := "<catalog>", fileMap := default, maxHeartbeats := 0 }
    { env }
  return (r.1, r.2.names)

/-- The schemas the named constant declares; with the reason where they cannot be read. The
catalog is whole without them. -/
def declaredSchemas (env : Environment) : Option Name → Flowtract.Schema.Declared
  | none => .none
  | some c => match Schemas.read env c with
    | .ok ts => .tables ts
    | .error e => .unread e

/-- The assumptions the requirements of the catalog state, with the tables each declares
(`AssumptionDef.tables`); none where that is not written as a list of texts. -/
def assumptionTables (env : Environment) (x : Extraction) : IO (List (String × Option (List String))) :=
  ((x.index.flatMap (·.premises)).eraseDups.filter fun n =>
      (env.find? n.toName).any (·.type.isConstOf ``Flowtract.AssumptionDef)).mapM fun n => do
    let act : MetaM (Option (List String)) := do
      let some l ← bounded? (Meta.whnf (mkApp (.const ``Flowtract.AssumptionDef.tables []) (.const n.toName []))) | return none
      return (litList l).bind (·.mapM strLit)
    let ts ← try (·.1) <$> act.run'.toIO { fileName := "<catalog>", fileMap := default } { env } catch _ => pure none
    return (n, ts)

/-- The declarations a person wrote, by the text of their name, and the goal of normal execution
where a requirement states it: the one declaration of the formal package that is shown as the content
of a proposition of the catalog. -/
def written (x : Extraction) (names : Std.HashMap String Name) (only : String → Bool) :
    List (String × Name) :=
  let goal := Flowtract.Spec.normalExecutionGoal.toString
  let stated := x.index.any (·.statements.contains goal)
  x.decls.filterMap fun c =>
    if (!c.external || (stated && c.entry.name == goal)) && c.parent.isNone && only c.entry.name then
      names[c.entry.name]?.map (c.entry.name, ·)
    else none

/-- The contracts the named constant declares, each by the name of its own constant; with the reason where they cannot be
read. The catalog is whole without them. -/
def declaredContracts (env : Environment) (sysroot : System.FilePath) : Option Name → IO Flowtract.DeclaredContracts.Declared
  | none => return .none
  | some c => do
    let dist ← Verifier.Kernel.distRootsOf env (← getLibDir sysroot)
    let own : Name → Bool := fun n => (Verifier.Kernel.moduleOf env n).all fun m => !dist.contains m.getRoot
    match ← try Contracts.read env own c catch e => pure (.error (toString e)) with
    | .error e => return .unread e
    | .ok ds => return .contracts ((Contracts.names env c).zip ds |>.map fun (n, d) => ⟨n.toString, d.callee.fn, d.callee.model, d.digest⟩)

/-- Does what Lean said on loading say that a compiled file is there and cannot be read (cut off, empty, no file)?
A module that is not found, and a file another version of Lean wrote, are matters of the project. -/
def unreadable (said : String) : Bool :=
  said.startsWith "failed to read " && !(said.splitOn "incompatible header").length > 1

/-- The mode `--schemas`: the declared schemas of a project, as one JSON document on the
standard output. -/
def runSchemas (a : Args) (constant : Name) : IO UInt32 := do
  let some lib := a.lib | IO.eprintln "--lib is required"; return 2
  if a.roots.isEmpty then IO.eprintln "at least one --root is required"; return 2
  let sysroot ← try findSysroot catch e => IO.eprintln s!"Lean toolchain: {e}"; return 5
  let paths := a.paths.map System.FilePath.mk
  let env ← try load sysroot lib a.roots paths catch e =>
    -- The project was compiled in this run against the compiled modules of the formal package, which `LEAN_PATH`
    -- names. That they are not found now is no matter of the sources of the project.
    let said := toString e
    if (said.splitOn "unknown module prefix 'Flowtract'").length > 1 then
      IO.eprintln s!"the compiled modules of the formal package of Flowtract, against which this run compiled the project, are not in the directories lake named: another program removed them, or this program was started without LEAN_PATH. Run the command again. What Lean said: {said}"
      return 5
    if unreadable said then
      IO.eprintln s!"a compiled module that this run made or uses could not be read; the cause was not identified (if the file is there and whole, the system may have had too little free memory, or another program changed the build area): run the command again. What Lean said: {said}"
      return 5
    IO.eprintln said; return 3
  -- a package used as found under the name of the formal package is the one of this tool
  let fault ← try Formal.check env (a.formal.map System.FilePath.mk) (a.asFound.map fun d => (System.FilePath.mk d, d)) catch e => pure (some ("whether the compiled modules of the formal package are the ones this program was built with could not be determined: " ++ toString e, ""))
  if let some (f, _) := fault then IO.eprintln s!"formalPackageNotOfThisTool: {f}"; return 3
  -- where the modules were read from: the copy this run compiled, a package used as found
  -- or the Lean distribution
  if let some runDir := a.run then
    let places := System.FilePath.mk runDir :: (a.asFound.map System.FilePath.mk) ++ paths ++ [← getLibDir sysroot]
    let stray ← try Formal.strayModule env places catch e => IO.eprintln s!"where the compiled modules of the project were read from could not be determined: {e}"; return 3
    if let some m := stray then
      IO.eprintln s!"moduleNotOfThisRun: the compiled file of the module {m}, which the Lean project loads, was read from a place that is neither the copy of the sources this run compiled in the build area of Flowtract (the project itself and the packages it names by a local path) nor a package that is used as lake finds it (a package at a fixed revision in the packages directory of the project, the formal package of Flowtract): a package named by a local path must be built inside its copy, so that no compiled file of an earlier run is used again; nothing was read"
      return 3
  match Schemas.read env constant with
  | .error e => IO.eprintln s!"schemas: {e}"; return 3
  | .ok ts =>
    let out ← IO.getStdout
    out.putStr (Flowtract.Schema.toJson ts).render
    out.putStr "\n"
    if let some constant := a.contracts then
      let dist ← Verifier.Kernel.distRootsOf env (← getLibDir sysroot)
      let own : Name → Bool := fun n => (Verifier.Kernel.moduleOf env n).all fun m => !dist.contains m.getRoot
      match ← Contracts.read env own constant with
      | .error e => IO.eprintln s!"contracts: {e}"; return 3
      | .ok cs =>
        out.putStr (Flowtract.Translate.contractsJson cs).render
        out.putStr "\n"
    out.flush
    return 0

/-- The targets with the output columns the specification states: read from the
statements listed for the target, with what is wrong with them. Which columns a system states and
what is a problem are the definitions of the specification (`Flowtract.Spec.System.outputColumns`,
`statementFaults`), run on the statements as they were read. -/
def withColumns (env : Environment) (x : Extraction) : IO Extraction := do
  let columnsOf (n : Name) : MetaM (Option (List Flowtract.OutputColumn)) := do
    let some ts ← Readings.outputColumnsOf (mkApp (.const ``Flowtract.ReqDef.columns []) (.const n [])) | return none
    return some (ts.toList.map fun (c, t) => ⟨c, t⟩)
  let targets ← x.targets.mapM fun t => do
    let names := ((x.index.filter (·.target == t.name)).flatMap (·.allStatements)).eraseDups
    let mut consts : List Flowtract.Spec.ConstInfo := []
    for n in names do
      if !(env.find? n.toName).any (·.type.isConstOf ``Flowtract.ReqDef) then continue
      -- columns that cannot be read are a fault the page names
      let cs ← try Readings.runCore env Readings.attemptBudget (columnsOf n.toName) catch _ => pure none
      consts := consts ++ [{ name := n.toName, digest := "", shape := cs.elim .other (.statement t.name) }]
    -- the definitions of the specification, asked about the statements listed for the target
    let s : Flowtract.Spec.System :=
      { target := t.name, title := "", requirements := [{ id := "", title := "", conditions :=
          [{ text := "", propositions := consts.map fun c => { id := "", statement := c.name } }] }] }
    return { t with columns := s.outputColumns consts
                    columnProblems := (s.statementFaults consts).map (·.describeJa) }
  return { x with targets }

/-- The lines of a reading in its data, and the text of each; nothing where there is no reading. -/
def linesOf (reading : String) : Option (String × List String) := do
  let ls ← ((Json.parse reading).toOption.bind fun j => (j.getObjVal? "lines").toOption)
  let text ← (ls.getArr?.toOption).map fun xs => xs.toList.map fun l =>
    String.join <| ((l.getArr?.toOption).getD #[]).toList.map fun p => match p with
      | .arr ys => ((ys[0]?.bind (·.getStr?.toOption))).getD ""
      | p => (p.getStr?.toOption).getD ""
  return (ls.compress, text)

unsafe def run (argv : List String) : IO UInt32 := do
  let a ← match parseArgs argv {} with
    | .ok a => pure a
    | .error e => IO.eprintln e; return 2
  if let some c := a.schemas then return ← runSchemas a c
  let (some lib, some src, some out) := (a.lib, a.src, a.out)
    | IO.eprintln "--lib, --src and --out are required"; return 2
  if a.roots.isEmpty then IO.eprintln "at least one --root is required"; return 2
  if a.baselineLib.isSome != a.baselineSrc.isSome then
    IO.eprintln "--baseline-lib and --baseline-src are given together"; return 2
  let t0 ← IO.monoMsNow
  -- the toolchain is not part of the project given: its absence is the generator's failure
  -- (a project naming an unusable toolchain ends here too; see the header)
  let sysroot ← try findSysroot catch e => IO.eprintln s!"Lean toolchain: {e}"; return 5
  let paths := a.paths.map System.FilePath.mk
  let basePaths := a.baselinePaths.map System.FilePath.mk
  let lists (s c : Option Name) (env : Environment) : List Name := (s.toList ++ c.toList).filter env.contains
  let baseline ← match a.baselineLib, a.baselineSrc with
    | some bl, some bs => do
      let env ← try load sysroot bl (a.roots ++ a.imports) basePaths catch e => IO.eprintln s!"baseline: {e}"; return 3
      -- a constant the older set does not have yet is no targets and no goals
      let has := fun (c : Option Name) => c.filter env.contains
      let contracts ← declaredContracts env sysroot a.baselineInputContracts
      -- an exception here (e.g. an unreadable source file) is reported as input, see above
      let extracted ← try
          runExtract env { roots := a.roots, indexes := a.indexes, targets := has a.targets,
                           goals := has a.goals, project := has a.project, schemas := declaredSchemas env a.baselineInputSchemas,
                           contracts, constants := lists a.baselineInputSchemas a.baselineInputContracts env,
                           systemsOf := Structured.systemsOf env, srcRoot := bs, libRoot := bl, packageLibs := basePaths }
        catch e => IO.eprintln s!"baseline: {e}"; return 3
      match extracted with
      | (.ok x, names) => pure (some (env, ← withColumns env x, names))
      | (.error e, _) => IO.eprintln s!"baseline: {e}"; return 3
    | _, _ => pure none
  let env ← try load sysroot lib (a.roots ++ a.imports) paths catch e => IO.eprintln s!"{e}"; return 3
  let t1 ← IO.monoMsNow
  let contracts ← declaredContracts env sysroot a.inputContracts
  let extracted ← try
      runExtract env { roots := a.roots, indexes := a.indexes, targets := a.targets,
                       goals := a.goals, project := a.project, schemas := declaredSchemas env a.inputSchemas,
                       contracts, constants := lists a.inputSchemas a.inputContracts env,
                       systemsOf := Structured.systemsOf env, srcRoot := src, libRoot := lib, packageLibs := paths }
    catch e => IO.eprintln s!"{e}"; return 3
  let (x, names) ← match extracted with
    | (.ok x, names) => pure (← withColumns env x, names)
    | (.error e, _) => IO.eprintln e; return 3
  let t2 ← IO.monoMsNow
  let d := display a.limit x (baseline.map (·.2.1))
  let n := d.modules.foldl (fun acc m => acc + m.decls.length) d.unplaced.length
  let t3 ← IO.monoMsNow
  -- the concise notation, by Lean's pretty printer with the tables of the distribution
  let core ← try coreEnvironment catch e => IO.eprintln s!"Lean distribution: {e}"; return 5
  -- what is shown with its content: notation, views and readings are made of it alone
  let content : List DeclView := (d.modules.flatMap (·.decls) ++ d.unplaced).filterMap fun
    | .content v => some v
    | _ => none
  let isContent : Std.HashSet String := Std.HashSet.ofList (content.map (·.decl.entry.name))
  let shownWhole := written x names isContent.contains
  -- what no source text says: made by Lean, from an instance it derives on; its body is printed (the modules of the
  -- Lean distribution are the language itself and are named with their type)
  let unsaid := content.filterMap fun v =>
    let c := v.decl
    if c.external && ofDistribution c.module then none else do
      let n ← names[c.entry.name]?
      match rangeOf env n, c.entry.source with
      -- the text at the place of a field or a constructor is its name; the definition it stands in says the rest
      | some p, some s =>
        if c.parent.isNone && (c.form.isSome || saysItself p s) then none else some (c.entry.name, n)
      | _, _ => some (c.entry.name, n)
  let isUnsaid := Std.HashSet.ofList (unsaid.map (·.1))
  -- the cases that Lean set apart stand in its type; the source text need not show them (a macro can hide them)
  let cases := (d.modules.flatMap (·.decls) ++ d.unplaced).filterMap fun
    | .named c (.readOff .branches _) => names[c.entry.name]?.map (c.entry.name, ·)
    | _ => none
  let printedOf ← printAll (graft core env) (shownWhole.filter (!isUnsaid.contains ·.1) ++ unsaid ++ cases) isUnsaid.contains
    (Std.HashSet.ofList ((content.filter (·.decl.external)).map (·.decl.entry.name))).contains
    (Std.HashSet.ofList (cases.map (·.1))).contains
  let tv0 ← IO.monoMsNow
  -- the views: condition structure, tables, data structure
  let expected : Std.HashMap String String :=
    content.foldl (fun m v =>
      if v.decl.parent.isSome || v.decl.external then m
      else m.insert v.decl.entry.name (Views.outline v.signature)) {}
  let viewsOf ← Views.all (graft core env) shownWhole expected
  let tv ← IO.monoMsNow
  -- the readings in words, each compared with its proposition; without them the catalog is whole
  let shown := a.indexes.map (·.1) ++ a.targets.toList ++ a.goals.toList ++ a.project.toList
  let systems := (x.index.filter (·.attributes.contains addedByFlowtract)).filterMap fun i =>
    (i.premises.mapM (names[·]?)).map (i.target, ·)
  -- the vocabulary is checked for everything a person wrote; a reading is made for what is shown with its content
  let rd ← try Readings.all (← Readings.basics) (Readings.prepare core env) (written x names fun _ => true) shown systems isContent.contains
    catch e => pure { counts := s!"none: {e}", made := false }
  let (readingOf, vocabulary, counts) := (rd.readings, rd.vocabulary, rd.counts)
  let titles ← (x.index.flatMap fun i => i.parts.flatMap (·.statements) ++ i.statements).eraseDups.filterMapM fun n => do
    if (env.find? n.toName).isNone then return none
    return some (n, (← findDocString? env n.toName).bind Flowtract.Describe.Doc.title?)
  let quality := qualityInput x d rd rd.notReached fun n => (titles.find? (·.1 == n)).map (·.2)
  let tr ← IO.monoMsNow
  let cmp ← match baseline with
    | some (benv, bx, bnames) => do
      let dc := d.declChanges.getD ⟨[], [], []⟩
      let want : Std.HashSet String := Std.HashSet.ofList
        (dc.changed ++ dc.removed ++ d.textChanges.map (·.name))
      let p ← printAll (graft core benv) (written bx bnames want.contains) (fun _ => false) (fun _ => false)
      -- also declarations the old set has that changed in wording or content, without notation
      let p := want.fold (fun m k => if m.contains k then m else m.insert k "null") p
      let schemas := match d.schemas with
        | some (.compared _) => a.inputSchemas.toList ++ a.baselineInputSchemas.toList
        | _ => []
      -- the readings of the old set, made as the present ones are: with its own words, the same program and the same basic words
      let listed : Std.HashSet String := Std.HashSet.ofList (x.index.flatMap (·.allStatements))
      let changed : Std.HashSet String := Std.HashSet.ofList dc.changed
      -- as for the present set, only of what the catalog shows with its content
      let keep (n : String) : Bool := isContent.contains n && (changed.contains n || listed.contains n && !dc.added.contains n)
      let old ← try Readings.all (← Readings.basics) (Readings.prepare core benv) (written bx bnames fun _ => true) shown (keep := keep)
        catch e => IO.eprintln s!"baseline readings: {e}"; pure { made := false }
      let readings := old.readings.toList.filterMap fun (n, j) => do
        let (ls, text) ← linesOf j
        if changed.contains n || ((readingOf[n]?).bind linesOf).any (·.2 != text) then some (n, ls) else none
      -- an unchanged proposition that reads differently: what its reading rests on and differs
      let (oldT, newT, oldP, newP) := (nameTable bx, nameTable x, projectOf bx, projectOf x)
      let under := readings.filterMap fun (n, _) => do
        if changed.contains n then none
        let (o, c) := (← oldT[n]?, ← newT[n]?)
        some (n, Flowtract.ReadingBasis.under a.limit oldP newP o.digest c.digest
          { inputs := old.inputs, outputs := old.outputs, contracts := bx.contracts } { inputs := rd.inputs, outputs := rd.outputs, contracts := x.contracts })
      let reads (m : Std.HashMap String String) (n : String) : Bool := ((m[n]?).bind linesOf).isSome
      let oneSided := if old.made && rd.made then
          (listed.toList.filter fun n => keep n && !changed.contains n).filterMap fun n =>
            match reads old.readings n, reads readingOf n with
            | true, false => some (n, "new")
            | false, true => some (n, "old")
            | _, _ => none
        else []
      let unmade := (if old.made then [] else ["比較対象"]) ++ (if rd.made then [] else ["現在"])
      pure (some ({ old := bx, printed := p, readings := readings.mergeSort (·.1 ≤ ·.1), shown := (shown ++ schemas).map toString, unmade, under, oneSided := oneSided.mergeSort (·.1 ≤ ·.1), tables := ← assumptionTables env x } : Compared))
    | none => pure none
  let t4 ← IO.monoMsNow
  try
    let to (write : IO.FS.Stream → IO Unit) : IO Unit := do
      if out == "-" then
        let h ← IO.getStdout
        write h
        h.flush
      else IO.FS.withFile out .write fun h => write (.ofHandle h)
    to fun h =>
      displayJ h x d cmp printedOf readingOf viewsOf [("readings", vocabulary), ("premises", rd.premises), ("schemas", rd.schemas), ("contracts", contractsJ x.contracts), ("runs", rd.runs),
        ("quality", Flowtract.Reading.Quality.json quality), ("qualityText", q (Flowtract.Reading.Quality.text quality)), ("lean", q Lean.versionString), ("roots", strs (a.roots.map (·.toString))),
        ("limit", toString a.limit), ("compared", bool baseline.isSome),
        ("symbols", Math.rulesJ), ("supportedFunctions", Flowtract.Translate.renderJson (Flowtract.Translate.supportedFunctionsJson (Flowtract.GoogleSql.Tree.supportTable ())))]
  catch e => IO.eprintln s!"output {out}: {e}"; return 5
  let t5 ← IO.monoMsNow
  IO.eprintln s!"declarations {n}, requirements {d.catalog.general.length}, diagnostics {d.diagnostics.length}"
  IO.eprintln s!"readings: {counts}"
  let qs := Flowtract.Reading.Quality.summary quality
  let qline (c : Flowtract.Reading.Quality.Counts) : String :=
    s!"{c.propositions} (read {c.read}, full {c.full}, fallback {c.fallback}, with missing names {c.withMissingNames}, with bare names {c.withBareNames}, titled {c.titled})"
  IO.eprintln s!"quality: under conditions {qline qs.conditions}; listed with requirements {qline qs.listed}"
  IO.eprintln s!"time ms: load {t1 - t0}, extract {t2 - t1}, model {t3 - t2}, notation {tv0 - t3}, views {tv - tv0}, readings {tr - tv}, write {t5 - t4}"
  return 0

/-- An exception that reaches this point was raised after the arguments were accepted and is
not one of the input failures reported by `run`: the generator's own processing failed. -/
unsafe def main (argv : List String) : IO UInt32 := do
  try run argv catch e => IO.eprintln s!"internal error: {e}"; return 5

end Generator

unsafe def main (argv : List String) : IO UInt32 := Generator.main argv
