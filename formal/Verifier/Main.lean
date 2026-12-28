import Translator.Transport
import Flowtract.Verify.Render
import Flowtract.Effects
import Verifier.Facts
import Verifier.Instructions
import Flowtract.SelfDescription
import Verifier.Authoring
import Verifier.TextNames
import Verifier.SavedResults
import Generator.Formal
import Generator.Contracts

/-!
# flowtract-verify — the verification of the specification, run as it is

The shell (`flowtract verify`, `flowtract check`, `flowtract instruct`) starts this program
with the search path of the user's Lean project (the environment `lake env` prints) after
it has built the project. This program

1. judges the command line (`Flowtract.Cli.parse` for the operation; for an operation
   about a pipeline also `Flowtract.Translate.proceed?` on the options of the pipeline);
2. for an operation about a pipeline, runs `Flowtract.Translate.step` **itself** on the
   hand-over document of `translate` (`flowtract-translate-input/2`, converted by the code
   of `flowtract-translate`, `Translator.Transport`). While `step` needs answers of the
   analyzer it answers `need`, exactly as `flowtract-translate` does, and the shell runs
   the analyzer. The model of the verification is the success value of `step` in this
   process (`Flowtract.Verify.modelOf`); no rendered file is read back;
3. loads the compiled modules of the project as data (`Verifier.Kernel.load`; no code of
   the project is evaluated) and reads the requirement systems and the evidence as
   literals (`Verifier.Project`);
4. computes the identities (`Verifier.Digest`, `Verifier.Facts.read`) and asks the kernel
   about every theorem the evidence names (`Verifier.Facts.facts`);
5. applies the definitions of the specification unchanged: `Flowtract.Verify.outcome`,
   `proofOutcome`, `draftSetProblems`, `reportJson`, `reportText`, `goalsModule`,
   `Flowtract.Assist.package`, `workPackageJson`. The exit code is `Flowtract.Cli.exitCode`
   of the outcome.

**This program judges nothing of its own about a proposition.** What it decides itself,
because no definition of the specification does, is listed here and is the implementer's
judgement:

* the operations it serves: `verify`; `check --artifact requirement` (structure only: no
  compiled artifact is read and no proof is looked at); `check --artifact proof`;
  `instruct --task prove` for a pipeline; `instruct --task formalize`, `amend` and
  `repair --artifact requirement` for a project. `repair --artifact proof` and the option
  `--requirements` (a specification outside the project) end as outside the supported range (4);
* a project whose compiled modules cannot be loaded: failure of the tool (5); a constant
  of the requirement systems or of the evidence that is missing or not a literal: unusable
  input (3); no requirement system, or more than one, for the target: unusable input (3);
  `instruct` for a requirement system with structural problems: unusable input (3);
* the identification of the requirement system is computed over the named constants that
  exist (a missing one is a structural problem of the system and prevents every
  established verification by itself); if it cannot be computed although every named
  constant exists: failure of the tool (5); a semantics digest of the project environment
  that cannot be computed is reported as the text `unavailable`, which differs from every
  digest;
* **the project's own modules are read from the build area** (`Verifier.Kernel.builtModules`):
  the shell copies the sources of the project, as they are when the run has the lock of the build area, into a
  directory of the run inside `.flowtract/build` in the project (new and empty at the
  start of the run) and has `lake` compile the copy; the build directory `.lake/build` of
  the user is not read. The modules `flowtract.toml` names under
  `[verify]` and the modules that define the constant of the requirement systems, the
  constant of the evidence, a named statement or a named assumption must have been read
  from inside the build directory of that copy (a named theorem need not: the kernel checks it again wherever
  it comes from). Otherwise: unusable input (3). So a requirement or proof module that
  lives in a package the project requires is refused. **Every other loaded module that is
  not of the Lean distribution must have been read from one of two kinds of places**
  (otherwise: unusable input, 3, `moduleNotOfThisRun`): the directory of the run — the
  shell copies the sources of every package the manifest of the project names by a local
  path there too, and `lake` compiles the copies, so that such a package is compiled anew
  in every run like the project —; or a directory the shell names as used as found: the
  packages directory of the project (the packages at a fixed revision, Mathlib for
  example) and the directory of the formal package of Flowtract, whose compiled modules
  are taken as `lake` finds them; the mere presence of such a package refuses nothing.
  A module read from the directory the shell names as the formal package must be a
  compiled module this program was built with, by size and hash of its file
  (`Generator.Formal.check`; otherwise unusable input, 3, `formalPackageNotOfThisTool`):
  the name of a package is no identification.
  The rule looks at where each compiled file is, not at the lakefile. Not excluded by it:
  a build that itself puts files into the directory of the run (code the lakefile or the
  sources of the project run while they are built), and which source files the lakefile
  makes `lake` compile;
* **the specification is read from the first phase of the build only.** The shell builds
  the modules `[verify] specification` first, without the proofs, and asks this program
  (`--specification-files`) for the compiled files that are read as the specification
  (`Verifier.Kernel.specificationFiles`: the modules that the specification modules and
  the modules of the semantics digest import, directly or through other modules, that are
  not of the Lean distribution — modules of the project and modules of the packages it
  requires, the formal package among them). The shell records the SHA-256 of these files, builds the proofs, and compares
  the bytes with the record before it starts this program for the judgement and after
  this program has answered (a difference: unusable input, 3, decided by the shell; an
  integrity comparison of bytes, nothing about a proposition). This program, given the
  list again, loads the project with its proofs and refuses, as unusable input (3): a
  list of the files read as the specification that is not the recorded one (a module
  more or less, a file at another place); a module of `[verify] proofs` or the module
  `[verify] goals` among the modules read as the specification; the constant of the
  requirement systems, a statement or an assumption of the requirement system that is not
  defined in a module read as the specification (and compiled by this run). The constant
  of the evidence and an assumption that only the evidence names need a module compiled
  by this run, of either phase; a theorem is checked by the kernel wherever it is. What a
  module of the second phase can add to the environment takes no part in what is read as
  the specification: constants are read by name, a name is defined once in an
  environment, the values of the specification constants are in files of the record, and
  this program elaborates nothing (no instance, notation or macro is used). The generated
  goals module is not read at all: the certified goal is built here (`Verifier.Kernel.certGoalExpr`)
  from the translation of the run and the named constants;
* **what is judged is bound to the first phase by content, in this program.** The mode
  `--specification-files` also answers `identity`: the digest (`Verifier.Facts.identity`)
  of the closure of the roots of the semantics digest, of the constant of the requirement
  systems, of the constant of the contracts (`[catalog] contracts`, if the project names one), of the constant of the declared schemas (`[catalog] schemas`, likewise) and of every statement and assumption the systems name (`identityRoots`), computed
  from the modules that mode has loaded — before any module of the proofs is compiled. The
  step that judges loads the modules into memory of its own (`Verifier.Kernel.loadOwn`:
  not mapped from the files, which is checked), computes the same digest from what it
  loaded and ends the run unless it equals the one handed back (unusable input, 3, cause
  `specificationChanged`; an identification that cannot be computed: failure, 5). The
  systems, the shapes, the goal terms, the re-check by the kernel and the axioms are read
  from that one loading. A constant of the model term or of the goal definitions that the
  identification does not cover ends the run as a failure (5; `Facts.uncovered`), so the
  goal terms of a run refer only to declarations inside the identification (the
  statements and assumptions of the system are its roots) and to the Lean distribution.
  A declaration of a package the project requires is followed like one of the project —
  with its type, the body of a definition, its constructors, and what those refer to —,
  so a change of a definition the specification depends on, in whatever package, changes
  the identification (and the identification of the requirement system in the report).
  The comparison of bytes by the shell is kept as an early look and is not what this
  rests on. Not excluded: a program already running when the run begins that changes
  compiled files during the first phase; code that runs in the first phase (the lakefile,
  the specification modules); changes of the executables, of the Lean distribution or of
  the memory of a running program;
* **the contracts are those of the specification, too.** The constant of the contracts has to be
  defined in a module of the project that is read as the specification, like the requirement
  systems (unusable input, 3), and to be the one the translation of this run was made with. What
  the conversion was given of it — the data of every contract and its identification — is read
  again here from the loaded modules (`Generator.Contracts.read`); a difference ends the run
  (unusable input, 3, `specificationChanged`). The propositions of a contract are not read by any
  program: the goals refer to the constant itself, and the kernel computes that the data are its
  data (`Verify.certDeclared`);
* **so are the declared schemas.** The constant of the schemas has to be defined in a module that was
  read as the specification; unlike that of the contracts it may be one of a package the specification imports, such as
  declarations several projects share. The translation has to have been made with it. It is read again here from the loaded modules
  (`Generator.Schemas.read`) and has to have the digest of what the conversion was given; the kernel
  confirms that what was read is what the constant says (`Verify.schemasTree`), and the outcome
  requires every input table of the translation to be a declaration of it (`Verify.declaredInputs`).
  Other content than the conversion was given ends the run as for the contracts (unusable input, 3,
  `specificationChanged`): a change of the specification during the verification is 3 by the rule of the project,
  whichever part of it changed. A translation made with another constant is a failure of the tool (5), for both;
* the word `cause` of a JSON end without a result, for the rules of this program about
  where modules come from: `moduleNotFound` (`Kernel.builtModules`),
  `moduleNotOfThisRun`, `formalPackageNotOfThisTool`, `constantNotOfThisRun`, `specificationImportsProofs`,
  `specificationChanged` (the list of files and the identification; the shell uses the
  same word for the bytes), `constantNotOfSpecification`. The shell gives its own words
  through `--shell-end` (`buildAreaNotOwn`, `lakefileNotToml`, `manifestMissing`,
  `sourcesNotCopied` — the sources of the project or of a package named by a local path
  cannot be copied into the build area —, `namedPathNotFollowed` — a path the caller names passes through a link
  whose way the shell cannot take itself —, `namedPathAccessDenied` and `namedPathNotUsable` — an
  entry on that way cannot be looked at, or the path is no name of a file or a directory —,
  `sourcesChanging` — the sources or the compiled
  artifacts kept changing while they were read —,
  `projectDoesNotBuild`,
  `firstPhaseBuiltMore` — after the first phase of the build the build area holds a
  compiled module that is not one of the files read as the
  specification —, `specificationChanged`). An end without such a rule has no member
  `cause`. Some ends also have the member `path`: the path the end is about, as the caller
  would write it (`endDocument`);
* `verify --save-result <dir>` writes, beside the report, the result as the document
  `flowtract-saved-result/6` (`Flowtract.Verify.Saved`, `Verifier.SavedResults`), whenever
  the run has a report — also when the verification is not established —, under a name of
  its own per target (`Saved.fileName`), with the list of source files the shell copied
  (`sources` of the project). A run without a report saves nothing and says so. Saving does
  not change the verdict, and it never turns an end into 0; but it can end a run otherwise
  than the verification would: with 5 when the document cannot be made (here) or the file
  cannot be written (the shell), and with 3 when the shell refuses the place before
  anything is run (inside the Lean project or a package it requires by a local path, a place
  the run reads, or an earlier saved file that a person changed and `--overwrite yes` is not
  given) — as for a file of `--out`. No mode of this program that verifies reads a saved
  result;
* the names of the files written with `--out` (`reportFile`, `goalsFile`, `packageFile`,
  `instructionsFile`) and that `verify --out` writes its report also when the verification
  is not established.

**Trust boundary** (in addition to `Verifier.Kernel`, `Verifier.Project`,
`Verifier.Digest`, `Verifier.Quote`): parsing the documents, the conversion of the
translate document (shared with `flowtract-translate`), SHA-256, rendering, and that the
facts handed to the specification are the answers obtained. Nothing proves that this
program asks the kernel the questions the fact table records.

## Protocol

    flowtract-verify --check-options <operation>

reads the options as typed (a JSON array of pairs) and answers the step `final` the
command line alone decides, or the step `proceed`: the limits of the run, the end to
print when a limit stops it, and the plan (whether the project is built with its proofs,
whether a pipeline is translated and with which options, the modules of the formal
package the semantics digest needs, the files `--out` will receive when they are known, the
files `--save-result` can receive).

    flowtract-verify

reads one document `flowtract-verify-input/2` — operation, options, tool name and
version, the configuration of the project (`[verify]` of `flowtract.toml`), the source
directory, the build directory, the list `specificationFiles` and the text
`specificationIdentity` as the mode below answered them, and for a pipeline the translate document — and answers one step
(`flowtract-verify-step/1`): `need` (requests for the analyzer) or `final` (exit code,
standard output, standard error, files to write into `--out` and, as `saved`, into
`--save-result`).

    flowtract-verify --specification-files

reads the same document without `specificationFiles` and without `translate`, after the
first phase of the build (the specification without the proofs), and answers the step
`files` — the member `identity` (the identification of what is read as the specification,
or the empty text) and `{"module", "paths"}` per module read as the specification, with the compiled
files that loading it reads, as resolved paths (they are handed back by the shell and are
never printed) — or the step `final`, if the project cannot be loaded or breaks a rule
about where its modules come from. (That the first phase compiled nothing but these
modules is looked at by the shell, which lists the compiled modules of the directory of
the run, empty when the run began.)

    flowtract-verify --shell-end <operation>

reads `{"options": pairs as typed, "kind": "usage" | "input" | "unsupported" | "failed", "message": text,
"cause": the word of the shell for its rule, or the empty text}`
and answers the step `final` for an end the shell decided (`shellEnd`): the same first
line and, with `--format json`, the same document as for an end this program decides.

    flowtract-verify --write-effects <operation>

reads `{"overwrite": bool, "files": [{"name", "existing": the whole text of the file that is there, or null, "input": whether that file is one the run reads as an input}]}` and answers,
per file, what `Flowtract.Effects.writeEffect` decides for the operation (`Effects.regenerates`):
`create`, `replace`, `replaceGenerated` or `none`. The shell writes nothing if one answer is
`none` (`Translator.writeEffects`; `flowtract-translate` has the same mode). The report and the three files `instruct --out` writes are generated files (`Effects.markings`: the
goals module, the work package as `Translator.markedObject`, the instruction text), so a second
`instruct --out` replaces all of them while nobody has changed them.

    flowtract-verify --saved-results

is not part of a verification. It reads one document `flowtract-saved-input/10` — the options
of `docs` as typed, the configuration of the project (with the root modules of the catalog, from
which the purposes and goals are read when the specification and the proofs do not declare them), the files of the directory `docs
--results` names, and the hand-over document of `read` if compiled artifacts are named, or
null — with the search path of the compiled project, and answers `results` (every saved
result with what it was compared with, `Verifier.SavedResults.savedStep`, and the states of
proof they give, `Flowtract.Verify.Status`), `refused` (a file
or the project cannot be used) or `usage`. It asks the kernel nothing.

    flowtract-verify --identity

reads nothing and prints what this program was compiled with, as one JSON object: `semanticsDigest`
(the semantics digest of the tool, `Verifier.Digest.toolSemantics`) and `lean` (version and source
revision of the Lean distribution, `Verifier.Kernel.compiledLean`). It is for whoever packages or
installs the program (the identity file of a release); no judgement reads it.

Exit status: 0 if a step document was written, whatever it says; 1 if this program itself
failed (a document is not what the protocol says).
-/

open Lean
open Flowtract Flowtract.Translate

namespace Verifier

/-- The schema of the step documents. -/
def stepSchema : String := "flowtract-verify-step/1"

def reportFile (f : Cli.Format) : String :=
  match f with
  | .json => "flowtract-verify-report.json"
  | _ => "flowtract-verify-report.txt"

def packageFile : String := "flowtract-work-package.json"

def instructionsFile : String := "FLOWTRACT-INSTRUCTIONS.md"

/-- **The report as a file**: the marker line of its kind of generated file and the text
(`Effects.generatedAs`), so that the next run replaces it while nobody has changed it, and so
that a later run that finds it among the sources of the project knows it for a file of
Flowtract's own. What is printed without `--out` has no marker line. -/
def reportContent (hash : String → String) (f : Cli.Format) (text : String) : String :=
  match f with
  | .json => Translator.markedObject hash text
  | _ => Effects.generatedAs Effects.textMarking hash text

/-- What an invocation asks of this program. -/
inductive Mode where
  | verify
  | checkRequirement
  | checkProof
  | prove
  /-- `instruct --task formalize` or `--task amend` for a project: no pipeline. -/
  | author
  /-- `instruct --task repair --artifact requirement` for a project: no pipeline. -/
  | repairRequirement
  deriving DecidableEq, Repr

/-- The end of a run, as the shell prints it. -/
structure End where
  exit : Nat
  stdout : String := ""
  stderr : String := ""
  files : List (String × String) := []
  /-- The files `--save-result` receives. -/
  saved : List (String × String) := []

/-- How the ends of an invocation are printed: the operation, the target named, and whether
the output is the machine-readable form. Read from the options as typed, so that it is
known also for a command line that is refused. -/
structure Shape where
  operation : String
  target : String
  json : Bool

def Shape.of (operation : String) (options : List (String × String)) : Shape :=
  { operation, target := (options.lookup Cli.Opt.target.name).getD ""
    json := options.lookup Cli.Opt.format.name == some "json" }

def checkFormat : String := "flowtract-check-output/3"

def instructFormat : String := "flowtract-instruct-output/1"

/-- **The document of an end without a result** (`--format json`): the same members for
every operation and every kind of end — `schema` (the format of the operation), `message`
(the first line), `exit`, `reason` (`code`, and `text` where there is one), `detail` —
and, so that it cannot be read as a result, `established: false` for `verify`,
`verification: "none"` for `check`, `delivered: false` for `instruct`. `more` is appended
(the names of the files written, for an end that wrote its result with `--out`). `cause`,
where there is one, is a word of this program for the rule that ended the run (finer than
`reason.code`, for programs that read the document; the list of the words is in the head
of this file); it takes no part in the exit code. `path`, where there is one, is the path
the end is about (a link that is refused, a file that has to be changed), written as the
caller would write it: below the project as typed, or below the directory of a package as
the manifest of the project writes it (`<package NAME>` for an absolute one). -/
def endDocument (sh : Shape) (o : Cli.Outcome) (detail : String) (message : String)
    (more : List (String × Adapter.Json) := []) (cause : String := "") (path : String := "") (misread : Bool := false) : String :=
  Verify.renderDocument (.obj (
    [("schema", .str (match sh.operation with
        | "verify" => Verify.outputFormat
        | "check" => checkFormat
        | _ => instructFormat)),
     ("message", .str message)] ++
    (match sh.operation, o with
      | "verify", .verified r => [("established", .bool r.established)]
      | "verify", _ => [("established", .bool false)]
      | "check", _ => [("verification", .str "none")]
      | _, .delivered => [("delivered", .bool true)]
      | _, _ => [("delivered", .bool false)]) ++
    [("target", .str sh.target), ("exit", nat (Cli.exitCode o)), ("reason", Verify.reasonJson o misread),
     ("detail", .str detail)] ++ (if cause.isEmpty then [] else [("cause", .str cause)]) ++
     (if path.isEmpty then [] else [("path", .str path)]) ++ more))

/-- **The first line as it is printed outside a JSON document** (on the standard error,
and as the first line of the text form of `check`): one physical line. The first line names
the target and, for a confirmed counterexample, the identifiers of propositions, which are
texts of the command line and of authors and may contain characters that break a line; as
in the text report (`Verify.oneLine`), each such character is written as the two characters
`\n`, so that no such text begins a line that reads like a line of the tool (review R9, N-6).
Inside a JSON document the message is a string and is left as it is. -/
def firstLine (message : String) : String := Verify.oneLine message

/-- What `instruct` adds to its message where it only prints: that no file was written, and how to get
them. `files` names what `--out` would write. -/
def printedOnly (files : String) : String :=
  "note: printed only; no file was written. --out <dir> writes " ++ files ++ ".\n"

/-- The standard output and the standard error of an `instruct` that only prints: the note comes first, before the long text; before JSON it cannot. -/
def printedEnd (json : Bool) (note message packageText instructions : String) : End :=
  { exit := Cli.exitCode .delivered
    stdout := if json then packageText else "> " ++ note ++ "\n" ++ instructions
    stderr := if json then note ++ message else message }

/-- An end without a report: the first line and one line of detail on the standard error;
with `--format json` also the document `endDocument` on the standard output. -/
def endOf (sh : Shape) (o : Cli.Outcome) (detail : String) (cause : String := "")
    (path : String := "") : End :=
  let headline := Verify.headline sh.target o
  { exit := Cli.exitCode o
    stdout := if sh.json then endDocument sh o detail headline [] cause path else ""
    stderr := firstLine headline ++ "\n" ++ (if detail.isEmpty then "" else detail ++ "\n") }

def unsupported (sh : Shape) (what : String) : End :=
  endOf sh (.unsupported (.artifact [("", "invocation", what)])) ("not supported: " ++ what)

def unusable (sh : Shape) (detail : String) (cause : String := "") (path : String := "") : End :=
  endOf sh (.input (.artifact detail)) ("unusable input: " ++ detail) cause path

def failed (sh : Shape) (detail : String) : End := endOf sh (.failed detail) ""

/-- **An end the shell decided**, worded here (`--shell-end`): `usage` (the argument list
is not pairs), `input` (unusable input), `unsupported` (outside the supported range),
`failed` (a failure of the processing). The exit
code is the one of the kind. `cause`: the word of the shell for its rule, if it gave one; `path`: the path the end is about, if
it gave one (both are handed on into the JSON end). -/
def shellEnd (sh : Shape) (kind message : String) (cause path : String := "") : Except String End :=
  match kind with
  | "usage" => pure (endOf sh (.usage .incompleteSelection) ("wrong use: " ++ message) cause path)
  | "input" => pure (unusable sh message cause path)
  | "unsupported" =>
    pure (endOf sh (.unsupported (.artifact [("", "invocation", message)])) ("not supported: " ++ message) cause path)
  | "failed" => pure (endOf sh (.failed "see the next line") ("failure of the processing: " ++ message) cause path)
  | other => throw ("input document: unknown kind " ++ other)

open Lean Elab Term in
/-- The modules of the formal package that hold the roots of the semantics digest. -/
elab "semantics_modules%" : term => do
  let env ← getEnv
  let ms := (SemanticsDigest.roots.filterMap (Kernel.moduleOf env)).eraseDups
  return toExpr (ms.map (·.toString))

def semanticsModules : List String := semantics_modules%

/-- What the command line decides. -/
structure Plan where
  mode : Mode
  inv : Cli.Invocation
  shape : Shape
  target : String
  /-- The options of the pipeline, as `translate` takes them. -/
  translateOptions : List (String × String)
  limits : Cli.Limits

def Plan.pipeline (p : Plan) : Bool :=
  p.mode != .checkRequirement && p.mode != .author && p.mode != .repairRequirement

def Plan.proofs (p : Plan) : Bool := p.mode == .verify || p.mode == .checkProof

def Plan.format (p : Plan) : Cli.Format :=
  ((p.inv.get .format).bind Cli.parseFormat).getD .human

def Plan.out (p : Plan) : Bool := (p.inv.get .out).isSome

/-- The files `--out` receives, as far as the command line alone names them. -/
def Plan.knownFiles (p : Plan) : List String :=
  if p.out && p.mode == .verify then [reportFile p.format] else []

/-- The files `--save-result` receives if the run has a report. -/
def Plan.savedFiles (p : Plan) : List String :=
  if (p.inv.get .saveResult).isSome && p.mode == .verify then
    [Verify.Saved.fileName SavedResults.sha p.target] else []

def pipelineNames : List String :=
  ((Cli.Operation.translate.allowed.filter fun o =>
    o != .format && o != .out && o != .overwrite).map Cli.Opt.name)

/-- **The judgement of the command line.** -/
def plan (operation : String) (options : List (String × String)) : Except End Plan := do
  let target := (options.lookup Cli.Opt.target.name).getD ""
  let sh := Shape.of operation options
  if !["verify", "check", "instruct"].contains operation then
    throw (endOf sh (.usage (.unknownOperation operation)) (usageMessage (.unknownOperation operation)))
  let inv ← match Cli.parse ⟨operation, options⟩ with
    | .ok inv => pure inv
    | .error e => throw (endOf sh (.usage e) (usageMessage e))
  -- the combinations this version does not build: one judgement with `describe` (`SelfDescription.formGap`)
  if let some what := SelfDescription.formGap inv then
    throw (unsupported sh what)
  let mode := match inv.operation with
    | .verify => Mode.verify
    | .check => if Cli.artifactOf inv.options == some .proof then Mode.checkProof else Mode.checkRequirement
    | _ =>
      match Cli.taskOf inv.options with
      | some .prove => Mode.prove
      | some .formalize | some .amend => Mode.author
      | _ => Mode.repairRequirement
  let translateOptions := options.filter fun o => pipelineNames.contains o.1
  if mode != .checkRequirement && mode != .author && mode != .repairRequirement then
    match proceed? translateOptions with
    | .error o =>
      match o.outcome?, o.final? Reader.message with
      | some oc, some f => throw (endOf sh oc f.stderr.trimAsciiEnd.copy)
      | _, _ => throw (failed sh "the command line of the pipeline has no judgement")
    | .ok _ => pure ()
  pure { mode, inv, shape := sh, target, translateOptions, limits := inv.limits }

/-- What the author can do if a proof of the project took the memory. Which program it was is not known here, so it is said as a condition. -/
def proofMemoryHint : String :=
  " (if a proof of the project took it: where a proof computes a run or a property of the whole model, write `by decide +kernel` in the place of `by decide`; docs/verify-guide.md, section 5.1)"

def interruptedEnd (p : Plan) (k : Cli.LimitKind) (seen : Cli.LimitSeen := .stopped) : End :=
  endOf p.shape (.interrupted k)
    (Cli.limitText p.limits k seen ++ (if k == .memory then proofMemoryHint else "") ++
      "; nothing was verified, checked or delivered and no file was written. This is a technical interruption, not a result about the requirements or the SQL.")

/-! ## Documents -/

def filesJ (fs : List (String × String)) : Json :=
  .arr (fs.map fun f => Json.mkObj [("name", .str f.1), ("content", .str f.2)]).toArray

def endMembers (e : End) : List (String × Json) :=
  [("exit", .num e.exit), ("stdout", .str e.stdout), ("stderr", .str e.stderr),
   ("files", filesJ e.files), ("saved", filesJ e.saved)]

def finalJ (e : End) : Json :=
  Json.mkObj (([("schema", .str stepSchema), ("kind", "final")] : List (String × Json)) ++ endMembers e)

def pairsJ (xs : List (String × String)) : Json :=
  .arr (xs.map fun x => Json.arr #[.str x.1, .str x.2]).toArray

def proceedJ (p : Plan) : Json :=
  Json.mkObj
    [ ("schema", .str stepSchema), ("kind", "proceed"),
      ("limits", Json.mkObj
        [("timeSeconds", .num p.limits.timeSeconds), ("memoryMegabytes", .num p.limits.memoryMegabytes)]),
      ("interrupted", Json.mkObj
        [("time", Json.mkObj (endMembers (interruptedEnd p .time))),
         ("memory", Json.mkObj (endMembers (interruptedEnd p .memory))),
         ("buildMemory", Json.mkObj (endMembers (interruptedEnd p .memory .buildFailed)))]),
      ("plan", Json.mkObj
        [("pipeline", .bool p.pipeline), ("proofs", .bool p.proofs),
         ("translateOptions", pairsJ p.translateOptions),
         ("semanticsModules", Reader.strs semanticsModules),
         ("out", .bool p.out),
         ("files", Reader.strs p.knownFiles),
         ("saved", Reader.strs p.savedFiles)]) ]

def needJ (requests : List Translate.Request) (roundsLeft : Nat) : Json :=
  Json.mkObj
    [ ("schema", .str stepSchema), ("kind", "need"), ("roundsLeft", .num roundsLeft),
      ("requests", .arr (requests.map fun r => Json.mkObj
        [("id", .str r.id), ("entry", .str r.entry.name), ("payload", .str (Translator.hex r.payload))]).toArray) ]

/-- The configuration of the project, as the shell read it from `flowtract.toml`. -/
structure ProjectIn where
  systems : String
  evidence : String
  specification : List String
  proofs : List String
  goals : String
  /-- The constant of the contracts (`[catalog] contracts`); the empty text if the project names none. -/
  contracts : String
  /-- The constant of the declared schemas (`[catalog] schemas`); the empty text if the project names none. -/
  schemas : String
  /-- The source directory of the project (for the texts of a work package only). -/
  src : String
  /-- The build directory of the copy of the project in the directory of the run, into
  which the shell had `lake` compile the project's own modules (resolved). -/
  build : String
  /-- The directory of the run in the build area of Flowtract in the project
  (`.flowtract/build/<run>`, resolved): the copy of the sources of the project and of the
  packages it names by a local path, and what `lake` compiled of them. -/
  run : String
  /-- The directories of the packages whose compiled modules are used as `lake` finds them
  (resolved): the packages directory of the project and the formal package of Flowtract. -/
  asFound : List String
  /-- What each directory of `asFound` is called in a message, in the same order. -/
  asFoundNames : List String
  /-- Those of the directories `asFound` that are a package the project names by a local
  path under the name of the formal package of Flowtract (resolved). A module read from
  one of them must be a compiled module this program was built with
  (`Generator.Formal.check`). -/
  formal : List String
  /-- The source files the shell copied into the directory of the run, with the SHA-256 of
  each (`Verify.Saved.SourceFile`): what a saved result records of the sources. -/
  sources : List Verify.Saved.SourceFile

def ProjectIn.contractsConst (p : ProjectIn) : Option Name :=
  if p.contracts.isEmpty then none else some p.contracts.toName

def ProjectIn.schemasConst (p : ProjectIn) : Option Name :=
  if p.schemas.isEmpty then none else some p.schemas.toName

structure StepDoc where
  operation : String
  options : List (String × String)
  tool : String × String
  project : ProjectIn
  /-- The compiled files read as the specification, as the mode `--specification-files`
  answered them after the first phase of the build (module, files). -/
  specificationFiles : Option (List (String × List String))
  /-- The identification of what is read as the specification, as the mode
  `--specification-files` computed it after the first phase of the build (the empty text:
  it could not be computed then). -/
  specificationIdentity : Option String
  translate : Option Json
  /-- The build of the proofs failed: the step is `goalsStep`, and nothing is judged. -/
  proofsDoNotBuild : Bool := false
  /-- What that build printed. -/
  buildSaid : String := ""

def strList (j : Json) (k : String) : Except String (List String) := do
  (← Reader.arrField j k).mapM fun
    | .str s => pure s
    | _ => throw ("input document: key " ++ k ++ " is not an array of strings")

def stepDoc (j : Json) : Except String StepDoc := do
  Reader.onlyKeys "the document" ["schema", "operation", "options", "tool", "project", "specificationFiles", "specificationIdentity", "translate", "proofsDoNotBuild", "buildSaid"] j
  let schema ← Reader.strField j "schema"
  if schema != "flowtract-verify-input/2" then throw ("input document: unknown schema " ++ schema)
  let t ← Reader.field j "tool"
  Reader.onlyKeys "tool" ["name", "version"] t
  let p ← Reader.field j "project"
  Reader.onlyKeys "project" ["systems", "evidence", "specification", "proofs", "goals", "contracts", "schemas", "src", "build", "run", "asFound", "asFoundNames", "formal", "sources"] p
  pure { operation := ← Reader.strField j "operation"
         options := ← (← Reader.arrField j "options").mapM Reader.optionIn
         tool := (← Reader.strField t "name", ← Reader.strField t "version")
         project :=
           { systems := ← Reader.strField p "systems", evidence := ← Reader.strField p "evidence"
             specification := ← strList p "specification", proofs := ← strList p "proofs"
             goals := ← Reader.strField p "goals", contracts := ← Reader.strField p "contracts", schemas := ← Reader.strField p "schemas", src := ← Reader.strField p "src"
             build := ← Reader.strField p "build", run := ← Reader.strField p "run"
             asFound := ← strList p "asFound"
             asFoundNames := ← strList p "asFoundNames"
             formal := ← strList p "formal"
             sources := ← SavedResults.sourceFilesIn (← Reader.field p "sources") }
         specificationFiles := ← match (j.getObjVal? "specificationFiles").toOption with
           | none => pure none
           | some _ => do
             pure (some (← (← Reader.arrField j "specificationFiles").mapM fun f => do
               Reader.onlyKeys "a specification file" ["module", "paths"] f
               pure (← Reader.strField f "module", ← strList f "paths")))
         specificationIdentity := ← match (j.getObjVal? "specificationIdentity").toOption with
           | none => pure none
           | some _ => do pure (some (← Reader.strField j "specificationIdentity"))
         translate := (j.getObjVal? "translate").toOption
         proofsDoNotBuild := (j.getObjVal? "proofsDoNotBuild").toOption == some (.bool true)
         buildSaid := ← match (j.getObjVal? "buildSaid").toOption with
           | none => pure ""
           | some _ => Reader.strField j "buildSaid" }

/-! ## The run -/

/-- The modules whose root is one of the roots of the project's configured modules. -/
def projectRoots (p : ProjectIn) : List Name :=
  ((p.specification ++ p.proofs ++ [p.goals]).map fun m => m.toName.getRoot).eraseDups

/-- The texts and dependencies a work package gives for the constants of the project. -/
structure Texts where
  text : Digest → Option String
  deps : Digest → Option (List Digest)
  /-- The declarations outside the project and outside the Lean distribution that the
  constants of the project reach directly (a constructor, a projection or a recursor is
  named by its type), each with its module. -/
  outside : List Verify.OutsideDefinition
  /-- What a digest is the digest of (the first constant with that content), so that a missing
  dependency can be named and not only given by its digest. -/
  nameOf : Digest → Option Name
  /-- The constants of the project with a dependency whose content could not be read, and
  those dependencies. -/
  gaps : List (Name × List Name)

/-- The place of the source of a module of a package, from the place of its compiled file in the search path of the run
(`LEAN_PATH`): `lake` writes `<package>/.lake/build/lib/lean/A/B.olean` for `<package>/A/B.lean`. A package that arranges its
sources otherwise has no file there, and its text is then reported as not readable. -/
def packageSource (m : Name) : IO System.FilePath := do
  for lib in ← addSearchPathFromEnv [] do
    if ← (modToFilePath lib m "olean").pathExists then
      if let some package := (((lib.parent).bind (·.parent)).bind (·.parent)).bind (·.parent) then
        return modToFilePath package m "lean"
  throw (IO.userError "no compiled file of this module in the search path")

/-- Reads, for the named constants, the constants of the project they reach and the contracts it takes from a package, the
content identity, the source text of the defining module and the direct dependencies
inside the project. What a declaration depends on is what its content identity covers
(`Generator.readDecl`): the constants of its type, those of its body where the body is part
of the content (a definition), and what belongs to an inductive type. The proof of a theorem
is not followed: which proof Lean stored says nothing about what a statement means, and a
theorem Lean generated inside a definition (a `Decidable` instance, a definition by
well-founded recursion) refers in its proof to constants that nothing else reaches. -/
def projectTexts (l : Kernel.Loaded) (x : Catalog.Extraction) (p : ProjectIn) (named : List Name)
    (schemas : Digest) (schemasText : String) : IO Texts := do
  let roots := projectRoots p
  -- the modules of packages from which the project takes a contract into its list: a proof is written from the text of a contract
  let shared : List Name := match p.contractsConst.bind l.env.find? with
    | some (.defnInfo v) => ((v.value.getUsedConstantsAsSet.toList.filter fun c =>
        match l.env.find? c with
        | some ci => ci.type.isConstOf ``GoogleSql.Core.Contract && l.own c
        | none => false).filterMap (Kernel.moduleOf l.env)).eraseDups.filter fun m => !roots.contains m.getRoot
    | _ => []
  let ownProject (n : Name) : Bool :=
    match Kernel.moduleOf l.env n with
    | some m => roots.contains m.getRoot || shared.contains m
    | none => false
  -- what a constant refers to, the proof of a theorem left out (used for both lists below)
  let direct (n : Name) : List Name :=
    match l.env.find? n with
    | some (.thmInfo v) => v.type.getUsedConstantsAsSet.toList
    | some (.opaqueInfo v) => v.type.getUsedConstantsAsSet.toList
    | some ci => Kernel.refsOf ci
    | none => []
  let refs (n : Name) : List Name := (direct n).eraseDups.filter fun r => r != n && ownProject r
  -- the constants of the project the named ones reach
  let mut seen : List Name := []
  let mut work := named.filter ownProject
  let mut fuel := 100000
  while !work.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match work with
    | [] => pure ()
    | n :: rest =>
      work := rest
      if !seen.contains n then
        seen := n :: seen
        work := refs n ++ work
  -- what the extraction of the run does not hold is read here (`v.all` of a mutual type, for example)
  let held : NameSet := x.decls.foldl (fun s d => s.insert d.entry.name.toName) {}
  let tables := Digest.Tables.of x
  let missing := seen.filter fun n => !held.contains n && (tables.digest [n.toString]).isNone
  let more ← if missing.isEmpty then pure tables else Digest.Tables.of <$> Digest.extraction l.env l.own {} missing
  -- each identity once: a constant is asked for by everything that refers to it
  let read (n : Name) : Option Digest := (tables.digest [n.toString]).orElse fun _ => more.digest [n.toString]
  let ids : NameMap (Option Digest) := seen.foldl (fun m n => m.insert n (read n)) {}
  let digestOf (n : Name) : Option Digest := (ids.find? n).getD (read n)
  let mut names : List (Digest × Name) := []
  let mut gaps : List (Name × List Name) := []
  let mut sources : Std.HashMap Name (Option String) := {}
  let mut texts : List (Digest × Option String) := [(schemas, some schemasText)]
  let mut deps : List (Digest × Option (List Digest)) := [(schemas, some [])]
  for n in seen.reverse do
    let some d := digestOf n | continue
    let some m := Kernel.moduleOf l.env n | continue
    let source ← match sources[m]? with
      | some s => pure s
      | none =>
        let s ← try
            let file ← if roots.contains m.getRoot then pure (modToFilePath p.src m "lean") else packageSource m
            let t ← IO.FS.readFile file
            pure (some (t.replace "\r\n" "\n"))
          catch _ => pure none
        sources := sources.insert m s
        pure s
    texts := (d, source.map fun s =>
      (if shared.contains m then "-- Source of the module " ++ m.toString ++ " of a package the project uses.\n"
        else "-- Source of the project module " ++ m.toString ++ ".\n") ++ s) :: texts
    deps := (d, (refs n).mapM digestOf) :: deps
    names := (d, n) :: names
    let unread := (refs n).filter fun r => (digestOf r).isNone
    if !unread.isEmpty then gaps := (n, unread) :: gaps
  let typeOf (n : Name) : Name :=
    match l.env.find? n with
    | some (.ctorInfo v) => v.induct
    | some (.recInfo v) => v.all.headD n
    | _ => match l.env.getProjectionFnInfo? n with
      | some info => (match l.env.find? info.ctorName with
        | some (.ctorInfo v) => v.induct
        | _ => n)
      | none =>
        -- an auxiliary definition Lean generates for a type or a definition is named by it
        if n.isInternal || isAuxRecursor l.env n || isNoConfusion l.env n ||
            (match n with
              | .str _ last => ["ctorIdx", "toCtorIdx", "ctorElim", "ctorElimType"].contains last
              | _ => false) then n.getPrefix else n
  let outside := (seen.flatMap fun n =>
    ((direct n).filter fun r => !ownProject r && l.own r).map typeOf).eraseDups.map fun n =>
      { name := n, module := (Kernel.moduleOf l.env n).getD .anonymous }
  let named := names.reverse
  return { text := fun d => (texts.lookup d).join, deps := fun d => (deps.lookup d).join, outside
           nameOf := fun d => named.lookup d, gaps := gaps.reverse }

/-- One line per thing a package names without giving it: what it is, by name where the
project has one, and what to do. -/
def unavailableLines (texts : Option Texts) (p : Assist.Package) : List String :=
  let name (d : Digest) : String := match texts.bind (·.nameOf d) with
    | some n => "`" ++ n.toString ++ "`"
    | none => "the content " ++ d
  let gaps := (texts.map (·.gaps)).getD []
  let gapText := if gaps.isEmpty then "" else
    " Not readable in this project: " ++ "; ".intercalate (gaps.map fun (n, ms) =>
      ", ".intercalate (ms.map fun m => "`" ++ m.toString ++ "`") ++ " (referred to by `" ++ n.toString ++ "`)") ++ "."
  p.unavailable.map fun u => match u with
    | .text d => "the Lean source of " ++ name d ++ " could not be read; report it"
    | .goal k => "the proof goal of proposition " ++ k.1 ++ " (" ++ Verify.kindName k.2 ++ ") could not be written; report it"
    | .node n => "the Lean text of the node " ++ n ++ " could not be written; report it"
    | .dependencies d => "what " ++ name d ++ " depends on could not be determined." ++ gapText ++
        " Write the definition with fewer generated parts (a function to Bool instead of a predicate with an instance of your own, for example) or report it; missing dependency information is never \"no dependencies\""

/-- The answer of `check`: the first line, what is said once about all problems (`notes`), then the problems. In the text form every
problem and every confirmed counterexample is one physical line (`firstLine`): they name
identifiers of propositions, which authors wrote. -/
def checkEnd (p : Plan) (artifact target : String) (o : Cli.Outcome) (problems : List String)
    (evidence : List Adapter.Json) (confirmed : List String := []) (notes : List String := [])
    (more : List (String × Adapter.Json) := []) : End :=
  -- as many problems as are listed (a proposition whose columns differ too has one line); none stays none
  let shown : Cli.Outcome := match o with
    | .checked (n + 1) => .checked (if problems.isEmpty && confirmed.isEmpty then n + 1 else problems.length + confirmed.length)
    | o => o
  let message :=
    match shown with
    | .checked 0 =>
      "CHECKED (" ++ artifact ++ "): no problem found. NO VERIFICATION WAS PERFORMED OR ESTABLISHED BY THIS CHECK; `flowtract verify` decides."
    | .checked n =>
      "CHECKED (" ++ artifact ++ "): " ++
        toString n ++ " problem(s)" ++
        (if confirmed.isEmpty then "" else ", of which " ++ toString confirmed.length ++
          " confirmed counterexample(s): that evidence is in order and shows that a goal does not hold") ++
        ". NO VERIFICATION WAS PERFORMED OR ESTABLISHED."
    | _ => Verify.headline target o
  let doc : Adapter.Json :=
    .obj ([("schema", .str checkFormat), ("message", .str message), ("verification", .str "none"),
      ("artifact", .str artifact), ("target", .str target), ("exit", nat (Cli.exitCode o)),
      ("reason", Verify.reasonJson shown), ("problems", strs problems),
      ("confirmedCounterexamples", strs confirmed), ("evidence", .arr evidence), ("notes", strs notes)] ++ more)
  match p.format with
  | .json => { exit := Cli.exitCode o, stdout := Verify.renderDocument doc, stderr := firstLine message ++ "\n" }
  | _ =>
    { exit := Cli.exitCode o
      stdout := Verify.lines ([firstLine message, ""] ++
        (if notes.isEmpty then [] else notes.map firstLine ++ [""]) ++ (if problems.isEmpty then [] else
        ["Problems:"] ++ problems.map (fun d => firstLine ("  - " ++ d)) ++ [""]) ++
        (if confirmed.isEmpty then [] else
          ["Confirmed counterexamples (not a defect of the evidence: a finding about the SQL or the requirement, in the formal model; `flowtract verify` prints the data):"] ++
            confirmed.map (fun d => firstLine ("  - " ++ d)) ++ [""]) ++
        (if evidence.isEmpty then [] else
          ["Evidence (facts established about the named theorems):"] ++
            evidence.map fun e => "  " ++ renderJson e)) }

/-- The refusal of something the run would take as the project's own although it does not
come from a module this run compiled. -/
def notOfThisRun (what : String) : String :=
  what ++ " is not in a module of the project itself, which this run had lake compile from the copy of the sources in the build area of Flowtract (.flowtract/build in the project): it comes from a package the project requires or from the Lean distribution. The requirement systems, the statements, the assumptions and the evidence have to be in modules of the project itself; nothing was verified"

/-- What a run knows of the compiled project after loading it. -/
structure Project where
  loaded : Kernel.Loaded
  /-- The modules read from inside the build directory of the build area. -/
  built : List Name
  /-- The modules read as the specification (`Kernel.importClosure` of the specification
  modules and of the modules of the semantics digest). -/
  spec : NameSet
  /-- Those of them that are not of the Lean distribution, with their compiled files. -/
  specificationFiles : List (String × List String)

/-- What is said when compiled modules cannot be loaded. The cause is not identified. -/
def loadingAdvice : String :=
  " (the cause was not identified; if the files are there, the system may have had too little free memory, also where physical memory is left: end other programs and run the command again)"

/-- What Lean said when a module could not be loaded: the first line, with the directory of the Lean
toolchain named as the shell names it, so that no place of the machine stands in a report. -/
def loadingSaid (e : String) : IO String := do
  let sysroot ← try pure (← findSysroot).toString catch _ => pure ""
  let line := (e.splitOn "\n").headD ""
  return if sysroot.isEmpty then line
    else (line.replace sysroot "<lean toolchain>").replace (sysroot.replace "\\" "/") "<lean toolchain>"

/-- **Loads the compiled project and applies the rules about where its modules come
from** (the head of this file). `proofs`: whether the modules of the proofs are loaded too
(the second phase of the build was run). `own`: whether the modules are loaded into memory
of this process alone (`Kernel.loadOwn`; the step that judges), or as the runtime maps
them (`Kernel.load`; the step after the first phase of the build, before any code of a
proof file has run in this run). -/
def loadProject (p : Plan) (cfg : ProjectIn) (proofs : Bool) (own : Bool) : IO (Except End Project) := do
  let specRoots := (cfg.specification ++ semanticsModules).eraseDups
  let modules := (specRoots ++ (if proofs then cfg.proofs else [])).eraseDups
  let loaded ← try
      let sysroot ← findSysroot
      if own then Kernel.loadOwn sysroot (modules.map String.toName)
      else pure (Except.ok (← Kernel.load sysroot (modules.map String.toName)))
    catch e => pure (Except.error (toString e))
  let l ← match loaded with
    | .ok l => pure l
    | .error e =>
      return .error (failed p.shape ("the compiled modules of the project could not be loaded: " ++
        (← loadingSaid e) ++ loadingAdvice))
  -- the Lean distribution the project selects must be the one this program was built with
  let dist ← try Kernel.distributionFault? l catch e => pure (some ("the compiled modules of the Lean distribution could not be read: " ++ ((toString e).splitOn "\n").headD ""))
  if let some fault := dist then
    return .error (failed p.shape ("the Lean toolchain of the project is not the one this version of Flowtract works with: " ++ fault ++
      ". The project has to select that toolchain (the file lean-toolchain), and it has to be the one on the PATH of the caller; nothing was verified"))
  -- which modules were read from the build area (`Kernel.builtModules`)
  let built ← try Kernel.builtModules l cfg.build cfg.run (cfg.asFound.map System.FilePath.mk) catch e => pure (.error ("moduleNotFound", "where the compiled modules of the project were read from could not be determined (" ++ ((toString e).splitOn "\n").headD "" ++ "); nothing was verified"))
  let built ← match built with
    | .ok b => pure b
    | .error (cause, e) => return .error (unusable p.shape e cause)
  -- a package used as found under the name of the formal package is the one of this tool
  let formal ← try Generator.Formal.check l.env (cfg.formal.map System.FilePath.mk) ((cfg.asFound.map System.FilePath.mk).zip cfg.asFoundNames) catch e => pure (some ("whether the compiled modules of the formal package are the ones this program was built with could not be determined (" ++ ((toString e).splitOn "\n").headD "" ++ "); nothing was verified", ""))
  if let some (fault, file) := formal then
    return .error (unusable p.shape fault "formalPackageNotOfThisTool" file)
  if let some m := (modules.filter fun m => !semanticsModules.contains m).find? fun m => !built.contains m.toName then
    return .error (unusable p.shape (notOfThisRun ("the module " ++ m ++ ", which flowtract.toml names under [verify],")) "moduleNotOfThisRun")
  -- what is read as the specification does not contain a module of the proofs or of the goals
  let spec := Kernel.importClosure l.env (specRoots.map String.toName) {}
  if let some m := (cfg.proofs ++ [cfg.goals]).find? fun m => spec.contains m.toName then
    return .error (unusable p.shape ("the module " ++ m ++ ", which flowtract.toml names under [verify] as a module of the proofs or as the module of the generated goals, is imported by the specification (a module of [verify] specification, directly or through other modules). The specification is built first and without the proofs, so that a proof file cannot take part in what is read as the requirement; a specification that imports the proofs cannot be verified; nothing was verified") "specificationImportsProofs")
  let files ← try pure (Except.ok (← Kernel.specificationFiles l (specRoots.map String.toName))) catch e => pure (Except.error (toString e))
  match files with
  | .ok specificationFiles => return .ok { loaded := l, built, spec, specificationFiles }
  | .error e =>
    return .error (failed p.shape ("the compiled files of the specification could not be listed: " ++ ((e.splitOn "\n").headD "")))

/-- **The statements and assumptions that are roots of the identification of the
specification**: those that the requirement systems name (all systems of the constant, not
only the one of the target), that the loaded environment has, and that are defined in a
module read as the specification. The same rule in both steps: after the first phase every
loaded module is one read as the specification; in the step that judges, a constant that a
module of the proofs defines is not a root (for the system of the target it is refused by
its own rule, `constantNotOfSpecification`). -/
def identityRoots (project : Project) (systems : List Spec.System) : List Name :=
  ((systems.flatMap fun s => s.statements ++ s.assumptions).eraseDups).filter fun c =>
    match Kernel.moduleOf project.loaded.env c with
    | some m => project.spec.contains m
    | none => false

/-- The identification of what is read as the specification, in the loaded project
(`Facts.identity` with `identityRoots`). A constant of the schemas that the project does not have is
left out: an operation about a requirement alone does not need it, and one about a pipeline refuses
it before. -/
def identityOf (project : Project) (systemsConst : Name) (contracts schemas : Option Name) (systems : List Spec.System) :
    IO (Option Facts.Identity) := do
  try Facts.identity project.loaded systemsConst contracts (schemas.filter project.loaded.env.contains) (identityRoots project systems)
  catch _ => pure none

/-- **What the requirement system alone decides about a run of a pipeline**, told as soon as the specification is built: there is no
requirement system for the target, or `Verify.systemFault?` ends the run (`Verify.fault_of_systemFault`: the whole run would end
in the same way). Constants that are not of this run or not of the specification are left to the step that judges, which says so. -/
def systemEnd? (p : Plan) (cfg : ProjectIn) (project : Project) (systems : List Spec.System) : Option End := do
  let own (c : Name) := (Kernel.moduleOf project.loaded.env c).any project.built.contains
  if !p.pipeline || !own cfg.systems.toName then none
  match Verify.systemFor p.target systems cfg.systems with
  | .error e => some (unusable p.shape e)
  | .ok s =>
    if !(Facts.namedConstants s []).all own then none
    let o ← Verify.systemFault? (Facts.shapes project.loaded s) s
    some (endOf p.shape o (match o with
      | .input (.artifact d) => d
      | _ => ""))

/-- The mode `--specification-files`: after the first phase of the build (the
specification without the proofs), the compiled files that are read as the specification
and the identification of what is read as the specification (`identity`; the empty text if
the requirement systems cannot be read or the identification cannot be computed — the step
that judges then ends the run, since it accepts only an identification equal to the one it
computes itself). The step `files`, or the end of the run. -/
def specificationFilesStep (j : Json) : IO (Except String Json) := do
  let doc ← match stepDoc j with
    | .ok d => pure d
    | .error e => return .error e
  let p ← match plan doc.operation doc.options with
    | .ok p => pure p
    | .error e => return .ok (finalJ e)
  match ← loadProject p doc.project false false with
  | .error e => return .ok (finalJ e)
  | .ok project =>
    let systemsConst := doc.project.systems.toName
    let identity ← match Project.readSystems project.loaded.env systemsConst with
      | .error _ => pure ""
      | .ok systems => do
        if let some e := systemEnd? p doc.project project systems then return .ok (finalJ e)
        pure (((← identityOf project systemsConst doc.project.contractsConst doc.project.schemasConst systems).map (·.value)).getD "")
    return .ok (Json.mkObj
      [ ("schema", .str stepSchema), ("kind", "files"), ("identity", .str identity),
        ("files", .arr (project.specificationFiles.map fun f =>
          Json.mkObj [("module", .str f.1), ("paths", Reader.strs f.2)]).toArray) ])

/-- The refusal of a constant of the requirement system that is defined in a module of the
proofs. -/
def notOfSpecification (what : String) : String :=
  what ++ " is not defined in a module that is read as the specification (a module flowtract.toml names under [verify] specification, or a module that one of them imports): it is defined in a module that is built with the proofs, or in none that was loaded. The requirement systems, the statements and the assumptions are read only from modules that were built before the proofs and without them; nothing was verified"

/-- The command line of the structural check of a requirement, as `instruct` was given it. -/
def requirementCheckCommand (p : Plan) : String :=
  let keep := ["project", "target"]
  "flowtract check --artifact requirement" ++ String.join ((p.inv.options.filter fun o => keep.contains o.1.name).map fun o =>
    " --" ++ o.1.name ++ " " ++ Instructions.quoteArg o.2)

/-- **The work package of a requirement** (`instruct --task formalize`, `amend`, `repair
--artifact requirement`): `Assist.package` with the context of the project, rendered by
`Verify.requirementPackageJson` and `Authoring.text`. What it decides itself, as the
implementer's judgement: `formalize` for a target that already has a requirement system ends as
unusable input (3) and names `amend`; `amend` needs exactly one system for the target (3
otherwise); `repair` takes the systems `check --artifact requirement` would check (the target's,
or all without a target) and gives back what that check reports. -/
def authorEnd (p : Plan) (cfg : ProjectIn) (l : Kernel.Loaded) (systemsConst : Name)
    (systems : List Spec.System) (target : String) (ownConstant specConstant : Name → Bool)
    (identified : IO (Except End Facts.Identity)) (toolVersions : List (String × String)) : IO End := do
  let task := (Cli.taskOf p.inv.options).getD .formalize
  let forTarget := systems.filter (·.target == target)
  let current ← match task with
    | .formalize =>
      if forTarget.isEmpty then pure none
      else return unusable p.shape ("the project already states a requirement system for the target " ++ target ++
        "; a new one would be a second system for the same target. Use --task amend to change it") "systemExists"
    | .amend =>
      match Verify.systemFor target systems cfg.systems with
      | .ok s => pure (some s)
      | .error e => return unusable p.shape e
    | _ =>
      -- repair: with --target, the system of that target by the rule of `check` (unknown or
      -- ambiguous: unusable input); without it, the one system of the project
      if !target.isEmpty then
        match Verify.systemFor target systems cfg.systems with
        | .ok s => pure (some s)
        | .error e => return unusable p.shape e
      else match systems with
        | [s] => pure (some s)
        | [] => return unusable p.shape ("the project states no requirement system (" ++ cfg.systems ++
            " is empty): there is nothing to repair; a new one is written with --task formalize") "noSystem"
        | _ => return unusable p.shape ("the project states " ++ toString systems.length ++
            " requirement systems; name the one to repair with --target (flowtract check --artifact requirement lists the problems of all of them)") "severalSystems"
  -- the systems the structural check reads (repair): the one repaired
  let checked := current.toList
  let mut drafts : List (Spec.System × List Spec.ConstInfo × Digest) := []
  for s in checked do
    if let some c := (Facts.namedConstants s []).find? fun c => !ownConstant c then
      return unusable p.shape (notOfThisRun ("the constant " ++ c.toString ++ ", which the requirement system names,")) "constantNotOfThisRun"
    if let some c := (Facts.namedConstants s []).find? fun c => !specConstant c then
      return unusable p.shape (notOfSpecification ("the constant " ++ c.toString ++ ", which the requirement system names,")) "constantNotOfSpecification"
    let r ← Facts.read l systemsConst s []
    drafts := drafts ++ [(s, r.consts, r.specDigest.getD "")]
  if let .error e ← identified then return e
  let target := if target.isEmpty then (current.map (·.target)).getD "" else target
  let problems := if task == .repair then Verify.draftSetProblems (some target) drafts else []
  -- the texts of the statements and assumptions of the current system, and what they reach
  let (consts, specDigest, extraction) ← match current with
    | some s => do
      let r ← Facts.read l systemsConst s []
      pure (r.consts, r.specDigest.getD "", some r.extraction)
    | none => pure ([], "", none)
  let texts ← match current, extraction with
    | some s, some x => some <$> projectTexts l x cfg (Facts.namedConstants s []) "" ""
    | _, _ => pure none
  let libraryText (d : Digest) : Option String := (Library.authorItems.find? (·.digest == d)).map (·.text)
  let ctx : Assist.Context :=
    { toolVersions, semanticsDigest := Digest.toolSemantics, imports := ["Flowtract.Verify", "Flowtract.Spec"] ++ cfg.specification
      library := Library.authorItems.map (·.digest)
      text := fun d => (libraryText d).orElse fun _ => texts.bind (·.text d)
      deps := fun d => if (libraryText d).isSome then some [] else texts.bind (·.deps d)
      limit := 100000, lowered := fun _ => none, goalText := fun _ => none, messages := fun _ => [] }
  let c := Verify.draftCheckers consts
  let req : Option Assist.Requirement := current.map fun s => ⟨s.identity consts specDigest []⟩
  let work : Assist.Work := match task, req with
    | .amend, some d => .amend d
    | .repair, some d => .repair (.draft target) (.requirement d)
    | _, _ => .formalize target
  let package := Assist.package c ctx work
  let otherTargets := (systems.filter (·.target != target)).map (·.target)
  -- the declarations outside the project that the package prints anyway (the library of authoring)
  -- are not listed as not printed
  let printed := Library.authorItems.map (·.name)
  let outside := ((texts.map (·.outside)).getD []).filter fun o => !printed.contains o.name.toString
  let checkCommand := requirementCheckCommand p
  let packageText := Verify.renderDocument
    (Verify.requirementPackageJson package current otherTargets outside problems checkCommand)
  let instructions := Authoring.text package
    { target, current, otherTargets, systemsConst := cfg.systems, specModules := cfg.specification
      problems, checkCommand, unavailable := unavailableLines texts package, notPrinted := outside.map (·.name.toString) }
  let sha : String → String := fun s => Generator.Sha256.hex s.toUTF8
  let message := firstLine ("WORK PACKAGE DELIVERED (" ++ Verify.tag task ++ ") for " ++ Authoring.targetWords target ++
    "; NO VERIFICATION WAS PERFORMED OR ESTABLISHED." ++
    (if package.usable then "" else " THE PACKAGE IS NOT COMPLETE: " ++ "; ".intercalate (unavailableLines texts package) ++ ".")) ++ "\n"
  if p.out then
    return { exit := Cli.exitCode .delivered, stderr := message
             files := [(packageFile, Translator.markedObject sha packageText),
               (instructionsFile, Effects.generatedAs Effects.markdownMarking sha instructions)]
             stdout := if p.format == .json then
                 endDocument p.shape .delivered "the work package was written into the output directory"
                   message.trimAsciiEnd.copy
                   [("usable", .bool package.usable), ("files", strs [packageFile, instructionsFile])]
               else "" }
  else
    return printedEnd (p.format == .json) (printedOnly "the instructions and the work package") message packageText instructions

/-- The goals module of a run as `instruct` writes it. The marker line carries the hash of the
module text (`Effects.generated`). -/
def goalsSource (cfg : ProjectIn) (i : Verify.Input) : String :=
  Effects.generated (fun s => Generator.Sha256.hex s.toUTF8)
    (Verify.goalsModule i cfg.goals.toName (cfg.specification.map String.toName))

/-- The goals module among the sources of the run, compared with the one of the run (line ends
apart). The marker line is left out: it carries the hash of the rest. `none`: no such file. -/
def goalsOnDisk (cfg : ProjectIn) (i : Verify.Input) : IO (Option Verify.GoalsOnDisk) := do
  let source ← try
      pure (some (← IO.FS.readFile (modToFilePath cfg.src cfg.goals.toName "lean")))
    catch _ => pure none
  let some source := source | return none
  let here := (source.replace "\r\n" "\n").splitOn "\n"
  let run := (goalsSource cfg i).splitOn "\n"
  let first := run.head?.getD ""
  let isMarker := ((here.head?.getD "").take 24) == first.take 24
  return some { module := cfg.goals
                difference := if isMarker then Verify.firstDifference 2 here.tail run.tail
                  else Verify.firstDifference 1 here run.tail }

/-- **The step after a build of the proofs that failed** (member `proofsDoNotBuild` of the
document): whether the goals module of the project is the one of this run, as a sentence; where it
cannot be told, the text is empty. Where it is the one of this run and the build says that Lean reached a limit
in that very module (`Verify.goalsLimit?`), the cause is a resource limit and not the input: the run ends with 5. -/
def goalsStep (p : Plan) (doc : StepDoc) (t : Delivered) : IO Json := do
  let cfg := doc.project
  let answer (s : String) : Json :=
    Json.mkObj [("schema", .str stepSchema), ("kind", "goals"), ("text", .str s)]
  let .ok project ← loadProject p cfg false true | return answer ""
  let .ok systems := Project.readSystems project.loaded.env cfg.systems.toName | return answer ""
  let .ok s := Verify.systemFor p.target systems cfg.systems | return answer ""
  let i : Verify.Input :=
    { translation := t, dialect := "", engine := "", declared := t.inputs, system := s, evidence := [], consts := []
      specDigest := "", facts := [], certificates := ⟨.no, .no, .no, .no, .no⟩
      projectSemantics := "", toolSemantics := "", toolVersions := [] }
  let disk ← goalsOnDisk cfg i
  match disk, Verify.goalsLimit? cfg.goals doc.buildSaid with
  | some ⟨_, none⟩, some limit =>
    let e := failed p.shape (Verify.goalsTooLargeText i cfg.goals (goalsSource cfg i) limit)
    return Json.mkObj (([("schema", .str stepSchema), ("kind", "goalsTooLarge")] : List (String × Json)) ++ endMembers e)
  | _, _ => return answer (firstLine (Verify.goalsModuleText false disk))

/-- The run after the translation (if any): everything read from the project. -/
def afterTranslation (p : Plan) (doc : StepDoc) (translation : Option Delivered)
    (reading : Option Adapter.ReadInput := none) : IO End := do
  let target := p.target
  let cfg := doc.project
  let project ← match ← loadProject p cfg p.proofs true with
    | .ok x => pure x
    | .error e => return e
  let l := project.loaded
  let built := project.built
  -- the compiled files read as the specification are those of the first phase of the build
  let some recorded := doc.specificationFiles
    | return failed p.shape "the run was started without the list of the compiled files of the specification"
  if project.specificationFiles != recorded then
    return unusable p.shape "the compiled files that are read as the specification are not the ones recorded after the first phase of the build (the specification alone, before the proofs were built): since then a module was added to or taken from what the specification imports, or a compiled file of it is found at another place. The build of the proofs must not change the specification; nothing was verified" "specificationChanged"
  let ownConstant (c : Name) : Bool :=
    match Kernel.moduleOf l.env c with
    | some m => built.contains m
    | none => !l.env.contains c
  -- of the project and read as the specification: compiled in the first phase, without the proofs
  let specConstant (c : Name) : Bool :=
    match Kernel.moduleOf l.env c with
    | some m => built.contains m && project.spec.contains m
    | none => !l.env.contains c
  let systemsConst := cfg.systems.toName
  if !ownConstant systemsConst then
    return unusable p.shape (notOfThisRun ("the constant " ++ cfg.systems ++ " of the requirement systems")) "constantNotOfThisRun"
  if !specConstant systemsConst then
    return unusable p.shape (notOfSpecification ("the constant " ++ cfg.systems ++ " of the requirement systems")) "constantNotOfSpecification"
  if let some c := cfg.contractsConst then
    if !ownConstant c then
      return unusable p.shape (notOfThisRun ("the constant " ++ cfg.contracts ++ " of the contracts")) "constantNotOfThisRun"
    if !specConstant c then
      return unusable p.shape (notOfSpecification ("the constant " ++ cfg.contracts ++ " of the contracts")) "constantNotOfSpecification"
  let systems ← match Project.readSystems l.env systemsConst with
    | .ok s => pure s
    | .error e => return unusable p.shape e
  -- what this process has loaded as the specification is what the first phase of the build gave
  let identified : IO (Except End Facts.Identity) := do
    let some recorded := doc.specificationIdentity
      | return .error (failed p.shape "the run was started without the identification of the specification")
    match ← identityOf project systemsConst doc.project.contractsConst doc.project.schemasConst systems with
    | none =>
      return .error (failed p.shape "the identification of what is read as the specification could not be computed from the loaded project (a declaration that the requirement systems, a statement, an assumption or the semantics reach could not be read); nothing was verified")
    | some i =>
      if i.value == recorded then return .ok i
      else return .error (unusable p.shape "the specification that this run loaded for its judgement — the requirement systems, the statements, the assumptions and every declaration of the project and of the formal package that they and the definitions of the proof goals refer to, as this program has them in memory — is not the one that the first phase of the build gave (the specification alone, identified before any module of the proofs was built). A compiled file of the specification was changed in between: by the build of the proofs (code that a proof file runs while it is built, or a program it started) or by another program. Nothing was verified" "specificationChanged")
  -- the Lean named is the one that was loaded: the check above ended the run otherwise
  let toolVersions := [doc.tool, ("lean", Kernel.compiledLean)]
  let moduleOf (c : String) : String := ((Kernel.moduleOf l.env c.toName).map (·.toString)).getD ""
  let origin : Verify.Origin :=
    { systems := cfg.systems, systemsModule := moduleOf cfg.systems
      evidence := cfg.evidence, evidenceModule := moduleOf cfg.evidence
      specificationModules := cfg.specification, proofModules := cfg.proofs }
  match p.mode, translation with
  | .checkRequirement, _ =>
    let chosen ← if target.isEmpty then pure systems else
      match Verify.systemFor target systems cfg.systems with
      | .ok s => pure [s]
      | .error e => return unusable p.shape e
    let mut drafts : List (Spec.System × List Spec.ConstInfo × Digest) := []
    for s in chosen do
      if let some c := (Facts.namedConstants s []).find? fun c => !ownConstant c then
        return unusable p.shape (notOfThisRun ("the constant " ++ c.toString ++ ", which the requirement system names,")) "constantNotOfThisRun"
      if let some c := (Facts.namedConstants s []).find? fun c => !specConstant c then
        return unusable p.shape (notOfSpecification ("the constant " ++ c.toString ++ ", which the requirement system names,")) "constantNotOfSpecification"
      let r ← Facts.read l systemsConst s []
      drafts := drafts ++ [(s, r.consts, r.specDigest.getD "")]
    let problems := Verify.draftSetProblems (if target.isEmpty then none else some target) drafts
    if let .error e ← identified then return e
    let o : Cli.Outcome := .checked problems.length
    return checkEnd p "requirement" target o problems []
  | .author, _ | .repairRequirement, _ =>
    authorEnd p cfg l systemsConst systems target ownConstant specConstant identified toolVersions
  | _, none => return failed p.shape "an operation about a pipeline was run without a translation"
  | mode, some t =>
    let s ← match Verify.systemFor target systems cfg.systems with
      | .ok s => pure s
      | .error e => return unusable p.shape e
    let stated ← if p.proofs then
        match Project.readEvidence l.env cfg.evidence.toName with
        | .ok es => pure es
        | .error e => return unusable p.shape e
      else pure []
    let evidence ← match Verify.evidenceFor s systems stated with
      | .ok es => pure es
      | .error e => return unusable p.shape e
    if p.proofs && !ownConstant cfg.evidence.toName then
      return unusable p.shape (notOfThisRun ("the constant " ++ cfg.evidence ++ " of the evidence")) "constantNotOfThisRun"
    if let some c := (Facts.namedConstants s evidence).find? fun c => !ownConstant c then
      return unusable p.shape (notOfThisRun ("the constant " ++ c.toString ++ ", which the requirement system or the evidence names,")) "constantNotOfThisRun"
    -- the statements and the assumptions of the requirement system (not what only the evidence names)
    if let some c := (Facts.namedConstants s []).find? fun c => !specConstant c then
      return unusable p.shape (notOfSpecification ("the constant " ++ c.toString ++ ", which the requirement system names,")) "constantNotOfSpecification"
    let identity ← match ← identified with
      | .ok i => pure i
      | .error e => return e
    -- the contracts the translation was made with are those of the loaded specification
    if t.constants.contracts != (if cfg.contracts.isEmpty then none else some cfg.contracts) then
      return failed p.shape "the translation of this run was made with another constant of contracts than the one the project names"
    if let some c := cfg.contractsConst then
      let here ← try Generator.Contracts.read l.env l.own c catch e => pure (.error (toString e))
      match here with
      | .error e => return unusable p.shape ("the contracts: " ++ e)
      | .ok cs =>
        if !(t.contracts ++ t.unusedContracts).all cs.contains then
          return unusable p.shape ("the contracts that this run loaded for its judgement (the constant " ++ cfg.contracts ++ ") are not the ones the SQL was converted with: they were changed in between. Nothing was verified") "specificationChanged"
    -- and so are the schemas of the input tables; that what is read here is what the constant says is asked of the kernel
    if t.constants.schemas != cfg.schemas then
      return failed p.shape "the translation of this run was made with another constant of schemas than the one the project names"
    let schemasConst := cfg.schemas.toName
    if !l.env.contains schemasConst then
      return unusable p.shape ("the constant " ++ cfg.schemas ++ " of the declared schemas is in no module that was loaded as the specification")
    -- it may be one of a package the specification imports, such as declarations shared by several projects: its content is
    -- what the kernel compares, and it is a root of the identification, wherever its module is
    if !(match Kernel.moduleOf l.env schemasConst with | some m => project.spec.contains m | none => false) then
      return unusable p.shape (notOfSpecification ("the constant " ++ cfg.schemas ++ " of the declared schemas")) "constantNotOfSpecification"
    let declared ← match Generator.Schemas.read l.env schemasConst with
      | .ok ts => pure ts
      | .error e => return unusable p.shape ("the declared schemas: " ++ e)
    if Generator.Sha256.hex ((Schema.toJson declared).render ++ "\n").toUTF8 != t.constants.schemasSha256 then
      return unusable p.shape ("the declared schemas that this run loaded for its judgement (the constant " ++ cfg.schemas ++ ") are not the ones the SQL was converted with: they were changed in between. Nothing was verified") "specificationChanged"
    -- every constant of the goal terms of this run is inside that identification
    let r ← Facts.read l systemsConst s evidence identity.read
    let unread := Verify.unreadOf t declared (Verify.lookedNames s r.consts)
    let terms := Facts.termsOf (Verify.modelOf t unread) cfg.contractsConst
    if let some c := Facts.uncovered l identity terms then
      return failed p.shape ("the constant " ++ c.toString ++ ", which the proof goals of this run refer to, is not inside the identification of the specification; nothing was verified")
    let allNamed := (s.statements ++ s.assumptions).all l.env.contains
    let specDigest ← match r.specDigest with
      | some d => pure d
      | none =>
        if allNamed then
          return failed p.shape "the identification of the requirement system could not be computed"
        else pure "unavailable"
    let some base := l.base
      | return failed p.shape "the modules of the Lean distribution were not loaded for the re-check"
    -- the certificates of the model term and of the reading, then the facts about the theorems
    let checked ← try
        pure (Except.ok (← Facts.facts l base r.tables terms (schemasConst, declared) systemsConst systems s
          (if p.proofs then some (cfg.evidence.toName, stated) else none) evidence))
      catch e => pure (Except.error (toString e))
    let (certificates, facts) ← match checked with
      | .ok c => pure c
      | .error e =>
        return failed p.shape ("the questions to the Lean kernel could not be put: " ++ ((e.splitOn "\n").headD ""))
    let i : Verify.Input :=
      { translation := t
        dialect := (p.inv.get .dialect).getD ""
        engine := (p.inv.get .engine).getD ""
        declared
        unread
        system := s
        evidence
        consts := r.consts
        specDigest
        facts
        certificates
        projectSemantics := r.projectSemantics.getD "unavailable"
        toolSemantics := Digest.toolSemantics
        toolVersions }
    let i := { i with aids := { goals := ← goalsOnDisk cfg i, states := if p.proofs then Facts.states l evidence else [], elsewhere := stated.length - evidence.length, titles := ← Facts.titles l (Facts.namedConstants s evidence) } }
    match mode with
    | .verify =>
      let o := Verify.outcome i
      let content := match p.format with
        | .json => Verify.renderDocument (Verify.reportJson i origin o)
        | _ => Verify.reportText i origin o
      let first := Verify.headline target o (Verify.misread i o)
      let headline := firstLine first ++ "\n"
      -- the result saved for review, if the user named a directory for it
      let saving : Except String (List (String × String)) :=
        if p.savedFiles.isEmpty then .ok [] else
        match o, reading with
        | .verified r, some reading =>
          (SavedResults.savedFile l i origin cfg.evidence.toName r
            { reading with operation := Cli.Operation.read.name, options := readOptions reading.options }
            cfg.sources).map ([·])
        | _, _ => .ok []
      let saved ← match saving with
        | .ok fs => pure fs
        | .error e => return failed p.shape ("the result could not be saved (--save-result): " ++ e)
      let note := if p.savedFiles.isEmpty then "" else
        match saved with
        | [] => "nothing was saved (--save-result): the run has no report\n"
        | fs => "saved for review (--save-result): " ++ ", ".intercalate (fs.map (·.1)) ++
            ". WARNING: " ++ Verify.Saved.confidentialityWarning ++ "\n"
      if p.out then
        return { exit := Cli.exitCode o, stderr := headline ++ note, files := [(reportFile p.format, reportContent (fun s => Generator.Sha256.hex s.toUTF8) p.format content)], saved
                 stdout := if p.format == .json then
                     endDocument p.shape o "the report was written into the output directory" first
                       [("files", strs [reportFile p.format])] (misread := Verify.misread i o)
                   else "" }
      else
        return { exit := Cli.exitCode o, stdout := content, saved
                 stderr := (if p.format == .json then headline else "") ++ note }
    | .checkProof =>
      let o := Verify.proofOutcome i
      let found := (Verify.request i).evidence.flatMap fun ev =>
        (Assist.proofProblems (Verify.checkers i (Verify.libOf i.consts)) (Verify.request i) ev).map fun d => (ev, d)
      let confirmed := found.filterMap fun (ev, d) =>
        match d with
        | .notProved _ _ _ .refuted =>
          some ("proposition " ++ ev.key.1 ++ " (" ++ Verify.kindName ev.key.2 ++
            "): CONFIRMED COUNTEREXAMPLE in the formal model; the goal of this run does not hold" ++
            (if (Verify.entries i).all fun en => (en.evidence.proposition, en.evidence.kind) != ev.key || !en.refutes || en.ownCheck i then ": " ++ Verify.reasonOwnCheck else ""))
        | _ => none
      let faulty := found.filterMap fun (ev, d) => match d with
        | .notProved .. => some ev.key
        | _ => none
      let problems :=
        (Spec.evidenceProblems i.consts i.system i.evidence).map Spec.Problem.describe ++
        (found.filterMap fun (ev, d) =>
            match d with
            | .notProved _ _ _ .refuted => none
            | .notProved _ _ _ verdict =>
              some ("proposition " ++ ev.key.1 ++ " (" ++ Verify.kindName ev.key.2 ++ "): " ++
                match ((Verify.entries i).filter fun en =>
                    en.evidence.proposition == ev.key.1 && en.evidence.kind == ev.key.2).flatMap (Verify.entryProblems i) with
                | [] =>
                  if Verify.columnsUnusable i then "not judged: the output columns of the SQL are others than the ones its statement is about" else
                  "no proof was accepted together with a satisfiability theorem (" ++ reprStr verdict ++ ")"
                | ps => "; ".intercalate ps.eraseDups)
            | .otherColumns _ =>
              -- where the proof is not accepted either, the note on the columns says it once
              if faulty.contains ev.key then none else
                some ("proposition " ++ ev.key.1 ++ " (" ++ Verify.kindName ev.key.2 ++
                  "): its proof was accepted; only the output columns of the SQL differ")
            | .noSuchProposition k => some ("evidence names the proposition " ++ k.1 ++ " (" ++
                Verify.kindName k.2 ++ "), which the requirement system does not have")
            | .foreignProvenance => some ("evidence for " ++ ev.key.1 ++ " does not belong to this run")
            | other => some (reprStr other))
      let differences := (found.filterMap fun (_, d) => match d with
        | .otherColumns ds => some ds
        | _ => none).head?
      let notes := Verify.goalsNotes i ++ (differences.map fun ds =>
        Verify.columnsHeadline ds ++ ". This difference is no defect of a proof: correct the SQL, or the stated columns if they are wrong").toList ++
        ((i.translation.readings.filter (·.apart)).map fun x => x.sentence ++ " " ++ "; ".intercalate x.lines) ++
        Verify.unreadNotes i
      let problems := match o with
        | .checked _ => problems
        | .failed d => [d]
        | .input (.artifact d) => [d]
        | _ => []
      let confirmed := match o with
        | .checked _ => confirmed
        | _ => []
      return checkEnd p "proof" target o problems ((Verify.entries i).map (Verify.entryJson i)) confirmed
        (match o with
          | .checked _ => notes
          | _ => []) [("goalsModule", Verify.goalsModuleJson i)]
    | _ =>
      if let some o := Verify.fault i then
        return endOf p.shape o (match o with
          | .input (.artifact d) => d
          | _ => "")
      let draft := Verify.draftProblems i.consts i.specDigest s (some target)
      if !draft.isEmpty then
        return unusable p.shape ("the requirement system has structural problems (see `flowtract check --artifact requirement`): " ++
          "; ".intercalate draft)
      let ns := cfg.goals.toName
      let goalsFile := match ns with
        | .str _ last => last ++ ".lean"
        | _ => "Goals.lean"
      let sha : String → String := fun s => Generator.Sha256.hex s.toUTF8
      let moduleSource := goalsSource cfg i
      let schemasText := "-- A RENDERING, written by Flowtract, of the declared schemas of the external input tables this run\n-- read. `declaredInputs` is not a constant of the project: the source is the constant that `schemas`\n-- in flowtract.toml names.\n" ++ Schema.render "declaredInputs" t.inputs
      let texts ← projectTexts l r.extraction cfg (Facts.namedConstants s [] ++ cfg.contractsConst.toList) t.constants.schemasSha256 schemasText
      let libraryText (d : Digest) : Option String :=
        (Library.items.find? (·.digest == d)).map (·.text)
      let ctx := Verify.contextOf i ("Flowtract.Verify" :: (if i.model.plain?.isSome then [] else ["Flowtract.Verify.Cases"]) ++ cfg.specification)
        (Library.items.map (·.digest))
        (fun d => (libraryText d).orElse fun _ => texts.text d)
        (fun d => if (libraryText d).isSome then some [] else texts.deps d) 100000
      let package := Assist.package (Verify.checkers i (Verify.libOf i.consts)) ctx (.prove (Verify.request i))
      let notPrinted := texts.outside.filter fun d => !Library.shown.contains d.name.toString
      let packageText := Verify.renderDocument (Verify.workPackageJson i package ns goalsFile moduleSource notPrinted)
      let info : Instructions.Info :=
        { pipelineOptions := p.translateOptions.filter fun o =>
            o.1 != Cli.Opt.timeLimit.name && o.1 != Cli.Opt.memoryLimit.name
          goalsNamespace := ns, goalsFile, packageFile
          specModules := cfg.specification, proofModules := cfg.proofs
          systemsConst := cfg.systems, evidenceConst := cfg.evidence
          unavailable := unavailableLines (some texts) package
          notPrinted := notPrinted.map (·.name.toString) }
      let instructions := Instructions.text i package info moduleSource
      let message := firstLine ("WORK PACKAGE DELIVERED for " ++ target ++
        "; NO VERIFICATION WAS PERFORMED OR ESTABLISHED." ++
        (if package.usable then "" else " THE PACKAGE IS NOT COMPLETE: " ++ "; ".intercalate (unavailableLines (some texts) package) ++ ".")) ++ "\n" ++
        String.join ((Verify.plainNotes i).map fun x => firstLine ("note: " ++ x) ++ "\n")
      if p.out then
        -- as files, the work package and the instruction text carry the marker line of generated
        -- files too (`Effects.generatedAs`), so that the next run replaces all three while nobody has
        -- changed them; what is printed without `--out` has no marker line
        return { exit := Cli.exitCode .delivered, stderr := message
                 files := [(goalsFile, moduleSource), (packageFile, Translator.markedObject sha packageText),
                   (instructionsFile, Effects.generatedAs Effects.markdownMarking sha instructions)]
                 stdout := if p.format == .json then
                     endDocument p.shape .delivered "the work package was written into the output directory"
                       message.trimAsciiEnd.copy
                       [("usable", .bool package.usable), ("files", strs [goalsFile, packageFile, instructionsFile])]
                   else "" }
      else
        return printedEnd (p.format == .json) (printedOnly ("the goals module (" ++ goalsFile ++ "), the instructions and the work package")) message packageText instructions

/-- One step. `error`: the document is not what the protocol says. -/
def runStep (j : Json) : IO (Except String Json) := do
  let doc ← match stepDoc j with
    | .ok d => pure d
    | .error e => return .error e
  let p ← match plan doc.operation doc.options with
    | .ok p => pure p
    | .error e => return .ok (finalJ e)
  if !p.pipeline then
    return .ok (finalJ (← afterTranslation p doc none))
  let some tj := doc.translate
    | return .error "input document: an operation about a pipeline needs the member translate"
  let i ← match Translator.stepInput tj with
    | .ok i => pure i
    | .error e => return .error e
  if i.read.options != p.translateOptions then
    return .error "input document: the options of the translate document are not the pipeline options of the command line"
  let out := step Generator.Sha256.hex i
  match out with
  | .need requests roundsLeft => return .ok (needJ requests roundsLeft)
  | .done _ _ t =>
    if doc.proofsDoNotBuild then return .ok (← goalsStep p doc t)
    return .ok (finalJ (← afterTranslation p doc (some t) (some i.read)))
  | _ =>
    match out.outcome?, out.final? Reader.message with
    | some o, some f => return .ok (finalJ (endOf p.shape o f.stderr.trimAsciiEnd.copy))
    | _, _ => return .ok (finalJ (failed p.shape "a step without an answer"))

end Verifier

def main (args : List String) : IO UInt32 := do
  let err ← IO.getStderr
  let out ← IO.getStdout
  let input ← Reader.readAll (← IO.getStdin) ByteArray.empty
  let put (j : Json) : IO UInt32 := do
    out.putStr j.compress
    out.putStr "\n"
    out.flush
    pure 0
  let fail (msg : String) : IO UInt32 := do
    err.putStrLn ("flowtract-verify: " ++ msg)
    pure 1
  match args with
  | ["--check-options", operation] =>
    let parsed : Except String (List (String × String)) := do
      let j ← Translator.parseStrict "the input" input
      (← j.getArr?).toList.mapM Reader.optionIn
    match parsed with
    | .error e => fail e
    | .ok options =>
      match Verifier.plan operation options with
      | .error e => put (Verifier.finalJ e)
      | .ok p => put (Verifier.proceedJ p)
  | ["--shell-end", operation] =>
    let parsed : Except String Verifier.End := do
      let j ← Translator.parseStrict "the input" input
      Reader.onlyKeys "the document" ["options", "kind", "message", "cause", "path"] j
      let options ← (← Reader.arrField j "options").mapM Reader.optionIn
      Verifier.shellEnd (Verifier.Shape.of operation options) (← Reader.strField j "kind")
        (← Reader.strField j "message") (← Reader.strField j "cause")
        (← Reader.strField j "path")
    match parsed with
    | .error e => fail e
    | .ok e => put (Verifier.finalJ e)
  | ["--specification-files"] =>
    match Translator.parseStrict "the input document" input with
    | .error e => fail e
    | .ok j =>
      match ← Verifier.specificationFilesStep j with
      | .error e => fail e
      | .ok j => put j
  | ["--saved-results"] =>
    match Translator.parseStrict "the input document" input with
    | .error e => fail e
    | .ok j =>
      let answer (kind key : String) (v : Json) : IO UInt32 :=
        put (Json.mkObj [("schema", .str Verifier.stepSchema), ("kind", .str kind), (key, v)])
      match ← Verifier.SavedResults.savedStep j Verifier.semanticsModules with
      | .error e => fail e
      | .ok (.usage m) => answer "usage" "message" (.str m)
      | .ok (.refused m) => answer "refused" "message" (.str m)
      | .ok (.results t st) =>
        put (Json.mkObj [("schema", .str Verifier.stepSchema), ("kind", .str "results"),
          ("results", .str t), ("status", .str st)])
  | ["--identity"] =>
    put (Json.mkObj [("semanticsDigest", .str Verifier.Digest.toolSemantics),
      ("lean", .str Verifier.Kernel.compiledLean), ("semanticsModules", Reader.strs Verifier.semanticsModules)])
  | ["--not-of-tool", dir] =>  -- scripts/release_package.py: the modules, one per line on the standard input
    try put (Reader.strs (← Generator.Formal.notOfTool dir ((((String.fromUTF8? input).getD "").splitOn "\n").filter (· ≠ "")))) catch e => fail (toString e)
  | ["--write-effects", operation] =>
    match (Translator.parseStrict "the input" input).bind (Translator.writeEffects operation) with
    | .error e => fail e
    | .ok j => put j
  | [] =>
    match Translator.parseStrict "the input document" input with
    | .error e => fail e
    | .ok j =>
      match ← Verifier.runStep j with
      | .error e => fail e
      | .ok j => put j
  | _ =>
    err.putStrLn "usage: flowtract-verify (one flowtract-verify-input/2 document on the standard input) | flowtract-verify --check-options <operation> | flowtract-verify --specification-files | flowtract-verify --shell-end <operation> | flowtract-verify --write-effects <operation> | flowtract-verify --saved-results | flowtract-verify --identity | flowtract-verify --not-of-tool <library directory>"
    pure 2
