import Translator.Transport
import Translator.Assess
import Flowtract.SelfDescription
import Flowtract.Setup

/-!
# flowtract-translate — the translation step of the specification, run as it is

The shell (`flowtract translate`) writes one JSON document (`flowtract-translate-input/2`)
to the standard input of this program in every round: the document of `read`, the declared
schemas with the name of the constant that declares them, the contracts of external processing (or null
where the project names none), what it observed of the analyzer bundle, the descriptor set and the answers of
the analyzer so far. This program converts the document into the values of the
specification, applies `Flowtract.Translate.step` — the definition of the formal
specification itself — and writes one step document (`flowtract-translate-step/1`) to the
standard output: the requests still needed, or the end of the run with its exit code and
texts.

**This program is transport code and carries no specification** (the conversions are in
`Translator.Transport`). Nothing is judged here. What it does, and what is therefore a trust boundary: parsing the input document
(`Lean.Json`), hexadecimal to bytes and back, SHA-256 (`Generator.Sha256`, handed to
`step`), and writing the step document.

**Strictness of the input.** The whole text on the standard input is scanned before it is
parsed (`repeatedKey?`): an object that has a key twice, anywhere in the document — in the
outer document, in `schemas`, in `bundle`, in an answer — and a key written with an escape
sequence (no key of the protocol needs one; two spellings of one key could otherwise pass
as different keys) are errors of the protocol, and this program ends with status 1, which
the shell reports as a failure of the tool. The JSON parser used here would keep one of
two equal keys without a word. Inside `read` the content of the artifact files is in the
order-keeping form and is checked as `flowtract-read` checks it, by the same code
(`Reader.toSpec`, which also rejects a key that occurs twice in a file). Every object of
the protocol is checked for members it does not name (`Reader.onlyKeys`). The same scan is
applied to the input of `--import-bq-schema` (there a repeated key is a refusal of the
metadata, status 3) and of `--check-options`.

A second mode converts BigQuery table metadata into a Lean declaration and connects to
nothing:

    flowtract-translate --import-bq-schema <Constant>

reads from the standard input the JSON of one table (the output of
`bq show --format=json`), a JSON array of such tables, or the rows of
`INFORMATION_SCHEMA.COLUMNS` as a JSON array (the forms `assess --metadata` reads), and writes the Lean source of the
constant (`Flowtract.Assess.Metadata.declare`, `Flowtract.Schema.render`) to the standard
output. Exit status 0 if the source was written, 3 if the metadata is refused (the reason
is on the standard error), 2 for wrong arguments.

A third mode, `flowtract-translate --check-options`, reads the options as typed (a JSON
array of pairs `[name, value]`) and answers what the command line alone decides
(`Flowtract.Translate.proceed?`): the step `final` that ends the run, or

    {"schema":"flowtract-translate-step/1","kind":"proceed",
     "limits":{"timeSeconds":3600,"memoryMegabytes":8192},
     "interrupted":{"time":{"exit":5,"stdout":"","stderr":"…"},
                    "memory":{"exit":5,"stdout":"","stderr":"…"},
                    "buildMemory":{"exit":5,"stdout":"","stderr":"…"}},
     "build":{"failed":3,"noStatus":5}}

— the resource limits of the run (`Cli.Invocation.limits`) and, for each of them, the end
the shell prints when that limit stops the run (`Flowtract.Translate.interruptedFinal`;
`buildMemory`: when the build of the project failed and a program of it had reached the
memory limit).
The shell asks for this before it starts the model generator, because the limits apply to
everything it starts.

The mode `flowtract-translate --describe` reads the options of `flowtract describe` as typed (a
JSON array of pairs `[name, value]`), judges them with `Flowtract.Cli.parse` (status 2 for wrong
use) and prints `Flowtract.SelfDescription.text` or, with `--format json`, the document
`Flowtract.SelfDescription.json` of `Flowtract.Cli.describe` and `Flowtract.Assist.workDescription`.

A fourth mode, `flowtract-translate --write-effects translate`, reads what is at the place
of the file to write and answers what `Flowtract.Effects.writeEffect` decides
(`Translator.writeEffects`; the document is described at `flowtract-verify`, which has the
same mode).

A fifth mode, `flowtract-translate --catalog-record`, reads a JSON array of texts and answers
for each what `Flowtract.Effects.recordedFiles` reads from it as the record of a catalog (an
array of names, or null). No operation uses it; scripts/check_translate.py compares with it
what the shell reads from the same texts.

A sixth and a seventh mode carry `flowtract init` and `flowtract upgrade`; what they write and
decide is `Flowtract.Setup`, run as it is:

    flowtract-translate --init      {"options":[[name,value],…],"tag":null|"v…","existing":null|[path,…],"found":FOUND}
    flowtract-translate --upgrade   {"options":…,"tag":…,"lakefileToml":null|"…","lakefileLean":bool,"toolchain":null|"…","found":FOUND}

FOUND is null or `{"shipped":bool,"present":[path,…]}` (`Setup.Found`); null asks which paths matter for the placement of the
compiled modules (`Setup.placeNeed`), and the answer has them as `"place":[path,…]`; `--upgrade` then answers nothing else.
`--init` with `existing` null answers `{"need":[path,…],"place":[path,…]}`, the paths `Setup.initNeed` asks about (the files `Setup.initFiles` would
write and `Setup.initBlockers`), so that the shell can say which of them are there; with `existing` it answers
`{"exit":n,"stdout":"…","stderr":"…","files":[{"name":…,"content":…},…],"place":null|{"into":…,"part":…,"aside":null|…}}` (`Setup.initAnswer`).
`--upgrade` answers the same form (`Setup.upgradeAnswer`). The toolchain of the release is the
one this executable was built with (`Lean.versionString`). Wrong use: status 2, with the
message on the standard error.

An eighth mode, `flowtract-translate --assess`, carries `flowtract assess`; it is a conversation
and described in `Translator.Assess`. `--check-options assess` is `--check-options` for its
command line (`Flowtract.Assess.proceed?`). A ninth and a tenth, `--converse` and `--collect`, make a translation, or the
answers it needs, in one conversation (same file).

Exit status of the step mode: 0 if a step document was written, whatever it says; 1 if
this program itself failed (the input document is not what the protocol says).
-/

open Flowtract Flowtract.Adapter Flowtract.Translate

/-- The options, the release tag and the rest of the input of `--init` and `--upgrade`. -/
def setupInput (op : String) (input : ByteArray) (keys : List String) :
    Except String (((Lean.Json × Flowtract.Cli.Invocation) ⊕ String) × Flowtract.Setup.Release) := do
  let j ← Translator.parseStrict "the input" input
  Reader.onlyKeys "the input" keys j
  let xs ← (← j.getObjVal? "options").getArr?
  let options ← xs.toList.mapM Reader.optionIn
  let tag : Option String := match j.getObjValAs? String "tag" with
    | .ok t => some t
    | .error _ => none
  let release : Flowtract.Setup.Release :=
    { tag, toolchain := "leanprover/lean4:v" ++ Lean.versionString }
  match Flowtract.Cli.parse ⟨op, options⟩ with
  | .error e => pure (.inr (Flowtract.SelfDescription.usageMessage e), release)
  | .ok inv => pure (.inl (j, inv), release)

def answerJ (a : Flowtract.Setup.Answer) : Lean.Json :=
  Lean.Json.mkObj [("exit", Lean.Json.num a.exit), ("stdout", .str a.stdout), ("stderr", .str a.stderr),
    ("files", .arr (a.files.map fun f => Lean.Json.mkObj [("name", .str f.1), ("content", .str f.2)]).toArray),
    ("place", match a.place with
      | none => .null
      | some p => Lean.Json.mkObj [("into", .str p.into), ("part", .str Flowtract.Setup.partDir),
          ("aside", match p.aside with | some d => .str d | none => .null)])]

/-- The paths whose presence matters for the placement of the compiled modules (`Setup.placeNeed`). -/
def placeNeedJ (r : Flowtract.Setup.Release) : Lean.Json :=
  .arr ((Flowtract.Setup.placeNeed r).map Lean.Json.str).toArray

/-- The member `found` (`Setup.Found`), none where it is null: the shell asks first which paths to look for. -/
def foundIn (j : Lean.Json) : Except String (Option Flowtract.Setup.Found) := do
  match j.getObjVal? "found" with
  | .ok .null => pure none
  | .ok v =>
    Reader.onlyKeys "found" ["shipped", "present"] v
    let present ← (← v.getObjVal? "present").getArr?
    pure (some { shipped := ← v.getObjValAs? Bool "shipped", present := ← present.toList.mapM (·.getStr?) })
  | .error _ => throw "the input has no member found"

def optStr (j : Lean.Json) (k : String) : Except String (Option String) :=
  match j.getObjVal? k with
  | .ok .null => pure none
  | .ok v => some <$> v.getStr?
  | .error _ => throw ("the input has no member " ++ k)


def main (args : List String) : IO UInt32 := do
  let err ← IO.getStderr
  let out ← IO.getStdout
  if args == ["--assess"] then return ← Translator.assess (← IO.getStdin) out err
  if args == ["--converse"] || args == ["--collect"] then
    return ← Translator.converse (args == ["--converse"]) (← IO.getStdin) out err
  let input ← Reader.readAll (← IO.getStdin) ByteArray.empty
  match args with
  | ["--import-bq-schema", constant] =>
    match Translator.importSchema constant input with
    | .ok source => out.putStr source; out.flush; pure 0
    | .error e => err.putStrLn ("flowtract-translate: " ++ e); pure 3
  | "--check-options" :: operation =>
    -- The options as typed (a JSON array of pairs [name, value]); answers the step `final`
    -- the command line alone decides, or the step `proceed`.
    let parsed : Except String (List (String × String)) := do
      let j ← Translator.parseStrict "the input" input
      let xs ← j.getArr?
      xs.toList.mapM Reader.optionIn
    match parsed with
    | .error e => err.putStrLn ("flowtract-translate: " ++ e); pure 1
    | .ok options =>
      let j := match operation with
        | ["assess"] =>
          match Assess.proceed? Reader.message options with
          | .error f => Lean.Json.mkObj
              (("schema", "flowtract-translate-step/1") :: ("kind", "final") :: Translator.finalMembers f)
          | .ok p => Translator.proceedJ p
        | _ =>
          match proceed? options with
          | .error o => Translator.stepJ o
          | .ok p => Translator.proceedJ p
      out.putStr j.compress
      out.putStr "\n"
      out.flush
      pure 0
  | ["--describe"] =>
    -- The options of `describe` as typed (a JSON array of pairs [name, value]); the command
    -- line is judged by `Cli.parse`, and the description is the definition run as it is.
    let parsed : Except String (List (String × String)) := do
      let j ← Translator.parseStrict "the input" input
      let xs ← j.getArr?
      xs.toList.mapM Reader.optionIn
    match parsed with
    | .error e => err.putStrLn ("flowtract-translate: " ++ e); pure 1
    | .ok options =>
      match Cli.parse ⟨"describe", options⟩ with
      | .error e => err.putStrLn ("flowtract describe: " ++ SelfDescription.usageMessage e); pure 2
      | .ok inv =>
        let doc := match (inv.get .format).bind Cli.parseFormat with
          | some .json => renderJson (SelfDescription.json Cli.describe Assist.workDescription) ++ "\n"
          | _ => SelfDescription.text Cli.describe Assist.workDescription
        out.putStr doc; out.flush; pure 0
  | ["--init"] =>
    match setupInput "init" input ["options", "tag", "existing", "found"] with
    | .error e => err.putStrLn ("flowtract-translate: " ++ e); pure 1
    | .ok (.inr m, _) => err.putStrLn ("flowtract init: " ++ m); pure 2
    | .ok (.inl (j, inv), release) =>
      let root := (inv.get .moduleName).getD Setup.defaultRoot
      match foundIn j with
      | .error e => err.putStrLn ("flowtract-translate: " ++ e); pure 1
      | .ok found =>
      match j.getObjVal? "existing" with
      | .ok .null =>
        let need := Setup.initNeed release root
        out.putStr (Lean.Json.mkObj [("need", .arr (need.map Lean.Json.str).toArray), ("place", placeNeedJ release)]).compress
        out.putStr "\n"; out.flush; pure 0
      | .ok v =>
        match (do let xs ← v.getArr?; xs.toList.mapM (·.getStr?) : Except String (List String)) with
        | .error e => err.putStrLn ("flowtract-translate: existing: " ++ e); pure 1
        | .ok existing =>
          out.putStr (answerJ (Setup.initAnswer release inv existing (found.getD {}))).compress
          out.putStr "\n"; out.flush; pure 0
      | .error e => err.putStrLn ("flowtract-translate: " ++ e); pure 1
  | ["--upgrade"] =>
    match setupInput "upgrade" input ["options", "tag", "lakefileToml", "lakefileLean", "toolchain", "found"] with
    | .error e => err.putStrLn ("flowtract-translate: " ++ e); pure 1
    | .ok (.inr m, _) => err.putStrLn ("flowtract upgrade: " ++ m); pure 2
    | .ok (.inl (j, inv), release) =>
      let files : Except String Setup.ProjectFiles := do
        let lakefileToml ← optStr j "lakefileToml"
        let toolchain ← optStr j "toolchain"
        let lakefileLean ← j.getObjValAs? Bool "lakefileLean"
        pure { lakefileToml, lakefileLean, toolchain }
      match (do pure (← files, ← foundIn j) : Except String _) with
      | .error e => err.putStrLn ("flowtract-translate: " ++ e); pure 1
      | .ok (_, none) =>
        out.putStr (Lean.Json.mkObj [("place", placeNeedJ release)]).compress
        out.putStr "\n"; out.flush; pure 0
      | .ok (p, some found) =>
        out.putStr (answerJ (Setup.upgradeAnswer release inv p found)).compress
        out.putStr "\n"; out.flush; pure 0
  | ["--write-effects", operation] =>
    match (Translator.parseStrict "the input" input).bind (Translator.writeEffects operation) with
    | .error e => err.putStrLn ("flowtract-translate: " ++ e); pure 1
    | .ok j => out.putStr j.compress; out.putStr "\n"; out.flush; pure 0
  | ["--catalog-record"] =>
    match (Translator.parseStrict "the input" input).bind Translator.catalogRecords with
    | .error e => err.putStrLn ("flowtract-translate: " ++ e); pure 1
    | .ok j => out.putStr j.compress; out.putStr "\n"; out.flush; pure 0
  | [] =>
    let fail (msg : String) : IO UInt32 := do
      err.putStrLn ("flowtract-translate: " ++ msg)
      pure 1
    match Translator.parseStrict "the input document" input with
    | .error e => fail e
    | .ok j =>
      match Translator.stepInput j with
      | .error e => fail e
      | .ok i =>
        out.putStr (Translator.stepJ (step Generator.Sha256.hex i)).compress
        out.putStr "\n"
        out.flush
        pure 0
  | _ =>
    err.putStrLn "usage: flowtract-translate (one flowtract-translate-input/2 document on the standard input) | flowtract-translate --import-bq-schema <Constant> (table metadata JSON on the standard input)"
    pure 2
