import Translator.Transport
import Flowtract.SelfDescription

/-!
# flowtract-translate — the translation step of the specification, run as it is

The shell (`flowtract translate`) writes one JSON document (`flowtract-translate-input/1`)
to the standard input of this program in every round: the document of `read`, the declared
schemas, what it observed of the analyzer bundle, the descriptor set and the answers of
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
`bq show --format=json`) or a JSON array of such tables, and writes the Lean source of the
constant (`Flowtract.Schema.ofBigQueryTableJson`, `Flowtract.Schema.render`) to the standard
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

Exit status of the step mode: 0 if a step document was written, whatever it says; 1 if
this program itself failed (the input document is not what the protocol says).
-/

open Flowtract Flowtract.Adapter Flowtract.Translate

def main (args : List String) : IO UInt32 := do
  let err ← IO.getStderr
  let out ← IO.getStdout
  let input ← Reader.readAll (← IO.getStdin) ByteArray.empty
  match args with
  | ["--import-bq-schema", constant] =>
    match Translator.importSchema constant input with
    | .ok source => out.putStr source; out.flush; pure 0
    | .error e => err.putStrLn ("flowtract-translate: " ++ e); pure 3
  | ["--check-options"] =>
    -- The options as typed (a JSON array of pairs [name, value]); answers the step `final`
    -- the command line alone decides, or the step `proceed`.
    let parsed : Except String (List (String × String)) := do
      let j ← Translator.parseStrict "the input" input
      let xs ← j.getArr?
      xs.toList.mapM Reader.optionIn
    match parsed with
    | .error e => err.putStrLn ("flowtract-translate: " ++ e); pure 1
    | .ok options =>
      let j := match proceed? options with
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
    err.putStrLn "usage: flowtract-translate (one flowtract-translate-input/1 document on the standard input) | flowtract-translate --import-bq-schema <Constant> (table metadata JSON on the standard input)"
    pure 2
