import Reader.Transport
import Flowtract.Translate
import Flowtract.Schema.Import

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

**This file is transport code and carries no specification.** Nothing is judged here.
What it does, and what is therefore a trust boundary: parsing the input document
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
                    "memory":{"exit":5,"stdout":"","stderr":"…"}}}

— the resource limits of the run (`Cli.Invocation.limits`) and, for each of them, the end
the shell prints when that limit stops the run (`Flowtract.Translate.interruptedFinal`).
The shell asks for this before it starts the model generator, because the limits apply to
everything it starts.

Exit status of the step mode: 0 if a step document was written, whatever it says; 1 if
this program itself failed (the input document is not what the protocol says).
-/

open Flowtract Flowtract.Adapter Flowtract.Translate

namespace Translator

/-- A plain JSON value as the value type of the specification. The order of the members of
an object is the one of the parser's map (sorted by key), not the one of the text: it is
used only for documents whose readers look members up by name and ignore their order
(`Flowtract.Schema.ofJson`, `Flowtract.Schema.ofBigQueryTableJson`). Repeated keys are
rejected before, on the text (`repeatedKey?`). -/
partial def plain : Lean.Json → Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (toString n)
  | .str s => .str s
  | .arr xs => .arr (xs.toList.map plain)
  | .obj kvs => .obj (kvs.foldl (init := []) fun acc k v => acc ++ [(k, plain v)])

/-- One open container of the scan: an array, or an object with the keys seen so far and
whether a key is expected next. -/
inductive Frame where
  | arr
  | obj (keys : List ByteArray) (expectKey : Bool)

/-- The end of the string that begins after position `i` (the position after its closing
quote), its bytes as written, and whether it contains an escape. `none`: not terminated. -/
partial def scanString (b : ByteArray) (i : Nat) (acc : ByteArray) (escaped : Bool) :
    Option (Nat × ByteArray × Bool) :=
  if h : i < b.size then
    let c := b[i]
    if c == 34 then some (i + 1, acc, escaped)
    else if c == 92 then
      if h' : i + 1 < b.size then scanString b (i + 2) ((acc.push c).push b[i + 1]) true else none
    else scanString b (i + 1) (acc.push c) escaped
  else none

/-- Scans JSON text for an object with a repeated key or a key written with an escape
sequence. `none`: there is none. The text is not validated here (the parser does that);
the scan only follows strings, brackets and commas. Keys are compared as the bytes
between their quotes. -/
partial def repeatedKey? (b : ByteArray) : Option String :=
  let rec go (i : Nat) (stack : List Frame) : Option String :=
    if h : i < b.size then
      let c := b[i]
      if c == 34 then
        match scanString b (i + 1) ByteArray.empty false with
        | none => none
        | some (j, text, escaped) =>
          match stack with
          | .obj keys true :: rest =>
            let shown := (String.fromUTF8? text).getD "(not UTF-8)"
            if escaped then some ("the key " ++ shown ++ " is written with an escape sequence")
            else if keys.any (·.data == text.data) then some ("the key " ++ shown ++ " occurs twice in an object")
            else go j (.obj (text :: keys) false :: rest)
          | _ => go j stack
      else if c == 123 then go (i + 1) (.obj [] true :: stack)
      else if c == 91 then go (i + 1) (.arr :: stack)
      else if c == 125 || c == 93 then go (i + 1) stack.tail
      else if c == 44 then
        match stack with
        | .obj keys _ :: rest => go (i + 1) (.obj keys true :: rest)
        | _ => go (i + 1) stack
      else go (i + 1) stack
    else none
  go 0 []

/-- The JSON value of a text that has no repeated key. -/
def parseStrict (what : String) (input : ByteArray) : Except String Lean.Json := do
  if let some e := repeatedKey? input then throw (what ++ ": " ++ e)
  let text ← (String.fromUTF8? input).elim (throw (what ++ " is not valid UTF-8")) pure
  (Lean.Json.parse text).mapError (what ++ " is not valid JSON: " ++ ·)

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

/-- Bytes from lower-case hexadecimal. -/
def unhex (what : String) (s : String) : Except String ByteArray := do
  let rec go : List Char → ByteArray → Except String ByteArray
    | [], acc => pure acc
    | [_], _ => throw ("input document: " ++ what ++ " has an odd number of hexadecimal digits")
    | a :: b :: rest, acc =>
      match hexDigit a, hexDigit b with
      | some x, some y => go rest (acc.push (UInt8.ofNat (x * 16 + y)))
      | _, _ => throw ("input document: " ++ what ++ " is not lower-case hexadecimal")
  go s.toList (ByteArray.emptyWithCapacity (s.length / 2))

/-- Lower-case hexadecimal of bytes. -/
def hex (b : ByteArray) : String :=
  let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.ofList (b.toList.flatMap fun x => [digit (x.toNat / 16), digit (x.toNat % 16)])

def boolField (j : Lean.Json) (k : String) : Except String Bool := do
  match (← Reader.field j k) with
  | .bool b => pure b
  | _ => throw ("input document: key " ++ k ++ " is not a boolean")

def runtimeIn (j : Lean.Json) : Except String Analyzer.Runtime := do
  Reader.onlyKeys "bundle.runtime" ["name", "version", "maxWasmStack", "memoryLimit", "fuel",
    "freshInstancePerCall", "cache", "nanCanonicalization"] j
  pure { name := ← Reader.strField j "name", version := ← Reader.strField j "version"
         maxWasmStack := ← Reader.natField j "maxWasmStack"
         memoryLimit := ← Reader.natField j "memoryLimit"
         fuel := ← Reader.natField j "fuel"
         freshInstancePerCall := ← boolField j "freshInstancePerCall"
         cache := ← boolField j "cache"
         nanCanonicalization := ← boolField j "nanCanonicalization" }

def bundleIn (j : Lean.Json) : Except String Bundle := do
  Reader.onlyKeys "bundle" ["moduleSha256", "descriptorSha256", "identity", "abiVersion", "runtime"] j
  pure { moduleSha256 := ← Reader.strField j "moduleSha256"
         descriptorSha256 := ← Reader.strField j "descriptorSha256"
         identity := ← Reader.strField j "identity"
         abiVersion := ← Reader.natField j "abiVersion"
         runtime := ← runtimeIn (← Reader.field j "runtime") }

def responseIn (j : Lean.Json) : Except String Response := do
  let id ← Reader.strField j "id"
  match j.getObjVal? "trap" with
  | .ok (.str t) =>
    Reader.onlyKeys "a response" ["id", "trap"] j
    pure ⟨id, .trap t⟩
  | .ok _ => throw "input document: key trap is not a string"
  | .error _ =>
    Reader.onlyKeys "a response" ["id", "status", "payload"] j
    pure ⟨id, .answer (← Reader.natField j "status")
      (← unhex "a payload" (← Reader.strField j "payload"))⟩

/-- The input document as the value the specification reads (`StepInput`). -/
def stepInput (j : Lean.Json) : Except String StepInput := do
  Reader.onlyKeys "the document" ["schema", "framework", "dialect", "engine", "target", "format",
    "read", "schemas", "schemasSha256", "bundle", "descriptor", "responses"] j
  let schema ← Reader.strField j "schema"
  if schema != "flowtract-translate-input/1" then throw ("input document: unknown schema " ++ schema)
  pure { framework := ← Reader.strField j "framework", dialect := ← Reader.strField j "dialect"
         engine := ← Reader.strField j "engine", target := ← Reader.strField j "target"
         format := ← Reader.strField j "format"
         read := ← Reader.readInput (← Reader.field j "read")
         schemas := plain (← Reader.field j "schemas")
         schemasSha256 := ← Reader.strField j "schemasSha256"
         bundle := ← bundleIn (← Reader.field j "bundle")
         descriptor := ← unhex "the descriptor set" (← Reader.strField j "descriptor")
         responses := ← (← Reader.arrField j "responses").mapM responseIn }

/-- The step document (`flowtract-translate-step/1`). -/
def stepJ (o : StepOutput) : Lean.Json :=
  match o, o.final? Reader.message with
  | .need requests roundsLeft, _ =>
    Lean.Json.mkObj
      [ ("schema", "flowtract-translate-step/1"), ("kind", "need"),
        ("roundsLeft", .num roundsLeft),
        ("requests", .arr (requests.map fun r => Lean.Json.mkObj
          [("id", .str r.id), ("entry", .str r.entry.name), ("payload", .str (hex r.payload))]).toArray) ]
  | _, some f =>
    Lean.Json.mkObj
      (([ ("schema", "flowtract-translate-step/1"), ("kind", "final"), ("exit", .num f.exit),
         ("stdout", .str f.stdout), ("stderr", .str f.stderr) ] : List (String × Lean.Json)) ++
        match f.file with
        | some (name, content) =>
          [("file", Lean.Json.mkObj [("name", .str name), ("content", .str content)])]
        | none => [])
  | _, none =>
    Lean.Json.mkObj
      [ ("schema", "flowtract-translate-step/1"), ("kind", "final"), ("exit", .num 5),
        ("stdout", ""), ("stderr", "failure of the tool: a step without an answer\n") ]

/-- One end of a run, as the members `exit`, `stdout`, `stderr` (and `file`). -/
def finalMembers (f : Final) : List (String × Lean.Json) :=
  ([ ("exit", .num f.exit), ("stdout", .str f.stdout), ("stderr", .str f.stderr) ] :
      List (String × Lean.Json)) ++
    match f.file with
    | some (name, content) =>
      [("file", Lean.Json.mkObj [("name", .str name), ("content", .str content)])]
    | none => []

/-- The answer of the mode `--check-options`. -/
def proceedJ (p : Proceed) : Lean.Json :=
  Lean.Json.mkObj
    [ ("schema", "flowtract-translate-step/1"), ("kind", "proceed"),
      ("limits", Lean.Json.mkObj
        [("timeSeconds", .num p.limits.timeSeconds), ("memoryMegabytes", .num p.limits.memoryMegabytes)]),
      ("interrupted", Lean.Json.mkObj
        [("time", Lean.Json.mkObj (finalMembers p.onTime)),
         ("memory", Lean.Json.mkObj (finalMembers p.onMemory))]) ]

/-- The mode `--import-bq-schema`. -/
def importSchema (constant : String) (input : ByteArray) : Except String String := do
  let j ← parseStrict "the metadata" input
  let tables ← match j with
    | .arr xs => xs.toList.mapM fun x => Schema.ofBigQueryTableJson (plain x)
    | x => do pure [← Schema.ofBigQueryTableJson (plain x)]
  if !Schema.wellFormed tables then
    throw ("the declaration is not well formed (" ++ Schema.wellFormedRule ++ ")")
  pure (Schema.render constant tables)

end Translator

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
