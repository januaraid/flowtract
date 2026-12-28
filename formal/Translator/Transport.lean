import Reader.Transport
import Flowtract.Translate
import Flowtract.Assess.Metadata
import Flowtract.Effects

/-!
# Translator.Transport — the transport code of the translation step

The conversion of the document `flowtract-translate-input/2` into the values of the
specification and of a step into the document `flowtract-translate-step/1`, used by
`flowtract-translate` (`Translator.Main`, which describes the protocol) and by
`flowtract-verify`, which runs the same step on the same document.

**This file is transport code and carries no specification.** Nothing is judged here.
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

def runtimeIn (j : Lean.Json) : Except String GoogleSql.Analyzer.Runtime := do
  Reader.onlyKeys "bundle.runtime" ["name", "version", "maxWasmStack", "memoryLimit", "fuel",
    "freshInstancePerCall", "machineCode", "nanCanonicalization"] j
  pure { name := ← Reader.strField j "name", version := ← Reader.strField j "version"
         maxWasmStack := ← Reader.natField j "maxWasmStack"
         memoryLimit := ← Reader.natField j "memoryLimit"
         fuel := ← Reader.natField j "fuel"
         freshInstancePerCall := ← boolField j "freshInstancePerCall"
         machineCode := ← Reader.strField j "machineCode"
         nanCanonicalization := ← boolField j "nanCanonicalization" }

def machineIn (j : Lean.Json) : Except String GoogleSql.Analyzer.Machine := do
  Reader.onlyKeys "bundle.machine" ["architecture", "cpuFeatures"] j
  let features ← match (← Reader.field j "cpuFeatures") with
    | .arr a => a.toList.mapM fun
        | .str f => pure f
        | _ => throw "input document: bundle.machine.cpuFeatures has an entry that is not a string"
    | _ => throw "input document: key cpuFeatures is not an array"
  pure { architecture := ← Reader.strField j "architecture", cpuFeatures := features }

def bundleIn (j : Lean.Json) : Except String Bundle := do
  Reader.onlyKeys "bundle" ["moduleSha256", "descriptorSha256", "identity", "abiVersion", "runtime",
    "machine"] j
  pure { moduleSha256 := ← Reader.strField j "moduleSha256"
         descriptorSha256 := ← Reader.strField j "descriptorSha256"
         identity := ← Reader.strField j "identity"
         abiVersion := ← Reader.natField j "abiVersion"
         runtime := ← runtimeIn (← Reader.field j "runtime")
         machine := ← machineIn (← Reader.field j "machine") }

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

/-- A constant of the project that was read as data: its name, its document, the digest stated for it. -/
def constantIn (key : String) : Lean.Json → Except String (Option (String × Flowtract.Adapter.Json × String))
  | .null => pure none
  | c => do
    Reader.onlyKeys key ["constant", "document", "sha256"] c
    pure (some (← Reader.strField c "constant", plain (← Reader.field c "document"), ← Reader.strField c "sha256"))

/-- The input document as the value the specification reads (`StepInput`). -/
def stepInput (j : Lean.Json) : Except String StepInput := do
  Reader.onlyKeys "the document" ["schema", "framework", "dialect", "engine", "target", "format",
    "read", "schemas", "schemasSha256", "schemasConstant", "contracts", "bundle", "descriptor", "responses"] j
  let schema ← Reader.strField j "schema"
  let contracts ← constantIn "contracts" (← Reader.field j "contracts")
  if schema != "flowtract-translate-input/2" then throw ("input document: unknown schema " ++ schema)
  let schemas := plain (← Reader.field j "schemas")
  pure <| StepInput.searched
       { framework := ← Reader.strField j "framework", dialect := ← Reader.strField j "dialect"
         engine := ← Reader.strField j "engine", target := ← Reader.strField j "target"
         format := ← Reader.strField j "format"
         read := { ← Reader.readInput (← Reader.field j "read") with declared := Translate.pastsIn schemas }, schemas
         schemasSha256 := ← Reader.strField j "schemasSha256"
         schemasConstant := ← Reader.strField j "schemasConstant", contracts
         bundle := ← bundleIn (← Reader.field j "bundle")
         descriptor := ← unhex "the descriptor set" (← Reader.strField j "descriptor")
         responses := joined (← (← Reader.arrField j "responses").mapM responseIn) }

/-- **A JSON document as a generated file**: the text of an object, `{` and the rest, with
the marker line of generated JSON documents in place of the brace (`Effects.jsonMarking`:
the brace and the member `generated`, whose text carries the hash of the rest of the file).
The file is the same object with one member more, put first. A text that does not begin
with `{` is left as it is (the documents this program renders are objects with members). -/
def markedObject (hash : String → String) (document : String) : String :=
  match document.toList with
  | '{' :: rest => Effects.generatedAs Effects.jsonMarking hash (String.ofList rest)
  | _ => document

/-- **The translation as a file**: with the marker line of its kind of generated file
(`Effects.generatedAs`), so that the next run replaces it while nobody has changed it. What
is printed without `--out` has no marker line. -/
def fileContent (name content : String) : String :=
  let hash := fun (s : String) => Generator.Sha256.hex s.toUTF8
  if name.endsWith ".lean" then Effects.generated hash content else markedObject hash content

/-- The step document (`flowtract-translate-step/1`). -/
def stepJ (o : StepOutput) : Lean.Json :=
  match o, o.final? Reader.message with
  | .need requests roundsLeft, _ =>
    Lean.Json.mkObj
      [ ("schema", "flowtract-translate-step/1"), ("kind", "need"),
        ("roundsLeft", .num roundsLeft),
        ("requests", .arr ((requests.flatMap Request.calls).map fun r => Lean.Json.mkObj
          [("id", .str r.id), ("entry", .str r.entry.name), ("payload", .str (hex r.payload))]).toArray) ]
  | _, some f =>
    Lean.Json.mkObj
      (([ ("schema", "flowtract-translate-step/1"), ("kind", "final"), ("exit", .num f.exit),
         ("stdout", .str f.stdout), ("stderr", .str f.stderr) ] : List (String × Lean.Json)) ++
        match f.file with
        | some (name, content) =>
          [("file", Lean.Json.mkObj [("name", .str name), ("content", .str (fileContent name content))])]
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

/-- The mode `--catalog-record`: the names `Effects.recordedFiles` reads from each record of a
list, or null. Used by scripts/check_translate.py only, to compare the code of the shell. -/
def catalogRecords (j : Lean.Json) : Except String Lean.Json := do
  let rs ← (← j.getArr?).toList.mapM (·.getStr?)
  pure (.arr (rs.map fun r =>
    match Effects.recordedFiles (fun s => Generator.Sha256.hex s.toUTF8) r with
    | some ns => .arr (ns.map Lean.Json.str).toArray
    | none => .null).toArray)

/-- The answer of the mode `--check-options`. -/
def proceedJ (p : Proceed) : Lean.Json :=
  Lean.Json.mkObj
    [ ("schema", "flowtract-translate-step/1"), ("kind", "proceed"),
      ("limits", Lean.Json.mkObj
        [("timeSeconds", .num p.limits.timeSeconds), ("memoryMegabytes", .num p.limits.memoryMegabytes)]),
      ("interrupted", Lean.Json.mkObj
        [("time", Lean.Json.mkObj (finalMembers p.onTime)),
         ("memory", Lean.Json.mkObj (finalMembers p.onMemory)),
         ("buildMemory", Lean.Json.mkObj (finalMembers p.onBuildMemory))]) ]

/-- The mode `--write-effects <operation>` of `flowtract-verify` and `flowtract-translate`: per
file to write, what `Flowtract.Effects.writeEffect` decides. -/
def writeEffects (operation : String) (j : Lean.Json) : Except String Lean.Json := do
  -- whether the operation writes files it generates anew at every run (`Effects.regenerates`)
  let regen := (([Cli.Operation.verify, .check, .instruct, .translate].find? (·.name == operation)).map
    Effects.regenerates).getD false
  Reader.onlyKeys "the document" ["overwrite", "files"] j
  let overwrite ← boolField j "overwrite"
  let files ← (← Reader.arrField j "files").mapM fun f => do
    Reader.onlyKeys "a file" ["name", "existing", "input"] f
    let name ← Reader.strField f "name"
    let existing ← match ← Reader.field f "existing" with
      | .null => pure none
      | .str s => pure (some s)
      | _ => throw "input document: key existing is neither null nor a string"
    pure (name, existing, ← boolField f "input")
  pure (Lean.Json.mkObj [("effects", .arr (files.map fun (name, existing, reads) =>
    Lean.Json.mkObj [("name", .str name), ("effect", .str (match Effects.writeEffect (fun s => Generator.Sha256.hex s.toUTF8) regen overwrite reads existing "" name with
      | some (.createFile ..) => "create"
      | some (.replaceFile ..) => "replace"
      | some (.replaceGenerated ..) => "replaceGenerated"
      | _ => "none"))]).toArray)])

/-- The mode `--import-bq-schema`. -/
def importSchema (constant : String) (input : ByteArray) : Except String String := do
  let j ← parseStrict "the metadata" input
  let tables ← Assess.Metadata.declare (plain j)
  let notes := (Assess.Metadata.ofJson (plain j)).notes
  if !Schema.wellFormed tables then
    throw ("the declaration is not well formed (" ++ Schema.wellFormedRule ++ ")")
  pure (Schema.render constant tables notes)

end Translator
