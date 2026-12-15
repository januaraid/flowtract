import Reader.Transport
import Flowtract.Translate
import Flowtract.Schema.Import

/-!
# Translator.Transport — the transport code of the translation step

The conversion of the document `flowtract-translate-input/1` into the values of the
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

def runtimeIn (j : Lean.Json) : Except String Analyzer.Runtime := do
  Reader.onlyKeys "bundle.runtime" ["name", "version", "maxWasmStack", "memoryLimit", "fuel",
    "freshInstancePerCall", "machineCode", "nanCanonicalization"] j
  pure { name := ← Reader.strField j "name", version := ← Reader.strField j "version"
         maxWasmStack := ← Reader.natField j "maxWasmStack"
         memoryLimit := ← Reader.natField j "memoryLimit"
         fuel := ← Reader.natField j "fuel"
         freshInstancePerCall := ← boolField j "freshInstancePerCall"
         machineCode := ← Reader.strField j "machineCode"
         nanCanonicalization := ← boolField j "nanCanonicalization" }

def machineIn (j : Lean.Json) : Except String Analyzer.Machine := do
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
