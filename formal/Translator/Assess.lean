import Translator.Transport
import Flowtract.Assess.Render

/-!
# Translator.Assess — the transport code of `flowtract assess`

`flowtract-translate --assess` carries one diagnosis (`Flowtract.Assess`), run as it is. Unlike
a translation, which is a new process per round, a diagnosis is **one process for the whole
run**: a project can have hundreds of nodes, and its artifacts are read once. The protocol is
lines of JSON, one document per line:

    shell    {"schema":"flowtract-assess-input/1","read":{…},"declared":null|{"schemas":…,"sha256":…},
              "metadata":null|"…","bundle":{…},"descriptor":"<hex>"}
    program  {"schema":"flowtract-assess-step/1","kind":"need","requests":[{"id","entry","payload"},…]}
    shell    {"responses":[{"id","status","payload"} | {"id","trap"},…]}
    …
    program  {"schema":"flowtract-assess-step/1","kind":"final","exit":0,"stdout":"…","stderr":"…"}

`read`, `bundle`, `descriptor` and the answers have the form they have for a translation
(`Translator.Transport`) and are read by the same code. The options as typed are in `read`.

**This file is transport code and carries no specification.** Nothing is judged here. Exit
status: 0 if the last line was a step `final`, 1 if the protocol was broken.
-/

open Flowtract Flowtract.Translate

namespace Translator

def assessInput (j : Lean.Json) : Except String Assess.Input := do
  Reader.onlyKeys "the document" ["schema", "read", "declared", "metadata", "bundle", "descriptor"] j
  let schema ← Reader.strField j "schema"
  if schema != "flowtract-assess-input/1" then throw ("input document: unknown schema " ++ schema)
  let read ← Reader.readInput (← Reader.field j "read")
  let declared ← match ← Reader.field j "declared" with
    | .null => pure none
    | d =>
      Reader.onlyKeys "declared" ["schemas", "sha256"] d
      pure (some (plain (← Reader.field d "schemas"), ← Reader.strField d "sha256"))
  let metadata ← match ← Reader.field j "metadata" with
    | .null => pure none
    | .str text => pure (some ((parseStrict "the metadata" text.toUTF8).map plain))
    | _ => throw "input document: key metadata is neither null nor a string"
  pure { options := read.options, read, declared, metadata
         bundle := ← bundleIn (← Reader.field j "bundle")
         descriptor := ← unhex "the descriptor set" (← Reader.strField j "descriptor") }

def assessNeed (requests : List Translate.Request) : Lean.Json :=
  Lean.Json.mkObj
    [ ("schema", "flowtract-assess-step/1"), ("kind", "need"),
      ("requests", .arr (requests.map fun r => Lean.Json.mkObj
        [("id", .str r.id), ("entry", .str r.entry.name), ("payload", .str (hex r.payload))]).toArray) ]

def assessFinal (f : Final) : Lean.Json :=
  Lean.Json.mkObj (("schema", "flowtract-assess-step/1") :: ("kind", "final") :: finalMembers f)

def assessResponses (line : String) : Except String (List Response) := do
  let j ← parseStrict "the answers" line.toUTF8
  Reader.onlyKeys "the answers" ["responses"] j
  (← Reader.arrField j "responses").mapM responseIn

/-- The conversation: a line in, a line out, until the end of the run. -/
partial def assessLoop (sha : ByteArray → String) (inp out err : IO.FS.Stream)
    (s : Assess.Session sha) (turn : Assess.Turn) : IO UInt32 := do
  let say (j : Lean.Json) : IO Unit := do out.putStr j.compress; out.putStr "\n"; out.flush
  match turn with
  | .done r => say (assessFinal (Assess.deliver s.base r)); pure 0
  | .failed m => say (assessFinal ⟨5, "", "failure of the tool: " ++ m ++ "\n", none⟩); pure 0
  | .need requests =>
    say (assessNeed requests)
    match assessResponses (← inp.getLine) with
    | .error e => err.putStrLn ("flowtract-translate: " ++ e); pure 1
    | .ok answers =>
      let (s, turn) := s.next answers
      assessLoop sha inp out err s turn

def assess (inp out err : IO.FS.Stream) : IO UInt32 := do
  match (parseStrict "the input document" (← inp.getLine).toUTF8).bind assessInput with
  | .error e => err.putStrLn ("flowtract-translate: " ++ e); pure 1
  | .ok i =>
    match Assess.begin Generator.Sha256.hex i with
    | .error stop =>
      out.putStr (assessFinal (Assess.stopFinal Reader.message stop)).compress
      out.putStr "\n"; out.flush; pure 0
    | .ok b =>
      let (s, turn) := Assess.Session.start b
      assessLoop _ inp out err s turn

end Translator
