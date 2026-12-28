import Translator.Transport
import Flowtract.Assess.Render
import Flowtract.Assess.Collect

/-!
# Translator.Assess — the transport code of `flowtract assess`

`flowtract-translate --assess` carries one diagnosis (`Flowtract.Assess`), run as it is. Unlike
a translation, which is a new process per round, a diagnosis is **one process for the whole
run**: a project can have hundreds of nodes, and its artifacts are read once. The protocol is
lines of JSON, one document per line:

    shell    {"schema":"flowtract-assess-input/2","read":{…},"schemas":null|{"constant","document","sha256"},
              "contracts":null|{"constant","document","sha256"},"metadata":null|"…","bundle":{…},"descriptor":"<hex>"}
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
  Reader.onlyKeys "the document" ["schema", "read", "schemas", "contracts", "metadata", "bundle", "descriptor"] j
  let schema ← Reader.strField j "schema"
  if schema != "flowtract-assess-input/2" then throw ("input document: unknown schema " ++ schema)
  let read ← Reader.readInput (← Reader.field j "read")
  let declared ← constantIn "schemas" (← Reader.field j "schemas")
  let contracts ← constantIn "contracts" (← Reader.field j "contracts")
  let metadata ← match ← Reader.field j "metadata" with
    | .null => pure none
    | .str text => pure (some ((parseStrict "the metadata" text.toUTF8).map plain))
    | _ => throw "input document: key metadata is neither null nor a string"
  pure { options := read.options, read, declared, contracts, metadata
         bundle := ← bundleIn (← Reader.field j "bundle")
         descriptor := ← unhex "the descriptor set" (← Reader.strField j "descriptor") }

def assessNeed (requests : List Translate.Request) : Lean.Json :=
  Lean.Json.mkObj
    [ ("schema", "flowtract-assess-step/1"), ("kind", "need"),
      ("requests", .arr ((requests.flatMap Translate.Request.calls).map fun r => Lean.Json.mkObj
        [("id", .str r.id), ("entry", .str r.entry.name), ("payload", .str (hex r.payload))]).toArray) ]

def assessFinal (f : Final) : Lean.Json :=
  Lean.Json.mkObj (("schema", "flowtract-assess-step/1") :: ("kind", "final") :: finalMembers f)

def assessResponses (line : String) : Except String (List Response) := do
  let j ← parseStrict "the answers" line.toUTF8
  Reader.onlyKeys "the answers" ["responses"] j
  return Translate.joined (← (← Reader.arrField j "responses").mapM responseIn)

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

/-! ## The answers of one translation, in one conversation

`flowtract-translate --converse`: the first line is the hand-over of `translate` (`flowtract-translate-input/2`) without answers, the
requests and the answers go as above, and the last line is the step `final` of `translate` or, where the collected answers give no
translation (`Assess.collected`), `{"schema":"flowtract-translate-step/1","kind":"rounds","why":"…"}`: the shell then goes on in rounds and
says why. `--collect` says `collected` in the place of `final`: the verifier makes the translation again from the answers. The member `used` names
the answers the translation was made from (its `exchanges`), or, for a refusal (`Assess.refusedEarly`), those it rests on; the shell hands on these alone. -/

def roundsJ (why : String) : Lean.Json :=
  .mkObj [("schema", "flowtract-translate-step/1"), ("kind", "rounds"), ("why", .str why)]

partial def converseLoop (sha : ByteArray → String) (inp out err : IO.FS.Stream) (i : StepInput) (whole : Bool)
    (s : Assess.Session sha) (turn : Assess.Turn) : IO UInt32 := do
  let say (j : Lean.Json) : IO Unit := do out.putStr j.compress; out.putStr "\n"; out.flush
  let target := s.base.target.getD i.target
  let ended (o : StepOutput) (used : List String) : Lean.Json :=
    (if whole then stepJ o else .mkObj [("schema", "flowtract-translate-step/1"), ("kind", "collected")]).setObjVal! "used" (.arr ((Translate.callIds used).map .str).toArray)
  let obstructed := s.obstructed target
  if let r :: _ := obstructed then
    let ids := (Assess.answersFor s.pool (obstructed.map (·.name))).map (·.id)
    let (rest, held) := (s.forTarget target).partition fun a => ids.contains a.id
    -- an answer that cannot be read is told by the rounds
    if let .ok i := ({ i with responses := held ++ rest } : StepInput).searched then
      if let some (o, used) := Assess.refusedEarly sha i s.asked held rest then
        say (ended o (used.map (·.id)))
        return 0
    say (roundsJ ("the node " ++ r.name ++ " has an obstacle" ++ (match r.obstacles with | o :: _ => ": " ++ o.detail | [] => "")))
    return 0
  match turn with
  | .need requests =>
    say (assessNeed requests)
    match assessResponses (← inp.getLine) with
    | .error e => err.putStrLn ("flowtract-translate: " ++ e); pure 1
    | .ok more =>
      let (s, turn) := s.next more
      converseLoop sha inp out err i whole s turn
  | .failed m => say (roundsJ m); pure 0
  | .done _ =>
    let answers := s.forTarget target
    say (match ({ i with responses := answers } : StepInput).searched.toOption.bind (Assess.collected sha · s.asked answers) with
      | some (.done format toFile T) => ended (.done format toFile T) (T.exchanges.map (·.id))
      | _ => roundsJ "the collected answers give no translation")
    pure 0

def converse (whole : Bool) (inp out err : IO.FS.Stream) : IO UInt32 := do
  match (parseStrict "the input document" (← inp.getLine).toUTF8).bind stepInput with
  | .error e => err.putStrLn ("flowtract-translate: " ++ e); pure 1
  | .ok i =>
    match Assess.begin Generator.Sha256.hex (.collecting i) with
    | .error _ => out.putStr ((roundsJ "the run ends before the analyzer is asked").compress ++ "\n"); out.flush; pure 0
    | .ok b =>
      let (s, turn) := Assess.Session.start b
      converseLoop _ inp out err i whole s turn

end Translator
