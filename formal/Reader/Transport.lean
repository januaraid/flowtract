import Lean.Data.Json
import Flowtract.Adapter.Read
import Generator.Sha256

/-!
# The transport of `flowtract-read` — the reading rules of the specification, run as they are

The shell (`flowtract read`) writes one JSON document to the standard input of this
program: the command line as typed and the content of the compiled artifacts it names.
This program converts the document into the values of the specification, applies
`Flowtract.Adapter.readAnswer` — the definition of the formal specification itself — and
writes the answer as one JSON document to the standard output.

**This file is the transport code of the executable (`Reader/Main.lean` holds only its entry point) and carries no specification.** The conversion of the input document and the one-line messages are also used by the transport of `flowtract-translate` (`Translator/Main.lean`), which hands the same document on. No
judgement, no rule and no wording of the judgement is defined here: the outcome, the exit
code, the report, its notes, the message of a delivered answer
(`ReadReport.deliveredMessage`) and the format of the answer (`answerFormat`) are
definitions of `Flowtract.Adapter`. The only texts written here are the one-line messages
of the outcomes other than "delivered", which name what the outcome of the specification
already says.

Nothing is judged here. What this file does, and what is therefore a trust boundary:
parsing the input document (`Lean.Json`), converting it into `Flowtract.Adapter.Json`
(the members of an object arrive in the order of the file, carried by the order-keeping
form of the shell, and without repeated keys: the shell's parser rejects a document with a
repeated key), computing SHA-256 of texts, and rendering the answer. The members of the
objects of the **answer** are written in alphabetical order by the JSON printer used
here; lists of the answer keep their order.

Exit status: 0 if an answer document was written, whatever the outcome in it; 1 if this
program itself failed (the input document is not what the protocol says).
-/

open Flowtract Flowtract.Adapter

namespace Reader

/-- The JSON value of the specification for the content of a file as the shell hands it
over. The shell writes an object as `{"o":[[key, value], ...]}` with the members in the
order of the file and an array as `{"a":[...]}` (`in_order` of the shell), because the
JSON parser used here does not keep the order of the members of an object. Anything that
is not of that form — a member beside `o` / `a`, a key that occurs twice in the list of
members — is an error of the protocol, and so is a member the protocol does not name in
the document itself or in one of its artifact or file entries (`onlyKeys`): the reader stops, which the shell reports as a
failure of the tool. (The shell refuses a file with a repeated key before; this is the
second line.) -/
partial def toSpec : Lean.Json → Except String Json
  | .null => pure .null
  | .bool b => pure (.bool b)
  | .num n => pure (.num (toString n))
  | .str s => pure (.str s)
  | j@(.obj kvs) => do
    if kvs.foldl (init := 0) (fun n _ _ => n + 1) != 1 then
      throw "input document: a value of a file is not in the order-keeping form (one member, o or a)"
    match j.getObjVal? "o", j.getObjVal? "a" with
    | .ok (.arr ms), .error _ => do
      let fs ← ms.toList.mapM fun m =>
        match m with
        | .arr #[.str k, v] => do pure (k, ← toSpec v)
        | _ => throw "input document: a member of an object is not a pair of a key and a value"
      if !(fs.map (·.1)).Nodup then
        throw "input document: a key occurs twice in an object"
      pure (.obj fs)
    | .error _, .ok (.arr xs) => do pure (.arr (← xs.toList.mapM toSpec))
    | _, _ => throw "input document: a value of a file is not in the order-keeping form"
  | .arr _ => throw "input document: a value of a file is not in the order-keeping form"

/-- SHA-256 of a text (of its UTF-8 bytes), in hexadecimal. -/
def sha (s : String) : String := Generator.Sha256.hex s.toUTF8

/-- The value of a key of the input document; an error if the key is missing. -/
def field (j : Lean.Json) (k : String) : Except String Lean.Json :=
  match j.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error ("input document: key " ++ k ++ " is missing")

/-- A key of the input document that must be a string. -/
def strField (j : Lean.Json) (k : String) : Except String String := do
  match (← field j k) with
  | .str s => pure s
  | _ => throw ("input document: key " ++ k ++ " is not a string")

/-- A key of the input document that must be a natural number. -/
def natField (j : Lean.Json) (k : String) : Except String Nat := do
  match (← field j k).getNat? with
  | .ok n => pure n
  | .error _ => throw ("input document: key " ++ k ++ " is not a natural number")

/-- A key of the input document that must be an array. -/
def arrField (j : Lean.Json) (k : String) : Except String (List Lean.Json) := do
  match (← field j k) with
  | .arr xs => pure xs.toList
  | _ => throw ("input document: key " ++ k ++ " is not an array")

/-- An optional array of the input document; absent means empty. -/
def optArr (j : Lean.Json) (k : String) : Except String (List Lean.Json) :=
  match j.getObjVal? k with
  | .ok (.arr xs) => .ok xs.toList
  | .ok _ => .error ("input document: key " ++ k ++ " is not an array")
  | .error _ => .ok []

/-- An optional string of the input document; absent means empty. -/
def optStrField (j : Lean.Json) (k : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => ""

/-- An object of the input document has no member beside the ones the protocol names. A
member the reader does not know is an error of the protocol, like a malformed value of a
file: the reader stops instead of ignoring it. -/
def onlyKeys (what : String) (allowed : List String) : Lean.Json → Except String Unit
  | .obj kvs =>
    match (kvs.foldl (init := ([] : List String)) fun acc k _ => k :: acc).find?
        (fun k => !allowed.contains k) with
    | some k => throw ("input document: " ++ what ++ " has the unknown member " ++ k)
    | none => pure ()
  | _ => throw ("input document: " ++ what ++ " is not an object")

/-- One JSON file handed over by the shell. -/
def fileIn (j : Lean.Json) : Except String FileIn := do
  onlyKeys "a file" ["name", "sha256", "bytes", "json", "error"] j
  let json ← match j.getObjVal? "json" with
    | .ok v => do pure (some (← toSpec v))
    | .error _ => pure none
  pure { name := ← strField j "name", sha256 := ← strField j "sha256", bytes := ← natField j "bytes"
         json := json, error := optStrField j "error" }

/-- One text file handed over by the shell. -/
def textIn (j : Lean.Json) : Except String TextIn := do
  onlyKeys "a text file" ["path", "sha256", "bytes", "text", "error"] j
  let text ← match j.getObjVal? "text" with
    | .ok (.str s) => pure (some s)
    | .ok _ => throw "input document: key text is not a string"
    | .error _ => pure none
  pure { path := ← strField j "path", sha256 := ← strField j "sha256", bytes := ← natField j "bytes"
         text := text, error := optStrField j "error" }

/-- One artifact (the content an option names) handed over by the shell. -/
def artifactIn (j : Lean.Json) : Except String ArtifactIn := do
  onlyKeys "an artifact" ["option", "kind", "detail", "files", "texts"] j
  pure { option := ← strField j "option", kind := ← strField j "kind"
         detail := optStrField j "detail"
         files := ← (← optArr j "files").mapM fileIn
         texts := ← (← optArr j "texts").mapM textIn }

/-- One option of the command line as typed: name and value. -/
def optionIn (j : Lean.Json) : Except String (String × String) :=
  match j with
  | .arr #[.str k, .str v] => .ok (k, v)
  | _ => .error "input document: an option is not a pair of strings"

/-- The input document as the value the specification reads (`ReadInput`). -/
def readInput (j : Lean.Json) : Except String ReadInput := do
  onlyKeys "the document" ["schema", "operation", "options", "artifacts"] j
  let schema ← strField j "schema"
  if schema != "flowtract-read-input/2" then throw ("input document: unknown schema " ++ schema)
  pure { operation := ← strField j "operation"
         options := ← (← arrField j "options").mapM optionIn
         artifacts := ← (← arrField j "artifacts").mapM artifactIn }

/-! ## Rendering -/

/-- A list of strings as a JSON array. -/
def strs (xs : List String) : Lean.Json := .arr (xs.map Lean.Json.str).toArray

/-- A string or `null`. -/
def optS : Option String → Lean.Json
  | some s => .str s
  | none => .null

/-- Reasons of one node for being outside the supported range, as JSON. -/
def features (fs : List (String × String)) : Lean.Json :=
  .arr (fs.map fun f => Lean.Json.mkObj [("feature", .str f.1), ("declared", .str f.2)]).toArray

/-- Reasons with the node they belong to, as JSON. -/
def located (fs : List (String × String × String)) : Lean.Json :=
  .arr (fs.map fun f => Lean.Json.mkObj
    [("node", .str f.1), ("feature", .str f.2.1), ("declared", .str f.2.2)]).toArray

/-- A JSON value of the specification, as a value of the printer. -/
partial def ofSpec : Json → Lean.Json
  | .null => .null
  | .bool b => .bool b
  | .num s => (Lean.Json.parse s).toOption.getD (.str s)
  | .str s => .str s
  | .arr xs => .arr (xs.map ofSpec).toArray
  | .obj ms => Lean.Json.mkObj (ms.map fun m => (m.1, ofSpec m.2))

/-- The declaration of an incremental update, as JSON. -/
def incrementalJ (inc : RawIncremental) : Lean.Json :=
  Lean.Json.mkObj
    [ ("query", optS inc.query), ("querySha256", optS (inc.query.map sha)),
      ("refresh", match inc.refresh with
        | some q => Lean.Json.mkObj [("query", .str q), ("querySha256", .str (sha q))]
        | none => .null),
      ("declaredStrategy", optS inc.strategy),
      ("declaredKey", .str inc.uniqueKey.written),
      ("method", ofSpec inc.update.toJson), ("statement", ofSpec inc.statement.toJson),
      ("fullRefresh", .str (fullRefreshName inc.fullRefresh)) ]

/-- One node that was read, as JSON. `kindSupported` says only that the kind is a supported
kind; `supported` is the notion of the specification (`RawNode.unsupported` is empty: a
supported kind and no declared feature without formal meaning). -/
def nodeJ (info : List NodeInfo) (n : RawNode) : Lean.Json :=
  let i := info.find? (·.name == n.name)
  Lean.Json.mkObj
    [ ("name", .str n.name), ("id", .str ((i.map (·.id)).getD n.name)),
      ("kind", .str (kindName n.kind)),
      ("kindSupported", .bool (supportedNodeKind n.kind)),
      ("supported", .bool n.unsupported.isEmpty),
      ("aliases", strs n.aliases), ("declaredDeps", strs n.declaredDeps),
      ("createSql", optS n.compiledSql), ("createSqlSha256", optS (n.compiledSql.map sha)),
      ("externalSha256", optS (n.external.map sha)),
      ("incremental", match n.incremental with
        | some inc => incrementalJ inc
        | none => .null),
      ("relation", .str n.relation), ("runs", ofSpec n.runs.toJson), ("notNull", strs ((n.contract.filter (·.notNull)).map (·.name))),
      ("unsupported", features n.unsupported),
      ("settings", .arr (((i.map (·.settings)).getD []).map fun s => Lean.Json.mkObj
        [("key", .str s.key), ("class", .str s.cls.name), ("reason", .str s.why)]).toArray),
      ("columns", match i.bind (·.columns) with
        | some cs => .arr (cs.map fun c =>
            Lean.Json.mkObj [("name", .str c.1), ("type", .str c.2)]).toArray
        | none => .null),
      ("definitionDigest", .str (sha n.identityText)) ]

/-- One defect of the extraction, as JSON. -/
def problemJ : AdapterError → Lean.Json
  | e =>
    let (kind, node) : String × String := match e with
      | .missingCompiledSql n => ("missingCompiledSql", n)
      | .duplicateNode n => ("duplicateNode", n)
      | .danglingDependency n _ => ("danglingDependency", n)
      | .sourceIsNode n => ("sourceIsNode", n)
      | .missingIncrementalDeclaration n => ("missingIncrementalDeclaration", n)
      | .missingIncrementalQuery n => ("missingIncrementalQuery", n)
      | .incrementalOnOtherKind n => ("incrementalOnOtherKind", n)
      | .noDependencyOrder _ => ("noDependencyOrder", "")
    Lean.Json.mkObj [("kind", .str kind), ("node", .str node), ("detail", .str e.describe)]

/-- The files of one artifact with their SHA-256 and size, as JSON. -/
def artifactJ (a : ArtifactIn) : Lean.Json :=
  Lean.Json.mkObj
    [ ("option", .str a.option), ("kind", .str a.kind),
      ("files", .arr (a.files.map fun f => Lean.Json.mkObj
        [("name", .str f.name), ("sha256", .str f.sha256), ("bytes", .num f.bytes)]).toArray),
      ("texts", .arr (a.texts.map fun t => Lean.Json.mkObj
        [("path", .str t.path), ("sha256", .str t.sha256), ("bytes", .num t.bytes)]).toArray) ]

/-- The name of a framework. -/
def frameworkName : Cli.Framework → String
  | .dataform => "dataform"
  | .dbt => "dbt"

/-- The report of a reading, as JSON. -/
def reportJ (input : ReadInput) (rep : ReadReport) : Lean.Json :=
  let r := rep.reading
  Lean.Json.mkObj
    [ ("framework", .str (frameworkName r.extraction.framework)),
      ("producer", Lean.Json.mkObj
        [("name", .str r.extraction.producer.1), ("version", .str r.extraction.producer.2)]),
      ("formatVersion", .str r.formatVersion),
      ("versionConfirmed", .bool r.versionConfirmed),
      ("warehouse", .str r.warehouse),
      ("dialect", .str r.config.dialect), ("engine", .str r.config.engine),
      ("artifacts", .arr (input.artifacts.map artifactJ).toArray),
      ("sources", strs r.extraction.content.sources),
      ("nodes", .arr (r.extraction.content.nodes.map (nodeJ r.info)).toArray),
      ("order", match rep.order with
        | some o => strs o
        | none => .null),
      ("malformed", strs r.malformed),
      ("problems", .arr (rep.problems.map problemJ).toArray),
      ("unsupported", located r.unsupported),
      ("targetNamed", .bool rep.targetNamed),
      ("supportedRangeJudged", .bool rep.rangeJudged),
      ("target", match rep.target with
        | some t => Lean.Json.mkObj
            [ ("name", .str t.name), ("closure", strs t.closure), ("sources", strs t.sources),
              ("unsupported", located t.unsupported),
              ("notAnalysed", located t.outside),
              ("sameBranches", strs t.sameBranches) ]
        | none => .null),
      ("verification", .str verificationState),
      ("warnings", .arr (rep.warningsShown.map fun w => Lean.Json.mkObj
        ([("code", .str w.code), ("node", .str w.node), ("subject", .str w.subject), ("confirm", .str w.confirm)] ++
          (w.inClosure.map fun c => ("inClosure", Lean.Json.bool c)).toList)).toArray),
      ("outsidePremises", strs rep.premises),
      ("notes", strs rep.notes) ]

/-- One line for a usage error. -/
def usageMessage : Cli.UsageError → String
  | .unknownOperation w => "unknown operation: " ++ w
  | .unknownOption n => "unknown option: --" ++ n
  | .notApplicable o => "option --" ++ o.name ++ " cannot be used here"
  | .duplicateOption o => "option --" ++ o.name ++ " is given more than once"
  | .missingOption o => "required option --" ++ o.name ++ " is missing"
  | .invalidValue o v => "option --" ++ o.name ++ " has a value that is not accepted: " ++ v
  | .incompleteSelection => "the options do not name one pipeline completely"

/-- A combination of framework, dialect and engine, as text. -/
def combo (k : Cli.Combination) : String :=
  "(" ++ k.framework ++ ", " ++ k.dialect ++ ", " ++ k.engine ++ ")"

/-- The first line of the answer. For a delivered answer it is the text the specification
defines (`ReadReport.deliveredMessage`); for the other outcomes it names the outcome. -/
def message (a : Answer) : String :=
  match a.outcome with
  | .delivered =>
    (match a.report with
      | some rep => rep.deliveredMessage
      | none => "The compiled artifacts were read. This is not a verification result.")
  | .usage e => usageMessage e
  | .input (.target (.unknown n)) =>
    "unusable input: target " ++ n ++ " does not name a node; a target is named by its full name (database.schema.name)"
  | .input (.target (.ambiguous n cs)) =>
    "unusable input: target " ++ n ++ " is ambiguous: " ++ ", ".intercalate cs
  | .input (.artifact d) => "unusable input: " ++ d
  | .input (.combination k d e) =>
    "unusable input: the named combination " ++ combo k ++
      " disagrees with the compiled artifact (dialect \"" ++ d ++ "\", engine \"" ++ e ++ "\")"
  | .input (.framework k f) =>
    "unusable input: the named framework " ++ k.framework ++
      " is not the framework of the compiled artifact (" ++ frameworkName f ++ ")"
  | .unsupported (.combination k) => "the combination " ++ combo k ++ " is not supported"
  | .unsupported (.artifact items) =>
    "outside the supported range: " ++ toString items.length ++ " declared item(s) without formal meaning; first: " ++
      (match items with
        | (n, f, d) :: _ => (if n == "" then "" else n ++ ": ") ++ f ++ " = " ++ d ++
          (if f == "node kind" && d == "assertion" then
            (if ((a.report.bind (·.target)).map (·.name)) == some n then
              ". The target itself is an assertion: name a table or a view as the target"
            else ". " ++ Flowtract.Cli.assertionDependency)
          else "")
        | [] => "")
  | _ => "unexpected outcome"

/-- The name of the class of an outcome. -/
def outcomeName : Cli.Outcome → String
  | .delivered => "delivered"
  | .usage _ => "usage"
  | .input _ => "input"
  | .unsupported _ => "unsupported"
  | _ => "failed"

/-- The name of the format of the answer (`answerFormat` of the specification). -/
def formatOf (input : ReadInput) : String :=
  match answerFormat input with
  | .json => "json"
  | .human => "human"
  -- `read` has no Lean format (`Cli.Operation.formats`); the parser never yields it here
  | .lean => "human"

/-- The answer document (`flowtract-read-output/3`). -/
def answerJ (input : ReadInput) (a : Answer) : Lean.Json :=
  Lean.Json.mkObj
    [ ("schema", "flowtract-read-output/3"),
      ("outcome", .str (outcomeName a.outcome)),
      ("exit", .num (Cli.exitCode a.outcome)),
      ("format", .str (formatOf input)),
      ("message", .str (message a)),
      ("report", match a.report with
        | some rep => reportJ input rep
        | none => .null) ]

/-- The whole standard input. -/
partial def readAll (h : IO.FS.Stream) (acc : ByteArray) : IO ByteArray := do
  let chunk ← h.read 1048576
  if chunk.isEmpty then pure acc else readAll h (acc ++ chunk)

end Reader
