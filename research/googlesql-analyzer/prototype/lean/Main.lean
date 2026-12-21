import Convert

/-!
# gsql-convert — reads hand-over documents, converts or rejects (research prototype)

    gsql-convert <out dir> <handover.json>...
    gsql-convert <out dir> @<file with one path per line>

For every hand-over document (written by the helper `gsql-handover`) one result document
`<out dir>/<id>.converted.json`; the time per document goes to standard output as JSON.
Research code, not product code. Exit status: 0 if every document was processed (whatever
the verdicts), 1 if a document could not be read at all, 2 for wrong use.

Trust boundary of this file: `Lean.Json.parse` (a repeated object key is not detected by
it; the helper writes the document from a decoded proto message, which has none).
-/

open Lean (Json)
open Convert Flowtract.GoogleSql

/-- The analyzer the field rules of `Convert` were written against. A document from any
other analyzer, proto schema or option set is rejected: the rules are not known to be
complete for it (see README, "Binding the analyzer"). -/
def pinned : List (String × String) :=
  [("build", "redivis/googlesql-wasm v0.3.0"), ("upstream_version", "2026.10.3"),
   ("wasm_sha256", "38f7cecc379407447d43dfa87aa9bbe629b1ead357e272763449f13f1684c6e4"),
   ("proto_schema_sha256", "f663f6ffa90a491353123c0feb2bc3bedc1c14a01920b5130b0a1a65e103ebac"),
   ("resolved_ast_proto_sha256", "aee87d196ec262e8121f462526a4929e5774bf7b33f0067d5b144c41e5a45d5e")]

def pinnedOptions : List (String × Json) :=
  [("product_mode", "PRODUCT_EXTERNAL"), ("language_features", "maximum-released"),
   ("enabled_feature_count", (261 : Nat)), ("statement_kinds", "all"), ("default_timezone", "UTC")]

/-- Consumes `k`, which must be present and equal to `v`. -/
def pin (k : String) (v : Json) : Dec Unit := do
  let x ← take k
  if x != v then
    fail "analyzer-not-pinned" k
      (short x.compress ++ " — the field rules of the converter were written for " ++ v.compress)

/-- The envelope of a hand-over document: the statement id and either the analyzer's error
or the Resolved AST of the pinned analyzer. -/
def envelope (doc : Json) : Conv (String × Except String Json) :=
  object "handover" doc do
    pin "format" "flowtract-prototype-handover/1"
    let id ← object "handover.statement" (← take "statement") do
      ignore "sql_sha256" "identification of the statement; the driver keeps it"
      takeStr "id"
    object "handover.analyzer" (← take "analyzer") do
      for (k, v) in pinned do pin k (.str v)
      ignore "route" "which helper ran the module; the module and the schema are pinned"
      ignore "catalog_sha256" "identification of the catalog; the driver keeps it"
      object "handover.analyzer.options" (← take "options") do
        for (k, v) in pinnedOptions do pin k v
        match ← takeArr "parameters" with
        | [] => pure ()
        | _ => fail "unsupported-shape" "parameters" "query parameters have no rule in the converter"
    match ← takeStr "verdict" with
    | "rejected" => pure (id, .error (← takeStr "error"))
    | "accepted" =>
      -- One statement, analysed alone: the script entry point returns the tree of the last
      -- statement of several, and the earlier ones (CREATE FUNCTION …) are not in the tree.
      if (← takeStr "entry_point") != "googlesql_analyze" then
        fail "script-input" "entry_point"
          "the input was analysable only as a script of several statements; the tree is that of the last one"
      ignore "rest_is_blank" "set by the script entry point only, which is refused above"
      pin "unknown_fields" (0 : Nat)
      pure (id, .ok (← take "resolved"))
    | other => fail "shape" "verdict" other

def tyName : Ty → String
  | .model t => showTy t
  | .other k raw => if raw == (Json.mkObj [("typeKind", k)]).compress then k else raw

def resultJson (id : String) (r : Conv Converted) : Json :=
  match r with
  | .error e =>
    Json.mkObj [("id", id), ("analyzer", "accepted"), ("converter", "rejected"),
      ("reason", Json.mkObj [("class", e.cls), ("at", e.path), ("detail", e.detail)])]
  | .ok c =>
    let cols := c.source.cols.map fun (col, idx) =>
      Json.mkObj [("position", idx), ("name", col.name), ("type", tyName col.ty)]
    let (schemaOk, schemaNote, typed) :=
      match c.source.schema with
      | .ok s =>
        let cat : Flowtract.Pipeline.Catalog := fun n => if n = c.query.source then some s else none
        (true, "", Flowtract.Pipeline.typeQ Registry.core cat c.query == some (c.outputs.map (fun o => o.2)))
      | .error why => (false, why, false)
    Json.mkObj [("id", id), ("analyzer", "accepted"),
      ("converter", if schemaOk && typed then "converted" else "converted-query-only"),
      ("term", renderQuery c.query),
      ("lowers", true),
      ("source", Json.mkObj [("table", c.source.table), ("columns", Json.arr cols.toArray),
        ("schema_expressible", schemaOk), ("schema_gap", schemaNote),
        ("typeQ_gives_output_types", typed)]),
      ("output_columns", Json.arr (c.outputs.map fun (o : String × SqlType) =>
        Json.mkObj [("name", Json.str o.1), ("type", Json.str (showTy o.2))]).toArray)]

def convertFile (outDir f : String) : IO (Option Json) := do
  let text ← IO.FS.readFile f
  let t0 ← IO.monoNanosNow
  let doc ← match Json.parse text with
    | .ok j => pure j
    | .error e => IO.eprintln (f ++ ": not JSON: " ++ e); return none
  let t1 ← IO.monoNanosNow
  -- The id is read first, so that a rejection of the envelope is a result of this statement.
  let id ← match (doc.getObjVal? "statement").bind (·.getObjValAs? String "id") with
    | .ok id => pure id
    | .error _ => IO.eprintln (f ++ ": no statement id"); return none
  let result := match envelope doc with
    | .error e => resultJson id (.error e)
    | .ok (_, .error err) =>
      Json.mkObj [("id", id), ("analyzer", "rejected"), ("analyzer_error", err), ("converter", "not-run")]
    | .ok (_, .ok resolved) => resultJson id (statement resolved)
  let out := result.compress ++ "\n"
  let t2 ← IO.monoNanosNow
  IO.FS.writeFile (outDir ++ "/" ++ id ++ ".converted.json") out
  return some (Json.mkObj [("id", id), ("parse_us", Json.num ((t1 - t0) / 1000 : Nat)),
    ("convert_us", Json.num ((t2 - t1) / 1000 : Nat)), ("input_bytes", text.utf8ByteSize)])

def main (args : List String) : IO UInt32 := do
  match args with
  | outDir :: rest@(_ :: _) =>
    let files ← match rest with
      | [one] =>
        if one.startsWith "@" then
          pure ((← IO.FS.lines (String.ofList (one.toList.drop 1))).toList.filter (· != ""))
        else pure rest
      | _ => pure rest
    let mut times : Array Json := #[]
    for f in files do
      match ← convertFile outDir f with
      | some t => times := times.push t
      | none => return 1
    IO.println (Json.arr times).compress
    return 0
  | _ =>
    IO.eprintln "usage: gsql-convert <out dir> <handover.json>... | gsql-convert <out dir> @<list file>"
    return 2
