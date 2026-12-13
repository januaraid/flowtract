import Lean.Data.Json
import Flowtract.Analyzer.Request
import Flowtract.Resolved.Read
import Flowtract.Resolved.Convert
import Flowtract.Sql.Exact
import Flowtract.Sql.Dml

/-!
# Expected.lean — what the definitions of the formal specification give for the cases of this comparison

A development-time driver, not part of the specification and not part of the product. It is run with the
compiled specification on the search path and adds nothing to it:

    cd formal && lake env lean --run <this file> <mode> ...

Modes:

* `requests <descriptor set> <cases.json> <out dir>` — writes one `<id>.request.pb` per case: the bytes of
  `Flowtract.Analyzer.analyzeRequest` (the product's settings, `Flowtract.Analyzer.settings`; a cases file may
  name other statement kinds for statements the product never sends) over the catalog of the tables of the
  cases file.
* `expected <descriptor set> <cases.json> <answers dir> <out.json>` — for every case reads the answer of the
  analyzer module (`<id>.response.pb`, `<id>.rejected.txt`, ...), applies `Flowtract.Resolved.read`,
  `Flowtract.Resolved.convert` and `Flowtract.Resolved.derivedColumns`, and evaluates the converted query on the
  rows of the cases file.
* `dml <cases.json> <out.json>` — the functions of `Flowtract.Sql.Dml` on the rows of the cases file.

What is a definition of the specification and what is not:

* run as they are: the request, the decoding, `read`, `convert`, `derivedColumns`, `Schema.Table.kept`,
  `Query.exactB`, `rowResult` (the exact fragment), the functions of the registry entries (`addD`, `absD`,
  `equalD`, ... through `Registry.core.entry`), `SafeSpec.apply`, `Conn.strict`, `Conn.absorbing`,
  `keyMerge`, `insertOnly`, `sourceColumns`, `MergeClauses.fails`, `MergeClauses.rows`;
* written here by hand, because the specification states them as relations (`Prop`): the enumeration of the
  permitted results of a call (`eagerLift`, `Conn.Out`, `SigSpec.RuleFor`), of a row (`Query.RowSem`,
  `Query.RowErr`) and of a query (`srcCore`). For queries of the exact fragment the enumeration is compared
  with `rowResult` (field `exact_agrees`). The wrappers of the statements (`Stmt.Sem`: a missing target fails,
  `InsertApplied`, `MergeClauses.Applied`) are read by hand as well.
-/

open Flowtract
open Flowtract.Sql (Value Row Table Res SqlError Registry Datum)

namespace E2Compare

abbrev J := Lean.Json

def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def ofExcept {α : Type} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => fail (what ++ ": " ++ e)

def str (j : J) (k : String) : Except String String := j.getObjVal? k >>= (·.getStr?)

def arr (j : J) (k : String) : Except String (List J) := do
  let a ← j.getObjVal? k >>= (·.getArr?)
  pure a.toList

def optArr (j : J) (k : String) : List J :=
  match arr j k with
  | .ok xs => xs
  | .error _ => []

def colType? : String → Option Schema.ColType
  | "BOOL" => some .bool
  | "INT64" => some .int64
  | "FLOAT64" => some .float64
  | "NUMERIC" => some .numeric
  | "STRING" => some .string
  | "BYTES" => some .bytes
  | "DATE" => some .date
  | "TIME" => some .time
  | "DATETIME" => some .datetime
  | "TIMESTAMP" => some .timestamp
  | "JSON" => some .json
  | "GEOGRAPHY" => some .geography
  | _ => none

def mode? : String → Option Schema.Mode
  | "NULLABLE" => some .nullable
  | "REQUIRED" => some .required
  | _ => none

structure TableData where
  schema : Schema.Table
  rows : List (List J)

def readTable (j : J) : Except String TableData := do
  let name ← str j "table"
  let cols ← (← arr j "columns").mapM fun c => do
    let n ← str c "name"
    let t ← str c "type"
    let m ← str c "mode"
    match colType? t, mode? m with
    | some ty, some md => pure ({ name := n, type := ty, mode := md } : Schema.Column)
    | _, _ => .error s!"column {n}: type {t} or mode {m} is not known to this driver"
  let rows ← (optArr j "rows").mapM fun r => do
    let a ← r.getArr?
    pure a.toList
  pure ⟨⟨name, cols⟩, rows⟩

/-- A cell of the cases file as a value of the value model; `none` for a cell that is not NULL, BOOL or an
integer (the content of a column the value semantics does not cover). -/
def cell : J → Option Value
  | .null => some none
  | .bool b => some (Value.bool b)
  | .num n => if n.exponent = 0 then some (Value.int n.mantissa) else none
  | _ => none

/-- The rows of the value model: the cells at the positions `Schema.Table.kept`. -/
def modelRows (t : TableData) : Option Table :=
  t.rows.mapM fun r => t.schema.kept.mapM fun i => r[i]? >>= cell

def valueJson : Value → J
  | none => .null
  | some (.bool b) => .bool b
  | some (.int i) => .num (Lean.JsonNumber.fromInt i)

def rowJson (r : Row) : J := .arr (r.map valueJson).toArray

def tableJson (t : Table) : J := .arr (t.map rowJson).toArray

def typeName : Sql.SqlType → String
  | .bool => "BOOL"
  | .int64 => "INT64"

/-! ## Enumeration of the permitted results (hand-written; see the head of the file) -/

def resKey : Res → String
  | .ok none => "N"
  | .ok (some (.bool b)) => s!"B{b}"
  | .ok (some (.int i)) => s!"I{i}"
  | .error e => s!"E{repr e}"

def dedupBy {α : Type} (key : α → String) : List α → List α
  | [] => []
  | x :: xs => x :: (dedupBy key xs).filter (fun y => key y != key x)

def cartesian {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (cartesian rest).map (x :: ·)

def conn? : String → Option Sql.Conn
  | "$and" => some .and
  | "$or" => some .or
  | _ => none

/-- The results `Conn.Out` permits for one result of each operand. -/
def connOut (c : Sql.Conn) (ra rb : Res) : List Res :=
  let errs : List Res := [ra, rb].filter fun r => match r with
    | .error _ => true
    | .ok _ => false
  let absorbing : Res := .ok (Value.bool c.absorbing)
  let abs : List Res :=
    if resKey ra == resKey absorbing || resKey rb == resKey absorbing then [absorbing] else []
  let nullNextToError : List Res :=
    match ra, rb with
    | .error _, .ok none => [.ok none]
    | .ok none, .error _ => [.ok none]
    | _, _ => []
  let both : List Res :=
    match ra, rb with
    | .ok x, .ok y => [c.strict x y]
    | _, _ => []
  errs ++ abs ++ nullNextToError ++ both

/-- The permitted results of an expression on a row. An empty list: the call has no usable registry entry
(no formal meaning), or an entry of a form this driver does not enumerate. -/
partial def permitted (g : Registry) (r : Row) : Sql.Expr → List Res
  | .col i => [match r[i]? with
      | some v => .ok v
      | none => .error .unknownColumn]
  | .lit _ v => [.ok v]
  | .call f sig args =>
    match g.entry f sig with
    | none => []
    | some s =>
      let combos := cartesian (args.map (permitted g r))
      dedupBy resKey <| combos.flatMap fun rs =>
        match s.body with
        | .eager sem =>
          match sem sig with
          | .fn fn =>
            let errs := rs.filter fun x => match x with
              | .error _ => true
              | .ok _ => false
            if errs.isEmpty then
              let vs := rs.filterMap fun x => match x with
                | .ok v => some v
                | .error _ => none
              let r₀ := fn vs
              if f.safe then
                match s.safe with
                | some sp => [sp.apply r₀]
                | none => []
              else [r₀]
            else errs
          | _ => []
        | .form _ _ =>
          match conn? f.id, rs with
          | some c, [ra, rb] => if f.safe then [] else connOut c ra rb
          | _, _ => []
        | .aggregate _ => []

structure RowPoss where
  /-- Permitted contributions of the row to a successful result: `some out` or dropped. -/
  succ : List (Option Row)
  /-- The row may make the query fail. -/
  fail : Bool
  /-- An expression of the row had no enumerable meaning. -/
  noMeaning : Bool

def optRowKey : Option Row → String
  | none => "-"
  | some r => "+" ++ ",".intercalate (r.map fun v => resKey (.ok v))

def rowPoss (g : Registry) (q : Sql.Query) (r : Row) : RowPoss :=
  let fs := permitted g r q.filter
  let sels := q.select.map (permitted g r)
  let selCombos := cartesian sels
  let okCombos : List Row := selCombos.filterMap fun rs => rs.mapM fun x => match x with
    | .ok v => some v
    | .error _ => none
  let selErr := sels.any fun s => s.any fun x => match x with
    | .error _ => true
    | .ok _ => false
  let succ : List (Option Row) := fs.flatMap fun x =>
    match x with
    | .error _ => []
    | .ok v =>
      match v.asBool with
      | .ok (some true) => okCombos.map some
      | .ok _ => [none]
      | .error _ => []
  let filterErr := fs.any fun x => match x with
    | .error _ => true
    | .ok v => match v.asBool with
      | .error _ => true
      | .ok _ => false
  ⟨dedupBy optRowKey succ, filterErr || selErr, fs.isEmpty || sels.any (·.isEmpty)⟩

def evalQuery (g : Registry) (q : Sql.Query) (schema : Sql.Schema) (rows : Table) : J :=
  let ps := rows.map (rowPoss g q)
  let noMeaning := ps.any (·.noMeaning)
  let canSucceed := ps.all fun p => !p.succ.isEmpty
  let unique := ps.all fun p => p.succ.length ≤ 1
  let canFail := ps.any (·.fail)
  let table : Table := ps.filterMap fun p => match p.succ with
    | [some out] => some out
    | _ => none
  let exact := q.exactB g schema
  let exactRows : Table := rows.filterMap (Sql.rowResult g q)
  let agrees := tableJson exactRows == tableJson table && canSucceed && !canFail && unique
  Lean.Json.mkObj
    ([("can_succeed", .bool canSucceed), ("can_fail", .bool canFail),
      ("success_table_unique", .bool unique), ("no_formal_meaning", .bool noMeaning),
      ("rows", if canSucceed && unique then tableJson table else .null),
      ("exact_fragment", .bool exact)] ++
     (if exact then [("exact_rows", tableJson exactRows), ("exact_agrees", .bool agrees)] else []))

/-! ## Mode `requests` -/

def settingsOf (cases : J) : Analyzer.Settings :=
  match arr cases "statement_kinds" with
  | .ok ks => { Analyzer.settings with statementKinds := ks.filterMap fun k => k.getStr?.toOption }
  | .error _ => Analyzer.settings

def loadCases (path : String) : IO (J × List TableData × List J) := do
  let text ← IO.FS.readFile path
  let j ← ofExcept path (Lean.Json.parse text)
  let tables ← ofExcept path ((optArr j "tables").mapM readTable)
  let cases ← ofExcept path (arr j "cases")
  pure (j, tables, cases)

def loadDescriptors (path : String) : IO Proto.Descriptors := do
  let b ← IO.FS.readBinFile path
  ofExcept path (Proto.Descriptors.ofFileDescriptorSet b)

def requests (desc cases out : String) : IO UInt32 := do
  let ds ← loadDescriptors desc
  let (j, tables, cs) ← loadCases cases
  let s := settingsOf j
  IO.FS.createDirAll out
  for c in cs do
    let id ← ofExcept "case" (str c "id")
    let sql ← ofExcept id (str c "sql")
    match Analyzer.analyzeRequest s (tables.map (·.schema)) sql with
    | .error e => fail s!"{id}: {e.describe}"
    | .ok m =>
      let bytes ← ofExcept id (Proto.encode ds m)
      IO.FS.writeBinFile (System.FilePath.mk out / (id ++ ".request.pb")) bytes
  IO.println s!"requests written: {cs.length}"
  pure 0

/-! ## Mode `expected` -/

def answerText (dir id kind : String) : IO (Option String) := do
  let p := System.FilePath.mk dir / (id ++ "." ++ kind)
  if ← p.pathExists then
    let b ← IO.FS.readBinFile p
    pure (some ((String.fromUTF8? b).getD "(not UTF-8)"))
  else pure none

def expectedCase (ds : Proto.Descriptors) (tables : List TableData) (dir : String) (c : J) :
    IO J := do
  let id ← ofExcept "case" (str c "id")
  let base : List (String × J) := [("id", .str id)]
  let resp := System.FilePath.mk dir / (id ++ ".response.pb")
  if !(← resp.pathExists) then
    for (kind, label) in [("rejected.txt", "rejected"), ("invalid.txt", "invalid_request"),
        ("failure.txt", "failure"), ("trap.txt", "trap")] do
      if let some t ← answerText dir id kind then
        return Lean.Json.mkObj (base ++ [("analyzer", .str label), ("analyzer_message", .str t)])
    fail s!"{id}: no answer of the analyzer in {dir}"
  let bytes ← IO.FS.readBinFile resp
  let base := base ++ [("analyzer", .str "accepted")]
  match Proto.decode ds "googlesql.local_service.AnalyzeResponse" bytes with
  | .error e =>
    pure (Lean.Json.mkObj (base ++ [("product", .str "failure"), ("stage", .str "decode"),
      ("reason", .str e.detail)]))
  | .ok msg =>
    match Resolved.read msg with
    | .error e =>
      pure (Lean.Json.mkObj (base ++ [("product", .str "refused"), ("stage", .str "read"),
        ("kind", .str (reprStr e.kind)), ("reason", .str e.describe)]))
    | .ok stmt =>
      let schemas := tables.map (·.schema)
      match Resolved.convert schemas stmt, Resolved.derivedColumns stmt with
      | .error e, _ =>
        pure (Lean.Json.mkObj (base ++ [("product", .str "refused"), ("stage", .str "convert"),
          ("kind", .str (reprStr e.kind)), ("reason", .str (reprStr e))]))
      | .ok _, .error e =>
        pure (Lean.Json.mkObj (base ++ [("product", .str "refused"), ("stage", .str "derived_columns"),
          ("kind", .str (reprStr e.kind)), ("reason", .str (reprStr e))]))
      | .ok q, .ok cols =>
        let colsJ : J := .arr (cols.map fun d =>
          Lean.Json.mkObj [("name", .str d.name), ("type", .str (typeName d.type))]).toArray
        let base := base ++ [("product", .str "accepted"), ("source", .str q.source),
          ("columns", colsJ)]
        match tables.find? (·.schema.table == q.source) with
        | none => pure (Lean.Json.mkObj (base ++ [("evaluation", .str "table not in the cases file")]))
        | some t =>
          match modelRows t with
          | none => pure (Lean.Json.mkObj (base ++ [("evaluation", .str "rows not in the value model")]))
          | some rows =>
            pure (Lean.Json.mkObj (base ++
              [("evaluation", evalQuery Registry.core q t.schema.modelSchema rows)]))

def expected (desc cases dir out : String) : IO UInt32 := do
  let ds ← loadDescriptors desc
  let (_, tables, cs) ← loadCases cases
  let rs ← cs.mapM (expectedCase ds tables dir)
  IO.FS.writeFile out ((Lean.Json.arr rs.toArray).pretty 200 ++ "\n")
  IO.println s!"cases: {rs.length}"
  pure 0

/-! ## Mode `dml` -/

def jsonTable (j : J) : Except String Table := do
  let rows ← j.getArr?
  rows.toList.mapM fun r => do
    let cells ← r.getArr?
    cells.toList.mapM fun x =>
      match cell x with
      | some v => pure v
      | none => .error "a cell that is not NULL, BOOL or an integer"

def nats (j : J) (k : String) : Except String (List Nat) := do
  (← arr j k).mapM fun x => x.getNat?

def dmlCase (c : J) : Except String J := do
  let id ← str c "id"
  let form ← str c "form"
  let src ← (c.getObjVal? "source") >>= jsonTable
  let tgt? ← match c.getObjVal? "target" with
    | .ok .null => pure none
    | .ok t => (jsonTable t).map some
    | .error _ => pure none
  let w ← (c.getObjVal? "width") >>= (·.getNat?)
  let outcome (o : Option Table) : J :=
    match o with
    | some t => Lean.Json.mkObj [("id", .str id), ("outcome", .str "success"), ("rows", tableJson t)]
    | none => Lean.Json.mkObj [("id", .str id), ("outcome", .str "failure")]
  let merge (cl : Sql.Dml.MergeClauses) : J :=
    match tgt? with
    | none => outcome none
    | some tgt => if cl.fails tgt src then outcome none else outcome (some (cl.rows tgt src))
  match form with
  | "create_or_replace" => pure (outcome (some src))
  | "insert_select" =>
    pure (match tgt? with
      | none => outcome none
      | some tgt => outcome (some (tgt ++ src.map (Sql.Dml.sourceColumns w))))
  | "merge_key" => pure (merge (Sql.Dml.keyMerge (← nats c "keys") w))
  | "merge_key_insert_only" =>
    pure (merge ⟨Sql.Dml.keyOn (← nats c "keys"), none, some (Sql.Dml.sourceColumns w)⟩)
  | "merge_insert_only" => pure (merge (Sql.Dml.insertOnly (Sql.Dml.sourceColumns w)))
  | other => .error s!"{id}: unknown form {other}"

def dml (cases out : String) : IO UInt32 := do
  let text ← IO.FS.readFile cases
  let j ← ofExcept cases (Lean.Json.parse text)
  let cs ← ofExcept cases (arr j "cases")
  let rs ← ofExcept cases (cs.mapM dmlCase)
  IO.FS.writeFile out ((Lean.Json.arr rs.toArray).pretty 200 ++ "\n")
  IO.println s!"cases: {rs.length}"
  pure 0

end E2Compare

def main (args : List String) : IO UInt32 :=
  match args with
  | ["requests", desc, cases, out] => E2Compare.requests desc cases out
  | ["expected", desc, cases, dir, out] => E2Compare.expected desc cases dir out
  | ["dml", cases, out] => E2Compare.dml cases out
  | _ => do
    IO.eprintln "usage: requests <desc> <cases.json> <out dir> | expected <desc> <cases.json> <answers dir> <out.json> | dml <cases.json> <out.json>"
    pure 2
