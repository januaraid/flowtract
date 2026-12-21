import Lean.Data.Json
import Flowtract.Pipeline
import Flowtract.GoogleSql.CoreFns

/-!
# Convert — Resolved AST (official proto, as JSON) into the formal model (research prototype)

Research code, not product code and not part of the formal specification.

Input: the canonical proto JSON of an `AnyResolvedStatementProto` of the official GoogleSQL
analyzer. Output: a `Flowtract.GoogleSql.Query` — the type of the formal specification itself, no
parallel model — or a rejection that names the node and the field.

## The rule this file is an experiment for

The converter is an **allow-list over node kinds and over every field of every node**.
A JSON object is only ever read through `object`, which hands out its members one by one
(`take`, `expect`, `ignore`) and **fails if a member is left over**. So a field that is
present in the analyzer's answer is either

* consumed into the term (`take`),
* checked to have the one value that the model means (`expect`: e.g. `isOrdered = false`),
* checked against information that was already consumed (the type and the label of a
  column reference must equal those of its definition), or
* named in an `ignore` call together with the reason why it cannot change the meaning,

and anything else — a node kind without a rule, a field without a rule — is a rejection.
Two statements whose analysis differs in a field the model does not express can therefore
not both be converted, unless that field is on the short `ignore` list.

Function calls are admitted in two steps: the analyzer's function and signature id must be
in `builtins` (the names and ids of exactly one analyzer version), and the resulting call
must have a usable entry in `Registry.core` (`Registry.entry`, the definition of the
specification). The finished query must lower (`lowerQ`).
-/

namespace Convert

open Lean (Json)
open Flowtract.GoogleSql

/-- Why a statement was not converted: the class of the reason, where, and what. -/
structure Reject where
  cls : String
  path : String
  detail : String
  deriving Inhabited

abbrev Conv := Except Reject

def reject {α : Type} (cls path detail : String) : Conv α := .error ⟨cls, path, detail⟩

/-! ## Reading JSON objects with every member accounted for -/

/-- The members of one JSON object that no rule has consumed yet. -/
structure Fields where
  path : String
  rest : List (String × Json)

abbrev Dec := StateT Fields Conv

def members (j : Json) : Option (List (String × Json)) :=
  match j with
  | .obj m => some (m.foldl (init := #[]) fun acc k v => acc.push (k, v)).toList
  | _ => none

def short (s : String) : String :=
  if s.length ≤ 120 then s else String.ofList (s.toList.take 120) ++ "…"

/-- Reads the object `j` with `body`. **Every member must have been consumed at the end.** -/
def object {α : Type} (path : String) (j : Json) (body : Dec α) : Conv α := do
  let some fs := members j | reject "shape" path "expected a JSON object"
  let (a, s) ← body.run ⟨path, fs⟩
  match s.rest with
  | [] => pure a
  | (k, v) :: _ =>
    reject "unconsumed-field" (path ++ "." ++ k)
      ("the field is present and the converter has no rule for it; value " ++ short v.compress)

def here : Dec String := do return (← get).path

def fail {α : Type} (cls key detail : String) : Dec α := do
  throw ⟨cls, (← here) ++ "." ++ key, detail⟩

/-- Consumes the member `k` if it is present. -/
def take? (k : String) : Dec (Option Json) := do
  let s ← get
  match s.rest.lookup k with
  | none => pure none
  | some v => set { s with rest := s.rest.filter (·.1 != k) }; pure (some v)

/-- Consumes the member `k`; it must be present. -/
def take (k : String) : Dec Json := do
  match ← take? k with
  | some v => pure v
  | none => fail "missing-field" k "a field the converter needs is absent"

/-- Consumes `k` and requires the one value the model means, **which must be the proto2
default of the field**: an absent field reads as its default and is accepted. (Each use
below was checked against the `.proto` files of the pinned analyzer; where the wanted value
is not the default, `require` is used.) -/
def expect (k : String) (v : Json) (why : String) : Dec Unit := do
  match ← take? k with
  | none => pure ()
  | some x =>
    if x == v then pure ()
    else
      let detail := short x.compress ++ " — only " ++ v.compress ++ " has a meaning in the model (" ++ why ++ ")"
      fail "unsupported-value" k detail

/-- Consumes `k`, which must be present and have the value `v` (for a wanted value that is
not the proto default of the field). -/
def require (k : String) (v : Json) (why : String) : Dec Unit := do
  let x ← take k
  if x != v then
    let detail := short x.compress ++ " — only " ++ v.compress ++ " has a meaning in the model (" ++ why ++ ")"
    fail "unsupported-value" k detail

/-- Consumes `k` without using it. The reason is part of the call: the list of these calls
is the complete list of what the converter knowingly drops. -/
def ignore (k : String) (_reason : String) : Dec Unit := do
  let _ ← take? k

def takeStr (k : String) : Dec String := do
  match ← take k with
  | .str s => pure s
  | _ => fail "shape" k "expected a string"

/-- A repeated field; without elements it is absent. -/
def takeArr (k : String) : Dec (List Json) := do
  match ← take? k with
  | none => pure []
  | some (.arr xs) => pure xs.toList
  | some _ => fail "shape" k "expected an array"

/-- A natural number: 64-bit integers arrive as decimal strings, 32-bit ones as numbers. -/
def natOf (path : String) (j : Json) : Conv Nat :=
  match j with
  | .str s =>
    match s.toNat? with
    | some n => if toString n == s then pure n else reject "shape" path "not a canonical number"
    | none => reject "shape" path "expected a natural number"
  | other =>
    match other.getNat? with
    | .ok n => pure n
    | .error _ => reject "shape" path "expected a natural number"

def takeNat (k : String) : Dec Nat := do
  let p ← here
  natOf (p ++ "." ++ k) (← take k)

/-- A `oneof` wrapper (`AnyResolved…Proto`): an object with exactly one member. -/
def variant (path : String) (j : Json) : Conv (String × Json) :=
  match members j with
  | some [(k, v)] => pure (k, v)
  | _ => reject "shape" path "expected an object with exactly one member (a oneof wrapper)"

def emptyObj : Json := Json.mkObj []

/-! ## Types and columns -/

/-- A type of the analyzer: one the model has, or another one. Another type is kept as the
analyzer wrote it (its whole JSON), so that nothing of it is dropped: it is never converted,
only compared and reported. -/
inductive Ty where
  | model (t : SqlType)
  | other (kind : String) (raw : String)
  deriving BEq

def tyOf (path : String) (j : Json) : Conv Ty :=
  match members j with
  | some [("typeKind", .str "TYPE_BOOL")] => pure (.model .bool)
  | some [("typeKind", .str "TYPE_INT64")] => pure (.model .int64)
  | some fs =>
    match fs.lookup "typeKind" with
    | some (.str k) => pure (.other k j.compress)
    | _ => reject "shape" path "a type without typeKind"
  | none => reject "shape" path "a type that is not an object"

def modelTy (path : String) (j : Json) : Conv SqlType := do
  match ← tyOf path j with
  | .model t => pure t
  | .other k _ =>
    reject "unsupported-type" path (k ++ " is not a type of the formal model (BOOL and INT64 only)")

/-- `ResolvedColumnProto`: identity (`columnId`) and labels. -/
structure RCol where
  id : Nat
  table : String
  name : String
  ty : Ty
  deriving BEq

def rcol (path : String) (j : Json) : Conv RCol :=
  object path j do
    let id ← takeNat "columnId"
    let table ← takeStr "tableName"
    let name ← takeStr "name"
    let ty ← tyOf (path ++ ".type") (← take "type")
    pure ⟨id, table, name, ty⟩

/-- The columns of the scanned table: each with its position in the table. -/
abbrev TableCols := List (RCol × Nat)

/-- A column reference must be a column of the scanned table and repeat its definition
exactly (labels and type are redundant with the definition: checked, not trusted). -/
def lookupCol (cols : TableCols) (path : String) (c : RCol) : Conv Nat :=
  match cols.find? (·.1.id == c.id) with
  | none =>
    reject "unsupported-shape" path
      ("column id " ++ toString c.id ++ " (" ++ c.name ++ ") is not a column of the scanned table")
  | some (d, i) =>
    if d == c then pure i
    else reject "inconsistent-input" path
      ("column id " ++ toString c.id ++ " differs from its definition in label or type")

/-! ## Expressions -/

/-- The analyzer's built-in functions the converter knows, with the signature id
(`FunctionSignatureId` of `builtin_function.proto`) and the function of the registry.
Valid for exactly the analyzer version pinned in `Main` (names and ids are not stable). -/
def builtins : List (String × Nat × FnId) :=
  [("GoogleSQL:$add", 4, "$add"), ("GoogleSQL:$and", 5, "$and"), ("GoogleSQL:$equal", 42, "$equal"),
   ("GoogleSQL:$less", 105, "$less"), ("GoogleSQL:$is_null", 101, "$is_null"),
   ("GoogleSQL:$not", 45, "$not"), ("GoogleSQL:$or", 46, "$or"), ("GoogleSQL:abs", 1301, "ABS")]

/-- `ResolvedExprProto`: the static type of the node. -/
def exprParent (path : String) (j : Json) : Conv SqlType :=
  object path j do
    let t ← modelTy (path ++ ".type") (← take "type")
    expect "typeAnnotationMap" emptyObj "no collation or other type annotation"
    pure t

/-- One `FunctionArgumentTypeProto` of a concrete signature: its type, repeated as often as
the call uses it. -/
def sigArg (path : String) (j : Json) (isReturn : Bool) : Conv (List SqlType) :=
  object path j do
    let kind ← takeStr "kind"
    if kind != "ARG_KIND_EXPR_FIXED" then
      fail "unsupported-value" "kind" (kind ++ " — only an argument of a fixed type has a rule")
    let t ← modelTy (path ++ ".type") (← take "type")
    let n ← takeNat "numOccurrences"
    let card ← object (path ++ ".options") (← take "options") do
      require "extraRelationInputColumnsAllowed" (.bool true)
        "what the analyzer sets for every argument; it concerns relation arguments only"
      takeStr "cardinality"
    let ok := match card with
      | "REQUIRED" => n == 1
      | "REPEATED" => !isReturn
      | "OPTIONAL" => !isReturn && n ≤ 1
      | _ => false
    if !ok then
      fail "unsupported-value" "options.cardinality" (card ++ " with numOccurrences " ++ toString n)
    pure (List.replicate n t)

def showTy : SqlType → String
  | .bool => "BOOL"
  | .int64 => "INT64"

def showSig (s : Signature) : String :=
  "(" ++ ", ".intercalate (s.params.map showTy) ++ ") -> " ++ showTy s.ret

/-- `FunctionSignatureProto` of a resolved call: the concrete signature and its id. -/
def signature (path : String) (j : Json) : Conv (Signature × Nat) :=
  object path j do
    let args ← takeArr "argument"
    let mut params : List SqlType := []
    let mut i := 0
    for a in args do
      params := params ++ (← sigArg (path ++ ".argument[" ++ toString i ++ "]") a false)
      i := i + 1
    let ret ← sigArg (path ++ ".returnType") (← take "returnType") true
    let id ← takeNat "contextId"
    object (path ++ ".options") (← take "options") do
      expect "isDeprecated" (.bool false) "not a deprecated signature"
      ignore "usesOperationCollation"
        "collation exists for STRING operands only; every argument type was checked to be BOOL or INT64"
    match ret with
    | [r] => pure (⟨params, r⟩, id)
    | _ => reject "shape" path "a signature without exactly one return type"

/-- `ValueWithTypeProto` of a literal: NULL, a BOOL or an INT64 in range. -/
def literal (path : String) (j : Json) : Conv (SqlType × Value) :=
  object path j do
    let t ← modelTy (path ++ ".type") (← take "type")
    let v ← take "value"
    match t, members v with
    | _, some [] => pure (t, none)
    | .bool, some [("boolValue", .bool b)] => pure (t, Value.bool b)
    | .int64, some [("int64Value", .str s)] =>
      match s.toInt? with
      | some i =>
        if toString i == s && decide (InInt64 i) then pure (t, Value.int i)
        else fail "shape" "value" "not a canonical INT64"
      | none => fail "shape" "value" "not an integer"
    | _, _ => fail "unsupported-value" "value" (short v.compress ++ " is not a value of the declared type")

mutual
/-- An expression and its static type. Any node kind without a rule is rejected by name. -/
partial def expr (cols : TableCols) (path : String) (j : Json) : Conv (Expr × SqlType) := do
  let (kind, v) ← variant path j
  let p := path ++ "." ++ kind
  match kind with
  | "resolvedColumnRefNode" =>
    object p v do
      let t ← exprParent (p ++ ".parent") (← take "parent")
      let c ← rcol (p ++ ".column") (← take "column")
      expect "isCorrelated" (.bool false) "no correlated reference"
      let i ← lookupCol cols (p ++ ".column") c
      if c.ty != .model t then fail "inconsistent-input" "parent.type" "differs from the type of the column"
      pure (.col i, t)
  | "resolvedLiteralNode" =>
    object p v do
      let t ← exprParent (p ++ ".parent") (← take "parent")
      let (vt, val) ← literal (p ++ ".value") (← take "value")
      expect "hasExplicitType" (.bool false)
        "a literal with an explicit type (for example a folded CAST) has no rule; see README"
      expect "floatLiteralId" (.str "0") "not a floating point literal"
      expect "preserveInLiteralRemover" (.bool false) "the default"
      if vt != t then fail "inconsistent-input" "value.type" "differs from the type of the node"
      pure (.lit t val, t)
  | "resolvedFunctionCallBaseNode" =>
    let (kind2, v2) ← variant p v
    let p2 := p ++ "." ++ kind2
    if kind2 != "resolvedFunctionCallNode" then
      reject "unsupported-node" p2 "only scalar function calls have a rule (no aggregate, no analytic call)"
    object p2 v2 do
      expect "functionCallInfo" emptyObj "no additional call information"
      call cols (p2 ++ ".parent") (← take "parent")
  | _ => reject "unsupported-node" p "this kind of expression has no rule in the converter"

/-- `ResolvedFunctionCallBaseProto`. -/
partial def call (cols : TableCols) (path : String) (j : Json) : Conv (Expr × SqlType) :=
  object path j do
    let t ← exprParent (path ++ ".parent") (← take "parent")
    let name ← object (path ++ ".function") (← take "function") do takeStr "name"
    let (sig, sigId) ← signature (path ++ ".signature") (← take "signature")
    let safe ← match ← takeStr "errorMode" with
      | "DEFAULT_ERROR_MODE" => pure false
      | "SAFE_ERROR_MODE" => pure true
      | other => fail "unsupported-value" "errorMode" other
    let some (_, _, fnId) := builtins.find? (fun b => b.1 == name && b.2.1 == sigId)
      | fail "unsupported-function" "function"
          (name ++ " with signature id " ++ toString sigId ++ " " ++ showSig sig ++
            " is not in the converter's list of built-in functions")
    let f : FnRef := ⟨fnId, safe⟩
    if (Registry.core.entry f sig).isNone then
      fail "no-registry-entry" "signature"
        ((if safe then "SAFE." else "") ++ fnId ++ " " ++ showSig sig ++
          " has no usable entry in Registry.core")
    let args ← takeArr "argumentList"
    let mut es : List Expr := []
    let mut ts : List SqlType := []
    let mut i := 0
    for a in args do
      let (e, ta) ← expr cols (path ++ ".argumentList[" ++ toString i ++ "]") a
      es := es ++ [e]; ts := ts ++ [ta]; i := i + 1
    if ts != sig.params then fail "inconsistent-input" "argumentList" "argument types differ from the signature"
    if t != sig.ret then fail "inconsistent-input" "parent.type" "differs from the return type of the signature"
    pure (.call f sig es, t)
end

/-! ## Scans and the statement -/

/-- `ResolvedScanProto`: the columns the scan produces. -/
def scanParent (path : String) (j : Json) : Conv (List RCol) :=
  object path j do
    let cs ← takeArr "columnList"
    expect "isOrdered" (.bool false) "no order-dependent result"
    expect "nodeSource" (.str "") "a scan written in the statement, not produced by a rewrite"
    let mut out : List RCol := []
    let mut i := 0
    for c in cs do
      out := out ++ [← rcol (path ++ ".columnList[" ++ toString i ++ "]") c]
      i := i + 1
    pure out

/-- What a table scan gives: the table and its columns with their positions. -/
structure Source where
  table : String
  cols : TableCols

def tableScan (path : String) (j : Json) : Conv Source :=
  object path j do
    let cs ← scanParent (path ++ ".parent") (← take "parent")
    let table ← object (path ++ ".table") (← take "table") do
      let name ← takeStr "name"
      let full ← takeStr "fullName"
      expect "serializationId" (.str "0") "the catalog handed to the analyzer assigns no id"
      if full != name then fail "inconsistent-input" "fullName" "differs from name"
      pure name
    let idxJ ← takeArr "columnIndexList"
    let mut idx : List Nat := []
    for x in idxJ do
      idx := idx ++ [← natOf (path ++ ".columnIndexList") x]
    ignore "alias" "a name used by name resolution only; every reference is resolved to a column id"
    expect "readAsRowType" (.bool false) "columns are read, not a row value"
    if idx.length != cs.length then fail "inconsistent-input" "columnIndexList" "length differs from columnList"
    if cs.any (·.table != table) then fail "inconsistent-input" "parent.columnList" "a column of another table"
    pure ⟨table, cs.zip idx⟩

/-- The input of the projection: a table scan, or a filter over a table scan. -/
def filtered (path : String) (j : Json) : Conv (Source × Option Expr) := do
  let (kind, v) ← variant path j
  let p := path ++ "." ++ kind
  match kind with
  | "resolvedTableScanNode" => pure (← tableScan p v, none)
  | "resolvedFilterScanNode" =>
    object p v do
      let cs ← scanParent (p ++ ".parent") (← take "parent")
      let (kind2, v2) ← variant (p ++ ".inputScan") (← take "inputScan")
      if kind2 != "resolvedTableScanNode" then
        fail "unsupported-node" ("inputScan." ++ kind2) "a filter has a rule only directly over a table scan"
      let src ← tableScan (p ++ ".inputScan." ++ kind2) v2
      if cs != src.cols.map (·.1) then
        fail "inconsistent-input" "parent.columnList" "the filter does not pass the columns of its input unchanged"
      let (e, t) ← expr src.cols (p ++ ".filterExpr") (← take "filterExpr")
      if t != .bool then fail "inconsistent-input" "filterExpr" "the condition is not BOOL"
      pure (src, some e)
  | _ => reject "unsupported-node" p "this kind of scan has no rule in the converter"

/-- The result of a conversion. Besides the query: what the query term itself has no place
for and a later stage needs — the columns of the source table as the analyzer was given
them, and the names and types of the output columns. -/
structure Converted where
  query : Query
  source : Source
  outputs : List (String × SqlType)

/-- One computed column of a projection. -/
def computedColumn (cols : TableCols) (path : String) (j : Json) : Conv (RCol × Expr × SqlType) :=
  object path j do
    let col ← rcol (path ++ ".column") (← take "column")
    let (e, t) ← expr cols (path ++ ".expr") (← take "expr")
    if col.ty != .model t then fail "inconsistent-input" "column.type" "differs from the type of the expression"
    pure (col, e, t)

/-- `ResolvedProjectScanProto` over a table scan or a filter. -/
def projection (path : String) (j : Json) :
    Conv (Source × Option Expr × List (RCol × Expr × SqlType) × List RCol) :=
  object path j do
    let projCols ← scanParent (path ++ ".parent") (← take "parent")
    let (src, filter) ← filtered (path ++ ".inputScan") (← take "inputScan")
    let mut computed : List (RCol × Expr × SqlType) := []
    let mut i := 0
    for c in ← takeArr "exprList" do
      computed := computed ++ [← computedColumn src.cols (path ++ ".exprList[" ++ toString i ++ "]") c]
      i := i + 1
    pure (src, filter, computed, projCols)

/-- `SELECT … FROM one table [WHERE …]`, nothing else. -/
def statement (j : Json) : Conv Converted := do
  let (kind, v) ← variant "$" j
  if kind != "resolvedQueryStmtNode" then
    reject "unsupported-node" kind "this kind of statement has no rule in the converter"
  object kind v do
    expect "isValueTable" (.bool false) "the result is a table with columns"
    let outsJ ← takeArr "outputColumnList"
    let (pk, pv) ← variant (kind ++ ".query") (← take "query")
    let p := kind ++ ".query." ++ pk
    if pk != "resolvedProjectScanNode" then
      fail "unsupported-node" ("query." ++ pk) "the query must be a projection over a table scan or a filter"
    let (src, filter, computed, projCols) ← projection p pv
    -- Each output column: a computed column of the projection or a column of the table.
    let mut select : List Expr := []
    let mut outputs : List (String × SqlType) := []
    let mut outIds : List Nat := []
    let mut i := 0
    for o in outsJ do
      let key := "outputColumnList[" ++ toString i ++ "]"
      let op := kind ++ "." ++ key
      let (name, col) ← object op o do
        pure (← takeStr "name", ← rcol (op ++ ".column") (← take "column"))
      if !projCols.contains col then
        fail "unsupported-shape" key "not a column of the projection"
      let (e, t) ← match computed.find? (·.1.id == col.id) with
        | some (def_, e, t) =>
          if def_ != col then fail "inconsistent-input" key "differs from the computed column"
          if def_.name != name then
            fail "unsupported-shape" key "the label of the computed column differs from the output name"
          pure (e, t)
        | none =>
          let idx ← lookupCol src.cols op col
          match col.ty with
          | .model t => pure (Expr.col idx, t)
          | .other k _ =>
            fail "unsupported-type" (key ++ ".column.type")
              (k ++ " is not a type of the formal model (BOOL and INT64 only)")
      select := select ++ [e]; outputs := outputs ++ [(name, t)]; outIds := outIds ++ [col.id]
      i := i + 1
    -- Nothing is computed that the result does not show (it could still fail at run time).
    if (computed.any fun c => !outIds.contains c.1.id) || (projCols.any fun c => !outIds.contains c.id) then
      fail "unsupported-shape" "query" "the projection has a column that is not an output column"
    let q : Query :=
      { source := src.table, select := select
        -- The model's query always has a condition; a statement without WHERE keeps every row.
        filter := filter.getD (.lit .bool (Value.bool true)) }
    if (lowerQ Registry.core q).isNone then
      fail "model-gate" "query" "lowerQ Registry.core rejects the converted query"
    pure ⟨q, src, outputs⟩

/-! ## Canonical rendering: Lean syntax that elaborates against `Flowtract.GoogleSql` -/

def renderTy : SqlType → String
  | .bool => ".bool"
  | .int64 => ".int64"

def renderValue : Value → String
  | none => "none"
  | some (.bool b) => "(some (.bool " ++ toString b ++ "))"
  | some (.int i) => "(some (.int (" ++ toString i ++ ")))"

mutual
partial def renderExpr : Expr → String
  | .col i => "(.col " ++ toString i ++ ")"
  | .lit t v => "(.lit " ++ renderTy t ++ " " ++ renderValue v ++ ")"
  | .call f sig args =>
    "(.call ⟨" ++ f.id.quote ++ ", " ++ toString f.safe ++ "⟩ ⟨[" ++
      ", ".intercalate (sig.params.map renderTy) ++ "], " ++ renderTy sig.ret ++ "⟩ " ++
      renderExprs args ++ ")"
partial def renderExprs (es : List Expr) : String :=
  "[" ++ ", ".intercalate (es.map renderExpr) ++ "]"
end

def renderQuery (q : Query) : String :=
  "{ source := " ++ q.source.quote ++ ", select := " ++ renderExprs q.select ++
    ", filter := " ++ renderExpr q.filter ++ ", orderBy := [], limit := none }"

/-- The schema of the source table in the model, if every column has a model type and the
positions are 0, 1, 2, … (otherwise: which column stands in the way). -/
def Source.schema (s : Source) : Except String Schema := do
  let mut out : Schema := []
  let mut i := 0
  for (c, idx) in s.cols do
    if idx != i then throw ("column positions are not 0, 1, 2, … at " ++ c.name)
    match c.ty with
    | .model t => out := out ++ [t]
    | .other k _ =>
      throw ("column " ++ toString idx ++ " (" ++ c.name ++ ") has type " ++ k ++
        ", which SqlType does not have (a row of this table cannot be written as a model Row)")
    i := i + 1
  pure out

end Convert
