import Flowtract.Resolved.Convert
import Flowtract.Resolved.Builtins
import Flowtract.Proto.Decode

/-!
# Flowtract.Resolved.Read — from the analyzer's answer to the typed model

`read` turns the decoded answer of the analyzer (`googlesql.local_service.AnalyzeResponse`,
a `Flowtract.Proto.Msg`: the fields **present on the wire**, by name) into the typed model
`Flowtract.Resolved.QueryStmt`. It is an allow-list: per message type a table says what is
done with each field, and **a field that is present and is not in the table is a
refusal** that names the message type and the field. Nothing is read from a default: a
field is consumed only if it is on the wire.

**`read` relies on the decoder.** A field that is not repeated is taken from the decoded
message as it is; that the wire did not carry it twice is checked by `Proto.decode`,
which refuses a second occurrence of a non-repeated field. `read` does not check it
again: a `Msg` built by hand with two values for such a field is read by its first
value.

Dispositions: **C** consumed (it determines the result); **E** expected — must be absent
or have exactly the stated value, anything else is refused; **I** ignored, with the
reason.

| Message | Fields |
|---|---|
| `AnalyzeResponse` | `resolved_statement` C. Every other field (`resolved_expression`, `resume_byte_position`) is refused. |
| `AnyResolvedStatementProto` | `resolved_query_stmt_node` C. Every other statement kind is refused. |
| `ResolvedQueryStmtProto` | `output_column_list` C (at least one column; an empty list is an inconsistency); `query` C; `is_value_table` E `false`; `parent` (hints, parse location) E absent. |
| `ResolvedOutputColumnProto` | `name` C; `column` C; `parent` E absent. |
| `ResolvedColumnProto` | `column_id` C; `name` C; `type` C; `table_name` C — compared wherever the same column occurs again (see "One column, one description"); `annotation_map` (collation and other annotations) E absent. |
| `TypeProto` | `type_kind` C. For `TYPE_BOOL` and `TYPE_INT64` no other field may be present. For every other kind the type has no value semantics: only the name of the kind is kept, and the parts of the type (`array_type`, `struct_type`, …) are I — a column or expression of such a type is never given a value here (reading or outputting it is refused), so its parts decide nothing. |
| `AnyResolvedScanProto` | `resolved_table_scan_node`, `resolved_filter_scan_node`, `resolved_project_scan_node` C. Every other scan kind is refused. |
| `ResolvedScanProto` (the `parent` of each scan) | `column_list` C; `is_ordered` E `false`; `node_source` E `""`; `hint_list` E absent; `parent` E absent. |
| `ResolvedTableScanProto` | `parent` C; `table` C; `column_index_list` C (as many as `column_list`); `alias` I — the names of a statement are resolved to column ids, an alias has no content left; `read_as_row_type` E `false`; `name_string` E `""`; `for_system_time_expr`, `lock_mode`, `table_column_list` E absent. |
| `TableRefProto` | `name` C; `full_name` E equal to `name`; `serialization_id` E `0` (the requests set none). |
| `ResolvedFilterScanProto` | `parent` C — its `column_list` must be exactly the column list of its input (same ids, table names, names, types, order), else refused; `input_scan` C; `filter_expr` C (its type must be BOOL). |
| `ResolvedProjectScanProto` | `parent` C — every column of `column_list` must be the column of a computed column of `expr_list`, or a column of the input (same id, table name, name, type); `expr_list` C; `input_scan` C. |
| `ResolvedComputedColumnProto` | `column` C; `expr` C (its type must be the column's); `parent` E absent. |
| `AnyResolvedExprProto` | `resolved_literal_node`, `resolved_column_ref_node`, `resolved_function_call_base_node` C. Every other expression kind is refused. |
| `ResolvedExprProto` (the `parent` of each expression) | `type` C (must be BOOL or INT64); `type_annotation_map` E absent or a message without fields; `parent` E absent. |
| `ResolvedColumnRefProto` | `parent` C; `column` C (must be a column of the scan the expression is evaluated on, with the same id, table name, name and type; a column of a type without value semantics: refused, naming table, column and type; otherwise its type must be the expression's); `is_correlated` E `false`. |
| `ResolvedLiteralProto` | `parent` C; `value` C; `has_explicit_type` E `false`; `float_literal_id` E `0`; `preserve_in_literal_remover` E `false`. |
| `ValueWithTypeProto` | `type` C (must be the expression's type); `value` C; `annotation_map` E absent. |
| `ValueProto` | no field: NULL. `int64_value` C for INT64 (must be in the INT64 range), `bool_value` C for BOOL. Every other field is refused; a value of another kind than the type is an inconsistency. |
| `AnyResolvedFunctionCallBaseProto` | `resolved_function_call_node` C. Aggregate and analytic calls are refused. |
| `ResolvedFunctionCallProto` | `parent` C; `function_call_info` E absent or a message without fields. |
| `ResolvedFunctionCallBaseProto` | `parent` C; `function` C; `signature` C; `argument_list` C; `error_mode` C (`DEFAULT_ERROR_MODE`: an ordinary call; `SAFE_ERROR_MODE`: a `SAFE.` call); `generic_argument_list`, `hint_list`, `collation_list` E absent. |
| `FunctionRefProto` | `name` C. |
| `FunctionSignatureProto` | `argument` C; `return_type` C; `context_id` C; `options` C. |
| `FunctionSignatureOptionsProto` | `is_deprecated` E `false`; `uses_operation_collation` I — it says that the function would take a collation from its arguments; every argument here is an expression of type BOOL or INT64 without annotation (`type_annotation_map` and `collation_list` above), so no collation exists. Every other option is refused. |
| `FunctionArgumentTypeProto` | `kind` E `ARG_KIND_EXPR_FIXED`; `type` C (BOOL or INT64); `num_occurrences` C; `options` C. |
| `FunctionArgumentTypeOptionsProto` | `cardinality` C; `extra_relation_input_columns_allowed` E `true` (the value every scalar argument carries; it concerns table-valued arguments). Every other option is refused. |

## One column, one description

A `ResolvedColumnProto` repeats, at every place where a column occurs, its id, its name,
the name of its table and its type. The typed model keeps the id only at a reference, so
**every occurrence must say exactly what the defining occurrence of that id says** — the
entry of the column in the column list of the table scan, or the `column` of the computed
column — in all four parts; otherwise the answer contradicts itself and is refused as an
inconsistent tree (a failure of the tool). Checked occurrences:

* a column reference in an expression (`ResolvedColumnRefProto.column`): must be a column
  of the scan the expression is evaluated on — the input scan of the filter or of the
  projection;
* the `column_list` of a filter scan: exactly the columns of its input;
* a column of the `column_list` of a project scan: the `column` of one of its computed
  columns, or a column of its input;
* the `column` of an output column: a column of the query's scan.

A reference whose `column_id` was changed to the id of another column while its name
still names the first one is therefore refused, and so is a reference to an id that no
column of the input has. Two different columns with the same id in one list are refused
by the conversion (`Resolved.convert`, uniqueness of ids). The `name` of a
`ResolvedOutputColumnProto` is the name the statement gives the output (an alias); it is
not the name of the column and is not compared with it.

## Literals and NULL

The value of a literal is a `ValueProto` inside a `ValueWithTypeProto`. In the descriptor
set of the pinned module every field of `ValueProto` is a member of its one `oneof`, and
the message has no separate marker for NULL: **a `ValueProto` that is present and has no
member set is the NULL of the stated type** — this is how the analyzer writes a typed NULL
literal. (The comment of the official `value.proto` says the same; it was not re-read for
this file, the descriptor set carries no comments.) A `ValueWithTypeProto` whose `value`
field is **absent** is a different thing — the proto has no value at all — and is refused
as an inconsistent tree ("value is missing").

## The function of a call

The pair of `function.name` and `signature.context_id` must be in the table of built-in
functions (`Flowtract.Resolved.builtin?`). The signature of the call is taken from the
analyzer's signature: every argument contributes `num_occurrences` times its type (a
`REQUIRED` argument exactly once, an `OPTIONAL` one at most once, a `REPEATED` one any
number of times), the result type is `return_type` (required, once). That list must be the
types of the actual arguments, and the result type the type of the call; anything else is
an inconsistency of the tree. Finally the function registry must give this function a
usable meaning for exactly this signature (`Registry.core.entry`); otherwise the call is
refused. So `a AND b AND c`, which the analyzer resolves to one call with three
arguments, is refused: the registry defines the binary connective only.

## Refusals

* **outside the supported range** (`RefusalKind.unsupported`): a field outside the tables, an
  expected field with another value, an unknown statement, scan or expression kind, a
  type without value semantics where a value is needed, a function or signature without
  a registry entry.
* **inconsistent tree** (`RefusalKind.toolFailure`): a required field is missing, a value
  is of another kind than the field's, types that must agree disagree, a list has the
  wrong length, the nesting exceeds the bound. The analyzer's answer contradicts itself
  or the descriptors; this is a failure of the tool, not a property of the SQL.

What is **not** done here, because the conversion does it (`Flowtract.Resolved.convert`):
the comparison of the columns of a table scan with the declared schema (position, name,
type — for a column without value semantics the name of its type kind), the uniqueness of column ids, and the restriction to the accepted shape of scans.

**Not proved.** `read` is a parser of the analyzer's answer; that the typed model it
returns is what the answer means is not a theorem. It is exercised on answers of the
pinned analyzer build. That the E values are the ones without effect on the meaning, and
that the I fields have none, is part of the trusted statement that `Resolved.sem` is the
meaning of GoogleSQL (`Flowtract.TrustBoundary`).
-/

namespace Flowtract.Resolved

open Flowtract.Proto (Msg Val)
open Flowtract.Sql (SqlType Value FnRef Signature Registry)

/-- 意味: 解析器の答えを読めない理由。対応範囲の外（表に無い項目、期待と違う値、知らない種類の
ノード、値の意味論が扱わない型、レジストリに無い関数）か、木そのものの不整合。 -/
inductive ReadRefusal where
  /-- A field that is present and is not in the table of its message type. -/
  | field (message field : String)
  /-- An expected field with another value than the stated one. -/
  | value (message field found expected : String)
  /-- A statement, scan or expression kind without a rule. -/
  | node (message arm : String)
  /-- An expression of a type without value semantics. -/
  | exprType (kind : String)
  /-- A column of a type without value semantics is read. -/
  | noValueRead (table column kind : String)
  /-- A function, or a signature of it, without a usable registry entry. -/
  | function (name : String) (contextId : Int) (signature : String)
  /-- The tree contradicts itself or the descriptors. -/
  | inconsistent (message detail : String)
  deriving DecidableEq, Repr

/-- 意味: 理由の分類。対応範囲の外か、道具の側の失敗（木の不整合）か。 -/
def ReadRefusal.kind : ReadRefusal → RefusalKind
  | .inconsistent _ _ => .toolFailure
  | _ => .unsupported

/-- 意味: 読めない理由を述べた文。メッセージの型と項目の名前を含む。 -/
def ReadRefusal.describe : ReadRefusal → String
  | .field m f =>
    "the analyzer's answer has the field " ++ f ++ " in " ++ m ++ ", for which no rule exists"
  | .value m f found expected =>
    "the analyzer's answer has " ++ f ++ " = " ++ found ++ " in " ++ m ++
      "; only " ++ expected ++ " has a rule"
  | .node m arm => "the analyzer's answer has a node of kind " ++ arm ++ " (" ++ m ++
      "), for which no rule exists"
  | .exprType k => "an expression of type " ++ k ++ ", which has no value semantics"
  | .noValueRead t c k =>
    "column " ++ c ++ " of table " ++ t ++ " has type " ++ k ++
      ", which has no value semantics, and the statement reads it"
  | .function n id sig =>
    "function " ++ n ++ " (signature number " ++ toString id ++ ") with signature " ++ sig ++
      " has no entry in the function registry"
  | .inconsistent m d => "the analyzer's answer is inconsistent: " ++ m ++ ": " ++ d

abbrev R := Except ReadRefusal

/-! ## Access to the fields of a message -/

/-- A short text for a value, for refusal messages. -/
def showVal : Val → String
  | .int i => toString i
  | .nat n => toString n
  | .bool b => if b then "true" else "false"
  | .enum e => e
  | .str s => "\"" ++ s ++ "\""
  | .bytes _ => "(bytes)"
  | .float _ => "(float)"
  | .double _ => "(double)"
  | .msg m => "(" ++ m.type ++ ")"

/-- Every field of the message is one of `allowed`. -/
def only (m : Msg) (allowed : List String) : R Unit :=
  match m.fields.find? fun f => !allowed.contains f.1 with
  | some f => .error (.field m.type f.1)
  | none => .ok ()

/-- The value of a field that is not repeated, if present. -/
def opt (m : Msg) (f : String) : R (Option Val) :=
  match m.get? f with
  | none => .ok none
  | some [v] => .ok (some v)
  | some _ => .error (.inconsistent m.type (f ++ " does not have exactly one value"))

/-- The value of a field that must be present. -/
def req (m : Msg) (f : String) : R Val :=
  match opt m f with
  | .ok (some v) => .ok v
  | .ok none => .error (.inconsistent m.type (f ++ " is missing"))
  | .error e => .error e

/-- The values of a repeated field (none if absent). -/
def many (m : Msg) (f : String) : List Val := (m.get? f).getD []

def reqMsg (m : Msg) (f : String) : R Msg :=
  match req m f with
  | .ok (.msg x) => .ok x
  | .ok _ => .error (.inconsistent m.type (f ++ " is not a message"))
  | .error e => .error e

def reqStr (m : Msg) (f : String) : R String :=
  match req m f with
  | .ok (.str x) => .ok x
  | .ok _ => .error (.inconsistent m.type (f ++ " is not a text"))
  | .error e => .error e

def reqInt (m : Msg) (f : String) : R Int :=
  match req m f with
  | .ok (.int x) => .ok x
  | .ok _ => .error (.inconsistent m.type (f ++ " is not a signed integer"))
  | .error e => .error e

def reqEnum (m : Msg) (f : String) : R String :=
  match req m f with
  | .ok (.enum x) => .ok x
  | .ok _ => .error (.inconsistent m.type (f ++ " is not an enum value"))
  | .error e => .error e

def manyMsg (m : Msg) (f : String) : R (List Msg) :=
  (many m f).mapM fun v =>
    match v with
    | .msg x => .ok x
    | _ => .error (.inconsistent m.type (f ++ " is not a message"))

/-- An expected field: absent, or exactly `v`. -/
def expect (m : Msg) (f : String) (v : Val) : R Unit :=
  match opt m f with
  | .ok none => .ok ()
  | .ok (some x) => if x == v then .ok () else .error (.value m.type f (showVal x) (showVal v))
  | .error e => .error e

/-- An expected field: absent, or a message without any field. -/
def expectEmpty (m : Msg) (f : String) : R Unit :=
  match opt m f with
  | .ok none => .ok ()
  | .ok (some (.msg x)) =>
    match x.fields with
    | [] => .ok ()
    | g :: _ => .error (.field x.type g.1)
  | .ok (some _) => .error (.inconsistent m.type (f ++ " is not a message"))
  | .error e => .error e

/-- The one member of a message that is a choice of node kinds. -/
def arm (m : Msg) : R (String × Msg) :=
  match m.fields with
  | [(name, [.msg x])] => .ok (name, x)
  | _ => .error (.inconsistent m.type "not exactly one node")

/-! ## Types and columns -/

/-- The name of a type kind without its prefix (`TYPE_TIMESTAMP` is `TIMESTAMP`). -/
def kindName (k : String) : String :=
  if "TYPE_".toList.isPrefixOf k.toList then String.ofList (k.toList.drop 5) else k

/-- 意味: 解析器の型（`TypeProto`）を読む。BOOL と INT64 は値の意味論が扱う型、それ以外は扱わない型
（種類の名前つき）。 -/
def readTy (m : Msg) : R Ty := do
  let k ← reqEnum m "type_kind"
  if k = "TYPE_BOOL" then
    only m ["type_kind"]
    pure (.known .bool)
  else if k = "TYPE_INT64" then
    only m ["type_kind"]
    pure (.known .int64)
  else pure (.noValue (kindName k))

/-- A type that must have value semantics. -/
def readSqlType (m : Msg) : R SqlType := do
  match ← readTy m with
  | .known t => pure t
  | .noValue k => .error (.exprType k)

/-- A column as the analyzer states it: id, table name (for messages only), name, type. -/
structure Col where
  id : ColId
  table : String
  name : String
  type : Ty
  deriving DecidableEq

/-- The refusal of an occurrence of a column that is not one of the columns in scope with
exactly that id, table name, name and type. -/
def strayRef (message : String) (c : Col) : ReadRefusal :=
  .inconsistent message
    ("column " ++ c.name ++ " (id " ++ toString c.id ++
      ") is not a column of the input with this id, table name, name and type")

/-- 意味: 列（`ResolvedColumnProto`）を読む。識別番号、名前、型。 -/
def readCol (m : Msg) : R Col := do
  only m ["column_id", "table_name", "name", "type"]
  let id ← reqInt m "column_id"
  if id < 0 then .error (.inconsistent m.type "column_id is negative")
  else
    let name ← reqStr m "name"
    let type ← readTy (← reqMsg m "type")
    let table := match m.get? "table_name" with
      | some [.str t] => t
      | _ => ""
    pure ⟨id.toNat, table, name, type⟩

/-! ## Expressions -/

/-- The type of an expression, from its `ResolvedExprProto`. -/
def readExprType (m : Msg) : R SqlType := do
  only m ["type", "type_annotation_map"]
  expectEmpty m "type_annotation_map"
  readSqlType (← reqMsg m "type")

/-- The value of a literal of type `t`. -/
def readValue (t : SqlType) (m : Msg) : R Value := do
  only m ["type", "value"]
  let t' ← readSqlType (← reqMsg m "type")
  if t' ≠ t then .error (.inconsistent m.type "the type of the value is not the type of the literal")
  else
    let v ← reqMsg m "value"
    match v.fields, t with
    | [], _ => pure Value.null
    | [("int64_value", [.int i])], .int64 =>
      if Sql.InInt64 i then pure (Value.int i)
      else .error (.inconsistent v.type "int64_value outside the INT64 range")
    | [("bool_value", [.bool b])], .bool => pure (Value.bool b)
    | [("int64_value", _)], _ | [("bool_value", _)], _ =>
      .error (.inconsistent v.type "the value is of another kind than its type")
    | f :: _, _ => .error (.field v.type f.1)

/-- One argument or the result of a signature: type, how often, cardinality. -/
def readSigArg (m : Msg) : R (SqlType × Int × String) := do
  only m ["kind", "type", "num_occurrences", "options"]
  expect m "kind" (.enum "ARG_KIND_EXPR_FIXED")
  let _ ← req m "kind"
  let t ← readSqlType (← reqMsg m "type")
  let n ← reqInt m "num_occurrences"
  let o ← reqMsg m "options"
  only o ["cardinality", "extra_relation_input_columns_allowed"]
  expect o "extra_relation_input_columns_allowed" (.bool true)
  let c ← reqEnum o "cardinality"
  pure (t, n, c)

/-- The types an argument of a signature stands for. -/
def expandArg (sig : Msg) (x : SqlType × Int × String) : R (List SqlType) :=
  let (t, n, c) := x
  if c = "REQUIRED" then
    if n = 1 then .ok [t] else .error (.inconsistent sig.type "a REQUIRED argument does not occur once")
  else if c = "OPTIONAL" then
    if n = 0 then .ok [] else if n = 1 then .ok [t]
    else .error (.inconsistent sig.type "an OPTIONAL argument occurs more than once")
  else if c = "REPEATED" then
    if n < 0 then .error (.inconsistent sig.type "a REPEATED argument occurs a negative number of times")
    else .ok (List.replicate n.toNat t)
  else .error (.value sig.type "cardinality" c "REQUIRED, OPTIONAL, REPEATED")

/-- The signature of a call as the analyzer resolved it, and its signature number. -/
def readSignature (m : Msg) : R (Signature × Int) := do
  only m ["argument", "return_type", "context_id", "options"]
  let args ← (← manyMsg m "argument").mapM readSigArg
  let params ← args.mapM (expandArg m)
  let (ret, n, c) ← readSigArg (← reqMsg m "return_type")
  if c ≠ "REQUIRED" ∨ n ≠ 1 then .error (.inconsistent m.type "the result does not occur exactly once")
  else
    let id ← reqInt m "context_id"
    let o ← reqMsg m "options"
    only o ["is_deprecated", "uses_operation_collation"]
    expect o "is_deprecated" (.bool false)
    pure (⟨params.flatten, ret⟩, id)

/-- A text for a signature, for refusal messages. -/
def showSignature (s : Signature) : String :=
  let name : SqlType → String := fun t => match t with
    | .bool => "BOOL"
    | .int64 => "INT64"
  "(" ++ ", ".intercalate (s.params.map name) ++ ") -> " ++ name s.ret

mutual
/-- 意味: 式（`AnyResolvedExprProto`）を読む。定数、列の参照、関数の呼び出しのいずれか。`fuel` は
入れ子の深さの残り。 -/
def readExpr (scope : List Col) : (fuel : Nat) → Msg → R Expr
  | 0, m => .error (.inconsistent m.type "nested too deeply")
  | fuel + 1, m =>
    match arm m with
    | .error e => .error e
    | .ok ("resolved_literal_node", x) => do
      only x ["parent", "value", "has_explicit_type", "float_literal_id",
        "preserve_in_literal_remover"]
      expect x "has_explicit_type" (.bool false)
      expect x "float_literal_id" (.int 0)
      expect x "preserve_in_literal_remover" (.bool false)
      let t ← readExprType (← reqMsg x "parent")
      let v ← readValue t (← reqMsg x "value")
      pure (.lit t v)
    | .ok ("resolved_column_ref_node", x) => do
      only x ["parent", "column", "is_correlated"]
      expect x "is_correlated" (.bool false)
      let c ← readCol (← reqMsg x "column")
      if !scope.contains c then .error (strayRef x.type c)
      else
      match c.type with
      | .noValue k => .error (.noValueRead c.table c.name k)
      | .known s =>
        let t ← readExprType (← reqMsg x "parent")
        if s = t then pure (.colRef c.id t)
        else .error (.inconsistent x.type "the type of the reference is not the type of the column")
    | .ok ("resolved_function_call_base_node", b) =>
      match arm b with
      | .error e => .error e
      | .ok ("resolved_function_call_node", x) =>
        match only x ["parent", "function_call_info"], expectEmpty x "function_call_info",
            reqMsg x "parent" with
        | .error e, _, _ | _, .error e, _ | _, _, .error e => .error e
        | .ok _, .ok _, .ok p =>
          match only p ["parent", "function", "signature", "argument_list", "error_mode"],
              reqMsg p "parent", reqMsg p "function", reqMsg p "signature", manyMsg p "argument_list",
              reqEnum p "error_mode" with
          | .ok _, .ok pe, .ok fn, .ok sg, .ok argMsgs, .ok mode =>
            match readExprType pe, only fn ["name"], reqStr fn "name", readSignature sg,
                readExprs scope fuel argMsgs with
            | .ok t, .ok _, .ok name, .ok (sig, id), .ok args =>
              if mode ≠ "DEFAULT_ERROR_MODE" ∧ mode ≠ "SAFE_ERROR_MODE" then
                .error (.value p.type "error_mode" mode "DEFAULT_ERROR_MODE, SAFE_ERROR_MODE")
              else if sig.params ≠ args.map Expr.type then
                .error (.inconsistent p.type
                  "the argument types of the signature are not the types of the arguments")
              else if sig.ret ≠ t then
                .error (.inconsistent p.type "the result type of the signature is not the type of the call")
              else
                match builtin? name id with
                | none => .error (.function name id (showSignature sig))
                | some f =>
                  let ref : FnRef := ⟨f, mode == "SAFE_ERROR_MODE"⟩
                  if (Registry.core.entry ref sig).isSome then .ok (.call ref sig args)
                  else .error (.function name id (showSignature sig))
            | .error e, _, _, _, _ | _, .error e, _, _, _ | _, _, .error e, _, _
            | _, _, _, .error e, _ | _, _, _, _, .error e => .error e
          | .error e, _, _, _, _, _ | _, .error e, _, _, _, _ | _, _, .error e, _, _, _
          | _, _, _, .error e, _, _ | _, _, _, _, .error e, _ | _, _, _, _, _, .error e => .error e
      | .ok (other, _) => .error (.node b.type other)
    | .ok (other, _) => .error (.node m.type other)
/-- The expressions of a list, in order. -/
def readExprs (scope : List Col) : (fuel : Nat) → List Msg → R (List Expr)
  | _, [] => .ok []
  | fuel, m :: ms =>
    match readExpr scope fuel m, readExprs scope fuel ms with
    | .ok e, .ok es => .ok (e :: es)
    | .error e, _ | _, .error e => .error e
end

/-! ## Scans -/

/-- The column list of a scan, from its `ResolvedScanProto`. -/
def readScanCols (m : Msg) : R (List Col) := do
  only m ["column_list", "is_ordered", "node_source"]
  expect m "is_ordered" (.bool false)
  expect m "node_source" (.str "")
  (← manyMsg m "column_list").mapM readCol

/-- The first column of `cols` that is neither the column of a computed column nor a
column of the input (each with exactly this id, table name, name and type). -/
def strayColumn (cols input : List Col) (computed : List Col) : Option Col :=
  cols.find? fun c => !(computed.contains c || input.contains c)

/-- 意味: 走査（`AnyResolvedScanProto`）を読む。走査の木と、その走査が上に渡す列の一覧。`fuel` は
入れ子の深さの残り。 -/
def readScan : (fuel : Nat) → Msg → R (Scan × List Col)
  | 0, m => .error (.inconsistent m.type "nested too deeply")
  | fuel + 1, m =>
    match arm m with
    | .error e => .error e
    | .ok ("resolved_table_scan_node", x) => do
      only x ["parent", "table", "column_index_list", "alias", "read_as_row_type", "name_string"]
      expect x "read_as_row_type" (.bool false)
      expect x "name_string" (.str "")
      let cols ← readScanCols (← reqMsg x "parent")
      let t ← reqMsg x "table"
      only t ["name", "serialization_id", "full_name"]
      let name ← reqStr t "name"
      expect t "full_name" (.str name)
      expect t "serialization_id" (.int 0)
      let idx ← (many x "column_index_list").mapM fun v =>
        match v with
        | .int i =>
          if i < 0 then .error (.inconsistent x.type "a column index is negative") else pure i.toNat
        | _ => .error (.inconsistent x.type "column_index_list is not a list of integers")
      if idx.length ≠ cols.length then
        .error (.inconsistent x.type "column_index_list and column_list have different lengths")
      else
        pure (.table name ((cols.zip idx).map fun (c, i) => ⟨c.id, i, c.name, c.type⟩), cols)
    | .ok ("resolved_filter_scan_node", x) =>
      match only x ["parent", "input_scan", "filter_expr"], reqMsg x "parent", reqMsg x "input_scan",
          reqMsg x "filter_expr" with
      | .ok _, .ok p, .ok i, .ok f =>
        match readScanCols p, readScan fuel i with
        | .ok cols, .ok (input, inCols) =>
          match readExpr inCols Proto.maxDepth f with
          | .ok pred =>
            if pred.type ≠ .bool then .error (.inconsistent x.type "filter_expr is not of type BOOL")
            else if cols ≠ inCols then
              .error (.value x.type "column_list" "another list than the columns of the input scan"
                "exactly the columns of the input scan")
            else .ok (.filter input pred, cols)
          | .error e => .error e
        | .error e, _ | _, .error e => .error e
      | .error e, _, _, _ | _, .error e, _, _ | _, _, .error e, _ | _, _, _, .error e => .error e
    | .ok ("resolved_project_scan_node", x) =>
      match only x ["parent", "expr_list", "input_scan"], reqMsg x "parent", reqMsg x "input_scan",
          manyMsg x "expr_list" with
      | .ok _, .ok p, .ok i, .ok es =>
        match readScanCols p, readScan fuel i with
        | .ok cols, .ok (input, inCols) =>
          match (es.mapM fun (e : Msg) => do
              only e ["column", "expr"]
              let c ← readCol (← reqMsg e "column")
              let ex ← readExpr inCols Proto.maxDepth (← reqMsg e "expr")
              if c.type ≠ Ty.known ex.type then
                .error (.inconsistent e.type "the type of the column is not the type of its expression")
              else pure (c, ex)) with
          | .ok computed =>
            match strayColumn cols inCols (computed.map (·.1)) with
            | some c =>
              .error (.inconsistent x.type
                ("column " ++ c.name ++ " (id " ++ toString c.id ++
                  ") of column_list is neither the column of a computed column nor a column of the input, with this id, table name, name and type"))
            | none =>
              .ok (.project input (cols.map Col.id) (computed.map fun (c, e) => (c.id, e)), cols)
          | .error e => .error e
        | .error e, _ | _, .error e => .error e
      | .error e, _, _, _ | _, .error e, _, _ | _, _, .error e, _ | _, _, _, .error e => .error e
    | .ok (other, _) => .error (.node m.type other)

/-! ## The statement -/

/-- 意味: 解析器の答え（`AnalyzeResponse`）から、解析を終えた問い合わせ文を読む。表に無い項目、
期待と違う値、知らない種類のノード、値の意味論が扱わない型の式、レジストリに無い関数は、理由を
つけて断る。答えが自分自身と食い違うときは、道具の側の失敗として断る。

例: `SELECT order_id FROM t WHERE NOT is_cancelled` の答えは、テーブルの走査の上に絞り込み、
その上に列の選択が載った木と、出力の列（`order_id`）になる。 -/
def read (response : Msg) : R QueryStmt := do
  if response.type ≠ "googlesql.local_service.AnalyzeResponse" then
    .error (.inconsistent response.type "not an AnalyzeResponse")
  else
    only response ["resolved_statement"]
    let (kind, stmt) ← arm (← reqMsg response "resolved_statement")
    if kind ≠ "resolved_query_stmt_node" then
      .error (.node "googlesql.AnyResolvedStatementProto" kind)
    else
      only stmt ["output_column_list", "is_value_table", "query"]
      expect stmt "is_value_table" (.bool false)
      let (scan, cols) ← readScan Proto.maxDepth (← reqMsg stmt "query")
      let output ← (← manyMsg stmt "output_column_list").mapM fun (o : Msg) => do
        only o ["name", "column"]
        let name ← reqStr o "name"
        let c ← readCol (← reqMsg o "column")
        if cols.contains c then pure (name, c.id)
        else
          .error (.inconsistent o.type
            ("output column " ++ name ++
              " is not a column of the query's scan with this id, table name, name and type"))
      if output.isEmpty then
        .error (.inconsistent stmt.type "output_column_list is empty: a query statement without an output column")
      else pure ⟨output, scan⟩

end Flowtract.Resolved
